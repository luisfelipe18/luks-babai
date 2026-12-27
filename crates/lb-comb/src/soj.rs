// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §5.2, Thm. 5.3, Prop. 5.7, Prop. 5.8]` Complete three-part **Split-or-Johnson**:
//!
//! 1. **Top-level `split_or_johnson`** (`Thm. 5.3`, p. 25): imprimitive reddest-disconnected
//!    split + uniprimitive 1-point `(aqua, beige, cyan)` bipartite reduction;
//! 2. **Bipartite Split-or-Johnson** (`Prop. 5.7`, "Una partita a poker"): twin-size/degree
//!    partition, complete $d_1$-uniform hypergraph Johnson detection, minimal-$d$ incidence-count
//!    hypergraph coloring (`Eq. 5`), `Ex. 5.5` zero-cost $V_2$-twin reduction, Design Lemma
//!    ($\alpha = 2/3$), combined $V_1' \cup V_2$ 2-WL refinement, and recursion;
//! 3. **Coherent Split-or-Johnson** (`Prop. 5.8`, with Babai's Jan 2017 non-forking UPCC fix):
//!    imprimitive $C_1$, imprimitive $C_2$ (`violet` check + `Ex. 2.18` `green` block contraction),
//!    and uniprimitive $C_1, C_2$ 1-point `(L_violet(y), L_blue(y))` non-forking reduction.

use std::collections::{BTreeMap, BTreeSet};

use lb_perm::Perm;

use crate::bipartite::BipartiteGraph;
use crate::coherent::{ClassicalCoherentConfig, ClassicalConfig};
use crate::design::{design_lemma, design_lemma_at, DesignOutcome, Rational};
use crate::error::CombError;
use crate::indexer::canonical_index;
use crate::johnson::{binom_u128, johnson_embedding_from_complete_hypergraph, JohnsonEmbedding};
use crate::kconfig::f2_to_configuration;
use crate::partition::{ColorClassPartition, ColoredPartition};
use crate::rel::{checked_tuple_count, index_to_tuple, KPartition};
use crate::twins::{bipartite_v1_twins, twin_classes_kconfig};
use crate::wl::{weisfeiler_leman_k, wl_2};
use crate::Color;

/// Maximum $V_2^d$ tuple table size used inside `bipartite_soj` before falling back to small-$|V_2|$ pinning.
const MAX_SOJ_DESIGN_TABLE: usize = 250_000;

/// Small-$|V_1|$ base threshold (`[HBD Prop. 5.7, l. 1530 & l. 1564]`: ensures $|V_1|/2 + 1 \le 2|V_1|/3$).
const SMALL_V1_THRESHOLD: usize = 6;

/// `[HBD §5.2]` Kind of non-canonical pinning choice recorded in a Split-or-Johnson transcript.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SojPinKind {
    /// Root point $x \in \Gamma$ in `Thm. 5.3`.
    RootPoint,
    /// Ordered $\ell$-tuple in $V_2^\ell$ chosen by `Design Lemma` (`Prop. 5.1`) inside `Prop. 5.7`.
    DesignTuple {
        /// Tuple length $\ell$ ($0 \le \ell < d$).
        ell: usize,
        /// `true` if Option 1 (`AlphaColoring`), `false` if Option 2 (`NonCliqueDominant`).
        is_alpha_coloring: bool,
    },
    /// Single vertex $y \in C_2$ chosen in `Coherent Split-or-Johnson` (`Prop. 5.8`).
    CoherentPoint,
    /// Small-$|V_1|$ fallback: pins an ordering of all vertices of $V_1$ (`[HBD l. 1530]`).
    SmallV1All {
        /// Number of pinned vertices $|V_1|$.
        count: usize,
    },
    /// Small-$|V_2|$ fallback: pins an ordering of all vertices of $V_2$ (`[HBD l. 1532]`).
    SmallV2All {
        /// Number of pinned vertices $|V_2|$.
        count: usize,
    },
}

/// `[HBD §5.2]` One recorded non-canonical pinning step during Split-or-Johnson execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SojPinRecord {
    /// Category of pinning step.
    pub kind: SojPinKind,
    /// Size of the pool from which items were chosen.
    pub pool_size: usize,
    /// Local indices inside the pool that were pinned.
    pub chosen_local: Vec<usize>,
    /// Ambient $\Gamma$-vertex witnesses representing each chosen pool item
    /// (`[v]` for a single vertex, or sorted block members after `Ex. 2.18` contraction).
    pub chosen_witnesses: Vec<Vec<u32>>,
}

/// `[HBD §5.2, Thm. 5.3]` Structural output of Split-or-Johnson on $\Gamma$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SojOutcome {
    /// A valid canonical colored $\alpha$-partition / $\alpha$-coloring splitting $\Gamma$.
    Split(ColoredPartition),
    /// A certified Johnson scheme $\mathscr{J}(m, k)$ embedded in a large subset $\Gamma_0 \subseteq \Gamma$
    /// with $|\Gamma_0| \ge \alpha |\Gamma|$ ($|\Gamma_0| = \binom{m}{k}$).
    Johnson {
        /// Sorted ambient vertices $\Gamma_0 \subseteq \Gamma$ hosting the Johnson scheme.
        subset: Vec<u32>,
        /// Certified Johnson embedding on `0..subset.len()`.
        embedding: JohnsonEmbedding,
    },
}

impl SojOutcome {
    /// For a [`SojOutcome::Johnson`], returns the $m$ ground-element stars mapped back to sorted
    /// ambient $\Gamma$-vertex subsets and sorted canonically (for permutation-invariance testing).
    #[must_use]
    pub fn canonical_ambient_johnson_stars(&self) -> Option<Vec<Vec<u32>>> {
        let Self::Johnson { subset, embedding } = self else {
            return None;
        };
        let mut stars: Vec<Vec<u32>> = embedding
            .ground_sets
            .iter()
            .map(|star| {
                let mut ambient: Vec<u32> = star.iter().map(|&loc| subset[loc as usize]).collect();
                ambient.sort_unstable();
                ambient
            })
            .collect();
        stars.sort();
        Some(stars)
    }
}

/// `[HBD §5.2]` Complete result of a Split-or-Johnson run, including its replayable pin transcript
/// and deterministic branch labels (used for `WO-07` alignment and `WO-12` branch coverage).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SojResult {
    /// Returned Split or embedded Johnson scheme.
    pub outcome: SojOutcome,
    /// Sequence of algorithmic branch tags hit during this run.
    pub branch_trace: Vec<&'static str>,
    /// Recorded sequence of non-canonical pinning steps.
    pub pin_steps: Vec<SojPinRecord>,
    /// Upper bound on subgroup index $[\Sym(\Gamma) : H] \le \prod \text{branching\_factor}$.
    pub index_bound: u128,
}

impl SojResult {
    /// Maps the recorded ambient witness choices through permutation `perm` ($v \mapsto v^{\text{perm}}$)
    /// for replay on a relabeled configuration $\mathfrak{X}^{\text{perm}}$.
    #[must_use]
    pub fn map_witnesses(&self, perm: &Perm) -> Vec<Vec<Vec<u32>>> {
        self.pin_steps
            .iter()
            .map(|step| {
                step.chosen_witnesses
                    .iter()
                    .map(|w| {
                        let mut mapped: Vec<u32> = w.iter().map(|&v| perm.apply(v)).collect();
                        mapped.sort_unstable();
                        mapped
                    })
                    .collect()
            })
            .collect()
    }
}

/// `[HBD §5.2, Prop. 5.8]` Output of Coherent Split-or-Johnson on $(C_1 \sqcup C_2, c)$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoherentSojOutcome {
    /// A colored $(1/2)$-partition / $(1/2)$-coloring of $C_1$ (ambient vertex labels).
    SplitC1(Vec<ColorClassPartition>),
    /// Reduced bipartite graph $(W_1, W_2; A')$ with $W_1 \subseteq C_1$, $|W_1| \ge |C_1|/2$,
    /// $|W_2| \le |C_2|/2$, max $W_1$-twin class $\le |W_1|/2$, plus ambient witnesses for $W_2$.
    ReducedBipartite {
        /// Reduced bipartite graph with ambient labels on $W_1$.
        graph: BipartiteGraph,
        /// Ambient $\Gamma$-witnesses for each vertex/block of $W_2$.
        w2_witnesses: Vec<Vec<u32>>,
        /// Discarded vertices $C_1 \setminus W_1$ (empty unless `W_1` strictly shrank in the UPCC branch).
        discarded_c1: Vec<u32>,
    },
}

/// Mode controlling how non-canonical pinning choices are obtained during execution.
enum ChoiceMode<'a> {
    /// Search mode: deterministically select the first valid canonical choice at each step.
    Search,
    /// Replay mode: look up pre-recorded ambient witnesses at each step.
    Replay {
        steps: &'a [Vec<Vec<u32>>],
        cursor: usize,
    },
}

impl<'a> ChoiceMode<'a> {
    /// Looks up the local pool index of a witness inside `pool_witnesses`.
    fn resolve_single(
        &mut self,
        pool_witnesses: &[Vec<u32>],
        default_idx: usize,
    ) -> Result<usize, CombError> {
        match self {
            Self::Search => Ok(default_idx),
            Self::Replay { steps, cursor } => {
                let step = steps.get(*cursor).ok_or(CombError::InvalidPartition {
                    reason: "replay transcript ended prematurely",
                })?;
                *cursor += 1;
                if step.len() != 1 {
                    return Err(CombError::InvalidPartition {
                        reason: "replay step arity mismatch (expected 1 witness)",
                    });
                }
                pool_witnesses.iter().position(|w| w == &step[0]).ok_or(
                    CombError::InvalidPartition {
                        reason: "replay witness not found in current canonical pool",
                    },
                )
            }
        }
    }

    /// Resolves a tuple of witnesses inside `pool_witnesses`, or returns `None` in Search mode.
    fn take_replay_tuple(
        &mut self,
        pool_witnesses: &[Vec<u32>],
    ) -> Result<Option<Vec<usize>>, CombError> {
        match self {
            Self::Search => Ok(None),
            Self::Replay { steps, cursor } => {
                let step = steps.get(*cursor).ok_or(CombError::InvalidPartition {
                    reason: "replay transcript ended prematurely",
                })?;
                *cursor += 1;
                let mut indices = Vec::with_capacity(step.len());
                for w in step {
                    let pos = pool_witnesses.iter().position(|cand| cand == w).ok_or(
                        CombError::InvalidPartition {
                            reason: "replay tuple witness not found in current pool",
                        },
                    )?;
                    indices.push(pos);
                }
                Ok(Some(indices))
            }
        }
    }
}

/// Internal mutable recorder shared across the three Split-or-Johnson routines.
struct SojTracker<'a> {
    mode: ChoiceMode<'a>,
    branch_trace: Vec<&'static str>,
    pin_steps: Vec<SojPinRecord>,
    index_bound: u128,
}

impl<'a> SojTracker<'a> {
    fn new(mode: ChoiceMode<'a>) -> Self {
        Self {
            mode,
            branch_trace: Vec::new(),
            pin_steps: Vec::new(),
            index_bound: 1,
        }
    }

    fn record_branch(&mut self, tag: &'static str) {
        self.branch_trace.push(tag);
    }

    fn record_pin(
        &mut self,
        kind: SojPinKind,
        pool_witnesses: &[Vec<u32>],
        chosen_local: Vec<usize>,
        factor: u128,
    ) {
        let chosen_witnesses: Vec<Vec<u32>> = chosen_local
            .iter()
            .map(|&idx| pool_witnesses[idx].clone())
            .collect();
        self.pin_steps.push(SojPinRecord {
            kind,
            pool_size: pool_witnesses.len(),
            chosen_local,
            chosen_witnesses,
        });
        self.index_bound = self.index_bound.saturating_mul(factor.max(1));
    }
}

/// Computes `n!` saturated to `u128` for index-bound accounting.
fn factorial_u128(n: usize) -> u128 {
    let mut acc: u128 = 1;
    for k in 2..=n {
        acc = acc.saturating_mul(k as u128);
    }
    acc
}

/// Computes `base^exp` saturated to `u128`.
fn pow_u128(base: usize, exp: usize) -> u128 {
    let mut acc: u128 = 1;
    for _ in 0..exp {
        acc = acc.saturating_mul(base as u128);
    }
    acc
}

/// Checks whether the largest twin class of $V_1$ in `bg` has size $\le 2 |V_1| / 3$.
fn v1_twins_within_two_thirds(bg: &BipartiteGraph) -> bool {
    let n1 = bg.len_v1();
    let max_t = bipartite_v1_twins(bg)
        .into_iter()
        .map(|c| c.len())
        .max()
        .unwrap_or(0);
    max_t * 3 <= n1 * 2
}

/// Checks whether the largest twin class of $V_1$ in `bg` has size $\le |V_1| / 2$.
fn v1_twins_within_half(bg: &BipartiteGraph) -> bool {
    let n1 = bg.len_v1();
    let max_t = bipartite_v1_twins(bg)
        .into_iter()
        .map(|c| c.len())
        .max()
        .unwrap_or(0);
    max_t * 2 <= n1
}

/// `[HBD Ex. 5.5]` Given a bipartite graph `bg = (V_1', V_2; A)` with NO twins in $V_1'$ and a
/// subset `s_local ⊆ 0..len_v2()` ($0 < |S| < |V_2|$), picks the canonical acceptable side
/// (`S` first if its max $V_1'$-twin class is $\le \frac{2}{3} |V_1'|$, otherwise `V_2 \ S`).
fn pick_ex55_side(
    bg: &BipartiteGraph,
    v2_witnesses: &[Vec<u32>],
    s_local: &[usize],
) -> (BipartiteGraph, Vec<Vec<u32>>) {
    let n1 = bg.len_v1();
    let n2 = bg.len_v2();
    let all_v1: Vec<usize> = (0..n1).collect();

    let sub_s = bg.induce_local(&all_v1, s_local);
    if v1_twins_within_two_thirds(&sub_s) {
        let w_s: Vec<Vec<u32>> = s_local.iter().map(|&j| v2_witnesses[j].clone()).collect();
        return (sub_s, w_s);
    }

    let mut in_s = vec![false; n2];
    for &j in s_local {
        in_s[j] = true;
    }
    let comp_local: Vec<usize> = (0..n2).filter(|&j| !in_s[j]).collect();
    let sub_comp = bg.induce_local(&all_v1, &comp_local);
    debug_assert!(
        v1_twins_within_two_thirds(&sub_comp),
        "[HBD Ex. 5.5] at least one side of V_2 partition must avoid > 2/3 twin class in V_1'"
    );
    let w_comp: Vec<Vec<u32>> = comp_local
        .iter()
        .map(|&j| v2_witnesses[j].clone())
        .collect();
    (sub_comp, w_comp)
}

/// `[HBD Prop. 5.7, l. 1570]` Builds a canonical union $S \subset V_2$ of color classes from a
/// $(2/3)$-coloring of $V_2$ satisfying $|V_2|/3 < |S| \le 2|V_2|/3$.
fn greedy_balanced_color_subset(coloring: &[Color]) -> Vec<usize> {
    let n2 = coloring.len();
    let mut by_col: BTreeMap<Color, Vec<usize>> = BTreeMap::new();
    for (idx, &c) in coloring.iter().enumerate() {
        by_col.entry(c).or_default().push(idx);
    }
    // If any class has size > n2/3, choose the lowest-ID (reddest) such class.
    for verts in by_col.values() {
        if verts.len() * 3 > n2 {
            debug_assert!(verts.len() * 3 <= n2 * 2);
            return verts.clone();
        }
    }
    // Otherwise accumulate classes from lowest ID upward until total > n2/3 (guaranteed <= 2*n2/3).
    let mut acc = Vec::new();
    for verts in by_col.into_values() {
        acc.extend(verts);
        if acc.len() * 3 > n2 {
            break;
        }
    }
    acc.sort_unstable();
    debug_assert!(acc.len() * 3 > n2 && acc.len() * 3 <= n2 * 2);
    acc
}

/// `[HBD Prop. 5.7, Eq. (5), ll. 1543–1558]` Attempts to construct a non-constant $d$-ary
/// incidence-count `KPartition` on $V_2^d$ for the smallest $d \in [2, d_1]$ with
/// $2d \le |V_2|$ and $|V_2|^d \le \text{MAX\_SOJ\_DESIGN\_TABLE}$.
///
/// Returns `Ok(Some((d, kpartition)))`, or `Ok(None)` if no valid $d$ fits (indicating $|V_2|$ is
/// small enough for the `[HBD l. 1532]` small-$|V_2|$ base case).
fn build_hypergraph_d_partition(
    bg: &BipartiteGraph,
    d1: usize,
) -> Result<Option<(usize, KPartition)>, CombError> {
    let n1 = bg.len_v1();
    let n2 = bg.len_v2();
    let max_d = d1.min(n2 / 2).min(4);
    if max_d < 2 {
        return Ok(None);
    }

    // Precompute sorted neighborhoods (hyperedges H in H) once.
    let hyperedges: Vec<Vec<usize>> = (0..n1).map(|i| bg.neighbors_of_v1(i)).collect();

    for d in 2..=max_d {
        let Ok(total) = checked_tuple_count(n2, d) else {
            break;
        };
        if total > MAX_SOJ_DESIGN_TABLE {
            break;
        }

        // Accumulate counts directly on distinct d-subsets by iterating over hyperedges
        // (for small d <= 4, counting via subsets of each hyperedge is O(n1 * C(d1, d))!).
        let mut raw_colors = vec![0 as Color; total]; // 0 = non-distinct tuple ("gray"); count + 1 = distinct tuple.
        let mut tuple = vec![0u32; d];
        let mut distinct_seen = false;
        let mut first_distinct_val: Option<Color> = None;
        let mut non_constant = false;

        // First mark all distinct d-tuples with base value 1 (meaning incidence count 0).
        for (idx, slot) in raw_colors.iter_mut().enumerate() {
            index_to_tuple(n2, idx, &mut tuple);
            let mut all_distinct = true;
            for a in 0..d {
                for b in (a + 1)..d {
                    if tuple[a] == tuple[b] {
                        all_distinct = false;
                        break;
                    }
                }
                if !all_distinct {
                    break;
                }
            }
            if all_distinct {
                *slot = 1;
            }
        }

        // For each hyperedge H, increment every ordered d-tuple of distinct elements of H.
        fn add_edge_tuples(
            edge: &[usize],
            d: usize,
            n2: usize,
            chosen: &mut Vec<usize>,
            used: &mut [bool],
            raw: &mut [Color],
        ) {
            if chosen.len() == d {
                let mut idx = 0usize;
                for &v in chosen.iter() {
                    idx = idx * n2 + v;
                }
                raw[idx] += 1;
                return;
            }
            for (pos, &v) in edge.iter().enumerate() {
                if !used[pos] {
                    used[pos] = true;
                    chosen.push(v);
                    add_edge_tuples(edge, d, n2, chosen, used, raw);
                    chosen.pop();
                    used[pos] = false;
                }
            }
        }

        let mut chosen = Vec::with_capacity(d);
        let mut used = vec![false; d1];
        for edge in &hyperedges {
            debug_assert_eq!(edge.len(), d1);
            used.fill(false);
            chosen.clear();
            add_edge_tuples(edge, d, n2, &mut chosen, &mut used, &mut raw_colors);
        }

        for &val in &raw_colors {
            if val == 0 {
                continue;
            }
            if !distinct_seen {
                distinct_seen = true;
                first_distinct_val = Some(val);
            } else if Some(val) != first_distinct_val {
                non_constant = true;
                break;
            }
        }

        if non_constant {
            let part = KPartition::new(n2, d, raw_colors)?;
            return Ok(Some((d, part)));
        }
    }

    Ok(None)
}

/// `[HBD Prop. 5.7, l. 1580]` Builds the combined classical configuration on $V_1' \sqcup V_2$
/// merging the bipartite edges $A$ with the Design-Lemma coloring on $V_2$ and the non-clique
/// coherent configuration $\mathfrak{Y}$ on $C \subseteq V_2$.
fn build_combined_v1_v2_config(
    bg: &BipartiteGraph,
    design_vcol: &[Color],
    dom_set: &[u32],
    y_coh: &ClassicalCoherentConfig,
) -> Result<ClassicalConfig, CombError> {
    let n1 = bg.len_v1();
    let n2 = bg.len_v2();
    let total_v = n1 + n2;

    let mut pos_in_dom: Vec<Option<usize>> = vec![None; n2];
    for (idx, &v) in dom_set.iter().enumerate() {
        pos_in_dom[v as usize] = Some(idx);
    }

    // 7-tuple key per pair (a, b) guaranteeing Def. 2.5 (a) & (b) automatically!
    // (is_diag, side_a, side_b, vcol_a, vcol_b, edge_ab, edge_ba)
    let mut keys: Vec<(bool, u8, u8, Color, Color, Color, Color)> =
        Vec::with_capacity(total_v * total_v);

    let edge_tag = |a: usize, b: usize| -> Color {
        if a == b {
            return 0;
        }
        match (a < n1, b < n1) {
            (true, true) => 0,
            (true, false) => u32::from(bg.has_edge(a, b - n1)),
            (false, true) => u32::from(bg.has_edge(b, a - n1)),
            (false, false) => {
                let va = a - n1;
                let vb = b - n1;
                if let (Some(pa), Some(pb)) = (pos_in_dom[va], pos_in_dom[vb]) {
                    y_coh.color(pa, pb) + 1
                } else {
                    0
                }
            }
        }
    };

    for a in 0..total_v {
        let side_a = u8::from(a >= n1);
        let vcol_a = if a < n1 { 0 } else { design_vcol[a - n1] };
        for b in 0..total_v {
            let side_b = u8::from(b >= n1);
            let vcol_b = if b < n1 { 0 } else { design_vcol[b - n1] };
            let e_ab = edge_tag(a, b);
            let e_ba = edge_tag(b, a);
            keys.push((a == b, side_a, side_b, vcol_a, vcol_b, e_ab, e_ba));
        }
    }

    let indexed = canonical_index(&keys);
    let cfg = ClassicalConfig::from_indexed(total_v, indexed.colors, indexed.palette.len());
    debug_assert!(cfg.is_valid_configuration());
    Ok(cfg)
}

/// `[HBD §5.2, Prop. 5.8 (with Jan 2017 non-forking UPCC fix)]` Coherent Split-or-Johnson on
/// a two-class coherent configuration $\mathfrak{X} = (C_1 \sqcup C_2, c)$ with $|C_1| > |C_2|$
/// and neither $c|_{C_1 \times C_2}$ nor $c|_{C_2 \times C_2}$ constant.
fn coherent_soj_inner(
    cfg: &ClassicalCoherentConfig,
    c1_local: &[usize],
    c2_local: &[usize],
    c1_ambient: &[u32],
    c2_witnesses: &[Vec<u32>],
    tracker: &mut SojTracker<'_>,
) -> Result<CoherentSojOutcome, CombError> {
    let n1 = c1_local.len();
    let n2 = c2_local.len();
    debug_assert!(n1 > n2 && n2 >= 2);

    let c1_u32: Vec<u32> = c1_local.iter().map(|&v| v as u32).collect();
    let xc1 = cfg.induce_subset(&c1_u32)?.into_coherent()?;
    debug_assert!(
        !xc1.is_clique(),
        "[HBD Prop. 5.8, l. 1660] Fisher's inequality forbids C_1 clique when |C_1| > |C_2|"
    );

    // Step 1 (l. 1662): If X[C_1] is imprimitive, reddest disconnected relation splits C_1!
    if let Some((_, comps)) = xc1.reddest_disconnected_relation()? {
        tracker.record_branch("soj.coherent.c1_imprimitive");
        let parts: Vec<Vec<u32>> = comps
            .into_iter()
            .map(|comp| comp.into_iter().map(|i| c1_ambient[i as usize]).collect())
            .collect();
        return Ok(CoherentSojOutcome::SplitC1(vec![ColorClassPartition {
            color: 0,
            parts,
        }]));
    }

    // Step 2: Check cross-degrees d_k = |{x in C_1 : c(x, w) = k}| (independent of w in C_2).
    let w0 = c2_local[0];
    let mut cross_deg: BTreeMap<Color, usize> = BTreeMap::new();
    for &x in c1_local {
        *cross_deg.entry(cfg.color(x, w0)).or_insert(0) += 1;
    }
    let violet = cross_deg
        .iter()
        .find(|(_, &deg)| deg * 2 > n1)
        .map(|(&col, _)| col);

    // Inspect X[C_2] (guaranteed non-clique by Prop. 5.8 hypothesis).
    let c2_u32: Vec<u32> = c2_local.iter().map(|&v| v as u32).collect();
    let xc2 = cfg.induce_subset(&c2_u32)?.into_coherent()?;
    debug_assert!(!xc2.is_clique());

    // Case 2A (ll. 1669–1705): X[C_2] is imprimitive!
    if let Some((_, c2_blocks)) = xc2.reddest_disconnected_relation()? {
        let Some(violet_col) = violet else {
            // No cross-color has degree > |C_1|/2: pin 1 vertex y in C_2 for a (1/2)-coloring of C_1.
            tracker.record_branch("soj.coherent.no_violet");
            let y_idx = tracker.mode.resolve_single(c2_witnesses, 0)?;
            tracker.record_pin(
                SojPinKind::CoherentPoint,
                c2_witnesses,
                vec![y_idx],
                n2 as u128,
            );
            let y_glob = c2_local[y_idx];
            let mut by_col: BTreeMap<Color, Vec<Vec<u32>>> = BTreeMap::new();
            for (i, &x) in c1_local.iter().enumerate() {
                by_col
                    .entry(cfg.color(x, y_glob))
                    .or_default()
                    .push(vec![c1_ambient[i]]);
            }
            let classes = by_col
                .into_iter()
                .enumerate()
                .map(|(cid, (_, parts))| ColorClassPartition {
                    color: cid as Color,
                    parts,
                })
                .collect();
            return Ok(CoherentSojOutcome::SplitC1(classes));
        };

        // Check if any block B_i of C_2 avoids a > |C_1|/2 twin class in (C_1, B_i; G_violet).
        let mut good_block_idx: Option<usize> = None;
        for (b_idx, blk) in c2_blocks.iter().enumerate() {
            let mut edges = Vec::with_capacity(n1 * blk.len());
            for &x in c1_local {
                for &u in blk {
                    edges.push(cfg.color(x, c2_local[u as usize]) == violet_col);
                }
            }
            let cand_v2: Vec<u32> = blk.clone();
            let cand_bg = BipartiteGraph::new(c1_ambient.to_vec(), cand_v2, edges)?;
            if v1_twins_within_half(&cand_bg) {
                good_block_idx = Some(b_idx);
                break;
            }
        }

        if let Some(default_blk) = good_block_idx {
            // Pin 1 element y in B_i (identifying block B_i canonically!).
            tracker.record_branch("soj.coherent.c2_imprim_block");
            let default_y = c2_blocks[default_blk][0] as usize;
            let y_idx = tracker.mode.resolve_single(c2_witnesses, default_y)?;
            tracker.record_pin(
                SojPinKind::CoherentPoint,
                c2_witnesses,
                vec![y_idx],
                n2 as u128,
            );
            let chosen_blk = c2_blocks
                .iter()
                .find(|blk| blk.contains(&(y_idx as u32)))
                .ok_or(CombError::InvalidPartition {
                    reason: "pinned vertex missing from C_2 block system",
                })?;

            let mut edges = Vec::with_capacity(n1 * chosen_blk.len());
            let mut w2_witnesses = Vec::with_capacity(chosen_blk.len());
            for &u in chosen_blk {
                w2_witnesses.push(c2_witnesses[u as usize].clone());
            }
            for &x in c1_local {
                for &u in chosen_blk {
                    edges.push(cfg.color(x, c2_local[u as usize]) == violet_col);
                }
            }
            let v2_ids: Vec<u32> = (0..chosen_blk.len()).map(|j| j as u32).collect();
            let bg = BipartiteGraph::new(c1_ambient.to_vec(), v2_ids, edges)?;
            debug_assert!(v1_twins_within_half(&bg));
            return Ok(CoherentSojOutcome::ReducedBipartite {
                graph: bg,
                w2_witnesses,
                discarded_c1: Vec::new(),
            });
        }

        // Otherwise (ll. 1697–1705): contract C_2 blocks along the reddest cross-color green != violet!
        tracker.record_branch("soj.coherent.c2_imprim_contract");
        let green_col = *cross_deg.keys().find(|&&col| col != violet_col).ok_or(
            CombError::InvalidPartition {
                reason: "cross-coloring C_1 x C_2 cannot be monochromatic in Prop. 5.8",
            },
        )?;

        let mut full_green_edges = Vec::with_capacity(n1 * n2);
        for &x in c1_local {
            for &w in c2_local {
                full_green_edges.push(cfg.color(x, w) == green_col);
            }
        }
        let full_bg = BipartiteGraph::new(
            c1_ambient.to_vec(),
            (0..n2).map(|j| j as u32).collect(),
            full_green_edges,
        )?;
        let blk_usize: Vec<Vec<usize>> = c2_blocks
            .iter()
            .map(|b| b.iter().map(|&u| u as usize).collect())
            .collect();
        let contracted = full_bg.contract_v2_blocks(&blk_usize);
        debug_assert!(!contracted.is_empty_edges() && !contracted.is_complete());
        debug_assert!(v1_twins_within_half(&contracted));

        let contracted_witnesses: Vec<Vec<u32>> = blk_usize
            .iter()
            .map(|blk| {
                let mut w: Vec<u32> = blk
                    .iter()
                    .flat_map(|&u| c2_witnesses[u].iter().copied())
                    .collect();
                w.sort_unstable();
                w.dedup();
                w
            })
            .collect();

        return Ok(CoherentSojOutcome::ReducedBipartite {
            graph: contracted,
            w2_witnesses: contracted_witnesses,
            discarded_c1: Vec::new(),
        });
    }

    // Case 2B (ll. 1707–1736 — Jan 2017 non-forking UPCC fix!): X[C_2] is uniprimitive!
    let y_idx = tracker.mode.resolve_single(c2_witnesses, 0)?;
    tracker.record_pin(
        SojPinKind::CoherentPoint,
        c2_witnesses,
        vec![y_idx],
        n2 as u128,
    );
    let y_glob = c2_local[y_idx];

    let Some(violet_col) = violet else {
        tracker.record_branch("soj.coherent.c2_prim_coloring");
        let mut by_col: BTreeMap<Color, Vec<Vec<u32>>> = BTreeMap::new();
        for (i, &x) in c1_local.iter().enumerate() {
            by_col
                .entry(cfg.color(x, y_glob))
                .or_default()
                .push(vec![c1_ambient[i]]);
        }
        let classes = by_col
            .into_iter()
            .enumerate()
            .map(|(cid, (_, parts))| ColorClassPartition {
                color: cid as Color,
                parts,
            })
            .collect();
        return Ok(CoherentSojOutcome::SplitC1(classes));
    };

    tracker.record_branch("soj.coherent.c2_prim_upcc_fix");
    let mut w1_local_c1: Vec<usize> = Vec::new();
    let mut w1_ambient: Vec<u32> = Vec::new();
    let mut discarded_c1: Vec<u32> = Vec::new();
    for (i, &x) in c1_local.iter().enumerate() {
        if cfg.color(x, y_glob) == violet_col {
            w1_local_c1.push(x);
            w1_ambient.push(c1_ambient[i]);
        } else {
            discarded_c1.push(c1_ambient[i]);
        }
    }
    debug_assert!(w1_local_c1.len() * 2 > n1);

    // Choose the bluest (lowest-ID) off-diagonal color in X[C_2] with 1 <= |L_blue(y)| < |C_2|/2.
    let mut c2_col_deg: BTreeMap<Color, usize> = BTreeMap::new();
    let diag_c2 = cfg.color(y_glob, y_glob);
    for &u in c2_local {
        let col = cfg.color(u, y_glob);
        if col != diag_c2 {
            *c2_col_deg.entry(col).or_insert(0) += 1;
        }
    }
    let blue_col = *c2_col_deg
        .iter()
        .find(|(_, &deg)| deg >= 1 && deg * 2 < n2)
        .map(|(col, _)| col)
        .ok_or(CombError::InvalidPartition {
            reason: "uniprimitive X[C_2] must have an off-diagonal color with degree < |C_2|/2",
        })?;

    let mut w2_local_c2: Vec<usize> = Vec::new();
    let mut w2_witnesses: Vec<Vec<u32>> = Vec::new();
    for (j, &u) in c2_local.iter().enumerate() {
        if cfg.color(u, y_glob) == blue_col {
            w2_local_c2.push(u);
            w2_witnesses.push(c2_witnesses[j].clone());
        }
    }
    debug_assert!(!w2_local_c2.is_empty() && w2_local_c2.len() * 2 < n2);

    let mut edges = Vec::with_capacity(w1_local_c1.len() * w2_local_c2.len());
    for &x in &w1_local_c1 {
        for &u in &w2_local_c2 {
            edges.push(cfg.color(x, u) == violet_col);
        }
    }
    let v2_ids: Vec<u32> = (0..w2_local_c2.len()).map(|j| j as u32).collect();
    let reduced = BipartiteGraph::new(w1_ambient, v2_ids, edges)?;
    debug_assert!(!reduced.is_empty_edges() && !reduced.is_complete());
    debug_assert!(v1_twins_within_half(&reduced));

    Ok(CoherentSojOutcome::ReducedBipartite {
        graph: reduced,
        w2_witnesses,
        discarded_c1,
    })
}

/// Public standalone entry point for Coherent Split-or-Johnson (`[HBD §5.2, Prop. 5.8]`).
pub fn coherent_soj(
    cfg: &ClassicalCoherentConfig,
    c1: &[u32],
    c2: &[u32],
) -> Result<(CoherentSojOutcome, Vec<&'static str>), CombError> {
    let c1_local: Vec<usize> = c1.iter().map(|&v| v as usize).collect();
    let c2_local: Vec<usize> = c2.iter().map(|&v| v as usize).collect();
    let c2_witnesses: Vec<Vec<u32>> = c2.iter().map(|&v| vec![v]).collect();
    let mut tracker = SojTracker::new(ChoiceMode::Search);
    let outcome = coherent_soj_inner(cfg, &c1_local, &c2_local, c1, &c2_witnesses, &mut tracker)?;
    Ok((outcome, tracker.branch_trace))
}

/// Helper: merges `active_classes` with accumulated `discarded_classes`, renumbering color IDs
/// sequentially `0, 1, ...` while preserving canonical order.
fn assemble_v1_split(
    mut discarded: Vec<ColorClassPartition>,
    active: Vec<ColorClassPartition>,
) -> Vec<ColorClassPartition> {
    discarded.extend(active);
    for (cid, cls) in discarded.iter_mut().enumerate() {
        cls.color = cid as Color;
    }
    discarded
}

/// Internal result of `bipartite_soj_inner` on the original $V_1$ set.
enum BipartiteSojOutcome {
    SplitV1(Vec<ColorClassPartition>),
    JohnsonV1 {
        subset: Vec<u32>,
        embedding: JohnsonEmbedding,
    },
}

/// `[HBD §5.2, Prop. 5.7 ("Una partita a poker")]` Recursive Bipartite Split-or-Johnson on
/// `(bg, v2_witnesses)` tracking `orig_v1_len`, `orig_beta`, and previously discarded classes
/// of `orig_v1` so any Split output lifts cleanly to a full partition of `orig_v1`.
fn bipartite_soj_inner(
    bg: &BipartiteGraph,
    v2_witnesses: &[Vec<u32>],
    orig_v1_len: usize,
    orig_beta: Rational,
    mut discarded: Vec<ColorClassPartition>,
    tracker: &mut SojTracker<'_>,
) -> Result<BipartiteSojOutcome, CombError> {
    let n1 = bg.len_v1();
    let n2 = bg.len_v2();

    // If active V_1 already shrank to <= orig_beta * orig_v1_len, we are immediately done!
    if orig_beta.is_within_bound(n1, orig_v1_len) {
        tracker.record_branch("soj.bipartite.shrunk_v1");
        let active_parts: Vec<Vec<u32>> = bg.v1_labels().iter().map(|&v| vec![v]).collect();
        return Ok(BipartiteSojOutcome::SplitV1(assemble_v1_split(
            discarded,
            vec![ColorClassPartition {
                color: 0,
                parts: active_parts,
            }],
        )));
    }

    // Step 2 (l. 1537 — zero-cost twin-size + degree partition of V_1):
    // Run BEFORE small-size fallbacks so complete hypergraphs and twin splits pay 0 index!
    let v1_twins = bipartite_v1_twins(bg);
    let mut by_key: BTreeMap<(usize, usize), Vec<Vec<usize>>> = BTreeMap::new();
    for cls in v1_twins {
        let deg = bg.degree_v1(cls[0]);
        by_key.entry((cls.len(), deg)).or_default().push(cls);
    }

    // Check if there is a singleton twin-size==1 class V_1' of degree d_1 with |V_1'| > orig_beta * orig_v1_len.
    let dom_singleton_key = by_key
        .iter()
        .find(|(&(t_sz, _), classes)| {
            t_sz == 1 && orig_beta.is_strictly_dominant(classes.len(), orig_v1_len)
        })
        .map(|(&k, _)| k);

    let Some(dom_key) = dom_singleton_key else {
        tracker.record_branch("soj.bipartite.twin_degree_split");
        let active_classes: Vec<ColorClassPartition> = by_key
            .into_values()
            .enumerate()
            .map(|(cid, classes)| ColorClassPartition {
                color: cid as Color,
                parts: classes
                    .into_iter()
                    .map(|cls| cls.into_iter().map(|i| bg.v1_labels()[i]).collect())
                    .collect(),
            })
            .collect();
        return Ok(BipartiteSojOutcome::SplitV1(assemble_v1_split(
            discarded,
            active_classes,
        )));
    };

    // Move all non-dominant classes of cur V_1 into `discarded` (total size < (1 - orig_beta) * orig_v1_len).
    let mut v1_prime_local: Vec<usize> = Vec::new();
    for (k, classes) in by_key {
        if k == dom_key {
            v1_prime_local = classes.into_iter().map(|cls| cls[0]).collect();
        } else {
            discarded.push(ColorClassPartition {
                color: 0,
                parts: classes
                    .into_iter()
                    .map(|cls| cls.into_iter().map(|i| bg.v1_labels()[i]).collect())
                    .collect(),
            });
        }
    }
    v1_prime_local.sort_unstable();
    let mut d1 = dom_key.1;
    let all_v2: Vec<usize> = (0..n2).collect();
    let mut bg_prime = bg.induce_local(&v1_prime_local, &all_v2);
    if d1 * 2 > n2 {
        bg_prime = bg_prime.complement();
        d1 = n2 - d1;
    }

    // Complete d_1-uniform hypergraph -> Johnson scheme S_{d_1}(V_2) ([HBD l. 1539])!
    let n1_prime = bg_prime.len_v1();
    if d1 >= 2 && binom_u128(n2, d1) == Some(n1_prime as u128) {
        tracker.record_branch("soj.bipartite.complete_johnson");
        let mut pairs: Vec<(u32, Vec<u32>)> = (0..n1_prime)
            .map(|i| {
                let amb = bg_prime.v1_labels()[i];
                let nbrs: Vec<u32> = bg_prime
                    .neighbors_of_v1(i)
                    .into_iter()
                    .map(|j| j as u32)
                    .collect();
                (amb, nbrs)
            })
            .collect();
        pairs.sort_by_key(|(amb, _)| *amb);
        let subset: Vec<u32> = pairs.iter().map(|(amb, _)| *amb).collect();
        let subsets: Vec<Vec<u32>> = pairs.into_iter().map(|(_, s)| s).collect();
        let embedding = johnson_embedding_from_complete_hypergraph(n2, d1, subsets);
        return Ok(BipartiteSojOutcome::JohnsonV1 { subset, embedding });
    }

    // Small-|V_1'| base case ([HBD l. 1530]): pin all of V_1' if |V_1'| <= 6.
    if n1_prime <= SMALL_V1_THRESHOLD {
        tracker.record_branch("soj.bipartite.small_v1");
        let v1_wits: Vec<Vec<u32>> = bg_prime.v1_labels().iter().map(|&v| vec![v]).collect();
        let chosen = match tracker.mode.take_replay_tuple(&v1_wits)? {
            Some(idxs) => idxs,
            None => (0..n1_prime).collect(),
        };
        tracker.record_pin(
            SojPinKind::SmallV1All { count: n1_prime },
            &v1_wits,
            chosen.clone(),
            factorial_u128(n1_prime),
        );
        let classes: Vec<ColorClassPartition> = chosen
            .into_iter()
            .enumerate()
            .map(|(cid, idx)| ColorClassPartition {
                color: cid as Color,
                parts: vec![vec![bg_prime.v1_labels()[idx]]],
            })
            .collect();
        return Ok(BipartiteSojOutcome::SplitV1(assemble_v1_split(
            discarded, classes,
        )));
    }

    // Try building the minimal-d non-constant incidence-count coloring on V_2^d ([HBD Eq. (5)]).
    let maybe_d_part = if n2 <= 4 {
        None
    } else {
        build_hypergraph_d_partition(&bg_prime, d1)?
    };

    let Some((d, part_v2)) = maybe_d_part else {
        // Small-|V_2| base case ([HBD l. 1532]): pin ordering of V_2, color V_1' by exact neighborhood!
        tracker.record_branch("soj.bipartite.small_v2");
        let order = match tracker.mode.take_replay_tuple(v2_witnesses)? {
            Some(idxs) => idxs,
            None => (0..n2).collect(),
        };
        tracker.record_pin(
            SojPinKind::SmallV2All { count: n2 },
            v2_witnesses,
            order.clone(),
            factorial_u128(n2),
        );
        let mut by_sig: BTreeMap<Vec<bool>, Vec<Vec<u32>>> = BTreeMap::new();
        for i in 0..n1_prime {
            let sig: Vec<bool> = order.iter().map(|&j| bg_prime.has_edge(i, j)).collect();
            by_sig
                .entry(sig)
                .or_default()
                .push(vec![bg_prime.v1_labels()[i]]);
        }
        let classes: Vec<ColorClassPartition> = by_sig
            .into_values()
            .enumerate()
            .map(|(cid, parts)| ColorClassPartition {
                color: cid as Color,
                parts,
            })
            .collect();
        return Ok(BipartiteSojOutcome::SplitV1(assemble_v1_split(
            discarded, classes,
        )));
    };

    // Apply F_2 to V_2^d and check for a large twin class S in V_2 (|S| > |V_2|/2, [HBD l. 1562]).
    let (cfg_v2, _) = f2_to_configuration(&part_v2)?;
    let v2_twins = twin_classes_kconfig(&cfg_v2);
    if let Some(big_twin) = v2_twins.into_iter().find(|cls| cls.len() * 2 > n2) {
        tracker.record_branch("soj.bipartite.v2_twin_reduction");
        let s_local: Vec<usize> = big_twin.into_iter().map(|v| v as usize).collect();
        let (next_bg, next_w2) = pick_ex55_side(&bg_prime, v2_witnesses, &s_local);
        return bipartite_soj_inner(
            &next_bg,
            &next_w2,
            orig_v1_len,
            orig_beta,
            discarded,
            tracker,
        );
    }

    // Apply F_3 (d-WL) and Design Lemma (Prop. 5.1) with alpha = 2/3 ([HBD l. 1567])!
    let (coh_v2, _) = weisfeiler_leman_k(&cfg_v2)?;
    let design_alpha = Rational::new(2, 3);
    let design_out = match tracker.mode.take_replay_tuple(v2_witnesses)? {
        Some(pinned_usize) => {
            let pinned_u32: Vec<u32> = pinned_usize.iter().map(|&j| j as u32).collect();
            design_lemma_at(&coh_v2, &pinned_u32, design_alpha)?.ok_or(
                CombError::InvalidPartition {
                    reason: "replayed Design Lemma tuple did not satisfy Prop. 5.1",
                },
            )?
        }
        None => design_lemma(&coh_v2, design_alpha)?,
    };
    let pinned_local: Vec<usize> = design_out.pinned().iter().map(|&v| v as usize).collect();
    let is_alpha_col = matches!(design_out, DesignOutcome::AlphaColoring { .. });
    let ell = pinned_local.len();
    tracker.record_pin(
        SojPinKind::DesignTuple {
            ell,
            is_alpha_coloring: is_alpha_col,
        },
        v2_witnesses,
        pinned_local,
        pow_u128(n2, ell),
    );
    let _ = d;

    match design_out {
        DesignOutcome::AlphaColoring { coloring, .. } => {
            // Design Case 1 (ll. 1570–1576): build balanced subset S (|V_2|/3 < |S| <= 2|V_2|/3), apply Ex. 5.5!
            tracker.record_branch("soj.bipartite.design_case1");
            let s_local = greedy_balanced_color_subset(&coloring);
            let (next_bg, next_w2) = pick_ex55_side(&bg_prime, v2_witnesses, &s_local);
            bipartite_soj_inner(
                &next_bg,
                &next_w2,
                orig_v1_len,
                orig_beta,
                discarded,
                tracker,
            )
        }
        DesignOutcome::NonCliqueDominant {
            vertex_coloring,
            dominant_set,
            induced_2config,
            ..
        } => {
            // Design Case 2 (ll. 1578–1618): refine combined V_1' U V_2 via 2-WL!
            tracker.record_branch("soj.bipartite.design_case2");
            let combined_cfg = build_combined_v1_v2_config(
                &bg_prime,
                &vertex_coloring,
                &dominant_set,
                &induced_2config,
            )?;
            let (coh_all, _) = wl_2(&combined_cfg)?;

            // Inspect vertex color classes on V_2 (indices n1_prime .. n1_prime + n2).
            let mut v2_vcolors = Vec::with_capacity(n2);
            let mut v2_classes: BTreeMap<Color, Vec<usize>> = BTreeMap::new();
            for j in 0..n2 {
                let c = coh_all.color(n1_prime + j, n1_prime + j);
                v2_vcolors.push(c);
                v2_classes.entry(c).or_default().push(j);
            }
            let dom_c2 = v2_classes
                .iter()
                .find(|(_, verts)| design_alpha.is_strictly_dominant(verts.len(), n2))
                .map(|(_, verts)| verts.clone());

            let Some(c2_in_v2) = dom_c2 else {
                // No 2/3-dominant class in V_2 after 2-WL -> Ex. 5.5 reduction on V_2!
                tracker.record_branch("soj.bipartite.wl_splits_v2");
                let s_local = greedy_balanced_color_subset(&v2_vcolors);
                let (next_bg, next_w2) = pick_ex55_side(&bg_prime, v2_witnesses, &s_local);
                return bipartite_soj_inner(
                    &next_bg,
                    &next_w2,
                    orig_v1_len,
                    orig_beta,
                    discarded,
                    tracker,
                );
            };

            // Inspect vertex color classes on V_1' (indices 0 .. n1_prime).
            let mut v1_classes: BTreeMap<Color, Vec<usize>> = BTreeMap::new();
            for i in 0..n1_prime {
                let c = coh_all.color(i, i);
                v1_classes.entry(c).or_default().push(i);
            }
            let dom_c1 = v1_classes
                .iter()
                .find(|(_, verts)| orig_beta.is_strictly_dominant(verts.len(), orig_v1_len))
                .map(|(&col, _)| col);

            let Some(c1_col) = dom_c1 else {
                // No orig_beta-dominant class in V_1' -> immediate Split!
                tracker.record_branch("soj.bipartite.wl_splits_v1");
                let active: Vec<ColorClassPartition> = v1_classes
                    .into_values()
                    .enumerate()
                    .map(|(cid, idxs)| ColorClassPartition {
                        color: cid as Color,
                        parts: idxs
                            .into_iter()
                            .map(|i| vec![bg_prime.v1_labels()[i]])
                            .collect(),
                    })
                    .collect();
                return Ok(BipartiteSojOutcome::SplitV1(assemble_v1_split(
                    discarded, active,
                )));
            };

            let mut c1_in_v1 = Vec::new();
            for (col, idxs) in v1_classes {
                if col == c1_col {
                    c1_in_v1 = idxs;
                } else {
                    discarded.push(ColorClassPartition {
                        color: 0,
                        parts: idxs
                            .into_iter()
                            .map(|i| vec![bg_prime.v1_labels()[i]])
                            .collect(),
                    });
                }
            }

            // Check if c|_{C_1 x C_2} is constant (l. 1603): if so, reduce to V_2 \ C_2!
            let first_cross = coh_all.color(c1_in_v1[0], n1_prime + c2_in_v2[0]);
            let cross_constant = c1_in_v1.iter().all(|&i| {
                c2_in_v2
                    .iter()
                    .all(|&j| coh_all.color(i, n1_prime + j) == first_cross)
            });
            if cross_constant {
                tracker.record_branch("soj.bipartite.cross_monochromatic");
                let mut in_c2 = vec![false; n2];
                for &j in &c2_in_v2 {
                    in_c2[j] = true;
                }
                let rem_v2: Vec<usize> = (0..n2).filter(|&j| !in_c2[j]).collect();
                let next_bg = bg_prime.induce_local(&c1_in_v1, &rem_v2);
                let next_w2: Vec<Vec<u32>> =
                    rem_v2.iter().map(|&j| v2_witnesses[j].clone()).collect();
                return bipartite_soj_inner(
                    &next_bg,
                    &next_w2,
                    orig_v1_len,
                    orig_beta,
                    discarded,
                    tracker,
                );
            }

            // Induce X[C_1 U C_2] and invoke Coherent Split-or-Johnson (Prop. 5.8, l. 1607)!
            let mut union_subset: Vec<u32> = Vec::with_capacity(c1_in_v1.len() + c2_in_v2.len());
            for &i in &c1_in_v1 {
                union_subset.push(i as u32);
            }
            for &j in &c2_in_v2 {
                union_subset.push((n1_prime + j) as u32);
            }
            let x_c1c2 = coh_all.induce_subset(&union_subset)?.into_coherent()?;
            let c1_loc: Vec<usize> = (0..c1_in_v1.len()).collect();
            let c2_loc: Vec<usize> = (c1_in_v1.len()..union_subset.len()).collect();
            let c1_amb: Vec<u32> = c1_in_v1.iter().map(|&i| bg_prime.v1_labels()[i]).collect();
            let c2_wits: Vec<Vec<u32>> =
                c2_in_v2.iter().map(|&j| v2_witnesses[j].clone()).collect();

            match coherent_soj_inner(&x_c1c2, &c1_loc, &c2_loc, &c1_amb, &c2_wits, tracker)? {
                CoherentSojOutcome::SplitC1(split_classes) => Ok(BipartiteSojOutcome::SplitV1(
                    assemble_v1_split(discarded, split_classes),
                )),
                CoherentSojOutcome::ReducedBipartite {
                    graph,
                    w2_witnesses,
                    discarded_c1,
                } => {
                    if !discarded_c1.is_empty() {
                        discarded.push(ColorClassPartition {
                            color: 0,
                            parts: discarded_c1.into_iter().map(|v| vec![v]).collect(),
                        });
                    }
                    bipartite_soj_inner(
                        &graph,
                        &w2_witnesses,
                        orig_v1_len,
                        orig_beta,
                        discarded,
                        tracker,
                    )
                }
            }
        }
    }
}

/// Core driver implementing `[HBD §5.2, Thm. 5.3]` under either Search or Replay mode.
fn split_or_johnson_core(
    cfg: &ClassicalCoherentConfig,
    alpha: Rational,
    mode: ChoiceMode<'_>,
) -> Result<SojResult, CombError> {
    if !cfg.is_homogeneous() {
        return Err(CombError::NotHomogeneous);
    }
    if cfg.is_clique() {
        return Err(CombError::InvalidPartition {
            reason: "Split-or-Johnson requires a non-trivial (non-clique) coherent configuration",
        });
    }
    if alpha.den == 0 || alpha.num * 3 < alpha.den * 2 || alpha.num >= alpha.den {
        return Err(CombError::InvalidPartition {
            reason: "Split-or-Johnson requires 2/3 <= alpha < 1",
        });
    }

    let n = cfg.domain_size();
    let mut tracker = SojTracker::new(mode);

    // Case 0 ([HBD §5.2, l. 1421]): Imprimitive -> reddest disconnected relation (0 pinned points!).
    if let Some((_, comps)) = cfg.reddest_disconnected_relation()? {
        tracker.record_branch("soj.imprimitive");
        let part = ColoredPartition::from_monochromatic_parts(n, comps)?;
        debug_assert!(part.is_valid_split(alpha.num, alpha.den));
        return Ok(SojResult {
            outcome: SojOutcome::Split(part),
            branch_trace: tracker.branch_trace,
            pin_steps: tracker.pin_steps,
            index_bound: tracker.index_bound,
        });
    }

    // Case 1 ([HBD Thm. 5.3, ll. 1443–1450]): Uniprimitive -> pin 1 root vertex x in Gamma!
    tracker.record_branch("soj.uniprimitive");
    let root_wits: Vec<Vec<u32>> = (0..n).map(|v| vec![v as u32]).collect();
    let x = tracker.mode.resolve_single(&root_wits, 0)?;
    tracker.record_pin(SojPinKind::RootPoint, &root_wits, vec![x], n as u128);

    // Color every y in Gamma by c(x, y).
    let mut by_col: BTreeMap<Color, Vec<u32>> = BTreeMap::new();
    let mut vcolors = Vec::with_capacity(n);
    for y in 0..n {
        let c = cfg.color(x, y);
        vcolors.push(c);
        by_col.entry(c).or_default().push(y as u32);
    }

    // Check for an alpha-dominant class C_aqua (|C_aqua| > alpha * n).
    let aqua_entry = by_col
        .iter()
        .find(|(_, verts)| alpha.is_strictly_dominant(verts.len(), n))
        .map(|(&col, verts)| (col, verts.clone()));

    let Some((aqua_col, v1_ambient)) = aqua_entry else {
        tracker.record_branch("soj.point_split");
        let part = ColoredPartition::from_coloring(n, &vcolors)?;
        debug_assert!(part.is_valid_split(alpha.num, alpha.den));
        return Ok(SojResult {
            outcome: SojOutcome::Split(part),
            branch_trace: tracker.branch_trace,
            pin_steps: tracker.pin_steps,
            index_bound: tracker.index_bound,
        });
    };

    // Find canonical lexicographically smallest (beige, cyan) with beige != diag, aqua and
    // cyan != diag, aqua such that gamma(cyan^{-1}, beige, aqua) > 0 ([HBD l. 1445]).
    let diag_col = cfg.color(x, x);
    let mut beige_cyan: Option<(Color, Color)> = None;
    'search: for b_id in 0..cfg.num_colors() {
        let beige = b_id as Color;
        if beige == diag_col || beige == aqua_col {
            continue;
        }
        for c_id in 0..cfg.num_colors() {
            let cyan = c_id as Color;
            if cyan == diag_col || cyan == aqua_col {
                continue;
            }
            if cfg.gamma(cfg.transpose_color(cyan), beige, aqua_col) > 0 {
                beige_cyan = Some((beige, cyan));
                break 'search;
            }
        }
    }
    let (beige_col, cyan_col) = beige_cyan.ok_or(CombError::InvalidPartition {
        reason: "complement of aqua in uniprimitive scheme must have diameter 2",
    })?;

    let v2_ambient = by_col[&beige_col].clone();
    let mut edges = Vec::with_capacity(v1_ambient.len() * v2_ambient.len());
    for &u in &v1_ambient {
        for &v in &v2_ambient {
            edges.push(cfg.color(u as usize, v as usize) == cyan_col);
        }
    }
    let bg = BipartiteGraph::new(v1_ambient.clone(), v2_ambient.clone(), edges)?;
    debug_assert!(!bg.is_empty_edges() && !bg.is_complete() && bg.is_semiregular());
    debug_assert!(v1_twins_within_half(&bg));

    let v2_wits: Vec<Vec<u32>> = v2_ambient.iter().map(|&v| vec![v]).collect();
    // beta = alpha * n / |V_1| (so beta * |V_1| == alpha * n).
    let beta = Rational::new(alpha.num * n, alpha.den * v1_ambient.len());
    let bip_out = bipartite_soj_inner(
        &bg,
        &v2_wits,
        v1_ambient.len(),
        beta,
        Vec::new(),
        &mut tracker,
    )?;

    match bip_out {
        BipartiteSojOutcome::JohnsonV1 { subset, embedding } => {
            debug_assert!(
                (subset.len() as u128) * (alpha.den as u128) >= (n as u128) * (alpha.num as u128)
            );
            Ok(SojResult {
                outcome: SojOutcome::Johnson { subset, embedding },
                branch_trace: tracker.branch_trace,
                pin_steps: tracker.pin_steps,
                index_bound: tracker.index_bound,
            })
        }
        BipartiteSojOutcome::SplitV1(mut v1_classes) => {
            // Combine Split of V_1 = C_aqua with the remaining color classes of Gamma \ C_aqua.
            for (col, verts) in by_col {
                if col == aqua_col {
                    continue;
                }
                v1_classes.push(ColorClassPartition {
                    color: 0,
                    parts: verts.into_iter().map(|v| vec![v]).collect(),
                });
            }
            for (cid, cls) in v1_classes.iter_mut().enumerate() {
                cls.color = cid as Color;
            }
            let full_part = ColoredPartition::from_classes(n, v1_classes)?;
            debug_assert!(full_part.is_valid_split(alpha.num, alpha.den));
            Ok(SojResult {
                outcome: SojOutcome::Split(full_part),
                branch_trace: tracker.branch_trace,
                pin_steps: tracker.pin_steps,
                index_bound: tracker.index_bound,
            })
        }
    }
}

/// `[HBD §5.2, Thm. 5.3]` Deterministic Split-or-Johnson search on a non-trivial homogeneous
/// classical coherent configuration `cfg` with threshold $\alpha \in [2/3, 1)$.
///
/// Always verifies the output invariants (`is_valid_split` or $|\Gamma_0| \ge \alpha |\Gamma|$)
/// before returning.
pub fn split_or_johnson_search(
    cfg: &ClassicalCoherentConfig,
    alpha: Rational,
) -> Result<SojResult, CombError> {
    let res = split_or_johnson_core(cfg, alpha, ChoiceMode::Search)?;
    match &res.outcome {
        SojOutcome::Split(part) => {
            assert!(
                part.is_valid_split(alpha.num, alpha.den),
                "split_or_johnson produced invalid split"
            );
        }
        SojOutcome::Johnson { subset, embedding } => {
            assert!(
                (subset.len() as u128) * (alpha.den as u128)
                    >= (cfg.domain_size() as u128) * (alpha.num as u128),
                "split_or_johnson Johnson subset smaller than alpha * |Gamma|"
            );
            assert_eq!(subset.len(), embedding.subsets.len());
        }
    }
    Ok(res)
}

/// `[HBD §5.2, Thm. 5.3]` Replays Split-or-Johnson on `cfg` using an explicit witness transcript
/// `witness_steps` (e.g. `res_x.map_witnesses(&pi)`), verifying exact canonical equivariance.
pub fn split_or_johnson_replay(
    cfg: &ClassicalCoherentConfig,
    alpha: Rational,
    witness_steps: &[Vec<Vec<u32>>],
) -> Result<SojResult, CombError> {
    split_or_johnson_core(
        cfg,
        alpha,
        ChoiceMode::Replay {
            steps: witness_steps,
            cursor: 0,
        },
    )
}

/// Public standalone entry point for Bipartite Split-or-Johnson (`[HBD §5.2, Prop. 5.7]`).
pub fn bipartite_soj(bg: &BipartiteGraph, beta: Rational) -> Result<SojResult, CombError> {
    if beta.den == 0 || beta.num * 3 < beta.den * 2 || beta.num >= beta.den {
        return Err(CombError::InvalidPartition {
            reason: "bipartite_soj requires 2/3 <= beta < 1",
        });
    }
    let n1 = bg.len_v1();
    let v2_wits: Vec<Vec<u32>> = bg.v2_labels().iter().map(|&v| vec![v]).collect();
    let mut tracker = SojTracker::new(ChoiceMode::Search);
    let out = bipartite_soj_inner(bg, &v2_wits, n1, beta, Vec::new(), &mut tracker)?;

    // Map ambient V_1 labels back to local 0..n1 for standalone ColoredPartition if needed.
    let mut amb_to_loc: BTreeMap<u32, u32> = BTreeMap::new();
    for (idx, &v) in bg.v1_labels().iter().enumerate() {
        amb_to_loc.insert(v, idx as u32);
    }

    let outcome = match out {
        BipartiteSojOutcome::SplitV1(classes) => {
            let local_classes: Vec<ColorClassPartition> = classes
                .into_iter()
                .map(|cls| ColorClassPartition {
                    color: cls.color,
                    parts: cls
                        .parts
                        .into_iter()
                        .map(|p| p.into_iter().map(|v| amb_to_loc[&v]).collect())
                        .collect(),
                })
                .collect();
            let part = ColoredPartition::from_classes(n1, local_classes)?;
            assert!(part.is_valid_split(beta.num, beta.den));
            SojOutcome::Split(part)
        }
        BipartiteSojOutcome::JohnsonV1 { subset, embedding } => {
            let local_sub: Vec<u32> = subset.into_iter().map(|v| amb_to_loc[&v]).collect();
            SojOutcome::Johnson {
                subset: local_sub,
                embedding,
            }
        }
    };

    Ok(SojResult {
        outcome,
        branch_trace: tracker.branch_trace,
        pin_steps: tracker.pin_steps,
        index_bound: tracker.index_bound,
    })
}

/// `[HBD §5.2–§5.3]` Enumerates ALL candidate Split-or-Johnson outcomes on `cfg_y` that follow
/// the same pinning structure `pin_plan` (from `res_x.pin_steps`) as `cfg_x`, pruning mismatched
/// branches immediately.
///
/// Guarantees that if $\phi : \mathfrak{X} \xrightarrow{\sim} \mathfrak{Y}$, then
/// `res_x.outcome^\phi` appears in the returned vector!
pub fn split_or_johnson_all_candidates(
    cfg_y: &ClassicalCoherentConfig,
    alpha: Rational,
    pin_plan: &[SojPinRecord],
) -> Result<Vec<SojOutcome>, CombError> {
    if pin_plan.is_empty() {
        let res = split_or_johnson_search(cfg_y, alpha)?;
        return Ok(vec![res.outcome]);
    }
    // For single-step RootPoint (the most common case: 1 vertex pinned in Thm. 5.3) or multi-step plans,
    // recursively explore the witness choices matching `pin_plan`.
    let mut results: Vec<SojOutcome> = Vec::new();
    let mut seen_splits: BTreeSet<Vec<(Color, Vec<Vec<u32>>)>> = BTreeSet::new();
    let mut seen_johnsons: BTreeSet<(Vec<u32>, Vec<Vec<u32>>)> = BTreeSet::new();

    let n = cfg_y.domain_size();
    let first_kind = pin_plan[0].kind;
    if first_kind != SojPinKind::RootPoint {
        return Ok(results);
    }

    // Recursive witness-tree explorer: at step `depth`, enumerate all candidate witness tuples
    // matching `pin_plan[depth]` by running partial replays or generating pool items.
    // Note: when `pin_plan.len() == 1` (single root point!), we directly replay all n roots!
    if pin_plan.len() == 1 {
        for root in 0..n as u32 {
            let step = vec![vec![vec![root]]];
            if let Ok(res) = split_or_johnson_replay(cfg_y, alpha, &step) {
                push_unique_outcome(
                    &mut results,
                    &mut seen_splits,
                    &mut seen_johnsons,
                    res.outcome,
                );
            }
        }
        return Ok(results);
    }

    // Multi-step plans (e.g. Thm. 5.3 root -> Prop. 5.7 DesignTuple -> Prop. 5.8 CoherentPoint):
    // Discover pool items dynamically at each step via `enumerate_step_choices`.
    let mut prefix: Vec<Vec<Vec<u32>>> = Vec::new();
    enumerate_plan_recursive(
        cfg_y,
        alpha,
        pin_plan,
        0,
        &mut prefix,
        &mut results,
        &mut seen_splits,
        &mut seen_johnsons,
    )?;
    Ok(results)
}

type SplitKey = Vec<(Color, Vec<Vec<u32>>)>;
type JohnsonKey = (Vec<u32>, Vec<Vec<u32>>);
type ProbePool = (SojPinKind, Vec<Vec<u32>>);

fn push_unique_outcome(
    results: &mut Vec<SojOutcome>,
    seen_splits: &mut BTreeSet<SplitKey>,
    seen_johnsons: &mut BTreeSet<JohnsonKey>,
    outcome: SojOutcome,
) {
    match &outcome {
        SojOutcome::Split(part) => {
            let key: SplitKey = part
                .vertex_classes()
                .iter()
                .map(|c| (c.color, c.parts.clone()))
                .collect();
            if seen_splits.insert(key) {
                results.push(outcome);
            }
        }
        SojOutcome::Johnson { subset, .. } => {
            let stars = outcome
                .canonical_ambient_johnson_stars()
                .unwrap_or_default();
            if seen_johnsons.insert((subset.clone(), stars)) {
                results.push(outcome);
            }
        }
    }
}

/// Discovers the exact `(kind, pool_witnesses)` encountered at step `prefix.len()` by replaying
/// `prefix` for steps `< prefix.len()`.
fn probe_pool_at_step(
    cfg: &ClassicalCoherentConfig,
    alpha: Rational,
    prefix: &[Vec<Vec<u32>>],
) -> Result<Option<ProbePool>, CombError> {
    let n = cfg.domain_size();
    if cfg.reddest_disconnected_relation()?.is_some() {
        return Ok(None);
    }
    if prefix.is_empty() {
        return Ok(Some((
            SojPinKind::RootPoint,
            (0..n).map(|v| vec![v as u32]).collect(),
        )));
    }
    // Resolve root from prefix[0].
    if prefix[0].len() != 1 || prefix[0][0].len() != 1 {
        return Ok(None);
    }
    let x = prefix[0][0][0] as usize;
    if x >= n {
        return Ok(None);
    }
    let mut by_col: BTreeMap<Color, Vec<u32>> = BTreeMap::new();
    for y in 0..n {
        by_col.entry(cfg.color(x, y)).or_default().push(y as u32);
    }
    let Some((aqua_col, v1_ambient)) = by_col
        .iter()
        .find(|(_, verts)| alpha.is_strictly_dominant(verts.len(), n))
        .map(|(&col, verts)| (col, verts.clone()))
    else {
        return Ok(None);
    };
    let diag_col = cfg.color(x, x);
    let mut beige_cyan: Option<(Color, Color)> = None;
    'search: for b_id in 0..cfg.num_colors() {
        let beige = b_id as Color;
        if beige == diag_col || beige == aqua_col {
            continue;
        }
        for c_id in 0..cfg.num_colors() {
            let cyan = c_id as Color;
            if cyan == diag_col || cyan == aqua_col {
                continue;
            }
            if cfg.gamma(cfg.transpose_color(cyan), beige, aqua_col) > 0 {
                beige_cyan = Some((beige, cyan));
                break 'search;
            }
        }
    }
    let Some((beige_col, cyan_col)) = beige_cyan else {
        return Ok(None);
    };
    let v2_ambient = by_col[&beige_col].clone();
    let mut edges = Vec::with_capacity(v1_ambient.len() * v2_ambient.len());
    for &u in &v1_ambient {
        for &v in &v2_ambient {
            edges.push(cfg.color(u as usize, v as usize) == cyan_col);
        }
    }
    let bg = BipartiteGraph::new(v1_ambient.clone(), v2_ambient.clone(), edges)?;
    let v2_wits: Vec<Vec<u32>> = v2_ambient.iter().map(|&v| vec![v]).collect();
    let beta = Rational::new(alpha.num * n, alpha.den * v1_ambient.len());
    probe_bipartite(&bg, &v2_wits, v1_ambient.len(), beta, &prefix[1..])
}

/// Probes the exact `(SojPinKind, pool_witnesses)` at the first unconsumed pin step inside `bipartite_soj`.
fn probe_bipartite(
    bg: &BipartiteGraph,
    v2_witnesses: &[Vec<u32>],
    orig_v1_len: usize,
    orig_beta: Rational,
    rem_prefix: &[Vec<Vec<u32>>],
) -> Result<Option<ProbePool>, CombError> {
    let n1 = bg.len_v1();
    let n2 = bg.len_v2();
    if orig_beta.is_within_bound(n1, orig_v1_len) {
        return Ok(None);
    }

    let v1_twins = bipartite_v1_twins(bg);
    let mut by_key: BTreeMap<(usize, usize), Vec<Vec<usize>>> = BTreeMap::new();
    for cls in v1_twins {
        let deg = bg.degree_v1(cls[0]);
        by_key.entry((cls.len(), deg)).or_default().push(cls);
    }
    let Some(dom_key) = by_key
        .iter()
        .find(|(&(t_sz, _), classes)| {
            t_sz == 1 && orig_beta.is_strictly_dominant(classes.len(), orig_v1_len)
        })
        .map(|(&k, _)| k)
    else {
        return Ok(None);
    };

    let mut v1_prime_local: Vec<usize> = by_key[&dom_key].iter().map(|c| c[0]).collect();
    v1_prime_local.sort_unstable();
    let mut d1 = dom_key.1;
    let all_v2: Vec<usize> = (0..n2).collect();
    let mut bg_prime = bg.induce_local(&v1_prime_local, &all_v2);
    if d1 * 2 > n2 {
        bg_prime = bg_prime.complement();
        d1 = n2 - d1;
    }
    let n1_prime = bg_prime.len_v1();
    if d1 >= 2 && binom_u128(n2, d1) == Some(n1_prime as u128) {
        return Ok(None);
    }
    if n1_prime <= SMALL_V1_THRESHOLD {
        let v1_wits: Vec<Vec<u32>> = bg_prime.v1_labels().iter().map(|&v| vec![v]).collect();
        return Ok(if rem_prefix.is_empty() {
            Some((SojPinKind::SmallV1All { count: n1_prime }, v1_wits))
        } else {
            None
        });
    }

    let maybe_d_part = if n2 <= 4 {
        None
    } else {
        build_hypergraph_d_partition(&bg_prime, d1)?
    };
    let Some((_, part_v2)) = maybe_d_part else {
        return Ok(if rem_prefix.is_empty() {
            Some((SojPinKind::SmallV2All { count: n2 }, v2_witnesses.to_vec()))
        } else {
            None
        });
    };

    let (cfg_v2, _) = f2_to_configuration(&part_v2)?;
    let v2_twins = twin_classes_kconfig(&cfg_v2);
    if let Some(big_twin) = v2_twins.into_iter().find(|cls| cls.len() * 2 > n2) {
        let s_local: Vec<usize> = big_twin.into_iter().map(|v| v as usize).collect();
        let (next_bg, next_w2) = pick_ex55_side(&bg_prime, v2_witnesses, &s_local);
        return probe_bipartite(&next_bg, &next_w2, orig_v1_len, orig_beta, rem_prefix);
    }

    let (coh_v2, _) = weisfeiler_leman_k(&cfg_v2)?;
    let design_alpha = Rational::new(2, 3);
    if rem_prefix.is_empty() {
        // Need a DesignTuple choice from `v2_witnesses`.
        let sample = design_lemma(&coh_v2, design_alpha)?;
        let kind = SojPinKind::DesignTuple {
            ell: sample.pinned().len(),
            is_alpha_coloring: matches!(sample, DesignOutcome::AlphaColoring { .. }),
        };
        return Ok(Some((kind, v2_witnesses.to_vec())));
    }

    // Consume rem_prefix[0] as DesignTuple.
    let mut pinned_u32 = Vec::with_capacity(rem_prefix[0].len());
    for w in &rem_prefix[0] {
        let Some(pos) = v2_witnesses.iter().position(|cand| cand == w) else {
            return Ok(None);
        };
        pinned_u32.push(pos as u32);
    }
    let Some(design_out) = design_lemma_at(&coh_v2, &pinned_u32, design_alpha)? else {
        return Ok(None);
    };
    let rest = &rem_prefix[1..];

    match design_out {
        DesignOutcome::AlphaColoring { coloring, .. } => {
            let s_local = greedy_balanced_color_subset(&coloring);
            let (next_bg, next_w2) = pick_ex55_side(&bg_prime, v2_witnesses, &s_local);
            probe_bipartite(&next_bg, &next_w2, orig_v1_len, orig_beta, rest)
        }
        DesignOutcome::NonCliqueDominant {
            vertex_coloring,
            dominant_set,
            induced_2config,
            ..
        } => {
            let combined_cfg = build_combined_v1_v2_config(
                &bg_prime,
                &vertex_coloring,
                &dominant_set,
                &induced_2config,
            )?;
            let (coh_all, _) = wl_2(&combined_cfg)?;

            let mut v2_vcolors = Vec::with_capacity(n2);
            let mut v2_classes: BTreeMap<Color, Vec<usize>> = BTreeMap::new();
            for j in 0..n2 {
                let c = coh_all.color(n1_prime + j, n1_prime + j);
                v2_vcolors.push(c);
                v2_classes.entry(c).or_default().push(j);
            }
            let Some(c2_in_v2) = v2_classes
                .iter()
                .find(|(_, verts)| design_alpha.is_strictly_dominant(verts.len(), n2))
                .map(|(_, verts)| verts.clone())
            else {
                let s_local = greedy_balanced_color_subset(&v2_vcolors);
                let (next_bg, next_w2) = pick_ex55_side(&bg_prime, v2_witnesses, &s_local);
                return probe_bipartite(&next_bg, &next_w2, orig_v1_len, orig_beta, rest);
            };

            let mut v1_classes: BTreeMap<Color, Vec<usize>> = BTreeMap::new();
            for i in 0..n1_prime {
                v1_classes.entry(coh_all.color(i, i)).or_default().push(i);
            }
            let Some(c1_in_v1) = v1_classes
                .into_values()
                .find(|verts| orig_beta.is_strictly_dominant(verts.len(), orig_v1_len))
            else {
                return Ok(None);
            };

            let first_cross = coh_all.color(c1_in_v1[0], n1_prime + c2_in_v2[0]);
            if c1_in_v1.iter().all(|&i| {
                c2_in_v2
                    .iter()
                    .all(|&j| coh_all.color(i, n1_prime + j) == first_cross)
            }) {
                let mut in_c2 = vec![false; n2];
                for &j in &c2_in_v2 {
                    in_c2[j] = true;
                }
                let rem_v2: Vec<usize> = (0..n2).filter(|&j| !in_c2[j]).collect();
                let next_bg = bg_prime.induce_local(&c1_in_v1, &rem_v2);
                let next_w2: Vec<Vec<u32>> =
                    rem_v2.iter().map(|&j| v2_witnesses[j].clone()).collect();
                return probe_bipartite(&next_bg, &next_w2, orig_v1_len, orig_beta, rest);
            }

            let mut union_subset: Vec<u32> = Vec::with_capacity(c1_in_v1.len() + c2_in_v2.len());
            for &i in &c1_in_v1 {
                union_subset.push(i as u32);
            }
            for &j in &c2_in_v2 {
                union_subset.push((n1_prime + j) as u32);
            }
            let x_c1c2 = coh_all.induce_subset(&union_subset)?.into_coherent()?;
            let c1_loc: Vec<usize> = (0..c1_in_v1.len()).collect();
            let c2_loc: Vec<usize> = (c1_in_v1.len()..union_subset.len()).collect();
            let c1_amb: Vec<u32> = c1_in_v1.iter().map(|&i| bg_prime.v1_labels()[i]).collect();
            let c2_wits: Vec<Vec<u32>> =
                c2_in_v2.iter().map(|&j| v2_witnesses[j].clone()).collect();

            // Check if coherent_soj requires a CoherentPoint pin here.
            let c1_u32: Vec<u32> = c1_loc.iter().map(|&v| v as u32).collect();
            let xc1 = x_c1c2.induce_subset(&c1_u32)?.into_coherent()?;
            if xc1.reddest_disconnected_relation()?.is_some() {
                return Ok(None);
            }
            let mut probe_tracker = SojTracker::new(ChoiceMode::Search);
            let test_out = coherent_soj_inner(
                &x_c1c2,
                &c1_loc,
                &c2_loc,
                &c1_amb,
                &c2_wits,
                &mut probe_tracker,
            )?;
            let needs_pin = !probe_tracker.pin_steps.is_empty();
            if needs_pin && rest.is_empty() {
                return Ok(Some((SojPinKind::CoherentPoint, c2_wits)));
            }
            let (coh_out, next_rest) = if needs_pin {
                let mut rep_tracker = SojTracker::new(ChoiceMode::Replay {
                    steps: &rest[..1],
                    cursor: 0,
                });
                let o = coherent_soj_inner(
                    &x_c1c2,
                    &c1_loc,
                    &c2_loc,
                    &c1_amb,
                    &c2_wits,
                    &mut rep_tracker,
                )?;
                (o, &rest[1..])
            } else {
                (test_out, rest)
            };
            match coh_out {
                CoherentSojOutcome::SplitC1(_) => Ok(None),
                CoherentSojOutcome::ReducedBipartite {
                    graph,
                    w2_witnesses,
                    ..
                } => probe_bipartite(&graph, &w2_witnesses, orig_v1_len, orig_beta, next_rest),
            }
        }
    }
}

/// Generates all permutations of `0..k` for tiny `SmallV1All`/`SmallV2All` pools.
fn all_permutations(k: usize) -> Vec<Vec<usize>> {
    fn rec(cur: &mut Vec<usize>, used: &mut [bool], out: &mut Vec<Vec<usize>>) {
        if cur.len() == used.len() {
            out.push(cur.clone());
            return;
        }
        for i in 0..used.len() {
            if !used[i] {
                used[i] = true;
                cur.push(i);
                rec(cur, used, out);
                cur.pop();
                used[i] = false;
            }
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    let mut used = vec![false; k];
    rec(&mut cur, &mut used, &mut out);
    out
}

#[allow(clippy::too_many_arguments)]
fn enumerate_plan_recursive(
    cfg_y: &ClassicalCoherentConfig,
    alpha: Rational,
    pin_plan: &[SojPinRecord],
    depth: usize,
    prefix: &mut Vec<Vec<Vec<u32>>>,
    results: &mut Vec<SojOutcome>,
    seen_splits: &mut BTreeSet<SplitKey>,
    seen_johnsons: &mut BTreeSet<JohnsonKey>,
) -> Result<(), CombError> {
    if depth == pin_plan.len() {
        if let Ok(res) = split_or_johnson_replay(cfg_y, alpha, prefix) {
            push_unique_outcome(results, seen_splits, seen_johnsons, res.outcome);
        }
        return Ok(());
    }

    let Some((kind, pool)) = probe_pool_at_step(cfg_y, alpha, prefix)? else {
        return Ok(());
    };
    let expected = &pin_plan[depth];
    if pool.len() != expected.pool_size {
        return Ok(());
    }

    match (kind, expected.kind) {
        (SojPinKind::RootPoint, SojPinKind::RootPoint)
        | (SojPinKind::CoherentPoint, SojPinKind::CoherentPoint) => {
            for w in pool {
                prefix.push(vec![w]);
                enumerate_plan_recursive(
                    cfg_y,
                    alpha,
                    pin_plan,
                    depth + 1,
                    prefix,
                    results,
                    seen_splits,
                    seen_johnsons,
                )?;
                prefix.pop();
            }
        }
        (SojPinKind::DesignTuple { .. }, SojPinKind::DesignTuple { ell, .. }) => {
            let p_len = pool.len();
            if ell == 0 {
                prefix.push(Vec::new());
                enumerate_plan_recursive(
                    cfg_y,
                    alpha,
                    pin_plan,
                    depth + 1,
                    prefix,
                    results,
                    seen_splits,
                    seen_johnsons,
                )?;
                prefix.pop();
            } else {
                let mut idxs = vec![0usize; ell];
                loop {
                    let choice: Vec<Vec<u32>> = idxs.iter().map(|&i| pool[i].clone()).collect();
                    prefix.push(choice);
                    enumerate_plan_recursive(
                        cfg_y,
                        alpha,
                        pin_plan,
                        depth + 1,
                        prefix,
                        results,
                        seen_splits,
                        seen_johnsons,
                    )?;
                    prefix.pop();

                    let mut pos = ell;
                    while pos > 0 {
                        pos -= 1;
                        idxs[pos] += 1;
                        if idxs[pos] < p_len {
                            break;
                        }
                        idxs[pos] = 0;
                        if pos == 0 {
                            pos = usize::MAX;
                            break;
                        }
                    }
                    if pos == usize::MAX {
                        break;
                    }
                }
            }
        }
        (SojPinKind::SmallV1All { count: c1 }, SojPinKind::SmallV1All { count: c2 })
        | (SojPinKind::SmallV2All { count: c1 }, SojPinKind::SmallV2All { count: c2 })
            if c1 == c2 =>
        {
            for perm in all_permutations(c1) {
                let choice: Vec<Vec<u32>> = perm.into_iter().map(|i| pool[i].clone()).collect();
                prefix.push(choice);
                enumerate_plan_recursive(
                    cfg_y,
                    alpha,
                    pin_plan,
                    depth + 1,
                    prefix,
                    results,
                    seen_splits,
                    seen_johnsons,
                )?;
                prefix.pop();
            }
        }
        _ => {}
    }

    Ok(())
}

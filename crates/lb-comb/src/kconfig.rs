// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.3, Def. 2.5–2.6; §2.4]` $k$-ary configurations, functor $F_2$, skeletons,
//! pointed restrictions, induced substructures, and configuration/coherence verification.

use std::collections::BTreeMap;

use lb_perm::Perm;

use crate::error::CombError;
use crate::indexer::canonical_index;
use crate::rel::{checked_tuple_count, index_to_tuple, tuple_strides, tuple_to_index, KPartition};
use crate::Color;

/// Maximum arity supported by explicit enumeration of all $k^k$ self-maps in $F_2$ ($6^6 = 46{,}656$).
const MAX_F2_ARITY: usize = 6;

/// `[HBD §2.3, Def. 2.5 & Ex. B.9]` Canonical semantic descriptor for a color produced by $F_2$:
/// - `eq_pattern`: canonical restricted-growth string $\rho(\vec{x}) \in [0..k)^k$ encoding the
///   equality equivalence relation $i \sim j \iff x_i = x_j$;
/// - `pullback_colors`: `[c(tau(x)) for tau in M({0..k-1})]` in lexicographic order of $\tau$.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct F2Descriptor {
    /// Restricted-growth equality pattern $\rho(\vec{x})$ (length $k$).
    pub eq_pattern: Vec<u8>,
    /// Pullback colors under all $k^k$ self-maps $\tau : \{0,\dots,k-1\} \to \{0,\dots,k-1\}$.
    pub pullback_colors: Vec<Color>,
}

/// Computes the canonical restricted-growth equality string $\rho(\vec{x})$ of `tuple`.
///
/// The first distinct value encountered gets `0`, the next distinct value gets `1`, etc.,
/// so `rho[i] == rho[j] <=> tuple[i] == tuple[j]`.
#[must_use]
pub fn equality_pattern(tuple: &[u32]) -> Vec<u8> {
    let k = tuple.len();
    let mut pat = vec![0u8; k];
    let mut next_id: u8 = 0;
    for i in 0..k {
        let mut found = None;
        for j in 0..i {
            if tuple[j] == tuple[i] {
                found = Some(pat[j]);
                break;
            }
        }
        if let Some(id) = found {
            pat[i] = id;
        } else {
            pat[i] = next_id;
            next_id += 1;
        }
    }
    pat
}

/// Enumerates all $k^k$ self-maps $\tau : \{0,\dots,k-1\} \to \{0,\dots,k-1\}$ in lexicographic order.
fn all_self_maps(k: usize) -> Result<Vec<Vec<usize>>, CombError> {
    if k == 0 {
        return Err(CombError::InvalidArity {
            expected: "arity >= 1",
            actual: 0,
        });
    }
    if k > MAX_F2_ARITY {
        return Err(CombError::ResourceLimit {
            reason: format!("F2 explicit monoid size {k}^{k} exceeds MAX_F2_ARITY={MAX_F2_ARITY}"),
        });
    }
    let total = k.pow(k as u32);
    let mut maps = Vec::with_capacity(total);
    let mut cur = vec![0usize; k];
    for _ in 0..total {
        maps.push(cur.clone());
        for slot in cur.iter_mut().rev() {
            *slot += 1;
            if *slot < k {
                break;
            }
            *slot = 0;
        }
    }
    Ok(maps)
}

/// Returns the generating set (size $\le 3$) of the full transformation monoid $\mathfrak{M}(\{0..k-1\})$:
/// - $k = 1$: empty (only the identity map exists)
/// - $k = 2$: swap `[1, 0]` and collapse `[1, 1]`
/// - $k \ge 3$: swap `[1, 0, 2, ...]`, $k$-cycle `[1, 2, ..., k-1, 0]`, and collapse `[1, 1, 2, ..., k-1]`.
fn monoid_generators(k: usize) -> Vec<Vec<usize>> {
    if k <= 1 {
        return Vec::new();
    }
    let mut gens = Vec::with_capacity(3);
    // Transposition (0 1).
    let mut swap: Vec<usize> = (0..k).collect();
    swap.swap(0, 1);
    gens.push(swap);

    // k-cycle (0 1 ... k-1) for k >= 3.
    if k >= 3 {
        let cycle: Vec<usize> = (0..k).map(|i| (i + 1) % k).collect();
        gens.push(cycle);
    }

    // Rank-(k-1) collapse: 0 -> 1, i -> i for i >= 1.
    let mut collapse: Vec<usize> = (0..k).collect();
    collapse[0] = 1;
    gens.push(collapse);

    gens
}

/// `[HBD §2.3, Def. 2.5]` A $k$-ary partition structure (typically satisfying Configuration axioms
/// (a) and (b) of Definition 2.5) with flat base-$m$ indexing over $\Gamma^k$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KConfig {
    domain_size: usize,
    arity: usize,
    colors: Vec<Color>,
    num_colors: usize,
}

impl KConfig {
    /// `[HBD §2.3]` Constructs a `KConfig` from raw colors (monotonically canonicalizing color IDs
    /// to contiguous `0..r`) without requiring Definition 2.5 axioms, so callers can inspect
    /// [`Self::is_valid_configuration`].
    pub fn from_raw(
        domain_size: usize,
        arity: usize,
        raw_colors: Vec<Color>,
    ) -> Result<Self, CombError> {
        let expected = checked_tuple_count(domain_size, arity)?;
        if raw_colors.len() != expected {
            return Err(CombError::DomainMismatch {
                expected,
                actual: raw_colors.len(),
            });
        }
        let indexed = canonical_index(&raw_colors);
        Ok(Self {
            domain_size,
            arity,
            num_colors: indexed.palette.len(),
            colors: indexed.colors,
        })
    }

    /// `[HBD §2.3, Def. 2.5]` Constructs a `KConfig` and validates Definition 2.5 axioms (a) & (b).
    pub fn new_checked(
        domain_size: usize,
        arity: usize,
        raw_colors: Vec<Color>,
    ) -> Result<Self, CombError> {
        let cfg = Self::from_raw(domain_size, arity, raw_colors)?;
        if !cfg.is_valid_configuration() {
            return Err(CombError::NotConfiguration {
                reason: "violates Def. 2.5 equality-pattern or monoid-action axiom",
            });
        }
        Ok(cfg)
    }

    /// Internal constructor when colors are already canonically indexed in `0..num_colors`.
    pub(crate) fn from_indexed(
        domain_size: usize,
        arity: usize,
        colors: Vec<Color>,
        num_colors: usize,
    ) -> Self {
        Self {
            domain_size,
            arity,
            colors,
            num_colors,
        }
    }

    /// Domain size $m = |\Gamma|$.
    #[inline]
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    /// Arity $k \ge 1$.
    #[inline]
    #[must_use]
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// Number of non-empty colors $r = |\mathscr{C}|$.
    #[inline]
    #[must_use]
    pub fn num_colors(&self) -> usize {
        self.num_colors
    }

    /// Flat array of colors in base-$m$ order (`len == m^k`).
    #[inline]
    #[must_use]
    pub fn colors(&self) -> &[Color] {
        &self.colors
    }

    /// Returns $c(\vec{x})$ for `tuple` of length $k$.
    #[inline]
    #[must_use]
    pub fn color_of(&self, tuple: &[u32]) -> Color {
        debug_assert_eq!(tuple.len(), self.arity);
        self.colors[tuple_to_index(self.domain_size, tuple)]
    }

    /// `[HBD §2.3, Def. 2.5]` Checks Conditions (a) and (b) of a $k$-ary configuration:
    /// - (a) $c(\vec{x}) = c(\vec{y}) \implies \rho(\vec{x}) = \rho(\vec{y})$;
    /// - (b) $c(\tau(\vec{x}))$ depends only on $c(\vec{x})$ for every $\tau \in \mathfrak{M}(\{0,\dots,k-1\})$
    ///   (verified on the $\le 3$ Piccard generators of the full transformation monoid).
    #[must_use]
    pub fn is_valid_configuration(&self) -> bool {
        if self.colors.is_empty() {
            return true;
        }
        let m = self.domain_size;
        let k = self.arity;
        let gens = monoid_generators(k);

        let mut eq_for_color: Vec<Option<Vec<u8>>> = vec![None; self.num_colors];
        let mut action_for_gen: Vec<Vec<Option<Color>>> =
            vec![vec![None; self.num_colors]; gens.len()];

        let mut tuple = vec![0u32; k];
        let mut pulled = vec![0u32; k];

        for (idx, &col) in self.colors.iter().enumerate() {
            let c_idx = col as usize;
            if c_idx >= self.num_colors {
                return false;
            }
            index_to_tuple(m, idx, &mut tuple);

            // Condition (a): equality pattern must be unique per color.
            let pat = equality_pattern(&tuple);
            match &eq_for_color[c_idx] {
                None => eq_for_color[c_idx] = Some(pat),
                Some(prev) if prev != &pat => return false,
                Some(_) => {}
            }

            // Condition (b): pullback color under each monoid generator must be unique per color.
            for (g_idx, tau) in gens.iter().enumerate() {
                for i in 0..k {
                    pulled[i] = tuple[tau[i]];
                }
                let pulled_col = self.colors[tuple_to_index(m, &pulled)];
                match action_for_gen[g_idx][c_idx] {
                    None => action_for_gen[g_idx][c_idx] = Some(pulled_col),
                    Some(prev) if prev != pulled_col => return false,
                    Some(_) => {}
                }
            }
        }

        true
    }

    /// `[HBD §2.4, Def. 2.8]` Verifies whether this $k$-ary configuration is **coherent**:
    /// valid per Definition 2.5 AND for every color $j$, all tuples $\vec{x}$ with $c(\vec{x}) = j$
    /// have the identical histogram of $(c(\vec{x}^1(z)), \dots, c(\vec{x}^k(z)))$ over $z \in \Gamma$.
    #[must_use]
    pub fn verify_coherence(&self) -> bool {
        if !self.is_valid_configuration() {
            return false;
        }
        if self.colors.is_empty() {
            return true;
        }
        let m = self.domain_size;
        let k = self.arity;
        let strides = tuple_strides(m, k);

        let mut expected_hist: Vec<Option<BTreeMap<Vec<Color>, u32>>> = vec![None; self.num_colors];
        let mut tuple = vec![0u32; k];

        for (idx, &col) in self.colors.iter().enumerate() {
            index_to_tuple(m, idx, &mut tuple);
            let mut hist: BTreeMap<Vec<Color>, u32> = BTreeMap::new();
            for z in 0..m {
                let mut key = Vec::with_capacity(k);
                for j in 0..k {
                    let xj = tuple[j] as usize;
                    let sub_idx = idx + z * strides[j] - xj * strides[j];
                    key.push(self.colors[sub_idx]);
                }
                *hist.entry(key).or_insert(0) += 1;
            }
            let c_idx = col as usize;
            match &expected_hist[c_idx] {
                None => expected_hist[c_idx] = Some(hist),
                Some(prev) if prev != &hist => return false,
                Some(_) => {}
            }
        }

        true
    }

    /// `[HBD §2.3, Def. 2.6]` Computes the $l$-skeleton $\mathfrak{X}^{(l)}$ ($1 \le l \le k$)
    /// defined by $c^{(l)}(x_1, \dots, x_l) = c(x_1, \dots, x_l, x_l, \dots, x_l)$,
    /// monotonically re-indexed to contiguous colors `0..r'`.
    pub fn skeleton(&self, l: usize) -> Result<Self, CombError> {
        if l == 0 || l > self.arity {
            return Err(CombError::InvalidArity {
                expected: "1 <= l <= arity",
                actual: l,
            });
        }
        let total = checked_tuple_count(self.domain_size, l)?;
        let mut raw = Vec::with_capacity(total);
        let mut short = vec![0u32; l];
        let mut full = vec![0u32; self.arity];

        for idx in 0..total {
            index_to_tuple(self.domain_size, idx, &mut short);
            full[..l].copy_from_slice(&short);
            let last = short[l - 1];
            for slot in &mut full[l..] {
                *slot = last;
            }
            raw.push(self.color_of(&full));
        }

        Self::from_raw(self.domain_size, l, raw)
    }

    /// `[HBD §2.4, l. 552]` Computes the pointed configuration $\mathfrak{X}_{\vec{x}}$ for
    /// `prefix` $\vec{x} \in \Gamma^l$ ($0 \le l < k$), defined on $\Gamma^{k-l}$ by
    /// $c_{\vec{x}}(\vec{y}) = c(\vec{x}\vec{y})$, monotonically re-indexed to `0..r'`.
    pub fn point_prefix(&self, prefix: &[u32]) -> Result<Self, CombError> {
        let l = prefix.len();
        if l >= self.arity {
            return Err(CombError::InvalidArity {
                expected: "prefix length < arity",
                actual: l,
            });
        }
        for &x in prefix {
            if (x as usize) >= self.domain_size {
                return Err(CombError::ElementOutOfBounds {
                    element: x,
                    domain_size: self.domain_size,
                });
            }
        }
        let new_arity = self.arity - l;
        let total = checked_tuple_count(self.domain_size, new_arity)?;
        let mut raw = Vec::with_capacity(total);
        let mut tail = vec![0u32; new_arity];
        let mut full = vec![0u32; self.arity];
        full[..l].copy_from_slice(prefix);

        for idx in 0..total {
            index_to_tuple(self.domain_size, idx, &mut tail);
            full[l..].copy_from_slice(&tail);
            raw.push(self.color_of(&full));
        }

        Self::from_raw(self.domain_size, new_arity, raw)
    }

    /// `[HBD §2.3, l. 475]` Computes the induced substructure $\mathfrak{X}[\Gamma']$ on `subset`
    /// $\Gamma' \subseteq \Gamma$ (re-indexed to `0..subset.len()` in the given order, with colors
    /// monotonically canonicalized to `0..r'`).
    pub fn induce_subset(&self, subset: &[u32]) -> Result<Self, CombError> {
        let mut seen = vec![false; self.domain_size];
        for &v in subset {
            if (v as usize) >= self.domain_size {
                return Err(CombError::ElementOutOfBounds {
                    element: v,
                    domain_size: self.domain_size,
                });
            }
            if seen[v as usize] {
                return Err(CombError::InvalidPartition {
                    reason: "duplicate element in induced subset",
                });
            }
            seen[v as usize] = true;
        }
        let m_sub = subset.len();
        let total = checked_tuple_count(m_sub, self.arity)?;
        let mut raw = Vec::with_capacity(total);
        let mut sub_tuple = vec![0u32; self.arity];
        let mut orig_tuple = vec![0u32; self.arity];

        for idx in 0..total {
            index_to_tuple(m_sub, idx, &mut sub_tuple);
            for (dst, &src) in orig_tuple.iter_mut().zip(&sub_tuple) {
                *dst = subset[src as usize];
            }
            raw.push(self.color_of(&orig_tuple));
        }

        Self::from_raw(m_sub, self.arity, raw)
    }

    /// `[HBD §2.3]` Relabels the domain $\Gamma$ by permutation `perm` ($x \mapsto x^{\text{perm}}$).
    pub fn relabel(&self, perm: &Perm) -> Result<Self, CombError> {
        if perm.degree() != self.domain_size {
            return Err(CombError::DomainMismatch {
                expected: self.domain_size,
                actual: perm.degree(),
            });
        }
        let mut new_colors = vec![0 as Color; self.colors.len()];
        let mut tuple = vec![0u32; self.arity];
        let mut mapped = vec![0u32; self.arity];
        for (idx, &col) in self.colors.iter().enumerate() {
            index_to_tuple(self.domain_size, idx, &mut tuple);
            for (dst, &src) in mapped.iter_mut().zip(&tuple) {
                *dst = perm.apply(src);
            }
            new_colors[tuple_to_index(self.domain_size, &mapped)] = col;
        }
        Ok(Self {
            domain_size: self.domain_size,
            arity: self.arity,
            colors: new_colors,
            num_colors: self.num_colors,
        })
    }
}

/// `[HBD §2.3, Def. 2.5]` Free-function wrapper checking whether `cfg` satisfies Definition 2.5.
#[must_use]
pub fn is_valid_configuration(cfg: &KConfig) -> bool {
    cfg.is_valid_configuration()
}

/// `[HBD §2.3, Def. 2.5 & Ex. B.9]` Functor $F_2$: refines a $k$-ary partition structure into
/// the coarsest $k$-ary configuration with canonical lexicographic color ordering.
///
/// Precomputes all $k^k$ self-maps $\tau : \{0,\dots,k-1\} \to \{0,\dots,k-1\}$ in lexicographic
/// order, builds the [`F2Descriptor`] $(\rho(\vec{x}), (c(\tau(\vec{x})))_\tau)$ for each tuple,
/// and canonically indexes them lexicographically.
pub fn f2_to_configuration(part: &KPartition) -> Result<(KConfig, Vec<F2Descriptor>), CombError> {
    let m = part.domain_size();
    let k = part.arity();
    let maps = all_self_maps(k)?;
    let total = part.colors().len();

    let mut descriptors = Vec::with_capacity(total);
    let mut tuple = vec![0u32; k];
    let mut pulled = vec![0u32; k];

    for idx in 0..total {
        index_to_tuple(m, idx, &mut tuple);
        let eq_pattern = equality_pattern(&tuple);
        let mut pullback_colors = Vec::with_capacity(maps.len());
        for tau in &maps {
            for i in 0..k {
                pulled[i] = tuple[tau[i]];
            }
            pullback_colors.push(part.color_of(&pulled));
        }
        descriptors.push(F2Descriptor {
            eq_pattern,
            pullback_colors,
        });
    }

    let indexed = canonical_index(&descriptors);
    let num_colors = indexed.palette.len();
    let cfg = KConfig::from_indexed(m, k, indexed.colors, num_colors);
    debug_assert!(cfg.is_valid_configuration());
    Ok((cfg, indexed.palette))
}

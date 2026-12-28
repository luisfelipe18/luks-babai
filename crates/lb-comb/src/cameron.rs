// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.8, §3.1, Theorem 3.1, pp. 13–19]` Constructive Cameron–Maróti primitive quotient
//! classifier, explicit $\Alt_m^{(k)}$ identification, Cartesian power product-action factoring,
//! and CFSG-free Pyber / Schurian uniprimitive fallback.

use std::collections::BTreeMap;

use lb_perm::{
    cartesian_power_decomposition, identify_giant_k1, is_giant, is_symmetric,
    verify_and_build_johnson_hom, BlockSystem, HomBsgs, JohnsonAction, Perm, PermError, PermGroup,
    Point,
};
use num_bigint::BigUint;

use crate::coherent::ClassicalCoherentConfig;
use crate::error::CombError;
use crate::johnson::{binom_u128, identify_johnson_scheme};

/// `[HBD §3.1, Theorem 3.1]` Classification of a primitive permutation group $H \le \Sym(R)$
/// ($|R| = r \ge 2$).
#[derive(Debug, Clone)]
pub enum PrimitiveClass {
    /// `[HBD Thm. 3.1(1) & Pyber CFSG-free 2-transitive bound]` Small primitive group
    /// ($|H| < r^{1 + \log_2 r}$, or $r \le 24$ 2-transitive Mathieu exception $M_{11}, M_{12}, M_{23}, M_{24}$
    /// bounded by $r^{O(\log^2 r)}$): handled directly via Luks coset branching.
    Small,
    /// `[HBD Thm. 3.1(2)]` Cameron–Maróti giant or product-action group:
    /// provides a certified subgroup $M \le H$ with $[H : M] \le r$, an $M$-invariant block
    /// system $\mathscr{B}'$ on $R$ with $m' = \binom{m}{k}$ blocks ($m \ge 5$, $k \ge 1$,
    /// $r = (m')^s$), and an explicit surjective homomorphism $\phi : M \to \Alt(\Lambda)$
    /// ($|\Lambda| = m$) realizing $M$'s action on $\mathscr{B}'$ as $\Alt_m^{(k)}$ via `subsets`.
    Giant {
        /// Subgroup $M \le H$ with $[H : M] \le r$ and $\phi(M) = \Alt(\Lambda)$.
        subgroup_m: PermGroup,
        /// $M$-invariant block system $\mathscr{B}'$ on $R$ of $m' = \binom{m}{k}$ blocks
        /// (singletons when $s = 1$; coordinate-0 hyperplanes when $s \ge 2$).
        blocks: BlockSystem,
        /// Ground set size $m = |\Lambda| \ge 5$.
        gamma_degree: usize,
        /// Subset cardinality $k \ge 1$ ($m' = \binom{m}{k}$).
        k: usize,
        /// Number of Cartesian factors $s \ge 1$ ($r = (m')^s$).
        s: usize,
        /// Bijection $\iota : \{0, \dots, m'-1\} \xrightarrow{\sim} \binom{\{0,\dots,m-1\}}{k}$.
        subsets: Vec<Vec<u32>>,
        /// Explicit surjective homomorphism $\phi : M \to \Alt(\Lambda)$ (`im(phi) == Alt(m)`).
        hom_to_alt: HomBsgs,
    },
    /// `[HBD §3.1, ll. 1087–1091]` CFSG-free Schurian uniprimitive fallback: when $H$ is primitive
    /// but not 2-transitive (and CFSG Cameron factoring is bypassed), its Schurian coherent
    /// configuration $\mathfrak{S}(H)$ is a non-clique homogeneous coherent configuration ready
    /// for Split-or-Johnson.
    SchurianUniprimitive(ClassicalCoherentConfig),
}

/// `[HBD §3.1, Theorem 3.1(1)]` Tests whether $|H| \ge r^{1 + \log_2 r}$ (Maróti's threshold).
///
/// Exact for powers of two ($r = 2^a \implies r^{1 + \log_2 r} = 2^{a(a+1)}$) and accurate to
/// top-64-bit logarithmic precision for all other $r \ge 2$.
#[must_use]
pub fn exceeds_maroti_bound(order: &BigUint, r: usize) -> bool {
    if r <= 1 {
        return false;
    }
    let bits = order.bits();
    if bits == 0 {
        return false;
    }
    if r.is_power_of_two() {
        let a = r.trailing_zeros() as usize;
        let threshold = BigUint::from(1u8) << (a * (a + 1));
        return order >= &threshold;
    }

    let log2_r = (r as f64).log2();
    let rhs_log2 = (1.0 + log2_r) * log2_r;
    if (bits as f64) < rhs_log2 - 2.0 {
        return false;
    }
    if ((bits - 1) as f64) > rhs_log2 + 2.0 {
        return true;
    }
    let shift = bits.saturating_sub(64);
    let top_big = order >> shift;
    let top: u64 = u64::try_from(&top_big).unwrap_or(u64::MAX);
    let lhs_log2 = (shift as f64) + (top as f64).log2();
    lhs_log2 >= rhs_log2
}

/// Returns `true` iff there exist integers $k \ge 2$ and $m \ge 2k + 1$ with $\binom{m}{k} = n$.
fn is_johnson_degree(n: usize) -> bool {
    if n < 10 {
        return false;
    }
    let target = n as u128;
    let mut k = 2usize;
    loop {
        let Some(min_val) = binom_u128(2 * k + 1, k) else {
            return false;
        };
        if min_val > target {
            return false;
        }
        let mut m = 2 * k + 1;
        while let Some(val) = binom_u128(m, k) {
            if val == target {
                return true;
            }
            if val > target {
                break;
            }
            m += 1;
        }
        k += 1;
    }
}

/// Returns `true` iff `r == (m')^s` for some integers $s \ge 2$ and $m' \ge \text{min\_base}$.
fn is_perfect_power_at_least(r: usize, min_base: usize) -> bool {
    let target = r as u128;
    let mut s = 2u32;
    loop {
        let Some(min_pow) = (min_base as u128).checked_pow(s) else {
            return false;
        };
        if min_pow > target {
            return false;
        }
        // Binary search for integer root m' >= min_base.
        let mut lo = min_base as u128;
        let mut hi = target;
        while lo <= hi {
            let mid = lo + (hi - lo) / 2;
            match mid.checked_pow(s) {
                Some(v) if v == target => return true,
                Some(v) if v < target => lo = mid + 1,
                _ => hi = mid - 1,
            }
        }
        s += 1;
    }
}

/// Canonical ordered undirected edge `(min(u, v), max(u, v))`.
#[inline]
fn canon_edge(u: u32, v: u32) -> (u32, u32) {
    if u < v {
        (u, v)
    } else {
        (v, u)
    }
}

/// Fast 2-transitivity check: $H$ is 2-transitive on `0..r` iff $H$ is transitive and
/// $H_0 = \operatorname{Stab}_H(0)$ acts transitively on `1..r`.
fn is_two_transitive(h: &PermGroup) -> Result<bool, PermError> {
    let r = h.degree();
    if r < 2 || !h.is_transitive() {
        return Ok(false);
    }
    let h0 = h.pointwise_stabilizer(&[0])?;
    let orb1 = h0.orbit_of(1)?;
    Ok(orb1.len() == r - 1)
}

/// `[HBD §2.8, pp. 13–14]` Constructively identifies whether `group` $\le \Sym(\Gamma_0)$ is
/// permutation-isomorphic to $\Alt_m^{(k)}$ or $\Sym_m^{(k)}$ ($m \ge 5, k \ge 1, m \ge 2k+1$
/// when $k \ge 2$), returning the certified [`JohnsonAction`] `(m, k, ground_sets, subsets, hom)`.
pub fn identify_alt_k_subsets(group: &PermGroup) -> Result<Option<JohnsonAction>, CombError> {
    let m_prime = group.degree();
    if m_prime < 5 {
        return Ok(None);
    }

    // Case k = 1: direct giant check Alt(Gamma_0) or Sym(Gamma_0).
    if let Some(action) = identify_giant_k1(group)? {
        return Ok(Some(action));
    }

    // Case k >= 2: requires transitive group on a binomial degree C(m, k) (m >= 2k + 1 >= 5).
    if !is_johnson_degree(m_prime) || !group.is_transitive() {
        return Ok(None);
    }

    let schurian = ClassicalCoherentConfig::schurian_from_group(group)?;
    let Some(emb) = identify_johnson_scheme(&schurian) else {
        return Ok(None);
    };
    if emb.m < 5 {
        return Ok(None);
    }

    let action = verify_and_build_johnson_hom(group, emb.m, emb.k, emb.ground_sets, emb.subsets)?;
    Ok(action)
}

/// Builds a `PrimitiveClass::Giant` from an identified `s = 1` [`JohnsonAction`] on `h`,
/// restricting to $M = \phi^{-1}(\Alt(\Lambda))$ so $\phi(M) = \Alt(\Lambda)$ and $[H : M] \le 2$.
fn finalize_single_factor_giant(
    h: &PermGroup,
    action: JohnsonAction,
) -> Result<PrimitiveClass, CombError> {
    let r = h.degree();
    let m = action.m;
    let k = action.k;
    let pts: Vec<Point> = (0..r).map(|i| i as Point).collect();
    let blocks = BlockSystem::discrete(r, &pts)?;

    let (subgroup_m, hom_to_alt) = if is_symmetric(&action.hom.image()) {
        let alt_m = PermGroup::alternating(m);
        let sub_m = action.hom.preimage_subgroup(&alt_m)?;
        let hom_m = action.hom.restrict_domain(&sub_m)?;
        (sub_m, hom_m)
    } else {
        (h.clone(), action.hom)
    };

    // Always-on boundary certification.
    assert!(
        subgroup_m.is_subgroup_of(h),
        "Cameron M must be a subgroup of H"
    );
    assert!(
        h.order() <= subgroup_m.order() * BigUint::from(r),
        "Cameron index [H:M] must be <= r"
    );
    let img = hom_to_alt.image();
    assert!(
        is_giant(&img) && !is_symmetric(&img),
        "Cameron homomorphism image must be exactly Alt(Lambda)"
    );
    assert_eq!(
        hom_to_alt.domain(),
        subgroup_m,
        "Cameron homomorphism domain must equal M"
    );

    if k == 1 {
        tracing::info!(
            branch = "cameron.direct_giant",
            r,
            m,
            "classified direct giant Alt/Sym(R)"
        );
    } else {
        tracing::info!(
            branch = "cameron.product_johnson",
            r,
            m,
            k,
            s = 1usize,
            "classified single-factor Johnson giant Alt_m^(k)"
        );
    }

    Ok(PrimitiveClass::Giant {
        subgroup_m,
        blocks,
        gamma_degree: m,
        k,
        s: 1,
        subsets: action.subsets,
        hom_to_alt,
    })
}

/// Attempts constructive Cartesian power ($s \ge 2$) Cameron–Maróti detection on primitive `h`.
///
/// Iterates over symmetric orbital graphs $\Upsilon$ of `h` (ordered by ascending degree),
/// runs [`cartesian_power_decomposition`], extracts $K_{\text{coord}} \trianglelefteq H$
/// fixing all $s$ factor classes, projects $K_{\text{coord}}$ onto coordinate $0$, identifies
/// its action as $\Alt_m^{(k)}$ or $\Sym_m^{(k)}$ ($m \ge 5$), and takes $M = \phi^{-1}(\Alt(\Lambda))$.
fn try_cartesian_product_cameron(h: &PermGroup) -> Result<Option<PrimitiveClass>, CombError> {
    let r = h.degree();
    if !is_perfect_power_at_least(r, 5) {
        return Ok(None);
    }

    // Suborbits of H_0 on R \ {0} index the orbitals of transitive H in O(r * |Delta|) time!
    let h0 = h.pointwise_stabilizer(&[0])?;
    let mut suborbits: Vec<Vec<Point>> = h0
        .orbits()
        .into_iter()
        .filter(|orb| !(orb.len() == 1 && orb[0] == 0))
        .collect();
    suborbits.sort_by_key(|orb| (orb.len(), orb[0]));

    let tree = h.schreier_tree(0)?;
    let mut transversals: Vec<&Perm> = Vec::with_capacity(r);
    for u in 0..r {
        let Some(t_u) = tree.transversal_for(u as Point) else {
            return Ok(None);
        };
        transversals.push(t_u);
    }

    for delta in &suborbits {
        // Must have degree >= 2 and < r - 1 (a complete graph K_r has s = 1).
        if delta.len() < 2 || delta.len() >= r - 1 {
            continue;
        }

        // Build adjacency list of orbital Upsilon(delta).
        let mut adj: Vec<Vec<u32>> = Vec::with_capacity(r);
        for &t_u in &transversals {
            let mut row: Vec<u32> = delta.iter().map(|&y| t_u.apply(y)).collect();
            row.sort_unstable();
            adj.push(row);
        }

        // Quick symmetry check via first neighbor y of 0 (transitivity guarantees uniform symmetry).
        let y0 = delta[0] as usize;
        if adj[y0].binary_search(&0).is_err() {
            continue;
        }

        let Some(decomp) = cartesian_power_decomposition(r, &adj) else {
            continue;
        };
        if decomp.factor_size < 5 {
            continue;
        }
        let s = decomp.num_factors;

        // Index undirected edges -> factor id in 0..s.
        let mut edge_to_factor: BTreeMap<(u32, u32), usize> = BTreeMap::new();
        for (fid, ef) in decomp.edge_factors.iter().enumerate() {
            for &e in ef {
                edge_to_factor.insert(e, fid);
            }
        }

        // Build homomorphism psi : H -> Sym({0..s-1}) from H's action on the s edge factors.
        let factor_hom = match HomBsgs::from_action(h, s, |gen| {
            let mut imgs = Vec::with_capacity(s);
            for ef in &decomp.edge_factors {
                let (u0, v0) = ef[0];
                let mapped0 = canon_edge(gen.apply(u0), gen.apply(v0));
                let Some(&target_f) = edge_to_factor.get(&mapped0) else {
                    return Err(PermError::InvalidHomomorphism);
                };
                for &(u, v) in &ef[1..] {
                    let mapped = canon_edge(gen.apply(u), gen.apply(v));
                    if edge_to_factor.get(&mapped) != Some(&target_f) {
                        return Err(PermError::InvalidHomomorphism);
                    }
                }
                imgs.push(target_f as Point);
            }
            Perm::try_from_images(imgs)
        }) {
            Ok(hom) => hom,
            Err(PermError::InvalidHomomorphism) => continue,
            Err(e) => return Err(e.into()),
        };

        // K_coord = ker(psi) fixes all s coordinate factors; project onto coordinate 0.
        let k_coord = factor_hom.kernel();
        let proj_0 = decomp.coord_blocks[0].action_hom(&k_coord)?;
        let m0 = proj_0.image();

        let Some(action) = identify_alt_k_subsets(&m0)? else {
            continue;
        };
        if action.m < 5 {
            continue;
        }

        let phi_k = proj_0.compose(&action.hom)?;
        let m = action.m;
        let k = action.k;
        let (subgroup_m, hom_to_alt) = if is_symmetric(&phi_k.image()) {
            let alt_m = PermGroup::alternating(m);
            let sub_m = phi_k.preimage_subgroup(&alt_m)?;
            let hom_m = phi_k.restrict_domain(&sub_m)?;
            (sub_m, hom_m)
        } else {
            (k_coord, phi_k)
        };

        // Verify Theorem 3.1 index bound [H : M] <= r.
        if h.order() > subgroup_m.order() * BigUint::from(r) {
            continue;
        }

        // Always-on certification of (M, B', phi).
        assert!(
            subgroup_m.is_subgroup_of(h),
            "Cameron M must be a subgroup of H"
        );
        let img = hom_to_alt.image();
        assert!(
            is_giant(&img) && !is_symmetric(&img),
            "Cameron homomorphism image must be exactly Alt(Lambda)"
        );
        assert_eq!(
            hom_to_alt.domain(),
            subgroup_m,
            "Cameron homomorphism domain must equal M"
        );

        tracing::info!(
            branch = "cameron.product_johnson",
            r,
            m,
            k,
            s,
            "classified Cartesian product-action Cameron giant (Alt_m^(k))^s"
        );

        return Ok(Some(PrimitiveClass::Giant {
            subgroup_m,
            blocks: decomp.coord_blocks[0].clone(),
            gamma_degree: m,
            k,
            s,
            subsets: action.subsets,
            hom_to_alt,
        }));
    }

    Ok(None)
}

/// `[HBD §3.1, Theorem 3.1, pp. 16–19]` Full Cameron–Maróti primitive quotient classifier.
///
/// Given a primitive permutation group $H \le \Sym(R)$ ($|R| = r \ge 2$):
/// 1. If $r \ge 5$ and `is_giant(h)` ($H \in \{\Alt(R), \Sym(R)\}$), returns
///    [`PrimitiveClass::Giant`] with $k = 1, s = 1, M = H \cap \Alt(R)$.
/// 2. If `force_cameron_test` is `false` and $|H| < r^{1 + \log_2 r}$ (Maróti bound), returns
///    [`PrimitiveClass::Small`] immediately.
/// 3. Runs constructive Cameron detection ($s = 1$ Johnson group $\Alt_m^{(k)}$ / $\Sym_m^{(k)}$,
///    then $s \ge 2$ Cartesian power factoring $(\Alt_m^{(k)})^s$); if certified with $m \ge 5$ and
///    $[H : M] \le r$, returns [`PrimitiveClass::Giant`].
/// 4. Otherwise (e.g. $r \le 24$ Mathieu exceptions $M_{12}, M_{24}$ or small groups tested under
///    `force_cameron_test = true`):
///    - If $|H| < r^{1 + \log_2 r}$ or `is_two_transitive(h)` (Pyber's CFSG-free bound), returns
///      [`PrimitiveClass::Small`].
///    - Otherwise returns [`PrimitiveClass::SchurianUniprimitive`] (`[HBD §3.1, ll. 1087–1091]`).
pub fn classify_primitive_group(
    h: &PermGroup,
    force_cameron_test: bool,
) -> Result<PrimitiveClass, CombError> {
    let r = h.degree();
    if r < 2 || !h.is_transitive() {
        return Err(CombError::InvalidPartition {
            reason: "classify_primitive_group requires a transitive primitive group of degree >= 2",
        });
    }

    // Step 1: direct giant Alt(R) or Sym(R) (r >= 5).
    if r >= 5 {
        if let Some(action) = identify_giant_k1(h)? {
            return finalize_single_factor_giant(h, action);
        }
    }

    let order = h.order();
    let is_large = exceeds_maroti_bound(&order, r);

    // Step 2: Maroti order fast-path unless constructive Cameron test is forced.
    if !force_cameron_test && !is_large {
        return Ok(PrimitiveClass::Small);
    }

    // Step 3a: constructive Cameron s = 1 (k >= 2 Johnson group Alt_m^(k) / Sym_m^(k)).
    if let Some(action) = identify_alt_k_subsets(h)? {
        if action.m >= 5 {
            return finalize_single_factor_giant(h, action);
        }
    }

    // Step 3b: constructive Cameron s >= 2 (Cartesian power (Alt_m^(k))^s).
    if let Some(giant) = try_cartesian_product_cameron(h)? {
        return Ok(giant);
    }

    // Step 4: fallback (small order under force_cameron_test, 2-transitive Pyber/Mathieu, or Schurian).
    if !is_large || is_two_transitive(h)? {
        return Ok(PrimitiveClass::Small);
    }

    let schurian = ClassicalCoherentConfig::schurian_from_group(h)?;
    tracing::info!(
        branch = "cameron.schurian_soj",
        r,
        "classified non-2-transitive primitive group via CFSG-free Schurian configuration"
    );
    Ok(PrimitiveClass::SchurianUniprimitive(schurian))
}

/// `[HBD §3.1, ll. 1067–1091]` Explicit CFSG-free primitive classifier (Babai's Remark):
/// bypasses CFSG Cameron–Maróti factoring and classifies any primitive group $H \le \Sym(R)$
/// directly into:
/// - [`PrimitiveClass::Giant`] ($k = 1, s = 1$) if $r \ge 5$ and $H \ge \Alt(R)$,
/// - [`PrimitiveClass::Small`] if $H$ is 2-transitive (Pyber's CFSG-free bound $|H| \le r^{O(\log^2 r)}$),
/// - [`PrimitiveClass::SchurianUniprimitive`] (non-clique Schurian coherent configuration $\mathfrak{S}(H)$
///   for Split-or-Johnson) if $H$ is primitive and not 2-transitive.
pub fn classify_primitive_group_cfsg_free(h: &PermGroup) -> Result<PrimitiveClass, CombError> {
    let r = h.degree();
    if r < 2 || !h.is_transitive() {
        return Err(CombError::InvalidPartition {
            reason: "classify_primitive_group_cfsg_free requires a transitive primitive group of degree >= 2",
        });
    }

    if r >= 5 {
        if let Some(action) = identify_giant_k1(h)? {
            return finalize_single_factor_giant(h, action);
        }
    }

    if is_two_transitive(h)? {
        return Ok(PrimitiveClass::Small);
    }

    let schurian = ClassicalCoherentConfig::schurian_from_group(h)?;
    debug_assert!(
        !schurian.is_clique(),
        "non-2-transitive primitive group must have non-clique Schurian configuration"
    );
    tracing::info!(
        branch = "cameron.schurian_soj",
        r,
        "classified non-2-transitive primitive group via CFSG-free Schurian configuration"
    );
    Ok(PrimitiveClass::SchurianUniprimitive(schurian))
}

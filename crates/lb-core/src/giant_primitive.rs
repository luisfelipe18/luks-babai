// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §4.2, pp. 21–23; §5, ll. 1333–1347]` Primitive giant String Isomorphism solver:
//! handles $G \cong \Alt_m^{(k)}$ acting faithfully on $W \leftrightarrow \binom{\Gamma}{k}$
//! ($|\Gamma| = m \ge 5$, $k \ge 1$).
//!
//! Covers all three branches of `[HBD §4.2 & §5]`:
//! 1. **`k == 1` (`"giant.prim_k1"`):** direct $O(m \log m)$ color alignment & parity check in $\Alt(\Gamma)$.
//! 2. **`k >= 2`, twin class $|C| > m/2$ (`"giant.prim_twins_pullback"`):** canonical twin-class
//!    alignment, index-$\le 2$ coset split $H' = \phi^{-1}(\Alt(C) \times \Alt(\Gamma \setminus C))$,
//!    and pullback onto $\Omega \setminus \Omega_0$ where every orbit has size $< n/2$.
//! 3. **`k >= 2`, no large twin class (`"giant.prim_rel_descent"`):** canonical $k$-ary relational
//!    structure $\mathfrak{X}, \mathfrak{Y}$ on $\Gamma$, $F_1 \to F_2 \to F_3$ ($k$-WL), and
//!    unified reduction via [`crate::reduction::reduce_from_coherent_kconfig`].

use std::collections::BTreeMap;

use lb_comb::{
    f1_to_partition_structure, f2_to_configuration, weisfeiler_leman_k, Color, Rational,
    RelStructure,
};
use lb_perm::{alt_generators_on_subset, BlockTower, HomBsgs, Perm, PermGroup, Point, RightCoset};

use crate::align::{align_colorings_in_alt, align_subsets_in_alt};
use crate::ctx::Ctx;
use crate::dispatch::babai_group_iso;
use crate::error::CoreError;
use crate::reduction::reduce_from_coherent_kconfig;
use crate::str_type::{Str, Symbol};

/// Computes equivalence classes of twins in $\Gamma = \{0, \dots, m-1\}$ for string `s` on a
/// $k$-subset window (`window_pts[b]` corresponds to sorted $k$-subset `subsets[b]`).
///
/// `[HBD §4.2, ll. 1239–1252]` Elements $\gamma_1, \gamma_2 \in \Gamma$ are twins for `s` iff
/// swapping $\gamma_1 \leftrightarrow \gamma_2$ in every $k$-subset preserves `s`.
fn compute_ksubset_twin_classes(
    m: usize,
    window_pts: &[Point],
    subsets: &[Vec<u32>],
    subset_to_point: &BTreeMap<Vec<u32>, Point>,
    s: &Str,
) -> Vec<Vec<u32>> {
    // Union-Find on 0..m.
    let mut parent: Vec<usize> = (0..m).collect();
    let find = |parent: &mut [usize], mut a: usize| -> usize {
        while parent[a] != a {
            let p = parent[a];
            parent[a] = parent[p];
            a = p;
        }
        a
    };

    let mut swapped = Vec::new();
    for g1 in 0..m as u32 {
        for g2 in (g1 + 1)..m as u32 {
            if find(&mut parent, g1 as usize) == find(&mut parent, g2 as usize) {
                continue;
            }
            let mut are_twins = true;
            for (&pt, sub) in window_pts.iter().zip(subsets.iter()) {
                let has1 = sub.binary_search(&g1).is_ok();
                let has2 = sub.binary_search(&g2).is_ok();
                if has1 == has2 {
                    continue;
                }
                swapped.clear();
                for &v in sub {
                    if v == g1 {
                        swapped.push(g2);
                    } else if v == g2 {
                        swapped.push(g1);
                    } else {
                        swapped.push(v);
                    }
                }
                swapped.sort_unstable();
                let other_pt = subset_to_point[&swapped];
                if s.get(pt) != s.get(other_pt) {
                    are_twins = false;
                    break;
                }
            }
            if are_twins {
                let r1 = find(&mut parent, g1 as usize);
                let r2 = find(&mut parent, g2 as usize);
                if r1 < r2 {
                    parent[r2] = r1;
                } else {
                    parent[r1] = r2;
                }
            }
        }
    }

    let mut groups: BTreeMap<usize, Vec<u32>> = BTreeMap::new();
    for v in 0..m {
        let r = find(&mut parent, v);
        groups.entry(r).or_default().push(v as u32);
    }
    groups.into_values().collect()
}

/// Invokes `visit` on all $k!$ permutations of `items` (small $k \ge 2$).
fn for_each_permutation<F>(items: &[u32], visit: &mut F)
where
    F: FnMut(&[u32]),
{
    fn rec<F: FnMut(&[u32])>(buf: &mut [u32], pos: usize, visit: &mut F) {
        if pos == buf.len() {
            visit(buf);
            return;
        }
        for i in pos..buf.len() {
            buf.swap(pos, i);
            rec(buf, pos + 1, visit);
            buf.swap(pos, i);
        }
    }
    let mut buf = items.to_vec();
    rec(&mut buf, 0, visit);
}

type CoherentBuild = (
    lb_comb::KConfig,
    Vec<Vec<usize>>,
    Vec<lb_comb::F2Descriptor>,
);

/// `[HBD §5, ll. 1335–1343]` Builds the canonical $k$-ary relational structure on $\Gamma$
/// from string `s` on $W \leftrightarrow \binom{\Gamma}{k}$ using shared sorted symbol palette
/// `palette`, then applies $F_1 \to F_2 \to F_3$ ($k$-ary Weisfeiler–Leman).
fn build_coherent_kconfig_from_string(
    m: usize,
    k: usize,
    window_pts: &[Point],
    subsets: &[Vec<u32>],
    palette: &[Symbol],
    s: &Str,
) -> Result<CoherentBuild, CoreError> {
    let mut sym_to_rel: BTreeMap<Symbol, usize> = BTreeMap::new();
    for (idx, &sym) in palette.iter().enumerate() {
        sym_to_rel.insert(sym, idx);
    }

    let mut rel = RelStructure::new(m, k, palette.len())?;
    let mut add_err: Option<CoreError> = None;
    for (&pt, sub) in window_pts.iter().zip(subsets.iter()) {
        let rel_id = sym_to_rel[&s.get(pt)];
        for_each_permutation(sub, &mut |perm_tup| {
            if add_err.is_none() {
                if let Err(e) = rel.add_tuple(rel_id, perm_tup) {
                    add_err = Some(e.into());
                }
            }
        });
        if let Some(e) = add_err {
            return Err(e);
        }
    }

    let (part, f1_idx) = f1_to_partition_structure(&rel)?;
    let f1_sigs: Vec<Vec<usize>> = f1_idx
        .iter()
        .map(lb_comb::BitSet::active_relations)
        .collect();
    let (cfg, f2_descs) = f2_to_configuration(&part)?;
    let (coh, _) = weisfeiler_leman_k(&cfg)?;
    Ok((coh, f1_sigs, f2_descs))
}

/// `[HBD §4.2, §5]` Solves $\Iso_{G}^W(\mathbf{x}, \mathbf{y})$ when $G \cong \Alt_m^{(k)}$
/// acts faithfully and primitively on `window_pts` $\leftrightarrow \binom{\Gamma}{k}$ via
/// explicit bijection `subsets` and isomorphism `phi : G -> Alt(Gamma)`.
#[allow(clippy::too_many_arguments)]
pub fn solve_primitive_giant(
    g: &PermGroup,
    phi: &HomBsgs,
    window_pts: &[Point],
    subsets: &[Vec<u32>],
    m: usize,
    k: usize,
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    let deg = g.degree();
    debug_assert_eq!(phi.image_degree(), m);
    debug_assert_eq!(window_pts.len(), subsets.len());

    // Branch 1: k == 1 trivial alternating action on Gamma ([HBD §4.2, ll. 1226–1235]).
    if k == 1 {
        ctx.record_branch("giant.prim_k1");
        let mut col_x = vec![0 as Color; m];
        let mut col_y = vec![0 as Color; m];
        for (&pt, sub) in window_pts.iter().zip(subsets.iter()) {
            debug_assert_eq!(sub.len(), 1);
            let gamma = sub[0] as usize;
            col_x[gamma] = x.get(pt);
            col_y[gamma] = y.get(pt);
        }
        let Some((tau_alt, aut_gens_alt)) = align_colorings_in_alt(m, &col_x, &col_y, &[]) else {
            return Ok(None);
        };
        // tau_alt maps col_y -> col_x, so rho_alt = tau_alt^{-1} maps col_x -> col_y!
        let rho = phi
            .lift(&tau_alt.inverse())
            .expect("even perm in Alt(Gamma) must lift");
        let aut_gamma = PermGroup::new(m, aut_gens_alt)?;
        let aut_g = phi.preimage_subgroup(&aut_gamma)?;
        return Ok(Some(RightCoset::new(aut_g, rho)?));
    }

    // Branch 2: k >= 2 — check for a large twin class |C| > m/2 ([HBD §4.2, ll. 1239–1310]).
    let mut subset_to_point: BTreeMap<Vec<u32>, Point> = BTreeMap::new();
    for (&pt, sub) in window_pts.iter().zip(subsets.iter()) {
        subset_to_point.insert(sub.clone(), pt);
    }

    let twins_x = compute_ksubset_twin_classes(m, window_pts, subsets, &subset_to_point, x);
    let twins_y = compute_ksubset_twin_classes(m, window_pts, subsets, &subset_to_point, y);
    let large_x = twins_x.iter().find(|c| 2 * c.len() > m);
    let large_y = twins_y.iter().find(|c| 2 * c.len() > m);

    match (large_x, large_y) {
        (Some(_), None) | (None, Some(_)) => return Ok(None),
        (Some(cx), Some(cy)) => {
            if cx.len() != cy.len() {
                return Ok(None);
            }
            ctx.record_branch("giant.prim_twins_pullback");

            let Some(sigma_alt) = align_subsets_in_alt(m, cx, cy) else {
                return Ok(None);
            };
            let sigma_tilde = phi
                .lift(&sigma_alt)
                .expect("sigma_alt in Alt(Gamma) must lift");
            let y1 = y.apply(&sigma_tilde)?;

            let mut in_c = vec![false; m];
            for &v in cx {
                in_c[v as usize] = true;
            }
            let u_set: Vec<Point> = (0..m as Point).filter(|&v| !in_c[v as usize]).collect();

            // H' = phi^{-1}(Alt(C) x Alt(Gamma \ C)).
            let mut h_prime_alt_gens = alt_generators_on_subset(m, cx)?;
            h_prime_alt_gens.extend(alt_generators_on_subset(m, &u_set)?);
            let h_prime_alt = PermGroup::new(m, h_prime_alt_gens)?;
            let h_prime = phi.preimage_subgroup(&h_prime_alt)?;

            // Optional index-2 coset representative h_5 = (c0 c1)(u0 u1) in Alt(Gamma)_C.
            let mut coset_shifts = vec![Perm::identity(deg)];
            if cx.len() >= 2 && u_set.len() >= 2 {
                let h5_alt = Perm::from_cycles(m, &[vec![cx[0], cx[1]], vec![u_set[0], u_set[1]]])?;
                debug_assert!(h5_alt.is_even());
                let h5_tilde = phi.lift(&h5_alt).expect("h5_alt in Alt(Gamma) must lift");
                coset_shifts.push(h5_tilde);
            }

            // Partition window_pts into Omega_0 (k-subsets inside C) and Omega' = W \ Omega_0.
            let mut omega_0: Vec<Point> = Vec::new();
            let mut omega_prime: Vec<Point> = Vec::new();
            for (&pt, sub) in window_pts.iter().zip(subsets.iter()) {
                if sub.iter().all(|&v| in_c[v as usize]) {
                    omega_0.push(pt);
                } else {
                    omega_prime.push(pt);
                }
            }
            omega_0.sort_unstable();
            omega_prime.sort_unstable();

            let mut base_h: Option<PermGroup> = None;
            let mut valid_reps: Vec<Perm> = Vec::new();

            for shift in coset_shifts {
                let y2 = y1.apply(&shift.inverse())?;
                // Because C is a twin class for x, x|_{Omega_0} is constant and Alt(C) fixes x|_{Omega_0};
                // hence x|_{Omega_0} == y2|_{Omega_0} is exact necessary & sufficient on Omega_0.
                if !omega_0.iter().all(|&pt| x.get(pt) == y2.get(pt)) {
                    continue;
                }

                let sub_coset = if omega_prime.is_empty() {
                    Some(RightCoset::from_group(h_prime.clone()))
                } else {
                    let sub_tower = BlockTower::new_on_window(deg, &omega_prime)?;
                    babai_group_iso(&h_prime, &omega_prime, &sub_tower, x, &y2, ctx)?
                };

                if let Some(sub) = sub_coset {
                    let (h_sub, rho) = sub.into_parts();
                    // rho maps x -> y2 = y1^{shift^{-1}}, so rho * shift maps x -> y1 = y^{sigma_tilde},
                    // hence rho * shift * sigma_tilde^{-1} maps x -> y!
                    let rep = rho.compose(&shift).compose(&sigma_tilde.inverse());
                    match &base_h {
                        None => base_h = Some(h_sub),
                        Some(existing) => {
                            debug_assert_eq!(existing, &h_sub);
                        }
                    }
                    valid_reps.push(rep);
                }
            }

            let Some(h) = base_h else {
                return Ok(None);
            };
            return Ok(RightCoset::union_same_left_group(&h, &valid_reps)?);
        }
        (None, None) => {}
    }

    // Branch 3: k >= 2, no twin class > m/2 — k-ary relational descent ([HBD §5, ll. 1333–1347]).
    ctx.record_branch("giant.prim_rel_descent");

    let mut palette = x.sorted_symbols_on(window_pts);
    palette.dedup();
    let (coh_x, f1_x, f2_x) =
        build_coherent_kconfig_from_string(m, k, window_pts, subsets, &palette, x)?;
    let (coh_y, f1_y, f2_y) =
        build_coherent_kconfig_from_string(m, k, window_pts, subsets, &palette, y)?;

    // Exact canonical invariant check across F1, F2, F3 palettes and color histograms.
    if f1_x != f1_y || f2_x != f2_y || coh_x.num_colors() != coh_y.num_colors() {
        return Ok(None);
    }
    let mut hist_x = vec![0usize; coh_x.num_colors()];
    let mut hist_y = vec![0usize; coh_y.num_colors()];
    for &c in coh_x.colors() {
        hist_x[c as usize] += 1;
    }
    for &c in coh_y.colors() {
        hist_y[c as usize] += 1;
    }
    if hist_x != hist_y {
        return Ok(None);
    }

    reduce_from_coherent_kconfig(
        g,
        phi,
        &coh_x,
        &coh_y,
        window_pts,
        tower,
        x,
        y,
        Rational::new(1, 2),
        ctx,
    )
}

// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §4.2, §5.3]` Alignment and stabilizer-generation utilities inside $\Alt(\Gamma)$.
//!
//! Right-action alignment convention used consistently across `lb-core`:
//! every alignment routine returns $\tau \in \Alt(\Gamma)$ mapping the target object (`_y`) onto
//! the source object (`_x`), i.e. $\text{obj}_y^\tau = \text{obj}_x$. Lifting $\tau$ to
//! $\tilde{\tau} = \phi^{-1}(\tau) \in G$ and replacing $\mathbf{y}$ by
//! $\mathbf{y}' = \mathbf{y}^{\tilde{\tau}}$ aligns the two structures identically, and every
//! isomorphism $h \in \Iso_{G'}(\mathbf{x}, \mathbf{y}')$ maps back via $h \cdot \tilde{\tau}^{-1}$.

use std::collections::BTreeMap;

use lb_comb::{Color, ColoredPartition, JohnsonEmbedding};
use lb_perm::{sym_generators_on_subset, Perm, PermGroup, Point};

/// `[HBD §4.2, §5.3]` Computes exact generators of $S \cap \Alt(m)$ from ANY generating set
/// `full_gens` of a subgroup $S \le \Sym(m)$, returning `(first_odd_gen, even_gens)`.
///
/// Uses Schreier's Lemma for the index-2 subgroup $S \cap \Alt(m) \le S$ with transversal
/// $\{e, g^*\}$ (where $g^*$ is the first odd generator in `full_gens`). In a finite group every
/// generator has finite order, so the positive Schreier generators
/// $\{ t \cdot a \cdot \overline{t a}^{-1} : t \in \{e, g^*\}, a \in \text{full\_gens} \}$
/// generate $S \cap \Alt(m)$ exactly in $O(|\text{full\_gens}| \cdot m)$ time.
#[must_use]
pub fn even_subgroup_generators(m: usize, full_gens: &[Perm]) -> (Option<Perm>, Vec<Perm>) {
    debug_assert!(full_gens.iter().all(|g| g.degree() == m));
    let first_odd = full_gens.iter().find(|g| !g.is_even()).cloned();
    let Some(g_star) = first_odd else {
        // Every generator is already even, so S <= Alt(m).
        let filtered: Vec<Perm> = full_gens
            .iter()
            .filter(|g| !g.is_identity())
            .cloned()
            .collect();
        return (None, filtered);
    };

    let g_star_inv = g_star.inverse();
    let mut even_gens: Vec<Perm> = Vec::with_capacity(2 * full_gens.len());
    for a in full_gens {
        if a.is_identity() {
            continue;
        }
        if a.is_even() {
            // t = e: a
            even_gens.push(a.clone());
            // t = g*: g* * a * (g*)^{-1}
            let conj = g_star.compose(a).compose(&g_star_inv);
            if !conj.is_identity() {
                even_gens.push(conj);
            }
        } else {
            // t = e: a * (g*)^{-1}
            let prod1 = a.compose(&g_star_inv);
            if !prod1.is_identity() {
                even_gens.push(prod1);
            }
            // t = g*: g* * a  (for a = g*, yields (g*)^2)
            let prod2 = g_star.compose(a);
            if !prod2.is_identity() {
                even_gens.push(prod2);
            }
        }
    }

    debug_assert!(even_gens.iter().all(Perm::is_even));
    (Some(g_star), even_gens)
}

/// `[HBD §4.2, ll. 1260–1269]` Constructs $\tau \in \Alt(m)$ such that $c_y^\tau = c_x$
/// (as unordered subsets of `{0, ..., m-1}`), or `None` if $|c_x| \ne |c_y|$ or no even
/// permutation maps $c_y$ to $c_x$ (possible only when $m \le 2$).
#[must_use]
pub fn align_subsets_in_alt(m: usize, c_x: &[u32], c_y: &[u32]) -> Option<Perm> {
    if c_x.len() != c_y.len() {
        return None;
    }
    let mut sx = c_x.to_vec();
    let mut sy = c_y.to_vec();
    sx.sort_unstable();
    sx.dedup();
    sy.sort_unstable();
    sy.dedup();
    if sx.len() != c_x.len() || sy.len() != c_y.len() {
        return None;
    }
    if sx.iter().any(|&v| v as usize >= m) || sy.iter().any(|&v| v as usize >= m) {
        return None;
    }

    let mut in_x = vec![false; m];
    let mut in_y = vec![false; m];
    for &v in &sx {
        in_x[v as usize] = true;
    }
    for &v in &sy {
        in_y[v as usize] = true;
    }
    let comp_x: Vec<u32> = (0..m as u32).filter(|&v| !in_x[v as usize]).collect();
    let comp_y: Vec<u32> = (0..m as u32).filter(|&v| !in_y[v as usize]).collect();

    let mut images = vec![0 as Point; m];
    for (&vy, &vx) in sy.iter().zip(sx.iter()) {
        images[vy as usize] = vx;
    }
    for (&vy, &vx) in comp_y.iter().zip(comp_x.iter()) {
        images[vy as usize] = vx;
    }
    let mut tau = Perm::try_from_images(images).ok()?;
    if !tau.is_even() {
        if sx.len() >= 2 {
            let swap = Perm::transposition(m, sx[0], sx[1]).ok()?;
            tau = tau.compose(&swap);
        } else if comp_x.len() >= 2 {
            let swap = Perm::transposition(m, comp_x[0], comp_x[1]).ok()?;
            tau = tau.compose(&swap);
        } else {
            return None;
        }
    }
    debug_assert!(tau.is_even());
    Some(tau)
}

/// `[HBD §5.3.1, Eq. (6)]` Constructs $\tau \in \Alt(m)$ mapping ordered tuple `tup_y`
/// pointwise onto `tup_x` ($\text{tup\_y}[i]^\tau = \text{tup\_x}[i]$ for all $i$),
/// or `None` if their equality patterns differ or no even bijection exists.
#[must_use]
pub fn align_tuples_in_alt(m: usize, tup_x: &[u32], tup_y: &[u32]) -> Option<Perm> {
    if tup_x.len() != tup_y.len() {
        return None;
    }
    if tup_x.is_empty() {
        return Some(Perm::identity(m));
    }

    let mut map_y_to_x: BTreeMap<u32, u32> = BTreeMap::new();
    let mut map_x_to_y: BTreeMap<u32, u32> = BTreeMap::new();
    for (&vx, &vy) in tup_x.iter().zip(tup_y.iter()) {
        if vx as usize >= m || vy as usize >= m {
            return None;
        }
        if let Some(&prev_x) = map_y_to_x.get(&vy) {
            if prev_x != vx {
                return None;
            }
        } else {
            map_y_to_x.insert(vy, vx);
        }
        if let Some(&prev_y) = map_x_to_y.get(&vx) {
            if prev_y != vy {
                return None;
            }
        } else {
            map_x_to_y.insert(vx, vy);
        }
    }

    let rest_x: Vec<u32> = (0..m as u32)
        .filter(|v| !map_x_to_y.contains_key(v))
        .collect();
    let rest_y: Vec<u32> = (0..m as u32)
        .filter(|v| !map_y_to_x.contains_key(v))
        .collect();
    debug_assert_eq!(rest_x.len(), rest_y.len());

    let mut images = vec![0 as Point; m];
    for (&vy, &vx) in &map_y_to_x {
        images[vy as usize] = vx;
    }
    for (&vy, &vx) in rest_y.iter().zip(rest_x.iter()) {
        images[vy as usize] = vx;
    }

    let mut tau = Perm::try_from_images(images).ok()?;
    if !tau.is_even() {
        if rest_x.len() >= 2 {
            let swap = Perm::transposition(m, rest_x[0], rest_x[1]).ok()?;
            tau = tau.compose(&swap);
        } else {
            return None;
        }
    }
    debug_assert!(tau.is_even());
    debug_assert!(tup_x
        .iter()
        .zip(tup_y.iter())
        .all(|(&vx, &vy)| tau.apply(vy) == vx));
    Some(tau)
}

/// `[HBD §4.2, ll. 1226–1235; §5.3.1]` Aligns vertex colorings `col_y` onto `col_x` inside
/// $\Alt(m)_{(\text{fixed})}$, returning `Some((tau, aut_gens))` where:
/// - $\tau \in \Alt(m)_{(\text{fixed})}$ satisfies $\text{col}_y[v] = \text{col}_x[v^\tau]$ for all $v$, and
/// - `aut_gens` generates $\Aut_{\Alt(m)_{(\text{fixed})}}(\text{col}_x)$ exactly!
///
/// Returns `None` if color multiplicities / fixed-point colors differ, or if every unfixed color
/// class has size $\le 1$ and the unique bijection is odd.
#[must_use]
pub fn align_colorings_in_alt(
    m: usize,
    col_x: &[Color],
    col_y: &[Color],
    fixed: &[u32],
) -> Option<(Perm, Vec<Perm>)> {
    if col_x.len() != m || col_y.len() != m {
        return None;
    }

    let mut is_fixed = vec![false; m];
    for &f in fixed {
        if f as usize >= m {
            return None;
        }
        if col_x[f as usize] != col_y[f as usize] {
            return None;
        }
        is_fixed[f as usize] = true;
    }

    let mut classes_x: BTreeMap<Color, Vec<Point>> = BTreeMap::new();
    let mut classes_y: BTreeMap<Color, Vec<Point>> = BTreeMap::new();
    for v in 0..m {
        if !is_fixed[v] {
            classes_x.entry(col_x[v]).or_default().push(v as Point);
            classes_y.entry(col_y[v]).or_default().push(v as Point);
        }
    }

    if classes_x.len() != classes_y.len() {
        return None;
    }

    let mut images = vec![0 as Point; m];
    for (v, slot) in images.iter_mut().enumerate() {
        if is_fixed[v] {
            *slot = v as Point;
        }
    }

    let mut full_gens: Vec<Perm> = Vec::new();
    for (&c, xs) in &classes_x {
        let ys = classes_y.get(&c)?;
        if xs.len() != ys.len() {
            return None;
        }
        for (&vy, &vx) in ys.iter().zip(xs.iter()) {
            images[vy as usize] = vx;
        }
        if xs.len() >= 2 {
            full_gens.extend(sym_generators_on_subset(m, xs).ok()?);
        }
    }

    let mut tau = Perm::try_from_images(images).ok()?;
    let (first_odd, even_gens) = even_subgroup_generators(m, &full_gens);
    if !tau.is_even() {
        let odd = first_odd?;
        tau = tau.compose(&odd);
    }

    debug_assert!(tau.is_even());
    debug_assert!(fixed.iter().all(|&f| tau.apply(f) == f));
    debug_assert!((0..m).all(|v| col_y[v] == col_x[tau.apply(v as Point) as usize]));
    Some((tau, even_gens))
}

/// Builds a permutation of `0..m` swapping two equal-sized disjoint blocks `b0` and `b1` elementwise.
fn swap_blocks_perm(m: usize, b0: &[u32], b1: &[u32]) -> Option<Perm> {
    debug_assert_eq!(b0.len(), b1.len());
    let mut images: Vec<Point> = (0..m as Point).collect();
    for (&u, &v) in b0.iter().zip(b1.iter()) {
        images[u as usize] = v;
        images[v as usize] = u;
    }
    Perm::try_from_images(images).ok()
}

/// Builds a permutation of `0..m` cyclically shifting `blocks[0] -> blocks[1] -> ... -> blocks[0]`
/// elementwise (for `blocks.len() >= 3`).
fn cycle_blocks_perm(m: usize, blocks: &[Vec<u32>]) -> Option<Perm> {
    let ell = blocks.len();
    debug_assert!(ell >= 3);
    let mut images: Vec<Point> = (0..m as Point).collect();
    for j in 0..ell {
        let next_j = (j + 1) % ell;
        for (&u, &v) in blocks[j].iter().zip(blocks[next_j].iter()) {
            images[u as usize] = v;
        }
    }
    Perm::try_from_images(images).ok()
}

/// `[HBD §5.3.2]` Aligns colored partitions `part_y` onto `part_x` inside $\Alt(m)_{(\text{fixed})}$,
/// returning `Some((tau, aut_gens))` where:
/// - $\tau \in \Alt(m)_{(\text{fixed})}$ maps `part_y` identically onto `part_x`, and
/// - `aut_gens` generates $\Aut_{\Alt(m)_{(\text{fixed})}}(\text{part}_x)$ exactly!
#[must_use]
pub fn align_colored_partitions_in_alt(
    m: usize,
    part_x: &ColoredPartition,
    part_y: &ColoredPartition,
    fixed: &[u32],
) -> Option<(Perm, Vec<Perm>)> {
    if part_x.domain_size() != m || part_y.domain_size() != m {
        return None;
    }
    let classes_x = part_x.vertex_classes();
    let classes_y = part_y.vertex_classes();
    if classes_x.len() != classes_y.len() {
        return None;
    }

    let mut is_fixed = vec![false; m];
    for &f in fixed {
        if f as usize >= m {
            return None;
        }
        is_fixed[f as usize] = true;
    }

    let mut images = vec![0 as Point; m];
    for (v, slot) in images.iter_mut().enumerate() {
        if is_fixed[v] {
            *slot = v as Point;
        }
    }

    let mut full_gens: Vec<Perm> = Vec::new();

    for (cx, cy) in classes_x.iter().zip(classes_y.iter()) {
        if cx.color != cy.color
            || cx.parts.len() != cy.parts.len()
            || cx.part_size() != cy.part_size()
        {
            return None;
        }

        // Split parts into pinned (containing >= 1 fixed point) vs free (containing 0 fixed points).
        let mut pinned_x: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
        let mut pinned_y: BTreeMap<Vec<u32>, Vec<u32>> = BTreeMap::new();
        let mut free_x: Vec<Vec<u32>> = Vec::new();
        let mut free_y: Vec<Vec<u32>> = Vec::new();

        for part in &cx.parts {
            let f_in: Vec<u32> = part
                .iter()
                .copied()
                .filter(|&v| is_fixed[v as usize])
                .collect();
            if f_in.is_empty() {
                free_x.push(part.clone());
            } else {
                let unfixed: Vec<u32> = part
                    .iter()
                    .copied()
                    .filter(|&v| !is_fixed[v as usize])
                    .collect();
                pinned_x.insert(f_in, unfixed);
            }
        }
        for part in &cy.parts {
            let f_in: Vec<u32> = part
                .iter()
                .copied()
                .filter(|&v| is_fixed[v as usize])
                .collect();
            if f_in.is_empty() {
                free_y.push(part.clone());
            } else {
                let unfixed: Vec<u32> = part
                    .iter()
                    .copied()
                    .filter(|&v| !is_fixed[v as usize])
                    .collect();
                pinned_y.insert(f_in, unfixed);
            }
        }

        if pinned_x.len() != pinned_y.len() || free_x.len() != free_y.len() {
            return None;
        }

        // Match each pinned block by its exact fixed-point signature.
        for (f_key, ux) in &pinned_x {
            let uy = pinned_y.get(f_key)?;
            if ux.len() != uy.len() {
                return None;
            }
            for (&vy, &vx) in uy.iter().zip(ux.iter()) {
                images[vy as usize] = vx;
            }
            if ux.len() >= 2 {
                full_gens.extend(sym_generators_on_subset(m, ux).ok()?);
            }
        }

        // Match free blocks elementwise and add wreath-product generators Sym(s) wr Sym(ell).
        for (by, bx) in free_y.iter().zip(free_x.iter()) {
            for (&vy, &vx) in by.iter().zip(bx.iter()) {
                images[vy as usize] = vx;
            }
        }
        let ell = free_x.len();
        if ell >= 1 {
            let s = free_x[0].len();
            if s >= 2 {
                // Sym(s) on block 0; conjugated by Sym(ell) below generates all Sym(s)^ell.
                full_gens.extend(sym_generators_on_subset(m, &free_x[0]).ok()?);
            }
            if ell >= 2 {
                full_gens.push(swap_blocks_perm(m, &free_x[0], &free_x[1])?);
            }
            if ell >= 3 {
                full_gens.push(cycle_blocks_perm(m, &free_x)?);
            }
        }
    }

    let mut tau = Perm::try_from_images(images).ok()?;
    let (first_odd, even_gens) = even_subgroup_generators(m, &full_gens);
    if !tau.is_even() {
        let odd = first_odd?;
        tau = tau.compose(&odd);
    }

    debug_assert!(tau.is_even());
    debug_assert!(fixed.iter().all(|&f| tau.apply(f) == f));
    debug_assert_eq!(part_y.relabel(&tau).ok().as_ref(), Some(part_x));
    Some((tau, even_gens))
}

/// `[HBD §5.3.3]` Aligns embedded Johnson schemes `(sub_y, emb_y)` onto `(sub_x, emb_x)` inside
/// $\Alt(m)_{(\text{fixed})}$ while also preserving the vertex colorings `vcol_y` $\to$ `vcol_x`
/// on $\Gamma \setminus \text{sub}$, returning `Some((tau, aut_gens))` where:
/// - $\tau \in \Alt(m)_{(\text{fixed})}$ maps `sub_y` onto `sub_x` preserving the Johnson scheme
///   and maps `vcol_y` onto `vcol_x` outside `sub`, and
/// - `aut_gens` generates the exact even stabilizer
///   $(\Sym_{m'}^{(k')}(\text{sub}_x) \times \Aut_{\Sym(\Gamma \setminus \text{sub}_x)_{(\text{fixed})}}(\text{vcol}_x)) \cap \Alt(m)$.
#[must_use]
#[allow(clippy::too_many_arguments)]
pub fn align_johnson_schemes_in_alt(
    m: usize,
    sub_x: &[u32],
    emb_x: &JohnsonEmbedding,
    sub_y: &[u32],
    emb_y: &JohnsonEmbedding,
    vcol_x: &[Color],
    vcol_y: &[Color],
    fixed: &[u32],
) -> Option<(Perm, Vec<Perm>)> {
    if sub_x.len() != sub_y.len()
        || emb_x.m != emb_y.m
        || emb_x.k != emb_y.k
        || vcol_x.len() != m
        || vcol_y.len() != m
    {
        return None;
    }

    let mut in_sub_x = vec![false; m];
    let mut in_sub_y = vec![false; m];
    for &v in sub_x {
        if v as usize >= m || in_sub_x[v as usize] {
            return None;
        }
        in_sub_x[v as usize] = true;
    }
    for &v in sub_y {
        if v as usize >= m || in_sub_y[v as usize] {
            return None;
        }
        in_sub_y[v as usize] = true;
    }

    let mut is_fixed = vec![false; m];
    for &f in fixed {
        if f as usize >= m {
            return None;
        }
        if in_sub_x[f as usize] || in_sub_y[f as usize] {
            // In Design Lemma + Split-or-Johnson, pinned points have singleton colors outside the
            // dominant class C >= sub; reject if a fixed point ever collides with the Johnson subset.
            return None;
        }
        if vcol_x[f as usize] != vcol_y[f as usize] {
            return None;
        }
        is_fixed[f as usize] = true;
    }

    // Map k'-subsets of Lambda = {0..m'-1} -> ambient vertex in sub_x.
    let mut subset_to_amb_x: BTreeMap<&[u32], Point> = BTreeMap::new();
    for (loc, &amb) in sub_x.iter().enumerate() {
        subset_to_amb_x.insert(emb_x.subsets[loc].as_slice(), amb);
    }
    if subset_to_amb_x.len() != sub_x.len() {
        return None;
    }

    let mut images = vec![0 as Point; m];
    for (v, slot) in images.iter_mut().enumerate() {
        if is_fixed[v] {
            *slot = v as Point;
        }
    }

    // Align sub_y onto sub_x via identity bijection Lambda_y -> Lambda_x.
    for (loc_y, &amb_y) in sub_y.iter().enumerate() {
        let &amb_x = subset_to_amb_x.get(emb_y.subsets[loc_y].as_slice())?;
        if vcol_y[amb_y as usize] != vcol_x[amb_x as usize] {
            return None;
        }
        images[amb_y as usize] = amb_x;
    }

    // Align unfixed complement Gamma \ sub_y onto Gamma \ sub_x by vcol.
    let mut out_x: BTreeMap<Color, Vec<Point>> = BTreeMap::new();
    let mut out_y: BTreeMap<Color, Vec<Point>> = BTreeMap::new();
    for v in 0..m {
        if !in_sub_x[v] && !is_fixed[v] {
            out_x.entry(vcol_x[v]).or_default().push(v as Point);
        }
        if !in_sub_y[v] && !is_fixed[v] {
            out_y.entry(vcol_y[v]).or_default().push(v as Point);
        }
    }
    if out_x.len() != out_y.len() {
        return None;
    }

    let mut full_gens: Vec<Perm> = Vec::new();
    for (&c, xs) in &out_x {
        let ys = out_y.get(&c)?;
        if xs.len() != ys.len() {
            return None;
        }
        for (&vy, &vx) in ys.iter().zip(xs.iter()) {
            images[vy as usize] = vx;
        }
        if xs.len() >= 2 {
            full_gens.extend(sym_generators_on_subset(m, xs).ok()?);
        }
    }

    // Add Sym_{m'}^{(k')} generators embedded on sub_x (fixing Gamma \ sub_x pointwise).
    let m_prime = emb_x.m;
    let sym_mp = PermGroup::symmetric(m_prime);
    let mut mapped_sub = vec![0u32; emb_x.k];
    for g_lam in sym_mp.generators() {
        let mut perm_imgs: Vec<Point> = (0..m as Point).collect();
        for (loc, &amb) in sub_x.iter().enumerate() {
            for (slot, &lam) in mapped_sub.iter_mut().zip(emb_x.subsets[loc].iter()) {
                *slot = g_lam.apply(lam);
            }
            mapped_sub.sort_unstable();
            let target_amb = subset_to_amb_x[mapped_sub.as_slice()];
            perm_imgs[amb as usize] = target_amb;
        }
        full_gens.push(Perm::try_from_images(perm_imgs).ok()?);
    }

    let mut tau = Perm::try_from_images(images).ok()?;
    let (first_odd, even_gens) = even_subgroup_generators(m, &full_gens);
    if !tau.is_even() {
        let odd = first_odd?;
        tau = tau.compose(&odd);
    }

    debug_assert!(tau.is_even());
    debug_assert!(fixed.iter().all(|&f| tau.apply(f) == f));
    Some((tau, even_gens))
}

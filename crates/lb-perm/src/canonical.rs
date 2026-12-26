// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[SW19 §9, Lemma 9.1 & Thm. 9.4]` Lexicographically minimal coset representatives and
//! canonical generating sets for permutation groups.

use crate::bsgs::Bsgs;
use crate::coset::{LeftCoset, RightCoset};
use crate::group::PermGroup;
use crate::perm::Perm;
use crate::point::Point;

/// `[SW19 §9, Lemma 9.1]` Given a natural-base BSGS (`base = [0, 1, ..., n-1]`) of $G$,
/// finds the unique lexicographically smallest permutation in the right coset $G_k \cdot h$
/// (where $G_k = G_{(0, \dots, k-1)}$) in $O(n^2)$ time.
///
/// Under right action $(x^g)^h = x^{gh}$, every $g \in G_k$ fixes $0, \dots, k-1$ (so positions
/// $0, \dots, k-1$ of $gh$ are invariant), and $k^{gh} = (k^g)^h$ is minimized by choosing
/// $u^* \in \text{keys}(C_k)$ minimizing $u^h$, taking $r_k \in C_k$ with $k^{r_k} = u^*$, and
/// left-multiplying $\text{cur} \gets r_k \cdot \text{cur}$, reducing to $G_{k+1} \cdot \text{cur}$.
fn lex_min_in_right_coset_from_level(natural_bsgs: &Bsgs, start_level: usize, h: &Perm) -> Perm {
    let n = natural_bsgs.degree();
    debug_assert_eq!(h.degree(), n);
    let mut cur = h.clone();

    for j in start_level..n {
        let Some(lvl) = natural_bsgs.levels().get(j) else {
            break;
        };
        debug_assert_eq!(lvl.base_point() as usize, j);
        if lvl.orbit_len() <= 1 {
            continue;
        }
        let mut best_img = Point::MAX;
        let mut best_u = j as Point;
        let mut best_r: Option<&Perm> = None;
        for (&u, (r, _)) in lvl.transversal_map() {
            let img = cur.apply(u);
            if img < best_img {
                best_img = img;
                best_u = u;
                best_r = Some(r);
            }
        }
        if best_u as usize != j {
            if let Some(r) = best_r {
                cur = r.compose(&cur);
            }
        }
    }

    cur
}

/// `[SW19 §9, Lemma 9.1]` Computes the unique lexicographically smallest permutation
/// (ordered by image vector `[0^p, 1^p, ..., (n-1)^p]`) in the right coset $H \sigma$.
#[must_use]
pub fn lex_min_in_right_coset(coset: &RightCoset) -> Perm {
    let n = coset.degree();
    let natural_base: Vec<Point> = (0..n).map(|i| i as Point).collect();
    let natural_bsgs = coset
        .group()
        .bsgs_with_base(&natural_base)
        .expect("natural base 0..n is always valid");
    lex_min_in_right_coset_from_level(&natural_bsgs, 0, coset.rep())
}

/// `[SW19 §9, Lemma 9.1]` Computes the unique lexicographically smallest permutation
/// in the left coset $\sigma H = (\sigma H \sigma^{-1}) \sigma$.
#[must_use]
pub fn lex_min_in_left_coset(coset: &LeftCoset) -> Perm {
    lex_min_in_right_coset(&coset.to_right_coset())
}

/// `[SW19 §9, Lemma 9.1 & Thm. 9.4]` Computes the unique **canonical generating set** of a
/// permutation group $G \le \Sym(\{0, \dots, n-1\})$.
///
/// Builds the stabilizer chain $G = G_0 \ge G_1 \ge \dots \ge G_n = \{e\}$ with respect to the
/// fixed natural base $(0, 1, \dots, n-1)$. For every level $i \in \{0, \dots, n-1\}$ and every
/// non-trivial basic orbit point $y \in i^{G_i} \setminus \{i\}$, normalizes the right coset
/// $G_{i+1} h_{i, y} = \{ g \in G_i : i^g = y \}$ to its unique lexicographically smallest element.
///
/// **Theorem (`[SW19 Lemma 9.1]`):** Two subgroups $G_1, G_2 \le \Sym(\{0, \dots, n-1\})$ are
/// equal **if and only if** `canonical_generators(&G_1) == canonical_generators(&G_2)`, completely
/// independent of their initial generating sets.
#[must_use]
pub fn canonical_generators(g: &PermGroup) -> Vec<Perm> {
    let n = g.degree();
    if g.is_trivial() || n <= 1 {
        return Vec::new();
    }
    let natural_base: Vec<Point> = (0..n).map(|i| i as Point).collect();
    let natural_bsgs = g
        .bsgs_with_base(&natural_base)
        .expect("natural base 0..n is always valid");

    let mut canon_gens = Vec::new();
    for i in 0..n {
        let lvl = &natural_bsgs.levels()[i];
        debug_assert_eq!(lvl.base_point() as usize, i);
        for (&y, (h, _)) in lvl.transversal_map() {
            if y as usize == i {
                continue;
            }
            let min_rep = lex_min_in_right_coset_from_level(&natural_bsgs, i + 1, h);
            debug_assert_eq!(min_rep.apply(i as Point), y);
            canon_gens.push(min_rep);
        }
    }
    canon_gens
}

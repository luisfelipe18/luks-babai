// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.1.1, Ex. 2.1(b)]` Subgroup construction by membership predicate, transversals,
//! and normal closure using modified deterministic Schreier–Sims.

use std::collections::VecDeque;

use crate::bsgs::{sift_working, Bsgs, WorkingLevel};
use crate::group::PermGroup;
use crate::perm::Perm;
use crate::point::{PermError, Point};

/// `[HBD §2.1.1, Ex. 2.1(b); §B, p. 38]` Computes a subgroup $H \le G$ and a complete right
/// transversal $C_{-1}$ of $H$ in $G$ ($G = \bigsqcup_{r \in C_{-1}} H r$, with $e \in C_{-1}$),
/// given a membership predicate `in_h(&Perm) -> bool` for $H$.
///
/// Runs modified Algorithm 1 on the chain $G \ge H \ge H_1 \ge \dots \ge H_L = \{e\}$,
/// where level `-1` stores right coset representatives $C_{-1}$ tested via
/// `in_h(&(g * r^{-1}))`. Complexity is polynomial in $n$, $|S|$, and the index $[G : H]$.
///
/// # Preconditions
/// `in_h` must define a true subgroup $H \le G$ (closed under identity, inverse, and product).
#[must_use]
pub fn subgroup_by_predicate<F>(g: &PermGroup, mut in_h: F) -> (PermGroup, Vec<Perm>)
where
    F: FnMut(&Perm) -> bool,
{
    let degree = g.degree();
    let id = Perm::identity(degree);
    debug_assert!(in_h(&id), "subgroup predicate must accept the identity");

    // Level -1: right coset representatives (r, r^{-1}) of H in G; index 0 is always (e, e).
    let mut c_top: Vec<(Perm, Perm)> = vec![(id.clone(), id)];
    // Levels 0..L: standard point-stabilizer chain for H.
    let mut in_base = vec![false; degree];
    let mut levels: Vec<WorkingLevel> = Vec::new();

    let mut queue: VecDeque<Perm> = VecDeque::new();
    for gen in g.generators() {
        if !gen.is_identity() {
            queue.push_back(gen.clone());
        }
    }

    let mut buf_cur = vec![0 as Point; degree];
    let mut buf_next = vec![0 as Point; degree];

    while let Some(elem) = queue.pop_front() {
        // Sift at level -1: find r in c_top with elem * r^{-1} in H.
        let mut matched: Option<Perm> = None;
        for (idx, (_, r_inv)) in c_top.iter().enumerate() {
            let candidate = if idx == 0 {
                elem.clone()
            } else {
                elem.compose(r_inv)
            };
            if in_h(&candidate) {
                matched = Some(candidate);
                break;
            }
        }

        let Some(h_elem) = matched else {
            // New right coset representative gamma at level -1.
            let gamma = elem;
            let gamma_inv = gamma.inverse();
            let old_len = c_top.len();
            c_top.push((gamma.clone(), gamma_inv));

            // [HBD Alg. 1, l. 204] Closure products for insertion at level i = -1:
            //   j <= -1 (i.e. j == -1): c * gamma for all c in C_{-1} \ {e} (including gamma * gamma).
            //   j >= -1: gamma * c for all c in C_j \ {e} (skipping duplicate gamma * gamma).
            for (c, _) in &c_top[1..] {
                queue.push_back(c.compose(&gamma));
            }
            for (c, _) in &c_top[1..old_len] {
                queue.push_back(gamma.compose(c));
            }
            for lvl in &levels {
                for (_, c, _) in &lvl.reps[1..] {
                    queue.push_back(gamma.compose(c));
                }
            }
            continue;
        };

        // Sift h_elem (now guaranteed to lie in H) through levels 0..L.
        let Some((level_idx, gamma)) = sift_working(&h_elem, &levels, &mut buf_cur, &mut buf_next)
        else {
            continue;
        };

        let i = if level_idx == levels.len() {
            let new_base = gamma
                .smallest_moved_point()
                .expect("non-identity residual must move at least one point");
            debug_assert!(!in_base[new_base as usize]);
            in_base[new_base as usize] = true;
            levels.push(WorkingLevel::new(degree, new_base));
            level_idx
        } else {
            level_idx
        };

        let img = gamma.apply(levels[i].base_point);
        levels[i].insert(img, gamma.clone());

        // [HBD Alg. 1, l. 204] Closure products for insertion at level i >= 0:
        //   j <= i (INCLUDING j == -1!): c * gamma for all c in C_j \ {e}.
        //   j >= i: gamma * c for all c in C_j \ {e} (skipping duplicate gamma * gamma).
        for (c, _) in &c_top[1..] {
            queue.push_back(c.compose(&gamma));
        }
        for lvl in &levels[..=i] {
            for (_, c, _) in &lvl.reps[1..] {
                queue.push_back(c.compose(&gamma));
            }
        }
        for (offset, lvl) in levels[i..].iter().enumerate() {
            let end = if offset == 0 {
                lvl.reps.len() - 1
            } else {
                lvl.reps.len()
            };
            for (_, c, _) in &lvl.reps[1..end] {
                queue.push_back(gamma.compose(c));
            }
        }
    }

    let final_levels = levels
        .into_iter()
        .map(WorkingLevel::into_bsgs_level)
        .collect();
    let bsgs_h = Bsgs::from_levels(degree, final_levels);
    let mut reps: Vec<Perm> = c_top.into_iter().map(|(r, _)| r).collect();
    // Deterministic ordering of transversal representatives with identity first.
    if reps.len() > 1 {
        reps[1..].sort();
    }
    (PermGroup::from_bsgs(bsgs_h), reps)
}

/// `[HBD §2.1.1, Ex. 2.1(b)]` Computes a complete right transversal $R$ of $H \cap G$ in $G$
/// ($G = \bigsqcup_{r \in R} (H \cap G) r$, with $e \in R$).
///
/// Efficient when the index $[G : H \cap G]$ is small or polynomial.
pub fn right_transversal(g: &PermGroup, h: &PermGroup) -> Result<Vec<Perm>, PermError> {
    if g.degree() != h.degree() {
        return Err(PermError::DegreeMismatch {
            expected: g.degree(),
            actual: h.degree(),
        });
    }
    let (_, reps) = subgroup_by_predicate(g, |x| h.contains(x));
    Ok(reps)
}

/// `[HBD §2.1.1, Ex. 2.1(b)]` Computes a complete left transversal $L$ of $H \cap G$ in $G$
/// ($G = \bigsqcup_{\ell \in L} \ell (H \cap G)$, with $e \in L$) by inverting a right transversal.
pub fn left_transversal(g: &PermGroup, h: &PermGroup) -> Result<Vec<Perm>, PermError> {
    let right = right_transversal(g, h)?;
    let mut left: Vec<Perm> = right.into_iter().map(|r| r.inverse()).collect();
    if left.len() > 1 {
        left[1..].sort();
    }
    Ok(left)
}

/// `[HBD §2.1.1]` Computes the normal closure $\langle \text{seed}^G \rangle = \langle s^g : s \in \text{seed}, g \in G \rangle$,
/// the smallest $G$-normalized subgroup of $\Sym(\Omega)$ containing `seed`.
///
/// Closes the BSGS simultaneously under Schreier–Sims multiplication and conjugation by `g.generators()`
/// in a single deterministic pass.
pub fn normal_closure(g: &PermGroup, seed: &[Perm]) -> Result<PermGroup, PermError> {
    let degree = g.degree();
    for s in seed {
        if s.degree() != degree {
            return Err(PermError::DegreeMismatch {
                expected: degree,
                actual: s.degree(),
            });
        }
    }

    let mut in_base = vec![false; degree];
    let mut levels: Vec<WorkingLevel> = Vec::new();
    let mut queue: VecDeque<Perm> = VecDeque::new();
    for s in seed {
        if !s.is_identity() {
            queue.push_back(s.clone());
        }
    }

    let mut buf_cur = vec![0 as Point; degree];
    let mut buf_next = vec![0 as Point; degree];

    while let Some(elem) = queue.pop_front() {
        let Some((level_idx, gamma)) = sift_working(&elem, &levels, &mut buf_cur, &mut buf_next)
        else {
            continue;
        };

        let i = if level_idx == levels.len() {
            let new_base = gamma
                .smallest_moved_point()
                .expect("non-identity residual must move at least one point");
            debug_assert!(!in_base[new_base as usize]);
            in_base[new_base as usize] = true;
            levels.push(WorkingLevel::new(degree, new_base));
            level_idx
        } else {
            level_idx
        };

        let img = gamma.apply(levels[i].base_point);
        levels[i].insert(img, gamma.clone());

        // Schreier–Sims closure products ([HBD Alg. 1, l. 204]).
        for lvl in &levels[..=i] {
            for (_, c, _) in &lvl.reps[1..] {
                queue.push_back(c.compose(&gamma));
            }
        }
        for (offset, lvl) in levels[i..].iter().enumerate() {
            let end = if offset == 0 {
                lvl.reps.len() - 1
            } else {
                lvl.reps.len()
            };
            for (_, c, _) in &lvl.reps[1..end] {
                queue.push_back(gamma.compose(c));
            }
        }

        // Normal closure: conjugate every newly discovered strong generator by generators of G.
        // Because G is finite, closure under g in gens(G) implies closure under g^{-1} as well.
        for gen in g.generators() {
            let conj = gamma.conjugate_by(gen);
            if !conj.is_identity() {
                queue.push_back(conj);
            }
        }
    }

    let final_levels = levels
        .into_iter()
        .map(WorkingLevel::into_bsgs_level)
        .collect();
    Ok(PermGroup::from_bsgs(Bsgs::from_levels(
        degree,
        final_levels,
    )))
}

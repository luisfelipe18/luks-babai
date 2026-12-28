// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.2, Def. 2.2, Eqs. (1)–(4), Thm. 2.4]` Luks's group-theoretic String Isomorphism
//! algorithm with block-tower recursion.

use std::collections::VecDeque;

use lb_perm::{BlockTower, Bsgs, Perm, PermGroup, Point, RightCoset};
use num_bigint::BigUint;

use crate::ctx::Ctx;
use crate::error::CoreError;
use crate::str_type::{Str, Symbol};

/// Walks every element of `bsgs` in deterministic order without materializing a `Vec<Perm>`,
/// invoking `visit` on each permutation.
pub(crate) fn for_each_bsgs_element<F>(bsgs: &Bsgs, mut visit: F)
where
    F: FnMut(&Perm),
{
    fn rec<F: FnMut(&Perm)>(bsgs: &Bsgs, rev_idx: usize, acc: &Perm, visit: &mut F) {
        let levels = bsgs.levels();
        if rev_idx == levels.len() {
            visit(acc);
            return;
        }
        let lvl = &levels[levels.len() - 1 - rev_idx];
        for (h, _) in lvl.transversal_map().values() {
            let next = if h.is_identity() {
                acc.clone()
            } else if acc.is_identity() {
                h.clone()
            } else {
                acc.compose(h)
            };
            rec(bsgs, rev_idx + 1, &next, visit);
        }
    }

    let id = Perm::identity(bsgs.degree());
    rec(bsgs, 0, &id, &mut visit);
}

/// Computes the $G$-orbits contained in `window`, validating that `window` is $G$-invariant.
/// Orbits are sorted internally ascending and ordered deterministically by `(len, min_point)`.
pub(crate) fn orbits_on_window(
    g: &PermGroup,
    window: &[Point],
) -> Result<Vec<Vec<Point>>, CoreError> {
    let deg = g.degree();
    let mut in_window = vec![false; deg];
    for &w in window {
        if (w as usize) >= deg {
            return Err(CoreError::InvalidWindow {
                reason: "window point out of bounds",
            });
        }
        if in_window[w as usize] {
            return Err(CoreError::InvalidWindow {
                reason: "duplicate point in window",
            });
        }
        in_window[w as usize] = true;
    }

    let mut visited = vec![false; deg];
    let mut result: Vec<Vec<Point>> = Vec::new();
    let mut queue = VecDeque::new();

    for &start in window {
        if visited[start as usize] {
            continue;
        }
        visited[start as usize] = true;
        queue.push_back(start);
        let mut orb = vec![start];
        while let Some(u) = queue.pop_front() {
            for gen in g.generators() {
                let v = gen.apply(u);
                if !in_window[v as usize] {
                    return Err(CoreError::InvalidWindow {
                        reason: "window is not invariant under group action",
                    });
                }
                if !visited[v as usize] {
                    visited[v as usize] = true;
                    orb.push(v);
                    queue.push_back(v);
                }
            }
        }
        orb.sort_unstable();
        result.push(orb);
    }

    result.sort_by_key(|orb| (orb.len(), orb[0]));
    Ok(result)
}

/// Solves $\Iso_G^W(\mathbf{x}, \mathbf{y})$ directly by deterministic BSGS enumeration,
/// maintaining a compact generating set for $\Aut_G^W(\mathbf{x})$.
pub(crate) fn solve_by_enumeration(
    g: &PermGroup,
    window: &[Point],
    x: &Str,
    y: &Str,
) -> Result<Option<RightCoset>, CoreError> {
    let deg = g.degree();
    let mut first_rep: Option<(Perm, Perm)> = None;
    let mut aut_group = PermGroup::trivial(deg);
    let mut aut_gens: Vec<Perm> = Vec::new();

    for_each_bsgs_element(g.bsgs(), |p| {
        if !x.maps_to_on(y, p, window) {
            return;
        }
        match &first_rep {
            None => {
                first_rep = Some((p.clone(), p.inverse()));
            }
            Some((_, rho_inv)) => {
                let aut = p.compose(rho_inv);
                if !aut.is_identity() && !aut_group.contains(&aut) {
                    aut_gens.push(aut);
                    aut_group =
                        PermGroup::new(deg, aut_gens.clone()).expect("matching degrees guaranteed");
                }
            }
        }
    });

    Ok(first_rep.map(|(rho, _)| RightCoset::new(aut_group, rho).expect("matching degrees")))
}

/// `[HBD §2.2, Thm. 2.4]` Core Luks recursion for a group $G$ acting on a $G$-invariant `window`.
fn luks_group_iso(
    g: &PermGroup,
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    ctx.enter_frame(tower.rho())?;
    let res = luks_group_iso_inner(g, window, tower, x, y, ctx);
    ctx.exit_frame();
    res
}

fn luks_group_iso_inner(
    g: &PermGroup,
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    if window.is_empty() {
        return Ok(Some(RightCoset::from_group(g.clone())));
    }

    // Exact constant-window base case (also subsumes |window| == 1 since window is G-invariant).
    if let Some(cx) = x.constant_on(window) {
        ctx.record_branch("luks.base_constant");
        return Ok(if y.constant_on(window) == Some(cx) {
            Some(RightCoset::from_group(g.clone()))
        } else {
            None
        });
    }
    if y.constant_on(window).is_some() {
        ctx.record_branch("luks.base_constant");
        return Ok(None);
    }

    // Necessary invariant: symbol multisets on the G-invariant window must agree.
    if x.sorted_symbols_on(window) != y.sorted_symbols_on(window) {
        return Ok(None);
    }

    // Small-order base case.
    if g.order() <= BigUint::from(ctx.params.brute_force_order) {
        ctx.record_branch("luks.brute_force");
        return solve_by_enumeration(g, window, x, y);
    }

    let orbs = orbits_on_window(g, window)?;

    // Case 1: G is intransitive on window ([HBD Thm. 2.4 Case 1, Eq. (3)]).
    if orbs.len() >= 2 {
        ctx.record_branch("luks.intransitive");
        let mut acc = RightCoset::from_group(g.clone());
        for orb in orbs {
            let sub_tower = tower.restrict_to_orbit(&orb)?;
            let Some(next) = luks_windowed_iso(&acc, &orb, &sub_tower, x, y, ctx)? else {
                return Ok(None);
            };
            acc = next;
        }
        return Ok(Some(acc));
    }

    // Case 2: G is transitive on window, |window| >= 2 ([HBD Thm. 2.4 Case 2, Eq. (4)]).
    let mut refined_tower = tower.clone();
    let hom = refined_tower.refine_to_primitive_top(g)?;
    if refined_tower.active_system().num_blocks() < window.len() {
        ctx.record_branch("luks.imprimitive");
    } else {
        ctx.record_branch("luks.small_primitive");
    }

    let n_group = hom.kernel();
    if n_group.is_trivial() {
        // Every right coset N*sigma is a singleton {sigma}; solve directly without allocating
        // per-coset shifted strings.
        return solve_by_enumeration(g, window, x, y);
    }

    // Precompute N-orbits and x's symbol multisets per N-orbit for exact coset pre-filtering.
    let n_orbs = orbits_on_window(&n_group, window)?;
    let x_orb_multisets: Vec<Vec<Symbol>> =
        n_orbs.iter().map(|orb| x.sorted_symbols_on(orb)).collect();

    let mut base_h: Option<PermGroup> = None;
    let mut valid_reps: Vec<Perm> = Vec::new();
    let mut iter_err: Option<CoreError> = None;
    let mut scratch_syms: Vec<Symbol> = Vec::new();

    let img_group = hom.image();
    for_each_bsgs_element(img_group.bsgs(), |bar_sigma| {
        if iter_err.is_some() {
            return;
        }
        let sigma = hom
            .lift(bar_sigma)
            .expect("element of im(hom) must lift to G");

        // Exact necessary condition: for every N-orbit Delta, multiset(x[Delta]) == multiset(y[Delta^sigma]).
        for (orb, x_syms) in n_orbs.iter().zip(&x_orb_multisets) {
            scratch_syms.clear();
            scratch_syms.extend(orb.iter().map(|&w| y.get(sigma.apply(w))));
            scratch_syms.sort_unstable();
            if &scratch_syms != x_syms {
                return;
            }
        }

        let y_shifted = match y.apply(&sigma.inverse()) {
            Ok(s) => s,
            Err(e) => {
                iter_err = Some(e);
                return;
            }
        };

        match luks_group_iso(&n_group, window, &refined_tower, x, &y_shifted, ctx) {
            Ok(Some(sub)) => {
                let (h_sub, tau) = sub.into_parts();
                let tau_sigma = tau.compose(&sigma);
                match &base_h {
                    None => {
                        base_h = Some(h_sub);
                    }
                    Some(existing_h) => {
                        debug_assert_eq!(existing_h, &h_sub);
                    }
                }
                valid_reps.push(tau_sigma);
            }
            Ok(None) => {}
            Err(e) => {
                iter_err = Some(e);
            }
        }
    });

    if let Some(e) = iter_err {
        return Err(e);
    }

    let Some(h) = base_h else {
        return Ok(None);
    };
    let combined = RightCoset::union_same_left_group(&h, &valid_reps)?;
    Ok(combined)
}

/// `[HBD §2.2, Def. 2.2, Eqs. (1)–(4), Thm. 2.4]` Computes the windowed string isomorphism set
/// $\Iso_{G \sigma}^W(\mathbf{x}, \mathbf{y}) = \{ g \sigma \in G \sigma : \forall w \in W,\, \mathbf{x}(w) = \mathbf{y}(w^{g\sigma}) \}$,
/// where `window` $W$ is $G$-invariant and `tower` is a block tower covering $W$.
///
/// Returns `Ok(None)` if no isomorphism exists in `coset`, or `Ok(Some(H * tau))` where
/// $H = \Aut_G^W(\mathbf{x})$ and $\mathbf{x}^\tau =_W \mathbf{y}$.
pub fn luks_windowed_iso(
    coset: &RightCoset,
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    let deg = coset.degree();
    if x.len() != deg {
        return Err(CoreError::DomainMismatch {
            expected: deg,
            actual: x.len(),
        });
    }
    if y.len() != deg {
        return Err(CoreError::DomainMismatch {
            expected: deg,
            actual: y.len(),
        });
    }
    if tower.domain_degree() != deg {
        return Err(CoreError::DomainMismatch {
            expected: deg,
            actual: tower.domain_degree(),
        });
    }
    let mut sorted_win = window.to_vec();
    sorted_win.sort_unstable();
    if sorted_win != tower.window() {
        return Err(CoreError::InvalidWindow {
            reason: "window does not match block tower domain",
        });
    }

    let sigma = coset.rep();
    let res = if sigma.is_identity() {
        luks_group_iso(coset.group(), window, tower, x, y, ctx)?
    } else {
        // [HBD Eq. (1)]: Iso_{G*sigma}^W(x, y) = Iso_G^W(x, y^{sigma^{-1}}) * sigma.
        let y_shifted = y.apply(&sigma.inverse())?;
        let inner = luks_group_iso(coset.group(), window, tower, x, &y_shifted, ctx)?;
        match inner {
            Some(c) => Some(c.mul_right(sigma)?),
            None => None,
        }
    };

    if let Some(ref out) = res {
        debug_assert!(
            x.maps_to_on(y, out.rep(), window),
            "luks_windowed_iso returned invalid representative"
        );
        debug_assert!(
            out.group()
                .generators()
                .iter()
                .all(|a| x.maps_to_on(x, a, window)),
            "luks_windowed_iso returned invalid automorphism generator"
        );
    }

    Ok(res)
}

/// `[HBD §2.2, Thm. 2.4]` Public entry point computing $\Iso_G(\mathbf{x}, \mathbf{y})$ over the
/// full domain $\Omega = \{0, \dots, n-1\}$ via Luks's algorithm, with always-on output certification.
pub fn luks_string_isomorphism(
    g: &PermGroup,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    let n = g.degree();
    let window: Vec<Point> = (0..n).map(|i| i as Point).collect();
    let tower = BlockTower::trivial_on_domain(n);
    let coset = RightCoset::from_group(g.clone());
    let res = luks_windowed_iso(&coset, &window, &tower, x, y, ctx)?;

    // Always-on public boundary certification ([WORKORDER §0.4]).
    if let Some(ref out) = res {
        assert!(
            g.contains(out.rep()),
            "certified representative must belong to input group G"
        );
        assert!(
            x.maps_to_on(y, out.rep(), &window),
            "certified representative must map x to y"
        );
        assert!(
            out.group().is_subgroup_of(g),
            "certified automorphism group must be a subgroup of G"
        );
        for gen in out.group().generators() {
            assert!(
                x.maps_to_on(x, gen, &window),
                "certified automorphism generator must stabilize x"
            );
        }
    }

    Ok(res)
}

/// `[HBD §2.2]` Convenience wrapper computing the string automorphism group $\Aut_G(\mathbf{x})$.
pub fn luks_string_automorphisms(
    g: &PermGroup,
    x: &Str,
    ctx: &mut Ctx,
) -> Result<PermGroup, CoreError> {
    let coset = luks_string_isomorphism(g, x, x, ctx)?
        .expect("a string is always isomorphic to itself via the identity");
    Ok(coset.into_parts().0)
}

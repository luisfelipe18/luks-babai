// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §3, Flowchart p. 15 & §3.1; §A.1–§A.2]` Top-level Luks–Babai–Helfgott String
//! Isomorphism dispatcher connecting Luks recursion (`WO-03`), Cameron–Maróti giant quotient
//! detection (`WO-06`), Primitive Giant symmetry breaking (`WO-07`), and the Imprimitive Giant
//! local-certificate hook (`WO-08`).

use lb_comb::{
    classify_primitive_group, split_or_johnson_search, ClassicalCoherentConfig, PrimitiveClass,
    Rational,
};
use lb_perm::{right_transversal, BlockTower, HomBsgs, Perm, PermGroup, Point, RightCoset};
use num_bigint::BigUint;

use crate::ctx::Ctx;
use crate::error::CoreError;
use crate::giant_primitive::solve_primitive_giant;
use crate::luks::{for_each_bsgs_element, orbits_on_window, solve_by_enumeration};
use crate::str_type::{Str, Symbol};

/// Executes Luks coset union over `hom : g -> H = g / N` (`[HBD Thm. 2.4 Case 2, Eq. (4)]`),
/// recursing into [`babai_group_iso`] on the kernel $N$.
fn luks_quotient_branch(
    g: &PermGroup,
    hom: &HomBsgs,
    window: &[Point],
    refined_tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    let n_group = hom.kernel();
    if n_group.is_trivial() {
        return solve_by_enumeration(g, window, x, y);
    }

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

        match babai_group_iso(&n_group, window, refined_tower, x, &y_shifted, ctx) {
            Ok(Some(sub)) => {
                let (h_sub, tau) = sub.into_parts();
                let tau_sigma = tau.compose(&sigma);
                match &base_h {
                    None => base_h = Some(h_sub),
                    Some(existing) => {
                        debug_assert_eq!(existing, &h_sub);
                    }
                }
                valid_reps.push(tau_sigma);
            }
            Ok(None) => {}
            Err(e) => iter_err = Some(e),
        }
    });

    if let Some(e) = iter_err {
        return Err(e);
    }
    let Some(h) = base_h else {
        return Ok(None);
    };
    Ok(RightCoset::union_same_left_group(&h, &valid_reps)?)
}

/// Hook for the Imprimitive Giant case (`[HBD §6]`, implemented in `WO-08`).
///
/// Until `WO-08` lands, falls back cleanly to Luks quotient branching over the active block system
/// of `tower_m` so `WO-07` is 100% exact end-to-end on arbitrary groups.
#[allow(clippy::too_many_arguments)]
fn solve_imprimitive_giant_hook(
    g_m: &PermGroup,
    _phi: &HomBsgs,
    window: &[Point],
    tower_m: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    let block_hom = tower_m.active_system().action_hom(g_m)?;
    luks_quotient_branch(g_m, &block_hom, window, tower_m, x, y, ctx)
}

/// Fallback handler for the CFSG-free Schurian uniprimitive branch (`[HBD §3.1, ll. 1087–1091]`):
/// runs Split-or-Johnson on the non-clique Schurian configuration of $H = G/N$ and falls back to
/// Luks quotient branching (only reachable if Cameron classification is bypassed).
#[allow(clippy::too_many_arguments)]
fn handle_schurian_uniprimitive(
    g: &PermGroup,
    hom: &HomBsgs,
    schurian: &ClassicalCoherentConfig,
    window: &[Point],
    refined_tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    ctx.record_branch("cameron.schurian_soj");
    let _soj = split_or_johnson_search(schurian, Rational::new(2, 3))?;
    luks_quotient_branch(g, hom, window, refined_tower, x, y, ctx)
}

/// `[HBD §3, Flowchart p. 15]` Core Luks–Babai recursion for a group $G$ acting on a
/// $G$-invariant `window` with block tower `tower`.
pub(crate) fn babai_group_iso(
    g: &PermGroup,
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    ctx.enter_frame(tower.rho())?;
    let res = babai_group_iso_inner(g, window, tower, x, y, ctx);
    ctx.exit_frame();
    res
}

fn babai_group_iso_inner(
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

    // Constant-window base case (also covers |window| == 1).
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

    // Case 1: G is intransitive on window ([HBD §3.1, l. 989; Thm. 2.4 Case 1]).
    if orbs.len() >= 2 {
        ctx.record_branch("luks.intransitive");
        let mut acc = RightCoset::from_group(g.clone());
        for orb in orbs {
            let sub_tower = tower.restrict_to_orbit(&orb)?;
            let Some(next) = babai_windowed_iso(&acc, &orb, &sub_tower, x, y, ctx)? else {
                return Ok(None);
            };
            acc = next;
        }
        return Ok(Some(acc));
    }

    // Case 2: G is transitive on window, |window| >= 2 ([HBD §3.1, ll. 995–1060]).
    let mut refined_tower = tower.clone();
    let hom = refined_tower.refine_to_primitive_top(g)?;
    let r = hom.image_degree();
    let h_group = hom.image();

    let class = classify_primitive_group(&h_group, ctx.params.force_cameron_test)?;
    let threshold = ctx.params.effective_giant_threshold(window.len());

    match class {
        PrimitiveClass::Small => {
            if r < window.len() {
                ctx.record_branch("luks.imprimitive");
            } else {
                ctx.record_branch("luks.small_primitive");
            }
            luks_quotient_branch(g, &hom, window, &refined_tower, x, y, ctx)
        }
        PrimitiveClass::SchurianUniprimitive(schurian) => {
            handle_schurian_uniprimitive(g, &hom, &schurian, window, &refined_tower, x, y, ctx)
        }
        PrimitiveClass::Giant {
            subgroup_m,
            blocks,
            gamma_degree: m,
            k,
            s,
            subsets,
            hom_to_alt,
        } => {
            if k == 1 && s == 1 {
                ctx.record_branch("cameron.direct_giant");
            } else {
                ctx.record_branch("cameron.product_johnson");
            }

            // If m is below the giant threshold, Luks coset branching is already quasipolynomial
            // ([HBD §3.1, ll. 1045–1053]).
            if m < threshold {
                if r < window.len() {
                    ctx.record_branch("luks.imprimitive");
                } else {
                    ctx.record_branch("luks.small_primitive");
                }
                return luks_quotient_branch(g, &hom, window, &refined_tower, x, y, ctx);
            }

            // Pass from H to M <= H ([H : M] <= r) and build phi : G_M -> Alt(Gamma).
            let g_m = hom.preimage_subgroup(&subgroup_m)?;
            let transversal_h = right_transversal(&h_group, &subgroup_m)?;

            // Update BlockTower when s >= 2 (lifting B' of m' blocks on R onto refined_tower).
            let mut tower_m = refined_tower.clone();
            if s >= 2 {
                let lifted_b = refined_tower.active_system().lift_coarsening(&blocks)?;
                tower_m.push_coarsening(lifted_b)?;
                debug_assert!(
                    tower_m.rho() < refined_tower.rho(),
                    "lifting s >= 2 Cameron block system must strictly decrease rho"
                );
            }

            let hom_gm = hom.restrict_domain(&g_m)?;
            let phi = hom_gm.compose(&hom_to_alt)?;

            let is_primitive_giant = s == 1 && r == window.len() && phi.kernel().is_trivial();
            let window_pts: Vec<Point> = if is_primitive_giant {
                refined_tower
                    .active_system()
                    .blocks()
                    .iter()
                    .map(|blk| {
                        debug_assert_eq!(blk.len(), 1);
                        blk[0]
                    })
                    .collect()
            } else {
                Vec::new()
            };

            let mut base_h: Option<PermGroup> = None;
            let mut valid_reps: Vec<Perm> = Vec::new();

            for bar_sigma in transversal_h {
                let sigma = hom
                    .lift(&bar_sigma)
                    .expect("transversal element of H must lift to G");
                let y_shifted = y.apply(&sigma.inverse())?;

                let sub_res = if is_primitive_giant {
                    solve_primitive_giant(
                        &g_m,
                        &phi,
                        &window_pts,
                        &subsets,
                        m,
                        k,
                        &tower_m,
                        x,
                        &y_shifted,
                        ctx,
                    )?
                } else {
                    solve_imprimitive_giant_hook(&g_m, &phi, window, &tower_m, x, &y_shifted, ctx)?
                };

                if let Some(sub) = sub_res {
                    let (h_sub, tau) = sub.into_parts();
                    let rep = tau.compose(&sigma);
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
            Ok(RightCoset::union_same_left_group(&h, &valid_reps)?)
        }
    }
}

/// `[HBD §3, Flowchart p. 15]` Computes the windowed string isomorphism coset
/// $\Iso_{G \sigma}^W(\mathbf{x}, \mathbf{y})$ using the Luks–Babai–Helfgott algorithm.
pub fn babai_windowed_iso(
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
        babai_group_iso(coset.group(), window, tower, x, y, ctx)?
    } else {
        let y_shifted = y.apply(&sigma.inverse())?;
        let inner = babai_group_iso(coset.group(), window, tower, x, &y_shifted, ctx)?;
        match inner {
            Some(c) => Some(c.mul_right(sigma)?),
            None => None,
        }
    };

    if let Some(ref out) = res {
        debug_assert!(
            x.maps_to_on(y, out.rep(), window),
            "babai_windowed_iso returned invalid representative"
        );
        debug_assert!(
            out.group()
                .generators()
                .iter()
                .all(|a| x.maps_to_on(x, a, window)),
            "babai_windowed_iso returned invalid automorphism generator"
        );
    }

    Ok(res)
}

/// `[HBD §3, Main Procedure]` Public entry point computing $\Iso_G(\mathbf{x}, \mathbf{y})$ over
/// the full domain $\Omega = \{0, \dots, n-1\}$ via the Luks–Babai–Helfgott quasipolynomial
/// String Isomorphism algorithm, with always-on output certification.
pub fn string_isomorphism(
    g: &PermGroup,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    let n = g.degree();
    let window: Vec<Point> = (0..n).map(|i| i as Point).collect();
    let tower = BlockTower::trivial_on_domain(n);
    let coset = RightCoset::from_group(g.clone());
    let res = babai_windowed_iso(&coset, &window, &tower, x, y, ctx)?;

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

/// `[HBD §3]` Convenience wrapper computing the string automorphism group $\Aut_G(\mathbf{x})$
/// via [`string_isomorphism`].
pub fn string_automorphisms(g: &PermGroup, x: &Str, ctx: &mut Ctx) -> Result<PermGroup, CoreError> {
    let coset = string_isomorphism(g, x, x, ctx)?
        .expect("a string is always isomorphic to itself via the identity");
    Ok(coset.into_parts().0)
}

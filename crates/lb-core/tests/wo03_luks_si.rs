// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[WO-03]` Integration & property tests for `lb-core` (`Str`, `Ctx`, `luks_windowed_iso`,
//! `luks_string_isomorphism`, cancellation, step limits, and right-action coset invariants).

use std::collections::BTreeSet;
use std::sync::atomic::AtomicBool;
use std::sync::Arc;

use lb_core::{
    luks_string_automorphisms, luks_string_isomorphism, luks_windowed_iso, CoreError, Ctx, Params,
    Str, Symbol,
};
use lb_perm::{sym_generators_on_subset, BlockTower, Perm, PermGroup, Point, RightCoset};
use proptest::prelude::*;

/// Builds imprimitive wreath product `Sym(a) wr Sym(b)` on `a * b` points.
fn wreath_imprimitive(a: usize, b: usize) -> PermGroup {
    let n = a * b;
    let mut gens = Vec::new();
    let pts0: Vec<Point> = (0..a).map(|i| i as Point).collect();
    gens.extend(sym_generators_on_subset(n, &pts0).unwrap());
    if b >= 2 {
        let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
        for k in 0..a {
            imgs[k] = (a + k) as Point;
            imgs[a + k] = k as Point;
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }
    if b >= 3 {
        let mut imgs = vec![0 as Point; n];
        for blk in 0..b {
            let next_blk = (blk + 1) % b;
            for k in 0..a {
                imgs[blk * a + k] = (next_blk * a + k) as Point;
            }
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }
    PermGroup::new(n, gens).unwrap()
}

#[test]
fn str_right_action_composition_and_mask() {
    let s = Str::new(vec![10, 20, 30, 40, 50]);
    let p = Perm::from_cycles(5, &[vec![0, 1, 2], vec![3, 4]]).unwrap();
    let q = Perm::from_cycles(5, &[vec![1, 3, 4]]).unwrap();

    let sp = s.apply(&p).unwrap();
    let sp_q = sp.apply(&q).unwrap();
    let s_pq = s.apply(&p.compose(&q)).unwrap();
    assert_eq!(sp_q, s_pq);
    assert!(s.maps_to_on(&sp, &p, &[0, 1, 2, 3, 4]));
    assert_eq!(
        s.mask_outside(&[1, 3], 99),
        Str::new(vec![99, 20, 99, 40, 99])
    );
}

#[test]
fn luks_wreath_product_imprimitive_and_intransitive_branches() {
    // Sym(3) wr Sym(4) on 12 points (order 31,104).
    let g = wreath_imprimitive(3, 4);
    let x = Str::new(vec![0, 1, 1, 0, 0, 1, 2, 2, 0, 1, 1, 0]);
    // Permute by a valid element of G: swap block 0 and block 3, and permute inside block 2.
    let perm = Perm::try_from_images(vec![9, 10, 11, 3, 4, 5, 7, 8, 6, 0, 1, 2]).unwrap();
    assert!(g.contains(&perm));
    let y = x.apply(&perm).unwrap();

    let mut ctx = Ctx::new(Params {
        brute_force_order: 6,
        ..Params::default()
    });
    let coset = luks_string_isomorphism(&g, &x, &y, &mut ctx)
        .unwrap()
        .expect("y is in G-orbit of x");
    assert!(coset.contains(&perm));
    // Verify expected Luks branches were hit!
    assert!(ctx.stats.hit_branches.contains("luks.imprimitive"));
    assert!(ctx.stats.hit_branches.contains("luks.intransitive"));

    // Non-isomorphic string: break block multiset structure (put both 2's in different blocks).
    let z = Str::new(vec![2, 1, 1, 0, 0, 1, 2, 0, 0, 1, 1, 0]);
    assert!(luks_string_isomorphism(&g, &x, &z, &mut ctx)
        .unwrap()
        .is_none());

    // Automorphism group matches exact order:
    // Block 0 = {0,1,1} (Aut=2), Block 3 = {1,1,0} (Aut=2) -> swap B0 <-> B3 gives *2 (total 8);
    // Block 1 = {0,0,1} (Aut=2); Block 2 = {2,2,0} (Aut=2) -> total |Aut_G(x)| = 8 * 2 * 2 = 32!
    let aut = luks_string_automorphisms(&g, &x, &mut ctx).unwrap();
    assert_eq!(aut.order(), 32u32.into());
    assert_eq!(aut, *coset.group());
}

#[test]
fn luks_cancellation_and_step_limit() {
    let g = wreath_imprimitive(3, 4);
    let x = Str::new(vec![0, 1, 2, 0, 1, 2, 1, 2, 0, 2, 0, 1]);

    let flag = Arc::new(AtomicBool::new(true));
    let mut ctx_cancel = Ctx::default().with_cancel_flag(flag);
    assert_eq!(
        luks_string_isomorphism(&g, &x, &x, &mut ctx_cancel).unwrap_err(),
        CoreError::Cancelled
    );

    let mut ctx_limit = Ctx::new(Params {
        brute_force_order: 1,
        max_steps: Some(3),
        record_branches: true,
        ..Params::default()
    });
    assert_eq!(
        luks_string_isomorphism(&g, &x, &x, &mut ctx_limit).unwrap_err(),
        CoreError::StepLimitExceeded { max_steps: 3 }
    );
}

#[test]
fn luks_windowed_non_trivial_coset_matches_brute_force() {
    // Intransitive group Sym({0,1,2}) x Sym({3,4,5}) with non-trivial right coset shift sigma.
    let mut gens = sym_generators_on_subset(6, &[0, 1, 2]).unwrap();
    gens.extend(sym_generators_on_subset(6, &[3, 4, 5]).unwrap());
    let g = PermGroup::new(6, gens).unwrap();
    let sigma = Perm::from_cycles(6, &[vec![0, 3], vec![1, 4], vec![2, 5]]).unwrap();
    let coset = RightCoset::new(g.clone(), sigma).unwrap();

    let x = Str::new(vec![1, 0, 1, 2, 2, 0]);
    let y = Str::new(vec![2, 0, 2, 1, 1, 0]);
    let window = vec![0, 1, 2];
    let tower = BlockTower::new_on_window(6, &window).unwrap();
    let mut ctx = Ctx::new(Params {
        brute_force_order: 1,
        ..Params::default()
    });

    let res = luks_windowed_iso(&coset, &window, &tower, &x, &y, &mut ctx)
        .unwrap()
        .expect("isomorphism exists in coset");
    let got: BTreeSet<Perm> = res.elements().into_iter().collect();
    let expected: BTreeSet<Perm> = coset
        .elements()
        .into_iter()
        .filter(|p| x.maps_to_on(&y, p, &window))
        .collect();
    assert_eq!(got, expected);
}

fn arb_perm(n: usize) -> impl Strategy<Value = Perm> {
    Just((0..n).map(|i| i as Point).collect::<Vec<_>>())
        .prop_shuffle()
        .prop_map(|imgs| Perm::try_from_images(imgs).unwrap())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// Luks SI matches exact brute-force enumeration of G on random subgroups of Sym(6)
    /// with brute_force_order set to 1 so every structural branch is exercised.
    #[test]
    fn prop_luks_matches_brute_force_on_deg6(
        (g1, g2) in (arb_perm(6), arb_perm(6)),
        x_syms in prop::collection::vec(0 as Symbol..3, 6..=6),
        y_syms in prop::collection::vec(0 as Symbol..3, 6..=6),
        use_permuted_y in any::<bool>(),
    ) {
        let g = PermGroup::new(6, vec![g1, g2]).unwrap();
        let x = Str::new(x_syms);
        let y = if use_permuted_y {
            let elems = g.elements();
            let chosen = &elems[elems.len() / 2];
            x.apply(chosen).unwrap()
        } else {
            Str::new(y_syms)
        };

        let mut ctx = Ctx::new(Params {
            brute_force_order: 1,
            max_steps: None,
            record_branches: true,
            ..Params::default()
        });
        let res = luks_string_isomorphism(&g, &x, &y, &mut ctx).unwrap();

        let expected: BTreeSet<Perm> = g
            .elements()
            .into_iter()
            .filter(|p| x.maps_to_on(&y, p, &[0, 1, 2, 3, 4, 5]))
            .collect();

        if expected.is_empty() {
            prop_assert!(res.is_none());
        } else {
            let got: BTreeSet<Perm> = res.unwrap().elements().into_iter().collect();
            prop_assert_eq!(got, expected);
        }
    }
}

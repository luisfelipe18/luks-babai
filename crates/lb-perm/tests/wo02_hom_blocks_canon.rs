// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[WO-02]` Integration & property tests for cosets, Ex. 2.1(b,c) subgroups & homomorphisms,
//! giant setwise stabilizers, block towers, and `[SW19 Lemma 9.1]` canonical generating sets.

use std::collections::BTreeSet;

use lb_perm::{
    all_minimal_coarsenings, alt_generators_on_subset, canonical_generators,
    contains_alt_on_subset, is_giant, is_symmetric, left_transversal, lex_min_in_left_coset,
    lex_min_in_right_coset, minimal_block_system, normal_closure, right_transversal,
    subgroup_by_predicate, sym_generators_on_subset, BlockSystem, BlockTower, HomBsgs, LeftCoset,
    Perm, PermError, PermGroup, Point, RightCoset,
};
use num_bigint::BigUint;
use proptest::prelude::*;

fn perm_from_cycles(n: usize, cycles: &[&[Point]]) -> Perm {
    let owned: Vec<Vec<Point>> = cycles.iter().map(|c| c.to_vec()).collect();
    Perm::from_cycles(n, &owned).expect("valid cycle test fixture")
}

/// Builds wreath product `Sym(a) wr Sym(b)` in imprimitive action on `a * b` points
/// (blocks `[0..a), [a..2a), ...`).
fn wreath_imprimitive(a: usize, b: usize) -> PermGroup {
    let n = a * b;
    let mut gens = Vec::new();
    // Base group generators acting on block 0: Sym(a).
    let pts0: Vec<Point> = (0..a).map(|i| i as Point).collect();
    gens.extend(sym_generators_on_subset(n, &pts0).unwrap());
    // Top group generators permuting the b blocks as Sym(b).
    if b >= 2 {
        // Swap block 0 and block 1.
        let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
        for k in 0..a {
            imgs[k] = (a + k) as Point;
            imgs[a + k] = k as Point;
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }
    if b >= 3 {
        // Cyclic shift of all b blocks.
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

/// Builds 3-level imprimitive wreath product `Sym(a) wr Sym(b) wr Sym(c)` on `a * b * c` points.
fn wreath_3level(a: usize, b: usize, c: usize) -> PermGroup {
    let ab = a * b;
    let n = ab * c;
    let mut gens = Vec::new();

    // Innermost Sym(a) on [0..a).
    let inner_pts: Vec<Point> = (0..a).map(|i| i as Point).collect();
    gens.extend(sym_generators_on_subset(n, &inner_pts).unwrap());

    // Middle Sym(b) permuting the b blocks of size a inside [0..ab).
    if b >= 2 {
        let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
        for k in 0..a {
            imgs[k] = (a + k) as Point;
            imgs[a + k] = k as Point;
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }
    if b >= 3 {
        let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
        for blk in 0..b {
            let next_blk = (blk + 1) % b;
            for k in 0..a {
                imgs[blk * a + k] = (next_blk * a + k) as Point;
            }
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }

    // Outer Sym(c) permuting the c super-blocks of size ab.
    if c >= 2 {
        let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
        for k in 0..ab {
            imgs[k] = (ab + k) as Point;
            imgs[ab + k] = k as Point;
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }
    if c >= 3 {
        let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
        for sb in 0..c {
            let next_sb = (sb + 1) % c;
            for k in 0..ab {
                imgs[sb * ab + k] = (next_sb * ab + k) as Point;
            }
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }

    PermGroup::new(n, gens).unwrap()
}

#[test]
fn coset_conversions_and_unions() {
    let s4 = PermGroup::symmetric(4);
    // H = stabilizer of 0 in Sym(4) (~ Sym(3), order 6).
    let h = s4.pointwise_stabilizer(&[0]).unwrap();
    let sigma = perm_from_cycles(4, &[&[0, 1, 2, 3]]);
    let tau = perm_from_cycles(4, &[&[0, 2], &[1, 3]]);

    let rc = RightCoset::new(h.clone(), sigma.clone()).unwrap();
    let lc = rc.to_left_coset();
    let rc_back = lc.to_right_coset();
    assert_eq!(rc, rc_back);

    let rc_set: BTreeSet<Perm> = rc.elements().into_iter().collect();
    let lc_set: BTreeSet<Perm> = lc.elements().into_iter().collect();
    assert_eq!(rc_set, lc_set);
    assert_eq!(rc_set.len(), 6);
    for p in &rc_set {
        assert!(rc.contains(p));
        assert!(lc.contains(p));
    }

    // Multiplication laws.
    let rc_left: BTreeSet<Perm> = rc.mul_left(&tau).unwrap().elements().into_iter().collect();
    let expected_left: BTreeSet<Perm> = rc_set.iter().map(|p| tau.compose(p)).collect();
    assert_eq!(rc_left, expected_left);

    let lc_right: BTreeSet<Perm> = lc.mul_right(&tau).unwrap().elements().into_iter().collect();
    let expected_right: BTreeSet<Perm> = lc_set.iter().map(|p| p.compose(&tau)).collect();
    assert_eq!(lc_right, expected_right);

    // Inverse laws.
    let rc_inv_set: BTreeSet<Perm> = rc.inverse().elements().into_iter().collect();
    let expected_inv: BTreeSet<Perm> = rc_set.iter().map(Perm::inverse).collect();
    assert_eq!(rc_inv_set, expected_inv);
    assert_eq!(
        lc.inverse().elements().into_iter().collect::<BTreeSet<_>>(),
        expected_inv
    );

    // RightCoset::union_same_left_group: decompose Alt(4) into 4 right cosets of V_4?
    // Better: decompose Sym(4) into 4 right cosets of Stab(0) and re-unite!
    let reps = right_transversal(&s4, &h).unwrap();
    assert_eq!(reps.len(), 4);
    let united = RightCoset::union_same_left_group(&h, &reps)
        .unwrap()
        .unwrap();
    assert_eq!(united, RightCoset::from_group(s4.clone()));

    // Shift by tau: union of H * (r_i * tau) == Sym(4) * tau == Sym(4).
    let shifted_reps: Vec<Perm> = reps.iter().map(|r| r.compose(&tau)).collect();
    let shifted_cosets: Vec<RightCoset> = shifted_reps
        .iter()
        .map(|r| RightCoset::new(h.clone(), r.clone()).unwrap())
        .collect();
    let united2 = RightCoset::union_right_cosets(&shifted_cosets)
        .unwrap()
        .unwrap();
    assert_eq!(united2, RightCoset::from_group(s4.clone()));

    // LeftCoset::union_subcosets: decompose a coset c * Alt(4) into left cosets of V_4.
    let a4 = PermGroup::alternating(4);
    let v4 = PermGroup::new(
        4,
        vec![
            perm_from_cycles(4, &[&[0, 1], &[2, 3]]),
            perm_from_cycles(4, &[&[0, 2], &[1, 3]]),
        ],
    )
    .unwrap();
    let left_reps = left_transversal(&a4, &v4).unwrap();
    assert_eq!(left_reps.len(), 3);
    let shift = perm_from_cycles(4, &[&[0, 1]]);
    let subcosets: Vec<LeftCoset> = left_reps
        .iter()
        .map(|l| LeftCoset::new(shift.compose(l), v4.clone()).unwrap())
        .collect();
    let united_left = LeftCoset::union_subcosets(&subcosets).unwrap().unwrap();
    assert_eq!(united_left, LeftCoset::new(shift, a4).unwrap());
}

#[test]
fn predicate_subgroup_transversals_and_normal_closure() {
    // Even permutations inside Sym(6) via predicate -> Alt(6), index 2.
    let s6 = PermGroup::symmetric(6);
    let (alt6, reps) = subgroup_by_predicate(&s6, Perm::is_even);
    assert_eq!(alt6, PermGroup::alternating(6));
    assert_eq!(reps.len(), 2);
    assert!(reps[0].is_identity());
    assert!(!reps[1].is_even());

    // Setwise stabilizer of {0, 1, 2} in Sym(6): index C(6, 3) = 20, order 3!*3! = 36.
    let (stab, stab_reps) =
        subgroup_by_predicate(&s6, |p| (0..3).all(|pt| p.apply(pt as Point) < 3));
    assert_eq!(stab.order(), BigUint::from(36u32));
    assert_eq!(stab_reps.len(), 20);
    // Verify cosets are pairwise disjoint and cover Sym(6).
    for i in 0..stab_reps.len() {
        for j in (i + 1)..stab_reps.len() {
            let diff = stab_reps[i].compose(&stab_reps[j].inverse());
            assert!(!stab.contains(&diff));
        }
    }

    // Normal closures.
    let s5 = PermGroup::symmetric(5);
    let a5 = PermGroup::alternating(5);
    let three_cycle = perm_from_cycles(5, &[&[0, 1, 2]]);
    assert_eq!(normal_closure(&s5, &[three_cycle]).unwrap(), a5);
    let swap = perm_from_cycles(5, &[&[0, 1]]);
    assert_eq!(normal_closure(&s5, &[swap]).unwrap(), s5);

    let a4 = PermGroup::alternating(4);
    let dbl = perm_from_cycles(4, &[&[0, 1], &[2, 3]]);
    let v4 = normal_closure(&a4, &[dbl]).unwrap();
    assert_eq!(v4.order(), BigUint::from(4u32));
}

#[test]
fn giant_helpers_and_orders() {
    for m in 0..=10 {
        let pts: Vec<Point> = (0..m).map(|i| i as Point).collect();
        let alt_gens = alt_generators_on_subset(m, &pts).unwrap();
        let alt_g = PermGroup::new(m, alt_gens).unwrap();
        assert_eq!(alt_g, PermGroup::alternating(m));
        assert!(is_giant(&alt_g));
        assert_eq!(is_symmetric(&alt_g), m <= 1);

        let sym_gens = sym_generators_on_subset(m, &pts).unwrap();
        let sym_g = PermGroup::new(m, sym_gens).unwrap();
        assert_eq!(sym_g, PermGroup::symmetric(m));
        assert!(is_giant(&sym_g));
        assert!(is_symmetric(&sym_g));
    }

    // Non-giants: C_5 and D_10 are transitive of degree 5, not giant.
    let c5 = PermGroup::new(5, vec![perm_from_cycles(5, &[&[0, 1, 2, 3, 4]])]).unwrap();
    assert!(!is_giant(&c5));
    assert!(!is_symmetric(&c5));

    // Embedded Alt({1, 3, 4, 6}) inside Sym(7).
    let s7 = PermGroup::symmetric(7);
    assert!(contains_alt_on_subset(&s7, &[1, 3, 4, 6]).unwrap());
    let c7 = PermGroup::new(7, vec![perm_from_cycles(7, &[&[0, 1, 2, 3, 4, 5, 6]])]).unwrap();
    assert!(!contains_alt_on_subset(&c7, &[1, 3, 4, 6]).unwrap());
}

#[test]
fn hom_bsgs_exact_sequence_and_invalid_rejection() {
    // Wreath product Sym(3) wr Sym(4) acting on 12 points (4 blocks of 3).
    let w = wreath_imprimitive(3, 4);
    assert_eq!(w.order(), BigUint::from(6u32.pow(4) * 24)); // 31,104

    let sys = minimal_block_system(&w).unwrap();
    assert_eq!(sys.num_blocks(), 4);
    assert_eq!(sys.block_size(), 3);

    let hom = sys.action_hom(&w).unwrap();
    let dom = hom.domain();
    let im = hom.image();
    let ker = hom.kernel();

    assert_eq!(dom, w);
    assert_eq!(im, PermGroup::symmetric(4));
    assert_eq!(ker.order(), BigUint::from(6u32.pow(4))); // 1,296
    assert_eq!(dom.order(), im.order() * ker.order());

    // Verify apply(lift(y)) == y for EVERY y in Sym(4), and kernel membership.
    for y in im.elements() {
        let lifted = hom.lift(&y).expect("y is in image");
        assert!(dom.contains(&lifted));
        assert_eq!(hom.apply(&lifted), Some(y));
    }
    for k in ker.generators() {
        assert_eq!(hom.apply(k), Some(Perm::identity(4)));
    }

    // preimage_subgroup: pullback of Alt(4) has index 2 in W, and membership agrees with apply.
    let a4 = PermGroup::alternating(4);
    let pre_a4 = hom.preimage_subgroup(&a4).unwrap();
    assert_eq!(pre_a4.order() * BigUint::from(2u32), dom.order());
    for g in w.strong_generators() {
        let phi_g = hom.apply(&g).unwrap();
        assert_eq!(pre_a4.contains(&g), a4.contains(&phi_g));
    }

    // restrict_domain to pre_a4, then preimage_subgroup of a subgroup NOT contained in im(restricted)
    // (exercises Case B intersection: Sym(4)_{0} \cap Alt(4) = Alt(3), order 3).
    let restricted = hom.restrict_domain(&pre_a4).unwrap();
    assert_eq!(restricted.image(), a4);
    let s4_stab0 = PermGroup::symmetric(4).pointwise_stabilizer(&[0]).unwrap();
    let pre_inter = restricted.preimage_subgroup(&s4_stab0).unwrap();
    assert_eq!(pre_inter.order(), ker.order() * BigUint::from(3u32));
    for g in pre_a4.strong_generators() {
        let phi_g = restricted.apply(&g).unwrap();
        assert_eq!(pre_inter.contains(&g), s4_stab0.contains(&phi_g));
    }

    // Composition: W -> Sym(4) -> Sym(2) (sign homomorphism on Sym(4)).
    let sign_pairs: Vec<(Perm, Perm)> = im
        .generators()
        .iter()
        .map(|g| {
            let img = if g.is_even() {
                Perm::identity(2)
            } else {
                perm_from_cycles(2, &[&[0, 1]])
            };
            (g.clone(), img)
        })
        .collect();
    let sign_hom = HomBsgs::from_pairs(4, 2, &sign_pairs).unwrap();
    assert_eq!(sign_hom.kernel(), a4);
    let composed = hom.compose(&sign_hom).unwrap();
    assert_eq!(composed.kernel(), pre_a4);

    // Invalid homomorphism: map (0 1 2) in Sym(3) to (0 1) in Sym(2) (order 3 -> order 2!).
    let bad = HomBsgs::from_pairs(
        3,
        2,
        &[(
            perm_from_cycles(3, &[&[0, 1, 2]]),
            perm_from_cycles(2, &[&[0, 1]]),
        )],
    );
    assert_eq!(bad.unwrap_err(), PermError::InvalidHomomorphism);

    // restriction_to_invariant_subset: ker acts on block 0 = [0, 1, 2] as Sym(3).
    let res_hom = HomBsgs::restriction_to_invariant_subset(&ker, &[0, 1, 2]).unwrap();
    assert_eq!(res_hom.image(), PermGroup::symmetric(3));
    assert_eq!(res_hom.kernel().order(), BigUint::from(6u32.pow(3)));
}

#[test]
fn setwise_stabilizer_via_giant_matches_predicate_on_s7_and_a8() {
    // 1. Identity hom on Sym(7), k = 3: T = {1, 3, 5}.
    let s7 = PermGroup::symmetric(7);
    let id_s7 = HomBsgs::from_action(&s7, 7, |g| Ok(g.clone())).unwrap();
    for t in [
        vec![],
        vec![2],
        vec![0, 6],
        vec![1, 3, 5],
        vec![0, 1, 2, 3, 4],
        vec![0, 1, 2, 3, 4, 5, 6],
    ] {
        let fast = id_s7.setwise_stabilizer_via_giant(&t).unwrap();
        let (pred, _) = subgroup_by_predicate(&s7, |p| t.iter().all(|&x| t.contains(&p.apply(x))));
        assert_eq!(fast, pred, "Sym(7) mismatch for T={t:?}");
    }

    // 2. Identity hom on Alt(8), k = 3: T = {0, 2, 5} (plus edge sizes 0, 1, 2, 6, 7, 8).
    let a8 = PermGroup::alternating(8);
    let id_a8 = HomBsgs::from_action(&a8, 8, |g| Ok(g.clone())).unwrap();
    for t in [
        vec![],
        vec![4],
        vec![1, 6],
        vec![0, 2, 5],
        vec![0, 1, 2, 3, 4, 5],
        vec![0, 1, 2, 3, 4, 5, 6],
        vec![0, 1, 2, 3, 4, 5, 6, 7],
    ] {
        let fast = id_a8.setwise_stabilizer_via_giant(&t).unwrap();
        let (pred, _) = subgroup_by_predicate(&a8, |p| t.iter().all(|&x| t.contains(&p.apply(x))));
        assert_eq!(fast, pred, "Alt(8) mismatch for T={t:?}");
    }

    // 3. Non-trivial kernel: Sym(2) wr Alt(6) acting on 6 blocks of size 2, T = {0, 2, 4}.
    // Build generators: swap (0 1) in block 0, plus Alt(6) on blocks.
    let n = 12;
    let mut gens = vec![perm_from_cycles(n, &[&[0, 1]])];
    let alt6 = PermGroup::alternating(6);
    for a in alt6.generators() {
        let mut imgs = vec![0 as Point; n];
        for blk in 0..6 {
            let dst = a.apply(blk as Point) as usize;
            imgs[2 * blk] = (2 * dst) as Point;
            imgs[2 * blk + 1] = (2 * dst + 1) as Point;
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }
    let w = PermGroup::new(n, gens).unwrap();
    let sys = minimal_block_system(&w).unwrap();
    let hom = sys.action_hom(&w).unwrap();
    assert_eq!(hom.image(), alt6);
    assert!(is_giant(&hom.image()));
    assert!(!is_symmetric(&hom.image()));

    let t = [0, 2, 4];
    let fast = hom.setwise_stabilizer_via_giant(&t).unwrap();
    let (pred, _) = subgroup_by_predicate(&w, |p| {
        let img = hom.apply(p).unwrap();
        t.iter().all(|&x| t.contains(&img.apply(x)))
    });
    assert_eq!(fast, pred);
    // Expected order: 2^6 * (3!*3!/2) = 64 * 18 = 1152.
    assert_eq!(fast.order(), BigUint::from(1152u32));
}

#[test]
fn block_tower_three_level_wreath_and_rho_decrease() {
    // Sym(3) wr Sym(4) wr Sym(2) on 24 points.
    let g = wreath_3level(3, 4, 2);
    // Expected order: ((6^4 * 24)^2) * 2 = 31104^2 * 2 = 1,934,917,632.
    let expected_order = BigUint::from(31_104u64).pow(2) * BigUint::from(2u32);
    assert_eq!(g.order(), expected_order);

    let mut tower = BlockTower::trivial_on_domain(24);
    let rho0 = tower.rho(); // single gap r = 24 -> 2*4 - 1 = 7.
    assert_eq!(rho0, 7);

    // Refine to primitive top: should discover 2 blocks of size 12!
    let hom_top = tower.refine_to_primitive_top(&g).unwrap();
    assert_eq!(tower.active_system().num_blocks(), 2);
    assert_eq!(tower.active_system().block_size(), 12);
    assert_eq!(hom_top.image(), PermGroup::symmetric(2));
    let rho1 = tower.rho(); // 24 -> 2 -> 1: r = 12 (5) + r = 2 (1) = 6 < 7!
    assert_eq!(rho1, 6);
    assert!(rho1 < rho0);

    // Insert intermediate block system of 8 blocks of size 3: 24 -> 8 -> 2 -> 1.
    let blocks8: Vec<Vec<Point>> = (0..8)
        .map(|b| (0..3).map(|k| (3 * b + k) as Point).collect())
        .collect();
    let sys8 = BlockSystem::from_blocks(24, blocks8).unwrap();
    tower.insert_intermediate_or_top(sys8).unwrap();
    let rho2 = tower.rho(); // 24->8 (r=3 -> 1) + 8->2 (r=4 -> 3) + 2->1 (r=2 -> 1) = 5 < 6!
    assert_eq!(rho2, 5);
    assert!(rho2 < rho1);

    // Pass to kernel N of top action (fixes each 12-block) and restrict to first orbit [0..12).
    let ker = hom_top.kernel();
    let ker_orbits = ker.orbits();
    assert_eq!(ker_orbits.len(), 2);
    assert_eq!(ker_orbits[0].len(), 12);

    let mut sub_tower = tower.restrict_to_orbit(&ker_orbits[0]).unwrap();
    // Levels collapse from [24, 8, 2, 1] to [12, 4, 1]!
    let sizes: Vec<usize> = sub_tower
        .levels()
        .iter()
        .map(BlockSystem::num_blocks)
        .collect();
    assert_eq!(sizes, vec![12, 4, 1]);
    let rho_sub = sub_tower.rho(); // 12->4 (r=3 -> 1) + 4->1 (r=4 -> 3) = 4 < 5!
    assert_eq!(rho_sub, 4);
    assert!(rho_sub < rho2);

    // Refine sub_tower with ker: active system (4 blocks of 3) is ALREADY primitive (Sym(4))!
    let hom_mid = sub_tower.refine_to_primitive_top(&ker).unwrap();
    assert_eq!(hom_mid.image(), PermGroup::symmetric(4));
    assert_eq!(sub_tower.levels().len(), 3);

    // Restrict to orbit of middle kernel (size 3): collapses to [3, 1], primitive Sym(3)!
    let ker_mid = hom_mid.kernel();
    let orb0 = ker_mid.orbit_of(0).unwrap();
    assert_eq!(orb0.len(), 3);
    let mut leaf_tower = sub_tower.restrict_to_orbit(&orb0).unwrap();
    assert_eq!(
        leaf_tower
            .levels()
            .iter()
            .map(BlockSystem::num_blocks)
            .collect::<Vec<_>>(),
        vec![3, 1]
    );
    assert_eq!(leaf_tower.rho(), 1);
    let hom_leaf = leaf_tower.refine_to_primitive_top(&ker_mid).unwrap();
    assert_eq!(hom_leaf.image(), PermGroup::symmetric(3));
}

#[test]
fn all_minimal_coarsenings_c6_and_v4() {
    // C_6 has 2 minimal block systems: 2 blocks of 3, and 3 blocks of 2.
    let c6 = PermGroup::new(6, vec![perm_from_cycles(6, &[&[0, 1, 2, 3, 4, 5]])]).unwrap();
    let systems_c6 = all_minimal_coarsenings(&c6).unwrap();
    assert_eq!(systems_c6.len(), 2);
    let counts: BTreeSet<usize> = systems_c6.iter().map(BlockSystem::num_blocks).collect();
    assert_eq!(counts, BTreeSet::from([2, 3]));

    // Regular V_4 on 4 points has 3 minimal block systems (all 3 pairings into 2 blocks of 2).
    let v4 = PermGroup::new(
        4,
        vec![
            perm_from_cycles(4, &[&[0, 1], &[2, 3]]),
            perm_from_cycles(4, &[&[0, 2], &[1, 3]]),
        ],
    )
    .unwrap();
    let systems_v4 = all_minimal_coarsenings(&v4).unwrap();
    assert_eq!(systems_v4.len(), 3);
    for sys in &systems_v4 {
        assert_eq!(sys.num_blocks(), 2);
        assert_eq!(sys.block_size(), 2);
    }
}

fn arb_perm(n: usize) -> impl Strategy<Value = Perm> {
    Just((0..n).map(|i| i as Point).collect::<Vec<_>>())
        .prop_shuffle()
        .prop_map(|imgs| Perm::try_from_images(imgs).unwrap())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// `[SW19 Lemma 9.1]` `canonical_generators` is completely invariant under scrambled
    /// generating sets (random Nielsen moves, inversions, conjugations, redundant words),
    /// and regenerates the exact same group.
    #[test]
    fn prop_canonical_generators_invariant_under_nielsen_moves(
        n in 2usize..=7,
        seed_gens in prop::collection::vec(0usize..100, 1..=4),
        moves in prop::collection::vec((0usize..4, 0usize..4, 0usize..4), 4..=12),
    ) {
        // Generate `seed_gens.len()` deterministic permutations of degree n from random indices.
        let mut gens = Vec::new();
        for (idx, s) in seed_gens.iter().enumerate() {
            let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
            let mut state = (*s as u64).wrapping_mul(6364136223846793005).wrapping_add(idx as u64 + 1);
            for i in (1..n).rev() {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let j = ((state >> 33) as usize) % (i + 1);
                imgs.swap(i, j);
            }
            gens.push(Perm::try_from_images(imgs).unwrap());
        }
        let g = PermGroup::new(n, gens.clone()).unwrap();

        // Build a wildly scrambled generating set S' of the exact same group via Nielsen moves
        // (invert, multiply g_i <- g_i * g_j for i != j, swap order) plus redundant words.
        let mut scrambled = gens;
        for (op, a, b) in moves {
            if scrambled.is_empty() {
                break;
            }
            let len = scrambled.len();
            let i = a % len;
            let j = b % len;
            match op {
                0 => {
                    scrambled[i] = scrambled[i].inverse();
                }
                1 if i != j => {
                    let prod = scrambled[i].compose(&scrambled[j]);
                    scrambled[i] = prod;
                }
                2 if i != j => {
                    let prod = scrambled[j].compose(&scrambled[i]);
                    scrambled[i] = prod;
                }
                _ => {
                    scrambled.swap(i, j);
                }
            }
        }
        // Append redundant words (still inside G!).
        if !scrambled.is_empty() {
            let w1 = scrambled[0].compose(&scrambled[scrambled.len() - 1]);
            let w2 = scrambled[0].pow(2);
            scrambled.push(w1);
            scrambled.push(w2);
        }
        let g_scrambled = PermGroup::new(n, scrambled).unwrap();
        prop_assert_eq!(&g, &g_scrambled);

        let canon1 = canonical_generators(&g);
        let canon2 = canonical_generators(&g_scrambled);
        prop_assert_eq!(&canon1, &canon2);

        // Canonical generators regenerate G exactly.
        let regen = PermGroup::new(n, canon1).unwrap();
        prop_assert_eq!(&regen, &g);
    }

    /// `[SW19 Lemma 9.1]` `lex_min_in_right_coset` and `lex_min_in_left_coset` match
    /// brute-force minimum over all elements of the coset.
    #[test]
    fn prop_lex_min_coset_matches_brute_force(
        (g1, g2, sigma) in (arb_perm(5), arb_perm(5), arb_perm(5)),
    ) {
        let h = PermGroup::new(5, vec![g1, g2]).unwrap();
        let rc = RightCoset::new(h.clone(), sigma.clone()).unwrap();
        let fast_right = lex_min_in_right_coset(&rc);
        let brute_right = rc.elements().into_iter().min().unwrap();
        prop_assert_eq!(fast_right, brute_right);

        let lc = LeftCoset::new(sigma, h).unwrap();
        let fast_left = lex_min_in_left_coset(&lc);
        let brute_left = lc.elements().into_iter().min().unwrap();
        prop_assert_eq!(fast_left, brute_left);
    }
}

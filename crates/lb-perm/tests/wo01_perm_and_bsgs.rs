// SPDX-License-Identifier: MIT OR Apache-2.0
//! Comprehensive unit, golden, and property tests for `WO-01` (`lb-perm`).

use std::collections::BTreeSet;

use lb_perm::{
    orbit_of, orbits, schreier_sims_with_base, Perm, PermError, PermGroup, Point, SchreierTree,
};
use num_bigint::BigUint;
use proptest::prelude::*;

fn factorial(n: usize) -> BigUint {
    (1..=n).fold(BigUint::from(1u32), |acc, k| acc * BigUint::from(k))
}

/// Converts 1-indexed cycles (as written in GAP/ATLAS) to 0-indexed `Perm`.
fn perm_from_1based_cycles(degree: usize, cycles: &[&[u32]]) -> Perm {
    let zero_based: Vec<Vec<Point>> = cycles
        .iter()
        .map(|cyc| cyc.iter().map(|&x| x - 1).collect())
        .collect();
    Perm::from_cycles(degree, &zero_based).expect("valid 1-based cycles")
}

#[test]
fn perm_validation_and_basic_algebra() {
    assert_eq!(
        Perm::try_from_images(vec![0, 2]),
        Err(PermError::PointOutOfBounds {
            point: 2,
            degree: 2
        })
    );
    assert_eq!(
        Perm::try_from_images(vec![1, 1, 0]),
        Err(PermError::DuplicateImage {
            point: 1,
            degree: 3
        })
    );
    assert_eq!(
        Perm::from_cycles(4, &[vec![0, 1], vec![1, 2]]),
        Err(PermError::DuplicateCyclePoint { point: 1 })
    );

    // Right action: (0 1 2) followed by (1 2):
    // 0 -> 1 -> 2, 1 -> 2 -> 1, 2 -> 0 -> 0 => (0 2)
    let a = Perm::from_cycles(3, &[vec![0, 1, 2]]).unwrap();
    let b = Perm::from_cycles(3, &[vec![1, 2]]).unwrap();
    let ab = &a * &b;
    assert_eq!(ab.apply(0), 2);
    assert_eq!(ab.apply(1), 1);
    assert_eq!(ab.apply(2), 0);
    assert_eq!(ab, Perm::transposition(3, 0, 2).unwrap());
    assert_eq!(ab.to_string(), "(0 2)");
    assert_eq!(Perm::identity(3).to_string(), "()");

    // Conjugation: g^s = s^{-1} * g * s satisfies (x^s)^{g^s} = (x^g)^s.
    let conj = a.conjugate_by(&b);
    assert_eq!(conj, b.inverse() * a.clone() * b.clone());
    for x in 0..3 {
        assert_eq!(conj.apply(b.apply(x)), b.apply(a.apply(x)));
    }

    // Powers including negative exponents and order.
    assert_eq!(a.order(), BigUint::from(3u32));
    assert_eq!(a.pow(0), Perm::identity(3));
    assert_eq!(a.pow(3), Perm::identity(3));
    assert_eq!(a.pow(-1), a.inverse());
    assert_eq!(a.pow(-2), a);

    // Subset & tuple actions.
    assert_eq!(a.apply_subset(&[0, 2]), vec![0, 1]);
    assert_eq!(a.apply_tuple(&[0, 2]), vec![1, 0]);
}

#[test]
fn degree_zero_one_and_extreme_exponents() {
    let id0 = Perm::identity(0);
    assert!(id0.is_identity());
    assert!(id0.is_even());
    assert_eq!(id0.order(), BigUint::from(1u32));
    assert_eq!(id0.smallest_moved_point(), None);
    let g0 = PermGroup::trivial(0);
    assert_eq!(g0.order(), BigUint::from(1u32));
    assert!(!g0.is_transitive());
    assert_eq!(g0.transitivity_degree(), 0);
    assert!(g0.contains(&id0));

    let g1 = PermGroup::symmetric(1);
    assert_eq!(g1.order(), BigUint::from(1u32));
    assert!(g1.is_transitive());
    assert_eq!(g1.transitivity_degree(), 1);

    // i64::MIN power on a 2-cycle must not overflow and must give identity (even exponent).
    let swap = Perm::transposition(4, 1, 3).unwrap();
    assert_eq!(swap.pow(i64::MIN), Perm::identity(4));
    assert_eq!(swap.pow(i64::MIN + 1), swap);

    // Duplicate points in pointwise_stabilizer are deduplicated cleanly.
    let s4 = PermGroup::symmetric(4);
    assert_eq!(
        s4.pointwise_stabilizer(&[2, 2, 0, 2]).unwrap().order(),
        BigUint::from(2u32)
    );
}

#[test]
fn symmetric_and_alternating_orders_and_transitivity() {
    for n in 1..=10 {
        let sym = PermGroup::symmetric(n);
        assert_eq!(sym.order(), factorial(n), "Sym({n}) order mismatch");
        assert!(sym.is_transitive());
        assert_eq!(sym.transitivity_degree(), n, "Sym({n}) transitivity");
    }

    for n in 3..=10 {
        let alt = PermGroup::alternating(n);
        assert_eq!(
            alt.order(),
            factorial(n) / BigUint::from(2u32),
            "Alt({n}) order mismatch"
        );
        assert!(alt.is_transitive());
        assert_eq!(alt.transitivity_degree(), n - 2, "Alt({n}) transitivity");
    }
}

#[test]
fn classical_small_groups_cyclic_dihedral_klein_psl27() {
    // Cyclic C_7
    let c7 = PermGroup::new(
        7,
        vec![Perm::from_cycles(7, &[vec![0, 1, 2, 3, 4, 5, 6]]).unwrap()],
    )
    .unwrap();
    assert_eq!(c7.order(), BigUint::from(7u32));
    assert_eq!(c7.transitivity_degree(), 1);

    // Dihedral D_12 (order 12 on 6 vertices)
    let rot = Perm::from_cycles(6, &[vec![0, 1, 2, 3, 4, 5]]).unwrap();
    let refl = Perm::from_cycles(6, &[vec![1, 5], vec![2, 4]]).unwrap();
    let d12 = PermGroup::new(6, vec![rot, refl]).unwrap();
    assert_eq!(d12.order(), BigUint::from(12u32));
    assert_eq!(d12.transitivity_degree(), 1);

    // Klein V_4 on 4 points
    let v4 = PermGroup::new(
        4,
        vec![
            Perm::from_cycles(4, &[vec![0, 1], vec![2, 3]]).unwrap(),
            Perm::from_cycles(4, &[vec![0, 2], vec![1, 3]]).unwrap(),
        ],
    )
    .unwrap();
    assert_eq!(v4.order(), BigUint::from(4u32));
    assert_eq!(v4.orbits(), vec![vec![0, 1, 2, 3]]);

    // PSL(2, 7) on P^1(F_7) = {0..6, 7=inf}: order 168, 2-transitive.
    let t = Perm::from_cycles(8, &[vec![0, 1, 2, 3, 4, 5, 6]]).unwrap(); // x -> x + 1 mod 7
    let s = Perm::from_cycles(8, &[vec![0, 7], vec![1, 6], vec![2, 3], vec![4, 5]]).unwrap(); // x -> -1/x
    let psl27 = PermGroup::new(8, vec![t, s]).unwrap();
    assert_eq!(psl27.order(), BigUint::from(168u32));
    assert!(psl27.is_transitive());
    assert_eq!(psl27.transitivity_degree(), 2);

    // Point stabilizer of PSL(2, 7) has order 168 / 8 = 21.
    let stab7 = psl27.pointwise_stabilizer(&[7]).unwrap();
    assert_eq!(stab7.order(), BigUint::from(21u32));
    assert_eq!(stab7.orbits(), vec![vec![0, 1, 2, 3, 4, 5, 6], vec![7]]);
}

#[test]
fn mathieu_groups_m11_m12_m24_orders_and_transitivity() {
    // M_11 (degree 11, order 7,920, sharply 4-transitive)
    let m11_a = perm_from_1based_cycles(11, &[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]);
    let m11_b = perm_from_1based_cycles(11, &[&[3, 7, 11, 8], &[4, 10, 5, 6]]);
    let m11 = PermGroup::new(11, vec![m11_a, m11_b]).unwrap();
    assert_eq!(m11.order(), BigUint::from(7_920u32));
    assert_eq!(m11.transitivity_degree(), 4);

    // M_12 (degree 12, order 95,040, sharply 5-transitive)
    let m12_a = perm_from_1based_cycles(12, &[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]);
    let m12_b = perm_from_1based_cycles(12, &[&[3, 7, 11, 8], &[4, 10, 5, 6]]);
    let m12_c = perm_from_1based_cycles(
        12,
        &[&[1, 12], &[2, 11], &[3, 6], &[4, 8], &[5, 9], &[7, 10]],
    );
    let m12 = PermGroup::new(12, vec![m12_a, m12_b, m12_c]).unwrap();
    assert_eq!(m12.order(), BigUint::from(95_040u32));
    assert_eq!(m12.transitivity_degree(), 5);

    // M_24 (degree 24, order 244,823,040, 5-transitive) — 3-generator presentation
    let m24_a = perm_from_1based_cycles(
        24,
        &[&[
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
        ]],
    );
    let m24_b = perm_from_1based_cycles(
        24,
        &[
            &[3, 17, 10, 7, 9],
            &[4, 13, 14, 19, 5],
            &[8, 18, 11, 12, 23],
            &[15, 20, 22, 21, 16],
        ],
    );
    let m24_c = perm_from_1based_cycles(
        24,
        &[
            &[1, 24],
            &[2, 23],
            &[3, 12],
            &[4, 16],
            &[5, 18],
            &[6, 10],
            &[7, 20],
            &[8, 14],
            &[9, 21],
            &[11, 17],
            &[13, 22],
            &[15, 19],
        ],
    );
    let m24 = PermGroup::new(24, vec![m24_a, m24_b, m24_c]).unwrap();
    assert_eq!(m24.order(), BigUint::from(244_823_040u64));
    assert_eq!(m24.transitivity_degree(), 5);

    // M_24 2-generator presentation (must yield identical order and transitivity)
    let m24_2a = perm_from_1based_cycles(
        24,
        &[
            &[1, 16, 8, 23, 13, 14, 5],
            &[2, 7, 11, 19, 20, 24, 12],
            &[3, 4, 17, 9, 22, 21, 15],
        ],
    );
    let m24_2b = perm_from_1based_cycles(
        24,
        &[
            &[1, 24],
            &[2, 21],
            &[3, 10],
            &[4, 22],
            &[5, 9],
            &[6, 23],
            &[7, 8],
            &[11, 18],
            &[12, 20],
            &[13, 14],
            &[15, 19],
            &[16, 17],
        ],
    );
    let m24_two_gen = PermGroup::new(24, vec![m24_2a, m24_2b]).unwrap();
    assert_eq!(m24_two_gen.order(), BigUint::from(244_823_040u64));
    assert_eq!(m24_two_gen.transitivity_degree(), 5);
}

#[test]
fn wreath_product_s4_wr_s3_imprimitive_and_product_action() {
    // Expected order: |Sym(4)|^3 * |Sym(3)| = 24^3 * 6 = 82,944.
    let expected = BigUint::from(82_944u64);

    // 1. Imprimitive action on 3 blocks of size 4 (degree 12):
    // Sym(4) acting on block 0 = {0, 1, 2, 3}, plus Sym(3) permuting blocks {0..3}, {4..7}, {8..11}.
    let b0_swap = Perm::transposition(12, 0, 1).unwrap();
    let b0_cyc = Perm::from_cycles(12, &[vec![0, 1, 2, 3]]).unwrap();
    let swap_blocks_01 =
        Perm::from_cycles(12, &[vec![0, 4], vec![1, 5], vec![2, 6], vec![3, 7]]).unwrap();
    let cyc_blocks_012 = Perm::from_cycles(
        12,
        &[vec![0, 4, 8], vec![1, 5, 9], vec![2, 6, 10], vec![3, 7, 11]],
    )
    .unwrap();
    let wreath_imprim =
        PermGroup::new(12, vec![b0_swap, b0_cyc, swap_blocks_01, cyc_blocks_012]).unwrap();
    assert_eq!(wreath_imprim.order(), expected);
    assert!(wreath_imprim.is_transitive());
    assert_eq!(wreath_imprim.transitivity_degree(), 1);

    // 2. Product action on {0,1,2,3}^3 (degree 64):
    // Point index = a*16 + b*4 + c.
    let lift_coord0 = |f: fn(usize) -> usize| -> Perm {
        let mut imgs = Vec::with_capacity(64);
        for a in 0..4 {
            for b in 0..4 {
                for c in 0..4 {
                    imgs.push((f(a) * 16 + b * 4 + c) as Point);
                }
            }
        }
        Perm::try_from_images(imgs).unwrap()
    };
    let g_swap0 = lift_coord0(|a| match a {
        0 => 1,
        1 => 0,
        _ => a,
    });
    let g_cyc0 = lift_coord0(|a| (a + 1) % 4);
    let swap_coords_01 = {
        let mut imgs = Vec::with_capacity(64);
        for a in 0..4 {
            for b in 0..4 {
                for c in 0..4 {
                    imgs.push((b * 16 + a * 4 + c) as Point);
                }
            }
        }
        Perm::try_from_images(imgs).unwrap()
    };
    let cyc_coords_012 = {
        let mut imgs = Vec::with_capacity(64);
        for a in 0..4 {
            for b in 0..4 {
                for c in 0..4 {
                    imgs.push((b * 16 + c * 4 + a) as Point);
                }
            }
        }
        Perm::try_from_images(imgs).unwrap()
    };
    let wreath_prod =
        PermGroup::new(64, vec![g_swap0, g_cyc0, swap_coords_01, cyc_coords_012]).unwrap();
    assert_eq!(wreath_prod.order(), expected);
    assert!(wreath_prod.is_transitive());
    assert_eq!(wreath_prod.transitivity_degree(), 1);
}

#[test]
fn schreier_tree_and_factorization_invariants() {
    let g = PermGroup::alternating(6);
    let tree = g.schreier_tree(2).unwrap();
    assert_eq!(tree.len(), 6);
    assert_eq!(tree.orbit(), &[0, 1, 2, 3, 4, 5]);
    for y in 0..6 {
        let u = tree.transversal_for(y).unwrap();
        assert_eq!(u.apply(2), y);
        assert!(g.contains(u));
    }

    // Check orbits / orbit_of on an intransitive group.
    let intrans = PermGroup::new(
        6,
        vec![
            Perm::from_cycles(6, &[vec![0, 2, 4]]).unwrap(),
            Perm::transposition(6, 1, 5).unwrap(),
        ],
    )
    .unwrap();
    assert_eq!(intrans.orbits(), vec![vec![0, 2, 4], vec![1, 5], vec![3]]);
    assert_eq!(orbit_of(6, intrans.generators(), 4).unwrap(), vec![0, 2, 4]);
    assert_eq!(orbits(6, intrans.generators()).unwrap(), intrans.orbits());
    assert_eq!(
        SchreierTree::build(6, intrans.generators(), 3)
            .unwrap()
            .len(),
        1
    );

    // Check BSGS factorization reconstructs g = h_{L-1} ... h_1 h_0.
    let bsgs = schreier_sims_with_base(6, g.generators(), &[4, 1]).unwrap();
    for elem in bsgs.elements() {
        let factors = bsgs.factorize(&elem).expect("element must factorize");
        let mut recon = Perm::identity(6);
        for h in factors.iter().rev() {
            recon = recon.compose(h);
        }
        assert_eq!(recon, elem);
    }
}

fn arb_perm(n: usize) -> impl Strategy<Value = Perm> {
    Just((0..n as Point).collect::<Vec<_>>())
        .prop_shuffle()
        .prop_map(|v| Perm::try_from_images(v).unwrap())
}

proptest! {
    #[test]
    fn prop_perm_group_axioms(
        n in 1usize..=9,
        (a, b, c) in (1usize..=9).prop_flat_map(|n| (arb_perm(n), arb_perm(n), arb_perm(n)))
    ) {
        let _ = n;
        let deg = a.degree();
        let id = Perm::identity(deg);

        // Associativity & identity
        prop_assert_eq!((&a * &b) * &c, &a * (&b * &c));
        prop_assert_eq!(&a * &id, a.clone());
        prop_assert_eq!(&id * &a, a.clone());

        // Inverse
        prop_assert_eq!(&a * a.inverse(), id.clone());
        prop_assert_eq!(a.inverse() * &a, id);

        // Parity homomorphism
        prop_assert_eq!((&a * &b).sign(), a.sign() * b.sign());

        // Cycle roundtrip
        let reconstructed = Perm::from_cycles(deg, &a.cycles()).unwrap();
        prop_assert_eq!(reconstructed, a.clone());

        // Conjugation law
        let conj = a.conjugate_by(&b);
        for x in 0..deg as Point {
            prop_assert_eq!(conj.apply(b.apply(x)), b.apply(a.apply(x)));
        }
    }

    #[test]
    fn prop_orbit_stabilizer_and_exhaustive_membership(
        (deg, gens) in (2usize..=6).prop_flat_map(|n| (Just(n), proptest::collection::vec(arb_perm(n), 0..=3))),
        pt_idx in 0usize..6,
        word_steps in proptest::collection::vec((0usize..3, any::<bool>()), 0..8),
    ) {
        let g = PermGroup::new(deg, gens.clone()).unwrap();
        let pt = (pt_idx % deg) as Point;

        // Orbit-stabilizer theorem: |G| = |pt^G| * |G_pt|.
        let orb = g.orbit_of(pt).unwrap();
        let stab = g.pointwise_stabilizer(&[pt]).unwrap();
        prop_assert_eq!(g.order(), BigUint::from(orb.len()) * stab.order());

        // Every stabilizer generator fixes pt and belongs to G.
        for s in stab.generators() {
            prop_assert_eq!(s.apply(pt), pt);
            prop_assert!(g.contains(s));
        }

        // Every random word in generators sifts to true.
        if !gens.is_empty() {
            let mut w = Perm::identity(deg);
            for (idx, inv) in word_steps {
                let gen = &gens[idx % gens.len()];
                w = if inv { w * gen.inverse() } else { w * gen };
            }
            prop_assert!(g.contains(&w));
        }

        // Exhaustive check against all elements of Sym(deg) for deg <= 6 (n! <= 720).
        let all_sym = PermGroup::symmetric(deg).elements();
        let mut count = 0usize;
        for p in &all_sym {
            if g.contains(p) {
                count += 1;
            }
        }
        prop_assert_eq!(BigUint::from(count), g.order());

        // Also verify g.elements() are all distinct and match order.
        let elems: BTreeSet<Perm> = g.elements().into_iter().collect();
        prop_assert_eq!(BigUint::from(elems.len()), g.order());
    }
}

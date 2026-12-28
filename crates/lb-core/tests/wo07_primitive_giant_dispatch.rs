// SPDX-License-Identifier: MIT OR Apache-2.0
//! Integration tests for `WO-07`: alignment & parity utilities (`align.rs`),
//! Primitive Giant solver (`giant_primitive.rs`: `k = 1`, twins pullback, `k >= 2` relational
//! descent), unified structure reductions (`reduction.rs`: alpha-coloring, colored partition,
//! and Johnson scheme), and the top-level Luks–Babai dispatcher (`dispatch.rs`).

use std::collections::BTreeSet;

use lb_comb::{build_johnson_scheme, ColoredPartition, Rational};
use lb_core::{
    align_colored_partitions_in_alt, align_colorings_in_alt, align_johnson_schemes_in_alt,
    align_subsets_in_alt, align_tuples_in_alt, luks_string_isomorphism, reduce_from_soj_candidates,
    string_automorphisms, string_isomorphism, Ctx, Params, Str,
};
use lb_perm::{
    alt_k_subsets, induce_k_subset_perm, k_subset_list, sym_k_subsets, BlockTower, HomBsgs, Perm,
    PermGroup, Point,
};
use num_bigint::BigUint;

fn force_giant_params(threshold: usize) -> Params {
    Params {
        brute_force_order: 24,
        giant_threshold: Some(threshold),
        force_cameron_test: true,
        max_steps: None,
        record_branches: true,
    }
}

/// Builds a string on $\binom{[m]}{2}$ encoding an undirected graph on `0..m`.
fn graph_string_on_pairs(m: usize, adj: impl Fn(usize, usize) -> bool) -> Str {
    let subs = k_subset_list(m, 2);
    let syms: Vec<u32> = subs
        .iter()
        .map(|s| u32::from(adj(s[0] as usize, s[1] as usize)))
        .collect();
    Str::new(syms)
}

#[test]
fn alignment_utilities_parity_and_stabilizers() {
    // 1. Subset alignment in Alt(m).
    let tau = align_subsets_in_alt(7, &[0, 2, 5], &[1, 3, 6]).unwrap();
    assert!(tau.is_even());
    let mut mapped: Vec<u32> = [1u32, 3, 6].iter().map(|&v| tau.apply(v)).collect();
    mapped.sort_unstable();
    assert_eq!(mapped, vec![0, 2, 5]);
    // Odd-only m = 2 obstruction: mapping {0} -> {1} requires (0 1), which is odd!
    assert!(align_subsets_in_alt(2, &[1], &[0]).is_none());

    // 2. Tuple alignment in Alt(m) with repeated entries.
    let tup_x = [3u32, 1, 3];
    let tup_y = [5u32, 0, 5];
    let tau_t = align_tuples_in_alt(7, &tup_x, &tup_y).unwrap();
    assert!(tau_t.is_even());
    for (&vx, &vy) in tup_x.iter().zip(tup_y.iter()) {
        assert_eq!(tau_t.apply(vy), vx);
    }
    assert!(align_tuples_in_alt(7, &[0, 0], &[0, 1]).is_none());

    // 3. Coloring alignment: all-distinct colors reject odd shift, accept even shift.
    let distinct_x = vec![0, 1, 2, 3, 4, 5];
    let odd_swap = Perm::transposition(6, 0, 1).unwrap();
    let distinct_y_odd: Vec<u32> = (0..6)
        .map(|i| distinct_x[odd_swap.apply(i) as usize])
        .collect();
    assert!(align_colorings_in_alt(6, &distinct_x, &distinct_y_odd, &[]).is_none());
    let even_3 = Perm::from_cycles(6, &[vec![0, 1, 2]]).unwrap();
    let distinct_y_even: Vec<u32> = (0..6)
        .map(|i| distinct_x[even_3.apply(i) as usize])
        .collect();
    let (tau_c, aut_gens) = align_colorings_in_alt(6, &distinct_x, &distinct_y_even, &[]).unwrap();
    assert!(tau_c.is_even());
    assert!(aut_gens.is_empty());

    // 4. Colored partition alignment: 3 blocks of size 2 on 6 points => |Aut_Sym| = 2^3 * 3! = 48,
    //    so |Aut_Alt| = 24!
    let px =
        ColoredPartition::from_monochromatic_parts(6, vec![vec![0, 1], vec![2, 3], vec![4, 5]])
            .unwrap();
    let shift = Perm::from_cycles(6, &[vec![0, 2, 5, 1, 4, 3]]).unwrap();
    let py = px.relabel(&shift).unwrap();
    let (tau_p, gens_p) = align_colored_partitions_in_alt(6, &px, &py, &[]).unwrap();
    assert!(tau_p.is_even());
    assert_eq!(py.relabel(&tau_p).unwrap(), px);
    let aut_p = PermGroup::new(6, gens_p).unwrap();
    assert_eq!(aut_p.order(), BigUint::from(24u32));

    // 5. Johnson scheme alignment on full J(5, 2) (10 points): transposition on [5] swaps 3 pairs
    //    (odd on 10 points!), so Aut_{Alt(10)}(J(5, 2)) has order 5!/2 = 60, and even vs odd shifts
    //    both align into Alt(10) because Sym_5^(2) contains odd permutations!
    let j52 = build_johnson_scheme(5, 2);
    let emb_x = lb_comb::identify_johnson_scheme(&j52).unwrap();
    let sub_all: Vec<u32> = (0..10).collect();
    let vcol_all = vec![0u32; 10];
    let (tau_j, gens_j) = align_johnson_schemes_in_alt(
        10,
        &sub_all,
        &emb_x,
        &sub_all,
        &emb_x,
        &vcol_all,
        &vcol_all,
        &[],
    )
    .unwrap();
    assert!(tau_j.is_even());
    let aut_j = PermGroup::new(10, gens_j).unwrap();
    assert_eq!(aut_j.order(), BigUint::from(60u32));
}

#[test]
fn primitive_giant_k1_even_and_odd_parity() {
    let alt8 = PermGroup::alternating(8);
    let sym8 = PermGroup::symmetric(8);

    // 1. All-distinct string on 8 points: even shift succeeds under Alt_8, odd shift returns None!
    let x_dist = Str::new(vec![10, 20, 30, 40, 50, 60, 70, 80]);
    let even_p = Perm::from_cycles(8, &[vec![0, 1, 2], vec![3, 4, 5, 6, 7]]).unwrap();
    let odd_p = Perm::from_cycles(8, &[vec![0, 1], vec![2, 3, 4]]).unwrap();
    assert!(even_p.is_even() && !odd_p.is_even());

    let y_even = x_dist.apply(&even_p).unwrap();
    let y_odd = x_dist.apply(&odd_p).unwrap();

    let mut ctx_e = Ctx::new(force_giant_params(5));
    let res_e = string_isomorphism(&alt8, &x_dist, &y_even, &mut ctx_e)
        .unwrap()
        .expect("even shift must be isomorphic under Alt_8");
    assert!(ctx_e.stats.hit_branches.contains("giant.prim_k1"));
    assert_eq!(res_e.group().order(), BigUint::from(1u32));
    assert_eq!(res_e.rep(), &even_p);

    let mut ctx_o = Ctx::new(force_giant_params(5));
    assert!(
        string_isomorphism(&alt8, &x_dist, &y_odd, &mut ctx_o)
            .unwrap()
            .is_none(),
        "odd-only bijection must return None under Alt_8"
    );
    assert!(ctx_o.stats.hit_branches.contains("giant.prim_k1"));

    // Same odd shift under Sym_8 MUST succeed!
    let mut ctx_s = Ctx::new(force_giant_params(5));
    let res_s = string_isomorphism(&sym8, &x_dist, &y_odd, &mut ctx_s)
        .unwrap()
        .expect("odd shift must succeed under Sym_8");
    assert_eq!(res_s.group().order(), BigUint::from(1u32));
    assert_eq!(res_s.rep(), &odd_p);

    // 2. Repeated symbols on Alt_7: cross-check exact coset against Luks SI!
    let alt7 = PermGroup::alternating(7);
    let x_rep = Str::new(vec![0, 0, 0, 1, 1, 2, 2]);
    let shift7 = Perm::from_cycles(7, &[vec![0, 3, 6, 2, 5]]).unwrap();
    let y_rep = x_rep.apply(&shift7).unwrap();

    let mut ctx_b = Ctx::new(force_giant_params(5));
    let res_b = string_isomorphism(&alt7, &x_rep, &y_rep, &mut ctx_b)
        .unwrap()
        .unwrap();
    assert!(ctx_b.stats.hit_branches.contains("giant.prim_k1"));

    let mut ctx_l = Ctx::default();
    let res_l = luks_string_isomorphism(&alt7, &x_rep, &y_rep, &mut ctx_l)
        .unwrap()
        .unwrap();
    assert_eq!(res_b, res_l);
    // |Sym(3) x Sym(2) x Sym(2) cap Alt(7)| = (6 * 2 * 2) / 2 = 12.
    assert_eq!(res_b.group().order(), BigUint::from(12u32));
}

#[test]
fn primitive_giant_k2_and_k3_twins_pullback() {
    // 1. Alt_7^(2) (21 points): twin class C = {0, 1, 2, 3} of size 4 > 7/2, and {4, 5} twins of size 2, {6} unique!
    //    Symbol on {u, v} encodes edge classes distinguishing C, {4,5}, {6}.
    //    Aut_{Alt_7}(x) = (Sym(4) x Sym(2) x Sym(1)) cap Alt(7), order = (24 * 2) / 2 = 24 (uses h_5 double swap!).
    let alt72 = alt_k_subsets(7, 2).unwrap();
    let bucket = |v: usize| {
        if v < 4 {
            0
        } else if v < 6 {
            1
        } else {
            2
        }
    };
    let subs7 = k_subset_list(7, 2);
    let x_syms: Vec<u32> = subs7
        .iter()
        .map(|s| {
            let a = bucket(s[0] as usize);
            let b = bucket(s[1] as usize);
            (a.min(b) * 3 + a.max(b)) as u32
        })
        .collect();
    let x = Str::new(x_syms);

    // Shift by an even permutation moving C = {0..3} to {2, 4, 5, 6} AND swapping {4,5} oddly inside U!
    let base_shift = Perm::from_cycles(7, &[vec![0, 2, 4, 6, 1, 5, 3]]).unwrap();
    assert!(base_shift.is_even());
    let induced_shift = induce_k_subset_perm(7, 2, &base_shift).unwrap();
    let y = x.apply(&induced_shift).unwrap();

    let mut ctx_b = Ctx::new(force_giant_params(5));
    let res_b = string_isomorphism(&alt72, &x, &y, &mut ctx_b)
        .unwrap()
        .expect("isomorphic twin string must succeed");
    assert!(ctx_b
        .stats
        .hit_branches
        .contains("giant.prim_twins_pullback"));
    assert_eq!(res_b.group().order(), BigUint::from(24u32));

    let mut ctx_l = Ctx::default();
    let res_l = luks_string_isomorphism(&alt72, &x, &y, &mut ctx_l)
        .unwrap()
        .unwrap();
    assert_eq!(res_b, res_l);

    // 2. Non-isomorphic check: shrink twin class size to 3 on y (not isomorphic!).
    let bucket_bad = |v: usize| {
        if v < 3 {
            0
        } else if v < 6 {
            1
        } else {
            2
        }
    };
    let y_bad = Str::new(
        subs7
            .iter()
            .map(|s| {
                let a = bucket_bad(s[0] as usize);
                let b = bucket_bad(s[1] as usize);
                (a.min(b) * 3 + a.max(b)) as u32
            })
            .collect(),
    );
    let mut ctx_bad = Ctx::new(force_giant_params(5));
    assert!(string_isomorphism(&alt72, &x, &y_bad, &mut ctx_bad)
        .unwrap()
        .is_none());

    // 3. Alt_7^(3) (35 points): twin class C = {0, 1, 2, 3} of size 4 > 7/2, with {4, 5, 6} distinct!
    //    Symbol depends on |sub cap C| and the exact subset of {4, 5, 6} present.
    //    Aut_{Alt_7}(x) = Alt(C) of order 4!/2 = 12!
    let alt73 = alt_k_subsets(7, 3).unwrap();
    let subs73 = k_subset_list(7, 3);
    let x3 = Str::new(
        subs73
            .iter()
            .map(|s| {
                let mut mask = 0u32;
                for &v in s {
                    if v >= 4 {
                        mask |= 1u32 << (v - 4);
                    }
                }
                mask
            })
            .collect(),
    );
    let shift73 = induce_k_subset_perm(7, 3, &base_shift).unwrap();
    let y3 = x3.apply(&shift73).unwrap();

    let mut ctx3 = Ctx::new(force_giant_params(5));
    let res3 = string_isomorphism(&alt73, &x3, &y3, &mut ctx3)
        .unwrap()
        .expect("Alt_7^(3) twin pullback must succeed");
    assert!(ctx3
        .stats
        .hit_branches
        .contains("giant.prim_twins_pullback"));
    assert_eq!(res3.group().order(), BigUint::from(12u32));
}

#[test]
fn primitive_giant_rel_descent_no_dominant_coloring() {
    // Path P_7 (0-1-2-3-4-5-6) on Alt_7^(2) (21 points):
    // 2-WL splits 7 vertices into pairs {0,6}, {1,5}, {2,4}, {3} -> max class size 2 <= 7/2 => design.no_dominant!
    // Aut(P_7) = {id, reversal (0 6)(1 5)(2 4)} — reversal is ODD (3 transpositions!),
    // so |Aut_{Alt_7}(P_7)| = 1 and |Aut_{Sym_7}(P_7)| = 2!
    let alt72 = alt_k_subsets(7, 2).unwrap();
    let sym72 = sym_k_subsets(7, 2).unwrap();

    let x_p7 = graph_string_on_pairs(7, |u, v| u.abs_diff(v) == 1);
    let even_perm = Perm::from_cycles(7, &[vec![0, 4, 2, 6, 1, 5, 3]]).unwrap();
    let odd_perm = Perm::transposition(7, 0, 1).unwrap();
    let y_even = x_p7
        .apply(&induce_k_subset_perm(7, 2, &even_perm).unwrap())
        .unwrap();
    let y_odd = x_p7
        .apply(&induce_k_subset_perm(7, 2, &odd_perm).unwrap())
        .unwrap();

    let mut ctx_a = Ctx::new(force_giant_params(5));
    let res_a = string_isomorphism(&alt72, &x_p7, &y_even, &mut ctx_a)
        .unwrap()
        .unwrap();
    assert!(ctx_a.stats.hit_branches.contains("giant.prim_rel_descent"));
    assert!(ctx_a.stats.hit_branches.contains("design.no_dominant"));
    assert_eq!(res_a.group().order(), BigUint::from(1u32));

    // Reversal of P_7 is odd, so shifting P_7 by odd_perm is ALSO even-isomorphic via reversal * odd_perm!
    let mut ctx_ao = Ctx::new(force_giant_params(5));
    let res_ao = string_isomorphism(&alt72, &x_p7, &y_odd, &mut ctx_ao)
        .unwrap()
        .expect("reversal * odd_perm is even in Alt_7");
    assert_eq!(res_ao.group().order(), BigUint::from(1u32));

    // Under Sym_7^(2), |Aut| == 2!
    let mut ctx_s = Ctx::new(force_giant_params(5));
    let res_s = string_isomorphism(&sym72, &x_p7, &y_odd, &mut ctx_s)
        .unwrap()
        .unwrap();
    assert_eq!(res_s.group().order(), BigUint::from(2u32));

    // Cross-check against Luks SI!
    let mut ctx_l = Ctx::default();
    let res_l = luks_string_isomorphism(&sym72, &x_p7, &y_odd, &mut ctx_l)
        .unwrap()
        .unwrap();
    assert_eq!(res_s, res_l);
}

#[test]
fn primitive_giant_rel_descent_soj_colored_partition_and_fano_k3() {
    // 1. Cube Q_3 on Alt_8^(2) (28 points) and Sym_8^(2):
    //    Homogeneous non-clique -> design.non_clique -> soj.imprimitive (antipodal blocks of size 2)!
    //    Every coordinate flip (4 transpositions) and coordinate swap (2 transpositions) on Q_3 is even,
    //    so ALL 48 automorphisms of Q_3 lie inside Alt_8 (|Aut_{Alt_8}| == |Aut_{Sym_8}| == 48)!
    let alt82 = alt_k_subsets(8, 2).unwrap();
    let sym82 = sym_k_subsets(8, 2).unwrap();
    let x_q3 = graph_string_on_pairs(8, |u, v| (u ^ v).count_ones() == 1);
    let shift8 = Perm::from_cycles(8, &[vec![0, 5, 2, 7, 1], vec![3, 6, 4]]).unwrap();
    let y_q3 = x_q3
        .apply(&induce_k_subset_perm(8, 2, &shift8).unwrap())
        .unwrap();

    let mut ctx_q = Ctx::new(force_giant_params(5));
    let res_q = string_isomorphism(&alt82, &x_q3, &y_q3, &mut ctx_q)
        .unwrap()
        .expect("relabeled Q_3 must be isomorphic under Alt_8^(2)");
    assert!(ctx_q.stats.hit_branches.contains("giant.prim_rel_descent"));
    assert!(ctx_q.stats.hit_branches.contains("design.non_clique"));
    assert!(ctx_q.stats.hit_branches.contains("soj.imprimitive"));
    assert_eq!(res_q.group().order(), BigUint::from(48u32));

    let mut ctx_qs = Ctx::new(force_giant_params(5));
    let aut_qs = string_automorphisms(&sym82, &x_q3, &mut ctx_qs).unwrap();
    assert_eq!(aut_qs.order(), BigUint::from(48u32));

    // 2. Petersen graph (SRG(10, 3, 0, 1), uniprimitive!) on Alt_10^(2) (45 points) and Sym_10^(2):
    //    Exercises uniprimitive Split-or-Johnson -> ColoredPartition reduction!
    //    |Aut(Petersen)| = 120; |Aut(Petersen) cap Alt_10| = 60.
    let k52_subs = k_subset_list(5, 2);
    let x_pet = graph_string_on_pairs(10, |u, v| {
        !k52_subs[u].iter().any(|a| k52_subs[v].contains(a))
    });
    let alt10_2 = alt_k_subsets(10, 2).unwrap();
    let sym10_2 = sym_k_subsets(10, 2).unwrap();
    let shift10 = Perm::from_cycles(10, &[vec![0, 3, 7, 1, 9], vec![2, 8, 4, 6, 5]]).unwrap();
    let y_pet = x_pet
        .apply(&induce_k_subset_perm(10, 2, &shift10).unwrap())
        .unwrap();

    let mut ctx_p = Ctx::new(force_giant_params(5));
    let res_p = string_isomorphism(&alt10_2, &x_pet, &y_pet, &mut ctx_p)
        .unwrap()
        .expect("relabeled Petersen must be isomorphic under Alt_10^(2)");
    assert!(ctx_p.stats.hit_branches.contains("giant.prim_rel_descent"));
    assert!(ctx_p.stats.hit_branches.contains("design.non_clique"));
    assert!(ctx_p.stats.hit_branches.contains("soj.uniprimitive"));
    assert_eq!(res_p.group().order(), BigUint::from(60u32));

    let mut ctx_ps = Ctx::new(force_giant_params(5));
    let aut_ps = string_automorphisms(&sym10_2, &x_pet, &mut ctx_ps).unwrap();
    assert_eq!(aut_ps.order(), BigUint::from(120u32));

    // 3. Fano plane 3-uniform hypergraph on Alt_7^(3) (35 points):
    //    2-skeleton is a CLIQUE => Design Lemma pins ell = 1 => 6-vertex imprimitive non-clique =>
    //    multi-coset union over all 7 tuples y in [7]^1 => Aut = PSL(2, 7) of exact order 168!
    let mut fano_lines = BTreeSet::new();
    for i in 0..7u32 {
        let mut triple = [i, (i + 1) % 7, (i + 3) % 7];
        triple.sort();
        fano_lines.insert(triple);
    }
    let subs73 = k_subset_list(7, 3);
    let x_fano = Str::new(
        subs73
            .iter()
            .map(|s| u32::from(fano_lines.contains(&[s[0], s[1], s[2]])))
            .collect(),
    );
    let alt73 = alt_k_subsets(7, 3).unwrap();
    let shift7 = Perm::from_cycles(7, &[vec![0, 4, 2, 6, 1, 5, 3]]).unwrap();
    let y_fano = x_fano
        .apply(&induce_k_subset_perm(7, 3, &shift7).unwrap())
        .unwrap();

    let mut ctx_f = Ctx::new(force_giant_params(5));
    let res_f = string_isomorphism(&alt73, &x_fano, &y_fano, &mut ctx_f)
        .unwrap()
        .expect("relabeled Fano 3-hypergraph must be isomorphic under Alt_7^(3)");
    assert!(ctx_f.stats.hit_branches.contains("giant.prim_rel_descent"));
    assert!(ctx_f.stats.hit_branches.contains("design.non_clique"));
    assert_eq!(res_f.group().order(), BigUint::from(168u32));
}

#[test]
fn reduction_from_soj_johnson_scheme_end_to_end() {
    // Part A: T(12) = J(12, 2) (66 vertices) -> Split-or-Johnson (alpha = 2/3) uncovers
    //         embedded J(10, 2) on 45 vertices; verify replay + align_johnson_schemes_in_alt!
    let t12 = build_johnson_scheme(12, 2);
    let soj_x = lb_comb::split_or_johnson_search(&t12, Rational::new(2, 3)).unwrap();
    let lb_comb::SojOutcome::Johnson {
        subset: sub_x,
        embedding: emb_x,
    } = &soj_x.outcome
    else {
        panic!("T(12) must return SojOutcome::Johnson");
    };
    assert_eq!(sub_x.len(), 45);
    assert_eq!((emb_x.m, emb_x.k), (10, 2));

    let sigma66 =
        Perm::from_cycles(66, &[vec![0, 17, 42, 5, 61], vec![1, 29, 50, 12, 33]]).unwrap();
    let t12_y = t12
        .config()
        .relabel(&sigma66)
        .unwrap()
        .into_coherent()
        .unwrap();
    let mapped_steps: Vec<Vec<Vec<u32>>> = soj_x
        .pin_steps
        .iter()
        .map(|rec| {
            rec.chosen_witnesses
                .iter()
                .map(|w| {
                    let mut v: Vec<u32> = w.iter().map(|&pt| sigma66.apply(pt)).collect();
                    v.sort_unstable();
                    v
                })
                .collect()
        })
        .collect();
    let soj_y =
        lb_comb::split_or_johnson_replay(&t12_y, Rational::new(2, 3), &mapped_steps).unwrap();
    let lb_comb::SojOutcome::Johnson {
        subset: sub_y,
        embedding: emb_y,
    } = &soj_y.outcome
    else {
        panic!("replayed T(12) must return SojOutcome::Johnson");
    };
    let vcol66 = vec![0u32; 66];
    let (tau66, gens66) =
        align_johnson_schemes_in_alt(66, sub_x, emb_x, sub_y, emb_y, &vcol66, &vcol66, &[])
            .expect("T(12) Johnson schemes must align inside Alt(66)");
    assert!(tau66.is_even());
    assert!(!gens66.is_empty());

    // Part B: Full recursive reduction through `reduce_from_soj_candidates` on Alt(15)
    //         where a Johnson scheme J(5, 2) is embedded on a 10-element subset of Gamma = 0..15!
    //         Reduces Alt(15) -> (Sym_5^(2) x Sym_5) cap Alt(15), then recurses via babai_group_iso!
    let m = 15usize;
    let alt15 = PermGroup::alternating(m);
    let id_pairs: Vec<(Perm, Perm)> = alt15
        .generators()
        .iter()
        .map(|g| (g.clone(), g.clone()))
        .collect();
    let phi = HomBsgs::from_pairs(m, m, &id_pairs).unwrap();

    let j52 = build_johnson_scheme(5, 2);
    let emb_j52 = lb_comb::identify_johnson_scheme(&j52).unwrap();
    let outcome_x = lb_comb::SojOutcome::Johnson {
        subset: (0..10u32).collect(),
        embedding: emb_j52.clone(),
    };

    // Shift by an even permutation moving subset 0..10 to a scrambled 10-subset of 0..15.
    let shift15 = Perm::from_cycles(15, &[vec![0, 12, 3, 14, 7], vec![1, 10, 5, 13, 9]]).unwrap();
    assert!(shift15.is_even());
    let mut sub_y_amb: Vec<u32> = (0..10u32).map(|v| shift15.apply(v)).collect();
    sub_y_amb.sort_unstable();
    // Relabel emb_j52 to match sorted sub_y_amb ordering.
    let mut pos_in_sub_y = [0usize; 15];
    for (loc, &amb) in sub_y_amb.iter().enumerate() {
        pos_in_sub_y[amb as usize] = loc;
    }
    let mut subsets_y = vec![Vec::new(); 10];
    for (loc_x, sub_x) in emb_j52.subsets.iter().enumerate() {
        let amb_y = shift15.apply(loc_x as Point) as usize;
        subsets_y[pos_in_sub_y[amb_y]] = sub_x.clone();
    }
    let mut ground_sets_y = vec![Vec::new(); 5];
    for (loc_y, sub) in subsets_y.iter().enumerate() {
        for &lam in sub {
            ground_sets_y[lam as usize].push(loc_y as u32);
        }
    }
    let emb_y_15 = lb_comb::JohnsonEmbedding {
        m: 5,
        k: 2,
        ground_sets: ground_sets_y,
        subsets: subsets_y,
        distance_to_color: emb_j52.distance_to_color.clone(),
    };
    let outcome_y = lb_comb::SojOutcome::Johnson {
        subset: sub_y_amb,
        embedding: emb_y_15,
    };

    // Binary string distinguishing a single point inside the Johnson subset and a point outside!
    let mut sx = vec![0u32; m];
    sx[0] = 1;
    sx[11] = 2;
    let x = Str::new(sx);
    let y = x.apply(&shift15).unwrap();

    let dom_set: Vec<u32> = (0..m as u32).collect();
    let vcol = vec![0u32; m];
    let window: Vec<Point> = (0..m as Point).collect();
    let tower = BlockTower::trivial_on_domain(m);

    let mut ctx = Ctx::new(force_giant_params(5));
    let res = reduce_from_soj_candidates(
        &alt15,
        &phi,
        &dom_set,
        &outcome_x,
        &[outcome_y],
        &vcol,
        &[],
        &window,
        &tower,
        &x,
        &y,
        &mut ctx,
    )
    .unwrap()
    .expect("embedded J(5, 2) reduction inside Alt(15) must find isomorphism");
    assert!(x.maps_to_on(&y, res.rep(), &window));
    assert!(res
        .group()
        .generators()
        .iter()
        .all(|a| x.maps_to_on(&x, a, &window)));
    // Exact stabilizer order inside (Sym_5^(2) x Sym_5) cap Alt(15) fixing 0 (1 pair in J(5,2) ->
    // Sym(2) x Sym(3) = 12 in Sym_5) and fixing 11 (Sym(4) = 24 in Sym_5): (12 * 24) / 2 = 144!
    assert_eq!(res.group().order(), BigUint::from(144u32));
}

#[test]
fn dispatcher_agrees_with_luks_on_alt62_and_wreath_products() {
    // 1. Various graphs on 6 vertices under Alt_6^(2) (15 points): compare Babai vs Luks!
    let alt62 = alt_k_subsets(6, 2).unwrap();
    let graphs: Vec<Str> = vec![
        // 6-cycle C_6
        graph_string_on_pairs(6, |u, v| u.abs_diff(v) == 1 || u.abs_diff(v) == 5),
        // Two disjoint triangles K_3 + K_3
        graph_string_on_pairs(6, |u, v| (u < 3 && v < 3) || (u >= 3 && v >= 3)),
        // Complete bipartite K_{2,4} (has twin class of size 4 > 6/2!)
        graph_string_on_pairs(6, |u, v| (u < 2) != (v < 2)),
        // Asymmetric tree on 6 vertices
        graph_string_on_pairs(6, |u, v| {
            matches!(
                (u.min(v), u.max(v)),
                (0, 1) | (1, 2) | (2, 3) | (3, 4) | (1, 5)
            )
        }),
    ];
    let shift6 = Perm::from_cycles(6, &[vec![0, 3, 5, 1, 4]]).unwrap();
    let shift62 = induce_k_subset_perm(6, 2, &shift6).unwrap();

    for (idx, x) in graphs.iter().enumerate() {
        let y_iso = x.apply(&shift62).unwrap();
        let mut ctx_b = Ctx::new(force_giant_params(5));
        let mut ctx_l = Ctx::default();
        let res_b = string_isomorphism(&alt62, x, &y_iso, &mut ctx_b).unwrap();
        let res_l = luks_string_isomorphism(&alt62, x, &y_iso, &mut ctx_l).unwrap();
        assert_eq!(
            res_b, res_l,
            "Babai vs Luks mismatch on isomorphic graph #{idx}"
        );

        // Non-isomorphic pair with next graph.
        let y_other = &graphs[(idx + 1) % graphs.len()];
        let mut ctx_bn = Ctx::new(force_giant_params(5));
        assert!(
            string_isomorphism(&alt62, x, y_other, &mut ctx_bn)
                .unwrap()
                .is_none(),
            "non-isomorphic graphs #{idx} vs #{} must return None",
            (idx + 1) % graphs.len()
        );
    }

    // 2. Imprimitive wreath product Sym(2) wr Alt(5) on 10 points (5 blocks of size 2):
    //    exercises Cameron direct giant on 5 blocks + imprimitive giant hook!
    let mut gens = vec![Perm::transposition(10, 0, 1).unwrap()];
    for g in PermGroup::alternating(5).generators() {
        let mut imgs = vec![0 as Point; 10];
        for b in 0..5usize {
            let nb = g.apply(b as Point) as usize;
            imgs[2 * b] = (2 * nb) as Point;
            imgs[2 * b + 1] = (2 * nb + 1) as Point;
        }
        gens.push(Perm::try_from_images(imgs).unwrap());
    }
    let w_group = PermGroup::new(10, gens).unwrap();
    let x_w = Str::new(vec![0, 1, 0, 1, 0, 0, 1, 1, 0, 1]);
    let w_shift = w_group.generators()[1].compose(&w_group.generators()[0]);
    let y_w = x_w.apply(&w_shift).unwrap();

    let mut ctx_wb = Ctx::new(force_giant_params(5));
    let mut ctx_wl = Ctx::default();
    let res_wb = string_isomorphism(&w_group, &x_w, &y_w, &mut ctx_wb).unwrap();
    let res_wl = luks_string_isomorphism(&w_group, &x_w, &y_w, &mut ctx_wl).unwrap();
    assert_eq!(res_wb, res_wl);
}

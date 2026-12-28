// SPDX-License-Identifier: MIT OR Apache-2.0
//! Integration tests for `WO-06`: Cartesian power factoring, explicit $\Alt_m^{(k)}$ / $\Sym_m^{(k)}$
//! Johnson homomorphisms, full Cameron–Maróti primitive classifier (`[HBD §2.8, §3.1, Thm. 3.1]`),
//! and CFSG-free Schurian uniprimitive fallback.

use lb_comb::{
    binom_u128, classify_primitive_group, classify_primitive_group_cfsg_free, exceeds_maroti_bound,
    identify_alt_k_subsets, split_or_johnson_search, PrimitiveClass, Rational,
};
use lb_perm::{
    alt_k_subsets, cartesian_power_decomposition, is_giant, is_symmetric, k_subset_list,
    sym_k_subsets, wreath_product_action, Perm, PermGroup, Point,
};
use num_bigint::BigUint;

fn perm_from_1based_cycles(deg: usize, cycles: &[&[u32]]) -> Perm {
    let zero_based: Vec<Vec<Point>> = cycles
        .iter()
        .map(|cyc| cyc.iter().map(|&x| x - 1).collect())
        .collect();
    Perm::from_cycles(deg, &zero_based).unwrap()
}

/// Builds adjacency list of the Johnson graph J(m, k) on C(m, k) vertices (distance-1 edges).
fn johnson_graph_adj(m: usize, k: usize) -> Vec<Vec<u32>> {
    let subs = k_subset_list(m, k);
    let n = subs.len();
    let mut adj = vec![Vec::new(); n];
    for i in 0..n {
        for j in (i + 1)..n {
            let inter = subs[i].iter().filter(|x| subs[j].contains(x)).count();
            if inter == k - 1 {
                adj[i].push(j as u32);
                adj[j].push(i as u32);
            }
        }
    }
    adj
}

/// Builds Cartesian product H1 □ H2 adjacency list on |V1| * |V2| vertices.
fn cartesian_product_adj(adj1: &[Vec<u32>], adj2: &[Vec<u32>]) -> Vec<Vec<u32>> {
    let n1 = adj1.len();
    let n2 = adj2.len();
    let mut adj = vec![Vec::new(); n1 * n2];
    for (u1, row1) in adj1.iter().enumerate() {
        for (u2, row2) in adj2.iter().enumerate() {
            let u = u1 * n2 + u2;
            for &v1 in row1 {
                adj[u].push((v1 as usize * n2 + u2) as u32);
            }
            for &v2 in row2 {
                adj[u].push((u1 * n2 + v2 as usize) as u32);
            }
        }
    }
    adj
}

/// Verifies every WO-06 certification invariant on a `PrimitiveClass::Giant` classification of `h`.
fn assert_certified_giant(
    h: &PermGroup,
    expected_m: usize,
    expected_k: usize,
    expected_s: usize,
    expected_max_index: u64,
    class: PrimitiveClass,
) {
    let r = h.degree();
    let PrimitiveClass::Giant {
        subgroup_m,
        blocks,
        gamma_degree,
        k,
        s,
        subsets,
        hom_to_alt,
    } = class
    else {
        panic!("expected PrimitiveClass::Giant, got {class:?}");
    };

    assert_eq!(gamma_degree, expected_m);
    assert_eq!(k, expected_k);
    assert_eq!(s, expected_s);

    let m_prime = binom_u128(expected_m, expected_k).unwrap() as usize;
    assert_eq!(blocks.num_blocks(), m_prime);
    assert_eq!(subsets.len(), m_prime);
    assert_eq!(blocks.block_size() * m_prime, r);

    // 1. M <= H and [H : M] <= r (and <= expected_max_index).
    assert!(subgroup_m.is_subgroup_of(h));
    let h_ord = h.order();
    let m_ord = subgroup_m.order();
    assert_eq!(&h_ord % &m_ord, BigUint::from(0u32));
    let idx = &h_ord / &m_ord;
    assert!(idx <= BigUint::from(r), "index {idx} exceeds r={r}");
    assert!(
        idx <= BigUint::from(expected_max_index),
        "index {idx} exceeds expected max {expected_max_index}"
    );

    // 2. phi is a verified group homomorphism on M with image == Alt(Lambda).
    assert_eq!(hom_to_alt.domain(), subgroup_m);
    let img = hom_to_alt.image();
    assert_eq!(img.degree(), expected_m);
    assert!(is_giant(&img) && !is_symmetric(&img));
    assert_eq!(img, PermGroup::alternating(expected_m));

    // 3. M preserves B' and iota(b^g) == iota(b)^{phi(g)} for every generator g of M and block b.
    let block_hom = blocks.action_hom(&subgroup_m).unwrap();
    for g in subgroup_m.generators() {
        let g_blocks = block_hom.apply(g).unwrap();
        let g_alt = hom_to_alt.apply(g).unwrap();
        assert!(g_alt.is_even());
        for (b, sub) in subsets.iter().enumerate() {
            let mut mapped_sub: Vec<u32> = sub.iter().map(|&lam| g_alt.apply(lam)).collect();
            mapped_sub.sort_unstable();
            let b_img = g_blocks.apply(b as Point) as usize;
            assert_eq!(subsets[b_img], mapped_sub);
        }
    }
}

#[test]
fn cartesian_power_decomposition_graphs() {
    // 1. Rook(4, 4) = K_4 □ K_4 (16 vertices): decomposes into s = 2, m' = 4.
    let k4: Vec<Vec<u32>> = (0..4)
        .map(|u| (0..4).filter(|&v| v != u).map(|v| v as u32).collect())
        .collect();
    let rook44 = cartesian_product_adj(&k4, &k4);
    let decomp_rook = cartesian_power_decomposition(16, &rook44).expect("Rook(4,4) = K_4 □ K_4");
    assert_eq!(decomp_rook.factor_size, 4);
    assert_eq!(decomp_rook.num_factors, 2);

    // 2. Shrikhande graph SRG(16, 6, 2, 2) (same SRG parameters as Rook(4,4), NOT a Cartesian power!).
    let mut shrikhande = vec![Vec::new(); 16];
    let diffs: [(i32, i32); 6] = [(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)];
    for x in 0..4i32 {
        for y in 0..4i32 {
            let u = (x * 4 + y) as usize;
            for &(dx, dy) in &diffs {
                let v = (((x + dx).rem_euclid(4)) * 4 + (y + dy).rem_euclid(4)) as u32;
                shrikhande[u].push(v);
            }
        }
    }
    assert!(
        cartesian_power_decomposition(16, &shrikhande).is_none(),
        "Shrikhande must NOT decompose as a Cartesian power"
    );

    // 3. 3-cube Q_3 = K_2 □ K_2 □ K_2 (8 vertices): decomposes into s = 3, m' = 2.
    let k2 = vec![vec![1u32], vec![0u32]];
    let q2 = cartesian_product_adj(&k2, &k2);
    let q3 = cartesian_product_adj(&q2, &k2);
    let decomp_q3 = cartesian_power_decomposition(8, &q3).expect("Q_3 = K_2^3");
    assert_eq!(decomp_q3.factor_size, 2);
    assert_eq!(decomp_q3.num_factors, 3);

    // 4. J(6, 2) alone (15 vertices) is prime; J(6, 2) □ J(6, 2) (225 vertices) factors with s = 2, m' = 15!
    let j62 = johnson_graph_adj(6, 2);
    assert!(cartesian_power_decomposition(15, &j62).is_none());
    let j62_sq = cartesian_product_adj(&j62, &j62);
    let decomp_j62 = cartesian_power_decomposition(225, &j62_sq).expect("J(6,2)^2 must factor");
    assert_eq!(decomp_j62.factor_size, 15);
    assert_eq!(decomp_j62.num_factors, 2);
}

#[test]
fn cameron_direct_giants_and_johnson_groups_s1() {
    // 1. Direct giants Alt_m and Sym_m (m = 5..=8, k = 1, s = 1).
    for m in 5..=8 {
        let alt = PermGroup::alternating(m);
        let cls_alt = classify_primitive_group(&alt, false).unwrap();
        assert_certified_giant(&alt, m, 1, 1, 1, cls_alt);

        let sym = PermGroup::symmetric(m);
        let cls_sym = classify_primitive_group(&sym, false).unwrap();
        assert_certified_giant(&sym, m, 1, 1, 2, cls_sym);
    }

    // 2. Johnson groups Alt_m^(2) and Sym_m^(2) for m = 5..=9 (m = 5 tests m < 3k; m = 6 tests m <= (k+1)^2 - 2!).
    for m in 5..=9 {
        let alt2 = alt_k_subsets(m, 2).unwrap();
        let act_alt = identify_alt_k_subsets(&alt2)
            .unwrap()
            .expect("Alt_m^(2) must be identified");
        assert_eq!((act_alt.m, act_alt.k), (m, 2));
        let cls_alt = classify_primitive_group(&alt2, true).unwrap();
        assert_certified_giant(&alt2, m, 2, 1, 1, cls_alt);

        let sym2 = sym_k_subsets(m, 2).unwrap();
        let cls_sym = classify_primitive_group(&sym2, true).unwrap();
        assert_certified_giant(&sym2, m, 2, 1, 2, cls_sym);
    }

    // 3. Relabeled (conjugated) Sym_6^(2) on 15 points verifies label-independence.
    let sym62 = sym_k_subsets(6, 2).unwrap();
    let relabel = Perm::from_cycles(15, &[vec![0, 7, 14, 3, 11, 5, 2], vec![1, 12, 8, 4]]).unwrap();
    let sym62_conj = sym62.conjugate_by(&relabel).unwrap();
    let cls_conj = classify_primitive_group(&sym62_conj, true).unwrap();
    assert_certified_giant(&sym62_conj, 6, 2, 1, 2, cls_conj);

    // 4. Higher-arity Johnson group Alt_7^(3) on C(7, 3) = 35 points (small-m regime 7 < 3*3 = 9!).
    let alt73 = alt_k_subsets(7, 3).unwrap();
    assert_eq!(alt73.degree(), 35);
    let cls_alt73 = classify_primitive_group(&alt73, true).unwrap();
    assert_certified_giant(&alt73, 7, 3, 1, 1, cls_alt73);
}

#[test]
fn cameron_cartesian_wreath_products_s2_and_s3() {
    let sym5 = PermGroup::symmetric(5);
    let alt5 = PermGroup::alternating(5);
    let sym2 = PermGroup::symmetric(2);
    let sym3 = PermGroup::symmetric(3);

    // 1. Sym_5 wr Sym_2 on 5^2 = 25 points (k = 1, s = 2, [H : M] = 4 <= 25).
    let s5_wr_s2 = wreath_product_action(&sym5, &sym2).unwrap();
    assert_eq!(s5_wr_s2.degree(), 25);
    assert_eq!(s5_wr_s2.order(), BigUint::from(120u64 * 120 * 2));
    let cls_25 = classify_primitive_group(&s5_wr_s2, true).unwrap();
    assert_certified_giant(&s5_wr_s2, 5, 1, 2, 4, cls_25);

    // 2. Alt_5 wr Sym_2 on 5^2 = 25 points (k = 1, s = 2, [H : M] = 2 <= 25).
    let a5_wr_s2 = wreath_product_action(&alt5, &sym2).unwrap();
    assert_eq!(a5_wr_s2.order(), BigUint::from(60u64 * 60 * 2));
    let cls_a25 = classify_primitive_group(&a5_wr_s2, true).unwrap();
    assert_certified_giant(&a5_wr_s2, 5, 1, 2, 2, cls_a25);

    // 3. Sym_5 wr Sym_3 on 5^3 = 125 points (k = 1, s = 3, [H : M] = 12 <= 125).
    let s5_wr_s3 = wreath_product_action(&sym5, &sym3).unwrap();
    assert_eq!(s5_wr_s3.degree(), 125);
    assert_eq!(s5_wr_s3.order(), BigUint::from(120u64 * 120 * 120 * 6));
    let cls_125 = classify_primitive_group(&s5_wr_s3, true).unwrap();
    assert_certified_giant(&s5_wr_s3, 5, 1, 3, 12, cls_125);

    // 4. Sym_6^(2) wr Sym_2 on 15^2 = 225 points (k = 2, s = 2, m = 6, [H : M] = 4 <= 225)!
    let sym62 = sym_k_subsets(6, 2).unwrap();
    let s62_wr_s2 = wreath_product_action(&sym62, &sym2).unwrap();
    assert_eq!(s62_wr_s2.degree(), 225);
    assert_eq!(s62_wr_s2.order(), BigUint::from(720u64 * 720 * 2));
    let cls_225 = classify_primitive_group(&s62_wr_s2, true).unwrap();
    assert_certified_giant(&s62_wr_s2, 6, 2, 2, 4, cls_225);
}

#[test]
fn cameron_small_primitive_mathieu_and_cfsg_free_schurian() {
    // 1. Exact power-of-two Maroti bound check: r = 8 = 2^3 => r^{1+log2(r)} = 2^12 = 4096.
    assert!(!exceeds_maroti_bound(&BigUint::from(4095u32), 8));
    assert!(exceeds_maroti_bound(&BigUint::from(4096u32), 8));

    // 2. PSL(2, 7) on 8 points (order 168, 2-transitive) -> Small.
    let t = Perm::from_cycles(8, &[vec![0, 1, 2, 3, 4, 5, 6]]).unwrap();
    let s = Perm::from_cycles(8, &[vec![0, 7], vec![1, 6], vec![2, 3], vec![4, 5]]).unwrap();
    let psl27 = PermGroup::new(8, vec![t, s]).unwrap();
    assert!(matches!(
        classify_primitive_group(&psl27, false).unwrap(),
        PrimitiveClass::Small
    ));
    assert!(matches!(
        classify_primitive_group(&psl27, true).unwrap(),
        PrimitiveClass::Small
    ));

    // 3. AGL(1, 7) on 7 points (order 42, sharply 2-transitive) -> Small.
    let add1 = Perm::from_cycles(7, &[vec![0, 1, 2, 3, 4, 5, 6]]).unwrap();
    let mul3 = Perm::from_cycles(7, &[vec![1, 3, 2, 6, 4, 5]]).unwrap();
    let agl17 = PermGroup::new(7, vec![add1, mul3]).unwrap();
    assert_eq!(agl17.order(), BigUint::from(42u32));
    assert!(matches!(
        classify_primitive_group(&agl17, true).unwrap(),
        PrimitiveClass::Small
    ));

    // 4. Mathieu groups M_11 (deg 11), M_12 (deg 12, exceeds Maroti!), M_24 (deg 24, exceeds Maroti!) -> Small.
    let m11 = PermGroup::new(
        11,
        vec![
            perm_from_1based_cycles(11, &[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]),
            perm_from_1based_cycles(11, &[&[3, 7, 11, 8], &[4, 10, 5, 6]]),
        ],
    )
    .unwrap();
    assert_eq!(m11.order(), BigUint::from(7_920u32));
    assert!(matches!(
        classify_primitive_group(&m11, false).unwrap(),
        PrimitiveClass::Small
    ));
    assert!(matches!(
        classify_primitive_group(&m11, true).unwrap(),
        PrimitiveClass::Small
    ));

    let m12 = PermGroup::new(
        12,
        vec![
            perm_from_1based_cycles(12, &[&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]]),
            perm_from_1based_cycles(12, &[&[3, 7, 11, 8], &[4, 10, 5, 6]]),
            perm_from_1based_cycles(
                12,
                &[&[1, 12], &[2, 11], &[3, 6], &[4, 8], &[5, 9], &[7, 10]],
            ),
        ],
    )
    .unwrap();
    assert_eq!(m12.order(), BigUint::from(95_040u32));
    assert!(exceeds_maroti_bound(&m12.order(), 12));
    assert!(matches!(
        classify_primitive_group(&m12, false).unwrap(),
        PrimitiveClass::Small
    ));
    assert!(matches!(
        classify_primitive_group(&m12, true).unwrap(),
        PrimitiveClass::Small
    ));

    let m24 = PermGroup::new(
        24,
        vec![
            perm_from_1based_cycles(
                24,
                &[&[
                    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
                    23,
                ]],
            ),
            perm_from_1based_cycles(
                24,
                &[
                    &[3, 17, 10, 7, 9],
                    &[4, 13, 14, 19, 5],
                    &[8, 18, 11, 12, 23],
                    &[15, 20, 22, 21, 16],
                ],
            ),
            perm_from_1based_cycles(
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
            ),
        ],
    )
    .unwrap();
    assert_eq!(m24.order(), BigUint::from(244_823_040u64));
    assert!(exceeds_maroti_bound(&m24.order(), 24));
    assert!(matches!(
        classify_primitive_group(&m24, false).unwrap(),
        PrimitiveClass::Small
    ));
    assert!(matches!(
        classify_primitive_group(&m24, true).unwrap(),
        PrimitiveClass::Small
    ));

    // 5. CFSG-free remark [HBD §3.1, ll. 1067–1091]:
    //    - 2-transitive M_12 -> Small via Pyber bound;
    //    - non-2-transitive primitive Alt_6^(2) -> SchurianUniprimitive -> Split-or-Johnson!
    assert!(matches!(
        classify_primitive_group_cfsg_free(&m12).unwrap(),
        PrimitiveClass::Small
    ));
    let alt62 = alt_k_subsets(6, 2).unwrap();
    match classify_primitive_group_cfsg_free(&alt62).unwrap() {
        PrimitiveClass::SchurianUniprimitive(cfg) => {
            assert!(!cfg.is_clique());
            assert_eq!(cfg.domain_size(), 15);
            let soj = split_or_johnson_search(&cfg, Rational::new(2, 3)).unwrap();
            assert!(!soj.branch_trace.is_empty());
        }
        other => panic!("expected SchurianUniprimitive under CFSG-free path, got {other:?}"),
    }
}

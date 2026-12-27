// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[WO-05]` Tests for twin detection, constructive Johnson scheme identification
//! (`Ex. B.15` verbatim matrix, small-$m$ $J(5,2)/J(7,3)$, and the killer `T(8)` vs 3 Chang
//! `SRG(28, 12, 6, 4)` discrimination), Design Lemma (`Prop. 5.1`), and full 3-part
//! Split-or-Johnson (`Thm. 5.3`, `Prop. 5.7`, `Prop. 5.8` with Jan 2017 UPCC fix) plus
//! relabeling replay equivariance.

use std::collections::BTreeSet;

use lb_comb::{
    bipartite_soj, build_johnson_scheme, coherent_soj, design_lemma, identify_johnson_scheme,
    split_or_johnson_all_candidates, split_or_johnson_replay, split_or_johnson_search,
    twin_classes_kconfig, weisfeiler_leman_k, wl_2, BipartiteGraph, ClassicalCoherentConfig,
    ClassicalConfig, Color, DesignOutcome, KConfig, Rational, SojOutcome,
};
use lb_perm::{Perm, Point};

/// Minimal graph6 parser local to `lb-comb` tests (since `lb-comb` sits below `lb-graph` in the crate DAG)
/// for reading `tests/data/chang_srg28.g6`.
fn parse_graph6_to_classical(line: &str) -> ClassicalCoherentConfig {
    let bytes = line.trim().as_bytes();
    let n = (bytes[0] - 63) as usize;
    let data = &bytes[1..];
    let mut adj = vec![false; n * n];
    let mut bit_idx = 0usize;
    for j in 1..n {
        for i in 0..j {
            let b = data[bit_idx / 6] - 63;
            let shift = 5 - (bit_idx % 6);
            if ((b >> shift) & 1) != 0 {
                adj[i * n + j] = true;
                adj[j * n + i] = true;
            }
            bit_idx += 1;
        }
    }
    ClassicalConfig::from_undirected_adj(n, |u, v| adj[u * n + v])
        .into_coherent()
        .expect("SRG graph6 fixture must be coherent")
}

fn seeded_perm(n: usize, mut seed: u64) -> Perm {
    let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
    for i in (1..n).rev() {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let j = ((seed >> 33) as usize) % (i + 1);
        imgs.swap(i, j);
    }
    Perm::try_from_images(imgs).unwrap()
}

/// Builds the Paley graph Paley(q) for prime q ≡ 1 (mod 4) (uniprimitive SRG).
fn paley_prime(q: usize) -> ClassicalCoherentConfig {
    let mut is_qr = vec![false; q];
    for a in 1..q {
        is_qr[(a * a) % q] = true;
    }
    ClassicalConfig::from_undirected_adj(q, |u, v| {
        let d = (u + q - v) % q;
        is_qr[d]
    })
    .into_coherent()
    .expect("Paley(q) is coherent")
}

/// `[HBD §B, Ex. B.15 (johnson), pp. 45 & 51]` Verbatim 15x15 matrix test!
#[test]
fn golden_ex_b15_verbatim_15x15_johnson_matrix() {
    // Exact verbatim transcription from BDHv8.tex lines 2448-2476:
    let matrix_rows: [&str; 15] = [
        "xzyyzyyzzzyyzzz", // v1
        "zxyzzyyyzyzzzzy", // v2
        "yyxyyzzzyzzzzzy", // v3
        "yzyxzzzyzyzzyyz", // v4
        "zzyzxyyzyzzzyyz", // v5
        "yyzzyxzzzyzyyzz", // v6
        "yyzzyzxyzzyzzyz", // v7
        "zyzyzzyxyzzyyzz", // v8
        "zzyzyzzyxyyyzzz", // v9
        "zyzyzyzzyxyzzyz", // v10
        "yzzzzzyzyyxzyzy", // v11
        "yzzzzyzyyzzxzyy", // v12
        "zzzyyyzyzzyzxzy", // v13
        "zzzyyzyzzyzyzxy", // v14
        "zyyzzzzzzzyyyyx", // v15
    ];

    let mut raw = Vec::with_capacity(15 * 15);
    for (r, row) in matrix_rows.iter().enumerate() {
        assert_eq!(row.len(), 15, "row {r} length");
        for ch in row.chars() {
            let col: Color = match ch {
                'x' => 0,
                'y' => 1,
                'z' => 2,
                _ => unreachable!(),
            };
            raw.push(col);
        }
    }
    let cfg = ClassicalConfig::from_matrix(15, raw)
        .unwrap()
        .into_coherent()
        .unwrap();
    let emb = identify_johnson_scheme(&cfg).expect("Ex. B.15 matrix is J(6, 2)");
    assert_eq!(emb.m, 6);
    assert_eq!(emb.k, 2);

    // Expected 6 ground-element stars from [HBD §B, p. 51, ll. 2825-2826] (converted from 1-based to 0-based):
    let mut expected_stars: Vec<Vec<u32>> = vec![
        vec![0, 4, 7, 9, 14],  // lambda_1 = {v1, v5, v8, v10, v15}
        vec![0, 1, 8, 12, 13], // lambda_2 = {v1, v2, v9, v13, v14}
        vec![1, 3, 4, 10, 11], // lambda_3 = {v2, v4, v5, v11, v12}
        vec![2, 6, 9, 11, 12], // lambda_4 = {v3, v7, v10, v12, v13}
        vec![2, 5, 7, 10, 13], // lambda_5 = {v3, v6, v8, v11, v14}
        vec![3, 5, 6, 8, 14],  // lambda_6 = {v4, v6, v7, v9, v15}
    ];
    expected_stars.sort();
    assert_eq!(emb.ground_sets, expected_stars);
}

/// Tests constructive Johnson identification across J(m, 2) (5 <= m <= 10), J(7, 3), J(8, 3),
/// and non-Johnson SRGs including the killer `T(8)` vs 3 Chang graphs (`SRG(28, 12, 6, 4)`).
#[test]
fn johnson_identification_and_chang_srg28_killer_test() {
    // 1. Positive Johnson schemes (including small-m 2k+1 <= m < 3k: J(5,2), J(7,3), J(8,3),
    //    valency tie J(7,2), and larger J(8,2)..J(10,2)).
    for (m, k) in [
        (5, 2),
        (6, 2),
        (7, 2),
        (8, 2),
        (9, 2),
        (10, 2),
        (7, 3),
        (8, 3),
        (9, 3),
    ] {
        let j_cfg = build_johnson_scheme(m, k);
        // Relabel randomly to ensure zero dependence on lexicographic vertex order!
        let pi = seeded_perm(j_cfg.domain_size(), (m * 100 + k) as u64);
        let relabeled = j_cfg
            .config()
            .relabel(&pi)
            .unwrap()
            .into_coherent()
            .unwrap();
        let emb = identify_johnson_scheme(&relabeled)
            .unwrap_or_else(|| panic!("must identify J({m}, {k})"));
        assert_eq!((emb.m, emb.k), (m, k));
    }

    // 2. Negative tests: Paley(9), Paley(13), Shrikhande SRG(16, 6, 2, 2).
    let paley9 =
        ClassicalConfig::from_undirected_adj(9, |u, v| (u / 3) == (v / 3) || (u % 3) == (v % 3))
            .into_coherent()
            .unwrap();
    assert!(identify_johnson_scheme(&paley9).is_none());
    assert!(identify_johnson_scheme(&paley_prime(13)).is_none());

    let shrikhande = ClassicalConfig::from_undirected_adj(16, |u, v| {
        let dr = ((u / 4) + 4 - (v / 4)) % 4;
        let dc = ((u % 4) + 4 - (v % 4)) % 4;
        matches!(
            (dr, dc),
            (1, 0) | (3, 0) | (0, 1) | (0, 3) | (1, 1) | (3, 3)
        )
    })
    .into_coherent()
    .unwrap();
    assert!(identify_johnson_scheme(&shrikhande).is_none());

    // 3. KILLER TEST: tests/data/chang_srg28.g6 contains T(8) = J(8, 2) + the 3 Chang graphs!
    // All 4 have IDENTICAL SRG(28, 12, 6, 4) intersection tables, yet ONLY T(8) is Johnson!
    let data_path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/data/chang_srg28.g6"
    );
    let content = std::fs::read_to_string(data_path).expect("chang_srg28.g6 must exist");
    let lines: Vec<&str> = content.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines.len(), 4);

    let configs: Vec<ClassicalCoherentConfig> = lines
        .iter()
        .map(|line| parse_graph6_to_classical(line))
        .collect();

    // All 4 share the exact same SRG(28, 12, 6, 4) intersection table!
    for (idx, c) in configs.iter().enumerate() {
        assert_eq!(c.domain_size(), 28);
        assert!(c.is_uniprimitive());
        assert_eq!(
            c.intersection_table(),
            configs[0].intersection_table(),
            "graph {idx} must have identical SRG(28,12,6,4) parameters to T(8)"
        );
    }

    // T(8) -> Some(J(8, 2))!
    let emb_t8 = identify_johnson_scheme(&configs[0]).expect("T(8) MUST identify as J(8, 2)");
    assert_eq!((emb_t8.m, emb_t8.k), (8, 2));

    // All 3 Chang graphs -> None!
    for (idx, chang) in configs[1..].iter().enumerate() {
        assert!(
            identify_johnson_scheme(chang).is_none(),
            "Chang graph {} is NOT Johnson and MUST return None!",
            idx + 1
        );
    }
}

#[test]
fn design_lemma_on_coherent_kconfigs() {
    // 1. 2-ary coherent configuration of C_6 (after 2-WL, homogeneous, non-clique, no twins).
    let c6 = ClassicalConfig::from_undirected_adj(6, |u, v| {
        let d = u.abs_diff(v);
        d == 1 || d == 5
    });
    let (coh_c6, _) = wl_2(&c6).unwrap();
    let k_c6 = coh_c6.config().to_kconfig();
    assert_eq!(twin_classes_kconfig(&k_c6).len(), 6);
    let out = design_lemma(&k_c6, Rational::new(1, 2)).unwrap();
    match out {
        DesignOutcome::NonCliqueDominant {
            pinned,
            dominant_set,
            induced_2config,
            ..
        } => {
            assert!(pinned.is_empty());
            assert_eq!(dominant_set.len(), 6);
            assert!(!induced_2config.is_clique());
        }
        DesignOutcome::AlphaColoring { .. } => panic!("C_6 at ell=0 is homogeneous non-clique"),
    }

    // 2. 3-ary coherent configuration where 2-skeleton IS a clique (2-transitive Fano plane
    //    3-uniform hypergraph on m = 7 points, Aut = PSL(2, 7)) -> Design Lemma must pin ell = 1!
    let m = 7usize;
    let mut fano_lines = BTreeSet::new();
    for i in 0..m {
        let mut triple = [i, (i + 1) % m, (i + 3) % m];
        triple.sort();
        fano_lines.insert(triple);
    }
    let mut raw = vec![0 as Color; m * m * m];
    for a in 0..m {
        for b in 0..m {
            for c in 0..m {
                let idx = (a * m + b) * m + c;
                let col = if a == b && b == c {
                    0
                } else if a == b {
                    1
                } else if a == c {
                    2
                } else if b == c {
                    3
                } else {
                    let mut triple = [a, b, c];
                    triple.sort();
                    if fano_lines.contains(&triple) {
                        4
                    } else {
                        5
                    }
                };
                raw[idx] = col;
            }
        }
    }
    let cfg3 = KConfig::new_checked(m, 3, raw).unwrap();
    let (coh3, _) = weisfeiler_leman_k(&cfg3).unwrap();
    assert_eq!(
        coh3.skeleton(2)
            .unwrap()
            .colors()
            .iter()
            .collect::<BTreeSet<_>>()
            .len(),
        2
    );
    let out3 = design_lemma(&coh3, Rational::new(1, 2)).unwrap();
    assert_eq!(
        out3.pinned().len(),
        1,
        "must pin ell = 1 point when 2-skeleton is a clique on Fano 3-config"
    );
    match out3 {
        DesignOutcome::NonCliqueDominant {
            dominant_set,
            induced_2config,
            ..
        } => {
            assert_eq!(dominant_set.len(), 6);
            assert!(!induced_2config.is_clique());
        }
        DesignOutcome::AlphaColoring { .. } => {
            panic!("Fano 3-config with alpha=1/2 has dominant non-clique class of size 6 after pinning 1 point")
        }
    }
}

#[test]
fn split_or_johnson_full_chain_and_relabeling_equivariance() {
    let alpha = Rational::new(2, 3);

    // 1. Imprimitive homogeneous config (C_4): hits "soj.imprimitive" with 0 pinned points!
    let c4 = ClassicalConfig::from_undirected_adj(4, |u, v| {
        let d = u.abs_diff(v);
        d == 1 || d == 3
    })
    .into_coherent()
    .unwrap();
    let res_c4 = split_or_johnson_search(&c4, alpha).unwrap();
    assert_eq!(res_c4.branch_trace, vec!["soj.imprimitive"]);
    assert!(res_c4.pin_steps.is_empty());
    assert!(matches!(res_c4.outcome, SojOutcome::Split(_)));

    // 2. T(12) = J(12, 2) (66 vertices): C_aqua has size 45 > (2/3)*66 = 44!
    //    Exercises the ENTIRE 3-part chain: Thm. 5.3 -> Prop. 5.7 -> Design Lemma -> Prop. 5.8
    //    (imprimitive C_2 contraction from 20 to 10 blocks!) -> Complete hypergraph Johnson(10, 2)!!
    let t12 = build_johnson_scheme(12, 2);
    let res_t12 = split_or_johnson_search(&t12, alpha).unwrap();
    assert!(res_t12.branch_trace.contains(&"soj.uniprimitive"));
    assert!(res_t12
        .branch_trace
        .contains(&"soj.bipartite.complete_johnson"));
    match &res_t12.outcome {
        SojOutcome::Johnson { subset, embedding } => {
            assert_eq!(subset.len(), 45);
            assert_eq!((embedding.m, embedding.k), (10, 2));
        }
        SojOutcome::Split(_) => panic!("T(12) must uncover the embedded J(10, 2) on 45 vertices!"),
    }
    // Verify exact relabeling replay equivariance on T(12)!
    let pi66 = seeded_perm(66, 2026);
    let t12_pi = t12
        .config()
        .relabel(&pi66)
        .unwrap()
        .into_coherent()
        .unwrap();
    let mapped_wits = res_t12.map_witnesses(&pi66);
    let rep_t12 = split_or_johnson_replay(&t12_pi, alpha, &mapped_wits).unwrap();
    let mut expected_stars: Vec<Vec<u32>> = res_t12
        .outcome
        .canonical_ambient_johnson_stars()
        .unwrap()
        .into_iter()
        .map(|s| {
            let mut m: Vec<u32> = s.into_iter().map(|v| pi66.apply(v)).collect();
            m.sort_unstable();
            m
        })
        .collect();
    expected_stars.sort();
    assert_eq!(
        rep_t12.outcome.canonical_ambient_johnson_stars().unwrap(),
        expected_stars
    );

    // 3. All 4 SRG(28, 12, 6, 4) graphs (T(8) + 3 Chang graphs), Paley(13), Paley(17),
    //    Rook(4, 4), Shrikhande: verify valid Split-or-Johnson output AND exact relabeling replay!
    let data_path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/data/chang_srg28.g6"
    );
    let content = std::fs::read_to_string(data_path).unwrap();
    let mut suite: Vec<(&str, ClassicalCoherentConfig)> = content
        .lines()
        .filter(|l| !l.trim().is_empty())
        .enumerate()
        .map(|(i, l)| {
            let name = match i {
                0 => "T(8)",
                1 => "Chang1",
                2 => "Chang2",
                _ => "Chang3",
            };
            (name, parse_graph6_to_classical(l))
        })
        .collect();

    suite.push(("Paley(13)", paley_prime(13)));
    suite.push(("Paley(17)", paley_prime(17)));
    suite.push((
        "Rook(4,4)",
        ClassicalConfig::from_undirected_adj(16, |u, v| (u / 4) == (v / 4) || (u % 4) == (v % 4))
            .into_coherent()
            .unwrap(),
    ));
    suite.push((
        "Shrikhande",
        ClassicalConfig::from_undirected_adj(16, |u, v| {
            let dr = ((u / 4) + 4 - (v / 4)) % 4;
            let dc = ((u % 4) + 4 - (v % 4)) % 4;
            matches!(
                (dr, dc),
                (1, 0) | (3, 0) | (0, 1) | (0, 3) | (1, 1) | (3, 3)
            )
        })
        .into_coherent()
        .unwrap(),
    ));

    for (idx, (name, cfg)) in suite.iter().enumerate() {
        let res = split_or_johnson_search(cfg, alpha)
            .unwrap_or_else(|e| panic!("Split-or-Johnson failed on {name}: {e}"));
        let pi = seeded_perm(cfg.domain_size(), (idx as u64 + 1) * 99991);
        let relabeled = cfg.config().relabel(&pi).unwrap().into_coherent().unwrap();
        let mapped = res.map_witnesses(&pi);
        let replayed = split_or_johnson_replay(&relabeled, alpha, &mapped)
            .unwrap_or_else(|e| panic!("Replay failed on {name}: {e}"));

        match (&res.outcome, &replayed.outcome) {
            (SojOutcome::Split(p1), SojOutcome::Split(p2)) => {
                assert!(p1.is_valid_split(2, 3), "{name} invalid split");
                assert_eq!(&p1.relabel(&pi).unwrap(), p2, "{name} replay mismatch");
            }
            (SojOutcome::Johnson { .. }, SojOutcome::Johnson { .. }) => {
                let mut s1: Vec<Vec<u32>> = res
                    .outcome
                    .canonical_ambient_johnson_stars()
                    .unwrap()
                    .into_iter()
                    .map(|s| {
                        let mut m: Vec<u32> = s.into_iter().map(|v| pi.apply(v)).collect();
                        m.sort_unstable();
                        m
                    })
                    .collect();
                s1.sort();
                assert_eq!(
                    replayed.outcome.canonical_ambient_johnson_stars().unwrap(),
                    s1
                );
            }
            _ => panic!("{name} outcome kind changed under replay"),
        }

        // Verify `split_or_johnson_all_candidates` on relabeled graph contains the exact replayed outcome!
        let all_cands = split_or_johnson_all_candidates(&relabeled, alpha, &res.pin_steps).unwrap();
        assert!(
            all_cands.contains(&replayed.outcome),
            "{name}: all_candidates must contain exact pi-image outcome"
        );
    }
}

/// Directly tests `coherent_soj` (`Prop. 5.8`) Jan 2017 UPCC non-forking fix on the exact
/// 2-class coherent configuration $C_1 = \binom{[7]}{3}$ (35 vertices, uniprimitive $\mathscr{J}(7,3)$)
/// $\sqcup$ $C_2 = \binom{[7]}{2}$ (21 vertices, uniprimitive $\mathscr{J}(7,2)$), where cross-color
/// $|A \cap B| = 1$ has degree $20 > 35/2$ (`violet`) and `blue` has degree $10 < 21/2$,
/// plus standalone `bipartite_soj` (`Prop. 5.7`)!
#[test]
fn coherent_soj_upcc_jan2017_fix_and_standalone_bipartite() {
    let mut triples = Vec::new();
    for a in 0..7usize {
        for b in (a + 1)..7 {
            for c in (b + 1)..7 {
                triples.push([a, b, c]);
            }
        }
    }
    let mut pairs = Vec::new();
    for a in 0..7usize {
        for b in (a + 1)..7 {
            pairs.push([a, b]);
        }
    }
    let n1 = triples.len(); // 35
    let n2 = pairs.len(); // 21
    let total = n1 + n2; // 56

    // Build the exact 2-class association configuration on C(7,3) U C(7,2) colored by intersection size!
    let mut keys = Vec::with_capacity(total * total);
    let inter_size = |u: usize, v: usize| -> u32 {
        match (u < n1, v < n1) {
            (true, true) => triples[u].iter().filter(|x| triples[v].contains(x)).count() as u32,
            (true, false) => triples[u]
                .iter()
                .filter(|x| pairs[v - n1].contains(x))
                .count() as u32,
            (false, true) => pairs[u - n1]
                .iter()
                .filter(|x| triples[v].contains(x))
                .count() as u32,
            (false, false) => pairs[u - n1]
                .iter()
                .filter(|x| pairs[v - n1].contains(x))
                .count() as u32,
        }
    };
    for a in 0..total {
        for b in 0..total {
            keys.push((
                a == b,
                u8::from(a >= n1),
                u8::from(b >= n1),
                inter_size(a, b),
            ));
        }
    }
    let indexed = lb_comb::canonical_index(&keys);
    let coh = ClassicalConfig::from_matrix(total, indexed.colors)
        .unwrap()
        .into_coherent()
        .expect("C(7,3) U C(7,2) intersection configuration is coherent");

    let c1: Vec<u32> = (0..n1 as u32).collect();
    let c2: Vec<u32> = (n1 as u32..total as u32).collect();
    let xc1 = coh.induce_subset(&c1).unwrap().into_coherent().unwrap();
    let xc2 = coh.induce_subset(&c2).unwrap().into_coherent().unwrap();
    assert!(xc1.is_uniprimitive());
    assert!(xc2.is_uniprimitive());

    let (coh_out, trace) = coherent_soj(&coh, &c1, &c2).unwrap();
    assert_eq!(trace, vec!["soj.coherent.c2_prim_upcc_fix"]);
    match coh_out {
        lb_comb::CoherentSojOutcome::ReducedBipartite {
            graph,
            w2_witnesses,
            discarded_c1,
        } => {
            assert_eq!(graph.len_v1(), 20); // |L_violet(y)| = 20 > 35/2
            assert_eq!(graph.len_v2(), 10); // |L_blue(y)| = 10 < 21/2
            assert_eq!(w2_witnesses.len(), 10);
            assert_eq!(discarded_c1.len(), 15);
            assert!(graph.is_semiregular());
            assert!(!graph.is_empty_edges() && !graph.is_complete());
        }
        lb_comb::CoherentSojOutcome::SplitC1(_) => {
            panic!("J(7,3) U J(7,2) must take the UPCC ReducedBipartite fix")
        }
    }

    // Standalone bipartite_soj on complete 2-uniform hypergraph on 9 vertices -> J(9, 2)!
    let mut b_edges = Vec::new();
    let mut v1_subs = Vec::new();
    for a in 0..9usize {
        for b in (a + 1)..9 {
            v1_subs.push((a, b));
            for j in 0..9 {
                b_edges.push(j == a || j == b);
            }
        }
    }
    let bg = BipartiteGraph::new(
        (0..v1_subs.len() as u32).collect(),
        (0..9u32).collect(),
        b_edges,
    )
    .unwrap();
    let b_res = bipartite_soj(&bg, Rational::new(2, 3)).unwrap();
    match b_res.outcome {
        SojOutcome::Johnson { subset, embedding } => {
            assert_eq!(subset.len(), 36);
            assert_eq!((embedding.m, embedding.k), (9, 2));
        }
        SojOutcome::Split(_) => panic!("complete 2-hypergraph must return Johnson(9, 2)"),
    }
}

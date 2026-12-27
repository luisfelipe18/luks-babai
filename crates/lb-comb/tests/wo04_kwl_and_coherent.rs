// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[WO-04]` Golden Appendix B tests (`Ex. B.4`, `Ex. B.9`, `Ex. B.11`, `Ex. B.12`, `Ex. B.13`),
//! k-WL vs 2-WL parity, Schurian coherent configurations, skeletons/pointed restrictions,
//! and colored alpha-partition invariants.

use lb_comb::{
    f1_to_partition_structure, f2_to_configuration, is_valid_configuration, weisfeiler_leman_k,
    wl_2, ClassicalCoherentConfig, ClassicalConfig, Color, ColorClassPartition, ColoredPartition,
    RelStructure,
};
use lb_perm::{Perm, PermGroup, Point};
use proptest::prelude::*;

/// `[HBD Ex. B.4]` Z/3Z with c(x, y) = (x - y) mod 3 is coherent, whereas its induced
/// substructure on {0, 1} is a valid configuration but NOT coherent.
#[test]
fn golden_ex_b4_z3_and_induced_substructure() {
    let mut raw = Vec::with_capacity(9);
    for x in 0..3usize {
        for y in 0..3usize {
            raw.push(((x + 3 - y) % 3) as Color);
        }
    }
    let z3 = ClassicalConfig::from_matrix(3, raw).unwrap();
    assert!(z3.is_valid_configuration());
    assert!(z3.verify_coherence());

    let coh = z3.clone().into_coherent().unwrap();
    assert!(coh.is_homogeneous());
    assert!(coh.is_primitive());
    assert!(coh.is_uniprimitive());
    assert_eq!(coh.transpose_color(0), 0);
    assert_eq!(coh.transpose_color(1), 2);
    assert_eq!(coh.transpose_color(2), 1);

    // Induced substructure on {0, 1}: still a valid configuration, NOT coherent!
    let induced = z3.induce_subset(&[0, 1]).unwrap();
    assert!(induced.is_valid_configuration());
    assert!(!induced.verify_coherence());

    // Same check via general KConfig API.
    let k_z3 = z3.to_kconfig();
    assert!(is_valid_configuration(&k_z3));
    assert!(k_z3.verify_coherence());
    let k_ind = k_z3.induce_subset(&[0, 1]).unwrap();
    assert!(is_valid_configuration(&k_ind));
    assert!(!k_ind.verify_coherence());
}

/// `[HBD Ex. B.11]` P_3, P_5, C_6 fail verify_coherence() pre-F3 and pass post-F3;
/// C_4 passes verify_coherence() immediately (0 WL split rounds).
#[test]
fn golden_ex_b11_paths_and_cycles() {
    let make_path = |n: usize| ClassicalConfig::from_undirected_adj(n, |u, v| u.abs_diff(v) == 1);
    let make_cycle = |n: usize| {
        ClassicalConfig::from_undirected_adj(n, |u, v| {
            let d = u.abs_diff(v);
            d == 1 || d == n - 1
        })
    };

    for cfg in [make_path(3), make_path(5), make_cycle(6)] {
        assert!(cfg.is_valid_configuration());
        assert!(!cfg.verify_coherence());
        let (coh, palettes) = wl_2(&cfg).unwrap();
        assert!(coh.verify_coherence());
        assert!(palettes.len() >= 2, "must take at least 1 split round");

        // Exact parity between general weisfeiler_leman_k(k=2) and fast wl_2!
        let (k_coh, k_palettes) = weisfeiler_leman_k(&cfg.to_kconfig()).unwrap();
        assert_eq!(k_coh.colors(), coh.colors());
        assert_eq!(k_palettes.len(), palettes.len());
    }

    // C_4 is already coherent before F3!
    let c4 = make_cycle(4);
    assert!(c4.is_valid_configuration());
    assert!(c4.verify_coherence());
    let (coh_c4, palettes_c4) = wl_2(&c4).unwrap();
    assert_eq!(palettes_c4.len(), 1, "C_4 must require 0 split rounds");
    assert!(coh_c4.is_homogeneous());
    // C_4 non-edge relation (diagonal opposite pairs) is disconnected into two K_2 components -> imprimitive!
    assert!(!coh_c4.is_primitive());
    let (_, comps) = coh_c4.reddest_disconnected_relation().unwrap().unwrap();
    assert_eq!(comps, vec![vec![0, 2], vec![1, 3]]);
}

/// `[HBD Ex. B.12]` Strongly regular graphs: Petersen, Paley(9), Rook(4,4), and Shrikhande
/// are coherent directly from their 3-color {vertex, edge, non-edge} configuration;
/// Rook(4,4) and Shrikhande (both SRG(16, 6, 2, 2)) yield IDENTICAL intersection tables under wl_2.
#[test]
fn golden_ex_b12_srg_and_rook_vs_shrikhande() {
    // 1. Petersen graph SRG(10, 3, 0, 1).
    let pet_edges = [
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 0),
        (0, 5),
        (1, 6),
        (2, 7),
        (3, 8),
        (4, 9),
        (5, 7),
        (7, 9),
        (9, 6),
        (6, 8),
        (8, 5),
    ];
    let petersen = ClassicalConfig::from_undirected_adj(10, |u, v| {
        pet_edges.contains(&(u, v)) || pet_edges.contains(&(v, u))
    });
    assert!(petersen.verify_coherence());
    let (coh_pet, pal_pet) = wl_2(&petersen).unwrap();
    assert_eq!(pal_pet.len(), 1);
    assert!(coh_pet.is_uniprimitive());
    // Verify Ex. B.12 formulas: k=3, lambda=0, mu=1 (0=vertex, 1=edge, 2=non-edge).
    assert_eq!(coh_pet.gamma(1, 1, 0), 3);
    assert_eq!(coh_pet.gamma(1, 1, 1), 0);
    assert_eq!(coh_pet.gamma(1, 1, 2), 1);

    // 2. Paley(9) = SRG(9, 4, 1, 2) = K_3 □ K_3 (Rook(3,3)).
    let paley9 = ClassicalConfig::from_undirected_adj(9, |u, v| {
        let (r1, c1) = (u / 3, u % 3);
        let (r2, c2) = (v / 3, v % 3);
        r1 == r2 || c1 == c2
    });
    assert!(paley9.verify_coherence());
    let (coh_p9, _) = wl_2(&paley9).unwrap();
    assert!(coh_p9.is_uniprimitive());
    assert_eq!(coh_p9.gamma(1, 1, 0), 4);
    assert_eq!(coh_p9.gamma(1, 1, 1), 1);
    assert_eq!(coh_p9.gamma(1, 1, 2), 2);

    // 3. Rook(4, 4) = SRG(16, 6, 2, 2).
    let rook44 = ClassicalConfig::from_undirected_adj(16, |u, v| {
        let (r1, c1) = (u / 4, u % 4);
        let (r2, c2) = (v / 4, v % 4);
        r1 == r2 || c1 == c2
    });
    assert!(rook44.verify_coherence());
    let (coh_rook, pal_rook) = wl_2(&rook44).unwrap();
    assert_eq!(pal_rook.len(), 1);
    assert!(coh_rook.is_uniprimitive());

    // 4. Shrikhande graph = Cayley(Z_4 x Z_4, {±(1,0), ±(0,1), ±(1,1)}) = SRG(16, 6, 2, 2).
    let shrikhande = ClassicalConfig::from_undirected_adj(16, |u, v| {
        let dr = ((u / 4) + 4 - (v / 4)) % 4;
        let dc = ((u % 4) + 4 - (v % 4)) % 4;
        matches!(
            (dr, dc),
            (1, 0) | (3, 0) | (0, 1) | (0, 3) | (1, 1) | (3, 3)
        )
    });
    assert!(shrikhande.verify_coherence());
    let (coh_shrik, pal_shrik) = wl_2(&shrikhande).unwrap();
    assert_eq!(pal_shrik.len(), 1);
    assert!(coh_shrik.is_uniprimitive());

    // Identical intersection numbers and WL-2 palettes on non-isomorphic Rook(4,4) and Shrikhande!
    assert_eq!(
        coh_rook.intersection_table(),
        coh_shrik.intersection_table()
    );
    assert_eq!(pal_rook, pal_shrik);
    assert_eq!(coh_rook.gamma(1, 1, 0), 6);
    assert_eq!(coh_rook.gamma(1, 1, 1), 2);
    assert_eq!(coh_rook.gamma(1, 1, 2), 2);

    // Sanity check they really are non-isomorphic: Rook(4,4) has K_4 cliques (every row/col),
    // while Shrikhande has NO K_4 cliques!
    let has_k4 = |cfg: &ClassicalConfig| -> bool {
        let m = cfg.domain_size();
        for a in 0..m {
            for b in (a + 1)..m {
                if cfg.color(a, b) != 1 {
                    continue;
                }
                for c in (b + 1)..m {
                    if cfg.color(a, c) != 1 || cfg.color(b, c) != 1 {
                        continue;
                    }
                    for d in (c + 1)..m {
                        if cfg.color(a, d) == 1 && cfg.color(b, d) == 1 && cfg.color(c, d) == 1 {
                            return true;
                        }
                    }
                }
            }
        }
        false
    };
    assert!(has_k4(&rook44));
    assert!(!has_k4(&shrikhande));
}

/// `[HBD Ex. B.13]` Symmetric BIBD (Fano plane 2-(7,3,1)) 4-color configuration is coherent
/// and homogeneous (wl_2 makes 0 splits), whereas non-symmetric BIBD 2-(6,3,2) is non-coherent,
/// splits points from blocks, and splits block-block pairs by intersection size!
#[test]
fn golden_ex_b13_fano_vs_nonsymmetric_bibd() {
    // Helper building the 4-color point-block configuration from [HBD Ex. B.13]:
    // 0 = V (x == y)
    // 1 = W (same side, x != y)
    // 2 = B (incident point-block or block-point)
    // 3 = D (non-incident point-block or block-point)
    let build_bibd_config = |v: usize, blocks: &[&[usize]]| -> ClassicalConfig {
        let b = blocks.len();
        let n = v + b;
        let mut raw = vec![0 as Color; n * n];
        for x in 0..n {
            for y in 0..n {
                raw[x * n + y] = if x == y {
                    0 // V
                } else if (x < v && y < v) || (x >= v && y >= v) {
                    1 // W
                } else {
                    let (pt, blk) = if x < v { (x, y - v) } else { (y, x - v) };
                    if blocks[blk].contains(&pt) {
                        2 // B
                    } else {
                        3 // D
                    }
                };
            }
        }
        ClassicalConfig::from_matrix(n, raw).unwrap()
    };

    // 1. Fano plane 2-(7, 3, 1): 7 points, 7 lines (cyclic difference set {0, 1, 3} mod 7).
    let fano_blocks_vec: Vec<[usize; 3]> = (0..7).map(|i| [i, (i + 1) % 7, (i + 3) % 7]).collect();
    let fano_refs: Vec<&[usize]> = fano_blocks_vec.iter().map(|b| b.as_slice()).collect();
    let fano = build_bibd_config(7, &fano_refs);

    assert!(fano.is_valid_configuration());
    assert!(fano.verify_coherence());
    let (coh_fano, pal_fano) = wl_2(&fano).unwrap();
    assert_eq!(
        pal_fano.len(),
        1,
        "Fano 4-color config must need 0 WL-2 splits"
    );
    assert!(coh_fano.is_homogeneous());
    // Check Ex. B.13 formulas (v=7, u=3, lambda=1):
    assert_eq!(coh_fano.gamma(1, 1, 0), 6); // v - 1
    assert_eq!(coh_fano.gamma(2, 2, 0), 3); // u
    assert_eq!(coh_fano.gamma(3, 3, 0), 4); // v - u
    assert_eq!(coh_fano.gamma(2, 2, 1), 1); // lambda

    // 2. Non-symmetric BIBD 2-(6, 3, 2): 6 points, 10 blocks.
    let bibd6_blocks: [&[usize]; 10] = [
        &[0, 1, 2],
        &[0, 1, 3],
        &[0, 2, 4],
        &[0, 3, 5],
        &[0, 4, 5],
        &[1, 2, 5],
        &[1, 3, 4],
        &[1, 4, 5],
        &[2, 3, 4],
        &[2, 3, 5],
    ];
    let bibd6 = build_bibd_config(6, &bibd6_blocks);
    assert!(bibd6.is_valid_configuration());
    assert!(!bibd6.verify_coherence());

    let (coh_bibd6, pal_bibd6) = wl_2(&bibd6).unwrap();
    assert!(pal_bibd6.len() >= 2);
    assert!(!coh_bibd6.is_homogeneous());

    // Vertex classes must separate the 6 points and 10 blocks.
    let vclasses = coh_bibd6.vertex_color_classes();
    assert_eq!(vclasses.len(), 2);
    let mut sizes: Vec<usize> = vclasses.iter().map(|(_, vs)| vs.len()).collect();
    sizes.sort_unstable();
    assert_eq!(sizes, vec![6, 10]);

    // Block-block off-diagonal pairs must be split by intersection size (1 vs 2)!
    // Blocks 0={0,1,2} and 1={0,1,3} share 2 points; blocks 0={0,1,2} and 3={0,3,5} share 1 point.
    let c_inter2 = coh_bibd6.color(6, 7);
    let c_inter1 = coh_bibd6.color(6, 9);
    assert_ne!(c_inter2, c_inter1);
}

#[test]
fn schurian_skeletons_pointed_and_colored_partitions() {
    // Schurian coherent config of C_6: homogeneous, imprimitive (even/odd triangle components of distance-2 orbital).
    let c6 = PermGroup::new(
        6,
        vec![Perm::from_cycles(6, &[vec![0, 1, 2, 3, 4, 5]]).unwrap()],
    )
    .unwrap();
    let schur_c6 = ClassicalCoherentConfig::schurian_from_group(&c6).unwrap();
    assert!(schur_c6.is_homogeneous());
    assert!(!schur_c6.is_primitive());
    let (_, comps) = schur_c6.reddest_disconnected_relation().unwrap().unwrap();
    assert!(comps.len() >= 2);
    let cp = ColoredPartition::from_monochromatic_parts(6, comps).unwrap();
    assert!(cp.is_admissible());
    assert!(cp.is_valid_alpha_partition(1, 2)); // max part <= 3 = (1/2)*6!

    // Schurian coherent config of Sym(5) is a clique (2-transitive -> 2 orbitals!).
    let s5 = PermGroup::symmetric(5);
    let schur_s5 = ClassicalCoherentConfig::schurian_from_group(&s5).unwrap();
    assert!(schur_s5.is_clique());
    assert!(schur_s5.is_primitive());
    assert!(!schur_s5.is_uniprimitive());

    // 3-ary coherent configuration -> skeleton(2) and point_prefix(&[0]) remain coherent (Ex. 2.11, 2.13)!
    let mut rel = RelStructure::new(4, 3, 2).unwrap();
    // Add cyclic 3-cycles on Z/4Z.
    for x in 0..4u32 {
        rel.add_tuple(0, &[x, (x + 1) % 4, (x + 2) % 4]).unwrap();
        rel.add_tuple(1, &[x, x, (x + 1) % 4]).unwrap();
    }
    let (part, _) = f1_to_partition_structure(&rel).unwrap();
    let (cfg3, _) = f2_to_configuration(&part).unwrap();
    let (coh3, _) = weisfeiler_leman_k(&cfg3).unwrap();
    assert!(coh3.verify_coherence());

    let skel2 = coh3.skeleton(2).unwrap();
    assert!(skel2.verify_coherence());
    let skel1 = coh3.skeleton(1).unwrap();
    assert!(skel1.verify_coherence());
    let pointed = coh3.point_prefix(&[0]).unwrap();
    assert!(pointed.verify_coherence());

    // ColoredPartition alpha-coloring & alpha-partition validation.
    let col_part = ColoredPartition::from_coloring(6, &[0, 0, 1, 1, 2, 2]).unwrap();
    assert!(!col_part.is_admissible()); // singleton parts
    assert!(col_part.is_valid_alpha_coloring(1, 3)); // max class size 2 <= 6/3
    assert!(!col_part.is_valid_alpha_coloring(1, 4)); // 2 > 6/4

    let mixed = ColoredPartition::from_classes(
        6,
        vec![
            ColorClassPartition {
                color: 0,
                parts: vec![vec![0, 1], vec![2, 3]],
            },
            ColorClassPartition {
                color: 1,
                parts: vec![vec![4, 5]],
            },
        ],
    )
    .unwrap();
    assert!(mixed.is_valid_alpha_partition(1, 3));
    assert!(!mixed.is_valid_alpha_partition(1, 4));
}

fn arb_perm(n: usize) -> impl Strategy<Value = Perm> {
    Just((0..n).map(|i| i as Point).collect::<Vec<_>>())
        .prop_shuffle()
        .prop_map(|imgs| Perm::try_from_images(imgs).unwrap())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    /// `[HBD Ex. B.9]` Random relabeling of a 3-ary relational structure produces IDENTICAL
    /// semantic palettes at F1, F2, and EVERY iteration of F3, and commutes with relabeling!
    #[test]
    fn golden_ex_b9_relabeling_invariance_f1_f2_f3(
        bits0 in prop::collection::vec(any::<bool>(), 64..=64),
        bits1 in prop::collection::vec(any::<bool>(), 64..=64),
        pi in arb_perm(4),
    ) {
        let mut rel = RelStructure::new(4, 3, 2).unwrap();
        for a in 0..4u32 {
            for b in 0..4u32 {
                for c in 0..4u32 {
                    let idx = (a * 16 + b * 4 + c) as usize;
                    if bits0[idx] {
                        rel.add_tuple(0, &[a, b, c]).unwrap();
                    }
                    if bits1[idx] {
                        rel.add_tuple(1, &[a, b, c]).unwrap();
                    }
                }
            }
        }
        let rel_pi = rel.relabel(&pi).unwrap();

        // F1 invariance.
        let (part1, pal1) = f1_to_partition_structure(&rel).unwrap();
        let (part2, pal2) = f1_to_partition_structure(&rel_pi).unwrap();
        prop_assert_eq!(pal1, pal2);

        // F2 invariance.
        let (cfg1, f2_pal1) = f2_to_configuration(&part1).unwrap();
        let (cfg2, f2_pal2) = f2_to_configuration(&part2).unwrap();
        prop_assert_eq!(f2_pal1, f2_pal2);
        prop_assert_eq!(&cfg1.relabel(&pi).unwrap(), &cfg2);

        // F3 (3-WL) invariance at EVERY iteration!
        let (coh1, wl_pal1) = weisfeiler_leman_k(&cfg1).unwrap();
        let (coh2, wl_pal2) = weisfeiler_leman_k(&cfg2).unwrap();
        prop_assert_eq!(wl_pal1, wl_pal2);
        prop_assert_eq!(&coh1.relabel(&pi).unwrap(), &coh2);
        prop_assert!(coh1.verify_coherence());
    }
}

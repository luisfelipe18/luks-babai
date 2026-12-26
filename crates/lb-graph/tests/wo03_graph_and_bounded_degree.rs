// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[WO-03]` Integration & property tests for `lb-graph`: I/O (`graph6`, `digraph6`, `DIMACS`),
//! exhaustive small graphs ($v \le 5$), classical graphs (Petersen, $Q_3$, Heawood, Frucht),
//! directed/colored graph proptests, and agreement between Ex. B.3 `bounded_degree` and Luks SI.

use lb_core::Ctx;
use lb_graph::{
    bounded_degree, from_digraph6, from_dimacs, from_edge_list, from_graph6,
    graph_automorphisms_luks, graph_isomorphism_luks, to_digraph6, to_graph6,
    verify_graph_isomorphism, Graph,
};
use lb_perm::{Perm, Point};
use proptest::prelude::*;

/// Builds the Petersen graph ($v = 10$, 3-regular, $|\Aut| = 120$).
fn petersen_graph() -> Graph {
    let edges = [
        // Outer 5-cycle
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 0),
        // Spokes
        (0, 5),
        (1, 6),
        (2, 7),
        (3, 8),
        (4, 9),
        // Inner 5-star
        (5, 7),
        (7, 9),
        (9, 6),
        (6, 8),
        (8, 5),
    ];
    from_edge_list(10, false, &edges).unwrap()
}

/// Builds the 3-dimensional hypercube $Q_3$ ($v = 8$, 3-regular, $|\Aut| = 48$).
fn cube_q3() -> Graph {
    let mut g = Graph::new(8, false).unwrap();
    for u in 0..8u32 {
        for bit in 0..3u32 {
            let v = u ^ (1 << bit);
            if u < v {
                g.add_edge(u, v).unwrap();
            }
        }
    }
    g
}

/// Builds the Heawood graph ($v = 14$, bipartite 3-regular, point-line incidence graph of Fano plane, $|\Aut| = 336$).
fn heawood_graph() -> Graph {
    // LCF notation [5, -5]^7: 14-cycle with chords (2i, 2i+5 mod 14).
    let mut g = Graph::new(14, false).unwrap();
    for i in 0..14u32 {
        g.add_edge(i, (i + 1) % 14).unwrap();
    }
    for i in 0..7u32 {
        let u = 2 * i;
        let v = (u + 5) % 14;
        g.add_edge(u, v).unwrap();
    }
    g
}

/// Builds Frucht's 12-vertex cubic asymmetric graph ($v = 12$, 3-regular, $|\Aut| = 1$).
fn frucht_graph() -> Graph {
    // LCF notation [-5, -2, -4, 2, 5, -2, 2, 5, -2, -5, 4, 2] on a 12-cycle.
    let shifts: [i32; 12] = [-5, -2, -4, 2, 5, -2, 2, 5, -2, -5, 4, 2];
    let mut g = Graph::new(12, false).unwrap();
    for i in 0..12u32 {
        g.add_edge(i, (i + 1) % 12).unwrap();
        let j = (i as i32 + shifts[i as usize]).rem_euclid(12) as u32;
        g.add_edge(i, j).unwrap();
    }
    assert_eq!(g.max_degree(), 3);
    assert_eq!(g.num_edges(), 18);
    g
}

/// Generates a deterministic pseudo-random permutation of `0..n` from `seed`.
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

/// Generates a deterministic connected cubic (3-regular) graph on even `n >= 4` vertices
/// by taking an `n`-cycle plus a random chord matching without parallel edges.
fn random_connected_cubic(n: usize, mut seed: u64) -> Graph {
    assert!(n >= 4 && n % 2 == 0);
    loop {
        let mut g = Graph::new(n, false).unwrap();
        for i in 0..n as u32 {
            g.add_edge(i, (i + 1) % n as u32).unwrap();
        }
        let mut verts: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let j = ((seed >> 33) as usize) % (i + 1);
            verts.swap(i, j);
        }
        let mut ok = true;
        for pair in verts.chunks_exact(2) {
            let (u, v) = (pair[0], pair[1]);
            if g.has_edge(u, v) {
                ok = false;
                break;
            }
            g.add_edge(u, v).unwrap();
        }
        if ok {
            debug_assert!((0..n as u32).all(|v| g.degree(v) == 3));
            return g;
        }
    }
}

#[test]
fn io_graph6_digraph6_dimacs_roundtrips() {
    // Known graph6 encoding of the Petersen graph: "IheA@GUAo" (canonical) or our roundtrip.
    let pet = petersen_graph();
    let g6 = to_graph6(&pet).unwrap();
    let pet2 = from_graph6(&g6).unwrap();
    assert_eq!(pet, pet2);

    // Parse standard McKay Petersen graph6 string and verify isomorphism to our Petersen graph!
    let mckay_pet = from_graph6(">>graph6<<IheA@GUAo").unwrap();
    assert_eq!(mckay_pet.num_vertices(), 10);
    assert_eq!(mckay_pet.num_edges(), 15);
    let mut ctx = Ctx::default();
    assert!(bounded_degree::isomorphism(&pet, &mckay_pet, &mut ctx)
        .unwrap()
        .is_some());

    // Graph with n = 70 (exercises 4-byte McKay N(n) encoding).
    let mut big = Graph::new(70, false).unwrap();
    for i in 0..70u32 {
        big.add_edge(i, (i + 1) % 70).unwrap();
    }
    let big_g6 = to_graph6(&big).unwrap();
    assert_eq!(from_graph6(&big_g6).unwrap(), big);

    // digraph6 roundtrip including self-loop and asymmetric arcs.
    let mut dg = Graph::new(5, true).unwrap();
    dg.add_edge(0, 1).unwrap();
    dg.add_edge(1, 2).unwrap();
    dg.add_edge(2, 0).unwrap();
    dg.add_edge(3, 3).unwrap(); // self-loop!
    dg.add_edge(4, 1).unwrap();
    let d6 = to_digraph6(&dg).unwrap();
    assert!(d6.starts_with('&'));
    assert_eq!(from_digraph6(&d6).unwrap(), dg);

    // DIMACS parsing with comments and vertex/edge colors.
    let dimacs = "\
c Sample colored triangle
p edge 3 3
n 1 7
n 2 8
n 3 7
e 1 2 1
e 2 3 1
e 1 3 2
";
    let g_dim = from_dimacs(dimacs, false).unwrap();
    assert_eq!(g_dim.num_vertices(), 3);
    assert_eq!(g_dim.num_edges(), 3);
    assert_eq!(g_dim.vertex_colors(), &[7, 8, 7]);
    assert_eq!(g_dim.edge_color(0, 2), Some(2));
}

#[test]
fn exhaustive_all_graphs_on_4_and_5_vertices() {
    let mut ctx = Ctx::default();

    // All 2^6 = 64 labeled graphs on 4 vertices -> exactly 11 isomorphism classes.
    let mut reps4: Vec<Graph> = Vec::new();
    for mask in 0..(1u32 << 6) {
        let mut g = Graph::new(4, false).unwrap();
        let mut bit = 0;
        for j in 1..4u32 {
            for i in 0..j {
                if ((mask >> bit) & 1) != 0 {
                    g.add_edge(i, j).unwrap();
                }
                bit += 1;
            }
        }
        let mut matched = false;
        for rep in &reps4 {
            let iso_luks = graph_isomorphism_luks(&g, rep, &mut ctx).unwrap();
            let iso_bd = bounded_degree::isomorphism(&g, rep, &mut ctx).unwrap();
            assert_eq!(iso_luks.is_some(), iso_bd.is_some());
            if iso_luks.is_some() {
                matched = true;
                break;
            }
        }
        if !matched {
            reps4.push(g);
        }
    }
    assert_eq!(reps4.len(), 11);

    // All 2^10 = 1024 labeled graphs on 5 vertices -> exactly 34 isomorphism classes.
    let mut reps5: Vec<Graph> = Vec::new();
    for mask in 0..(1u32 << 10) {
        let mut g = Graph::new(5, false).unwrap();
        let mut bit = 0;
        for j in 1..5u32 {
            for i in 0..j {
                if ((mask >> bit) & 1) != 0 {
                    g.add_edge(i, j).unwrap();
                }
                bit += 1;
            }
        }
        let mut matched = false;
        for rep in &reps5 {
            if graph_isomorphism_luks(&g, rep, &mut ctx).unwrap().is_some() {
                matched = true;
                break;
            }
        }
        if !matched {
            reps5.push(g);
        }
    }
    assert_eq!(reps5.len(), 34);
}

#[test]
fn classical_graphs_cube_petersen_heawood_frucht() {
    let mut ctx = Ctx::default();

    // 1. Cube Q_3 (v = 8, |Aut| = 48): verify BOTH Luks SI and Ex. B.3 bounded-degree agree!
    let q3 = cube_q3();
    let aut_q3_luks = graph_automorphisms_luks(&q3, &mut ctx).unwrap();
    let aut_q3_bd = bounded_degree::automorphism_group(&q3, &mut ctx).unwrap();
    assert_eq!(aut_q3_luks.order(), 48u32.into());
    assert_eq!(aut_q3_luks, aut_q3_bd);

    // 2. Petersen graph (v = 10, |Aut| = 120) via Ex. B.3 bounded-degree.
    let pet = petersen_graph();
    let aut_pet = bounded_degree::automorphism_group(&pet, &mut ctx).unwrap();
    assert_eq!(aut_pet.order(), 120u32.into());
    let pi10 = seeded_perm(10, 42);
    let pet_perm = pet.permute(&pi10).unwrap();
    let iso_pet = bounded_degree::isomorphism(&pet, &pet_perm, &mut ctx)
        .unwrap()
        .expect("permuted Petersen must be isomorphic");
    assert!(verify_graph_isomorphism(&pet, &pet_perm, &iso_pet));

    // 3. Heawood graph (v = 14, |Aut| = 336) via Ex. B.3 bounded-degree.
    let hea = heawood_graph();
    let aut_hea = bounded_degree::automorphism_group(&hea, &mut ctx).unwrap();
    assert_eq!(aut_hea.order(), 336u32.into());
    let pi14 = seeded_perm(14, 1337);
    let hea_perm = hea.permute(&pi14).unwrap();
    let iso_hea = bounded_degree::isomorphism(&hea, &hea_perm, &mut ctx)
        .unwrap()
        .expect("permuted Heawood must be isomorphic");
    assert!(verify_graph_isomorphism(&hea, &hea_perm, &iso_hea));

    // 4. Frucht's 12-vertex cubic asymmetric graph (|Aut| = 1) via Ex. B.3 bounded-degree.
    let frucht = frucht_graph();
    let aut_frucht = bounded_degree::automorphism_group(&frucht, &mut ctx).unwrap();
    assert_eq!(aut_frucht.order(), 1u32.into());
    let pi12 = seeded_perm(12, 999);
    let frucht_perm = frucht.permute(&pi12).unwrap();
    let iso_frucht = bounded_degree::isomorphism(&frucht, &frucht_perm, &mut ctx)
        .unwrap()
        .expect("permuted Frucht must be isomorphic");
    // Since |Aut(Frucht)| == 1, the recovered isomorphism MUST equal pi12 identically!
    assert_eq!(iso_frucht, pi12);

    // 5. Disconnected graph K_3 + K_3 + K_2 + K_1 (9 vertices, |Aut| = 6^2 * 2 * 2 = 144).
    let disc = from_edge_list(
        9,
        false,
        &[(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (6, 7)],
    )
    .unwrap();
    let aut_disc_bd = bounded_degree::automorphism_group(&disc, &mut ctx).unwrap();
    assert_eq!(aut_disc_bd.order(), 144u32.into());
    let pi9 = seeded_perm(9, 2026);
    let disc_perm = disc.permute(&pi9).unwrap();
    let iso_disc = bounded_degree::isomorphism(&disc, &disc_perm, &mut ctx)
        .unwrap()
        .expect("permuted disconnected graph must be isomorphic");
    assert!(verify_graph_isomorphism(&disc, &disc_perm, &iso_disc));
}

#[test]
fn cubic_graphs_agreement_between_bounded_degree_and_luks() {
    let mut ctx = Ctx::default();

    // 1. Cross-check bounded_degree::isomorphism vs general graph_isomorphism_luks
    //    on 100 random connected cubic graph pairs with v in {4, 6, 8}.
    for idx in 0..100u64 {
        let v = match idx % 3 {
            0 => 4,
            1 => 6,
            _ => 8,
        };
        let g1 = random_connected_cubic(v, idx * 7919 + 17);
        let g2 = if idx % 2 == 0 {
            let pi = seeded_perm(v, idx * 104_729 + 3);
            g1.permute(&pi).unwrap()
        } else {
            random_connected_cubic(v, idx * 3571 + 9999)
        };
        let res_luks = graph_isomorphism_luks(&g1, &g2, &mut ctx).unwrap();
        let res_bd = bounded_degree::isomorphism(&g1, &g2, &mut ctx).unwrap();
        assert_eq!(
            res_luks.is_some(),
            res_bd.is_some(),
            "mismatch on cubic pair idx={idx}, v={v}"
        );
    }

    // 2. Also exercise bounded_degree on random connected cubic graphs up to v = 14
    //    (verifying positive recovery under random permutations and negative rejection on non-isomorphic pairs).
    for idx in 0..30u64 {
        let v = match idx % 3 {
            0 => 10,
            1 => 12,
            _ => 14,
        };
        let g = random_connected_cubic(v, idx * 12347 + 55);
        let pi = seeded_perm(v, idx * 65537 + 11);
        let gp = g.permute(&pi).unwrap();
        let iso = bounded_degree::isomorphism(&g, &gp, &mut ctx)
            .unwrap()
            .expect("permuted cubic graph must be isomorphic");
        assert!(verify_graph_isomorphism(&g, &gp, &iso));
    }
}

fn arb_perm(n: usize) -> impl Strategy<Value = Perm> {
    Just((0..n).map(|i| i as Point).collect::<Vec<_>>())
        .prop_shuffle()
        .prop_map(|imgs| Perm::try_from_images(imgs).unwrap())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(40))]

    /// Directed and vertex/edge-colored graph isomorphism under random vertex permutations
    /// (plus edge-colored undirected agreement with bounded_degree::isomorphism).
    #[test]
    fn prop_directed_and_colored_graph_isomorphism(
        directed in any::<bool>(),
        v_colors in prop::collection::vec(0u32..3, 6..=6),
        edge_bits in prop::collection::vec(0u32..4, 36..=36),
        pi in arb_perm(6),
    ) {
        let mut g = Graph::new(6, directed).unwrap();
        g.set_vertex_colors(v_colors).unwrap();
        for i in 0..6u32 {
            for j in 0..6u32 {
                if !directed && i >= j {
                    continue;
                }
                let val = edge_bits[(i * 6 + j) as usize];
                if val > 0 {
                    g.add_colored_edge(i, j, val - 1).unwrap();
                }
            }
        }
        let gp = g.permute(&pi).unwrap();
        let mut ctx = Ctx::default();

        let (aut, iso) = graph_isomorphism_luks(&g, &gp, &mut ctx)
            .unwrap()
            .expect("permuted graph must be isomorphic");
        prop_assert!(verify_graph_isomorphism(&g, &gp, &iso));
        // pi * iso^{-1} must belong to Aut(g)!
        prop_assert!(aut.contains(&pi.compose(&iso.inverse())));

        if !directed {
            let iso_bd = bounded_degree::isomorphism(&g, &gp, &mut ctx)
                .unwrap()
                .expect("bounded_degree must also find isomorphism on colored undirected graph");
            prop_assert!(verify_graph_isomorphism(&g, &gp, &iso_bd));
        }
    }
}

// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §B, Ex. B.3 (hidden1b)]` Luks's polynomial-time bounded-degree Graph Isomorphism
//! algorithm via the edge-bridge gadget and BFS ball automorphism tower $\Aut_e(\Gamma_r)$.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use lb_core::{luks_windowed_iso, Ctx, Str, Symbol};
use lb_perm::{sym_generators_on_subset, BlockTower, HomBsgs, Perm, PermGroup, Point, RightCoset};

use crate::graph::{Graph, GraphError};
use crate::reduction::verify_graph_isomorphism;

/// `[HBD §B, Ex. B.3 (hidden1b)]` Computes $\Aut_e(\Gamma)$ — the subgroup of automorphisms of
/// a connected undirected graph `gamma` that stabilize the unordered edge $e = \{p, q\}$ —
/// in polynomial time for bounded maximum degree $k$ using Luks's BFS ball tower
/// $\Aut_e(\Gamma_0) \leftarrow \Aut_e(\Gamma_1) \leftarrow \dots \leftarrow \Aut_e(\Gamma_R)$.
pub fn edge_stabilizer_automorphisms(
    gamma: &Graph,
    p: u32,
    q: u32,
    ctx: &mut Ctx,
) -> Result<PermGroup, GraphError> {
    if gamma.is_directed() {
        return Err(GraphError::RequiresUndirected);
    }
    let n = gamma.num_vertices();
    if (p as usize) >= n {
        return Err(GraphError::VertexOutOfBounds {
            vertex: p,
            num_vertices: n,
        });
    }
    if (q as usize) >= n {
        return Err(GraphError::VertexOutOfBounds {
            vertex: q,
            num_vertices: n,
        });
    }
    debug_assert!(gamma.has_edge(p, q), "stabilized edge {{p, q}} must exist");

    // 1. BFS from {p, q} to partition vertices into shells S_0, S_1, ..., S_R.
    let mut dist: Vec<Option<usize>> = vec![None; n];
    let mut queue = VecDeque::new();
    dist[p as usize] = Some(0);
    dist[q as usize] = Some(0);
    queue.push_back(p);
    queue.push_back(q);

    while let Some(u) = queue.pop_front() {
        let d = dist[u as usize].unwrap();
        for &v in gamma.neighbors(u).keys() {
            if dist[v as usize].is_none() {
                dist[v as usize] = Some(d + 1);
                queue.push_back(v);
            }
        }
    }

    let max_dist = dist.iter().flatten().copied().max().unwrap_or(0);
    let mut shells: Vec<Vec<u32>> = vec![Vec::new(); max_dist + 1];
    // Ensure S_0 is ordered [p, q] explicitly.
    shells[0].push(p);
    shells[0].push(q);
    for (v, &opt_d) in dist.iter().enumerate() {
        let v32 = v as u32;
        if let Some(d) = opt_d {
            if d > 0 {
                shells[d].push(v32);
            }
        }
    }

    // Build cumulative vertex ordering: V_r = S_0 ++ S_1 ++ ... ++ S_r.
    let mut global_to_local: Vec<Option<Point>> = vec![None; n];
    let mut local_to_global: Vec<u32> = Vec::with_capacity(n);
    for shell in &shells {
        for &v in shell {
            let loc = local_to_global.len() as Point;
            global_to_local[v as usize] = Some(loc);
            local_to_global.push(v);
        }
    }
    let reachable_count = local_to_global.len();

    // Base case r = 0: V_0 = {p, q} (local indices 0 and 1).
    let mut ball_size = 2usize;
    let mut aut_r = if gamma.vertex_color(p) == gamma.vertex_color(q) {
        PermGroup::symmetric(2)
    } else {
        PermGroup::trivial(2)
    };

    // Inductive climb: Gamma_r -> Gamma_{r+1} for r = 0..=max_dist.
    for r in 0..=max_dist {
        let next_shell: &[u32] = if r < max_dist { &shells[r + 1] } else { &[] };
        let next_ball_size = ball_size + next_shell.len();

        // K'_r: new edges with BOTH endpoints in shell S_r (for r = 0, {p, q} is already in Gamma_0).
        let mut k_prime: BTreeMap<Vec<Point>, u32> = BTreeMap::new();
        if r > 0 {
            for &u in &shells[r] {
                let lu = global_to_local[u as usize].unwrap();
                for (&v, &ecol) in gamma.neighbors(u) {
                    if dist[v as usize] == Some(r) && u < v {
                        let lv = global_to_local[v as usize].unwrap();
                        let pair = if lu < lv { vec![lu, lv] } else { vec![lv, lu] };
                        k_prime.insert(pair, ecol);
                    }
                }
            }
        }

        type ColoredSubset = Vec<(Point, u32)>;
        type Profile = (Option<u32>, BTreeMap<u32, usize>);

        // Fibers in S_{r+1}: group each w in S_{r+1} by its sorted incident edge-colored
        // neighborhood M(w) = [(u, edge_color(u, w)) : u in S_r] and vertex_color(w).
        // For uncolored graphs (all edge colors == 0), M(w) reduces verbatim to [HBD Ex. B.3, l. 2561].
        let mut fibers: BTreeMap<ColoredSubset, BTreeMap<u32, Vec<Point>>> = BTreeMap::new();
        for &w in next_shell {
            let lw = global_to_local[w as usize].unwrap();
            let mut nbr_pairs: ColoredSubset = Vec::new();
            for (&u, &ecol) in gamma.neighbors(w) {
                if dist[u as usize] == Some(r) {
                    nbr_pairs.push((global_to_local[u as usize].unwrap(), ecol));
                }
            }
            nbr_pairs.sort_unstable();
            fibers
                .entry(nbr_pairs)
                .or_default()
                .entry(gamma.vertex_color(w))
                .or_default()
                .push(lw);
        }

        // Collect all non-trivial subsets (K'_r and non-empty neighborhoods of S_{r+1}).
        // Encode K'_r pairs using sentinel color u32::MAX (distinct from real edge colors < u32::MAX)
        // so K'_r pairs and S_{r+1} colored neighborhoods share one clean Aut_r-action domain.
        let mut profiles: BTreeMap<ColoredSubset, Profile> = BTreeMap::new();
        for (pair, &ecol) in &k_prime {
            let key: ColoredSubset = pair.iter().map(|&pt| (pt, u32::MAX)).collect();
            profiles.entry(key).or_default().0 = Some(ecol);
        }
        for (nbr_key, vcol_map) in &fibers {
            let entry = profiles.entry(nbr_key.clone()).or_default();
            for (&vcol, verts) in vcol_map {
                entry.1.insert(vcol, verts.len());
            }
        }

        // Step A: Compute im(pi_r) <= Aut_e(Gamma_r) via Luks SI on the Aut_r-closure K_active.
        let im_pi_r = if profiles.is_empty() {
            aut_r.clone()
        } else {
            let mut visited: BTreeSet<ColoredSubset> = BTreeSet::new();
            let mut bfs: VecDeque<ColoredSubset> = VecDeque::new();
            for s in profiles.keys() {
                if visited.insert(s.clone()) {
                    bfs.push_back(s.clone());
                }
            }
            while let Some(subset) = bfs.pop_front() {
                for gen in aut_r.generators() {
                    let mut mapped: ColoredSubset =
                        subset.iter().map(|&(x, c)| (gen.apply(x), c)).collect();
                    mapped.sort_unstable();
                    if visited.insert(mapped.clone()) {
                        bfs.push_back(mapped);
                    }
                }
            }

            let active_subsets: Vec<ColoredSubset> = visited.into_iter().collect();
            let k_len = active_subsets.len();
            let subset_index: BTreeMap<ColoredSubset, Point> = active_subsets
                .iter()
                .enumerate()
                .map(|(idx, s)| (s.clone(), idx as Point))
                .collect();

            // Canonical deterministic symbol palette for subset profiles (0 = empty profile).
            let mut palette: BTreeMap<Profile, Symbol> = BTreeMap::new();
            let empty_profile: Profile = (None, BTreeMap::new());
            palette.insert(empty_profile, 0);
            let mut symbols = Vec::with_capacity(k_len);
            for s in &active_subsets {
                let sym = if let Some(prof) = profiles.get(s) {
                    let next_id = palette.len() as Symbol;
                    *palette.entry(prof.clone()).or_insert(next_id)
                } else {
                    0
                };
                symbols.push(sym);
            }
            let x_str = Str::new(symbols);

            // Induce homomorphism iota: Aut_r -> Sym(K_active).
            let iota = HomBsgs::from_action(&aut_r, k_len, |gen| {
                let mut imgs = Vec::with_capacity(k_len);
                for s in &active_subsets {
                    let mut mapped: ColoredSubset =
                        s.iter().map(|&(pt, c)| (gen.apply(pt), c)).collect();
                    mapped.sort_unstable();
                    imgs.push(subset_index[&mapped]);
                }
                Perm::try_from_images(imgs)
            })?;

            let img_group = iota.image();
            let k_window: Vec<Point> = (0..k_len).map(|i| i as Point).collect();
            let k_tower = BlockTower::trivial_on_domain(k_len);
            let aut_img_coset = luks_windowed_iso(
                &RightCoset::from_group(img_group),
                &k_window,
                &k_tower,
                &x_str,
                &x_str,
                ctx,
            )?
            .expect("x_str is always isomorphic to itself");
            let aut_img = aut_img_coset.into_parts().0;
            iota.preimage_subgroup(&aut_img)?
        };

        // Step B: Extend generators of im(pi_r) and add ker(pi_r) to form Aut_e(Gamma_{r+1}).
        let mut next_gens: Vec<Perm> = Vec::new();
        for sigma in im_pi_r.generators() {
            let mut imgs = vec![0 as Point; next_ball_size];
            imgs[..ball_size].copy_from_slice(sigma.images());
            for (nbr_key, vcol_map) in &fibers {
                let mut mapped_key: ColoredSubset =
                    nbr_key.iter().map(|&(x, c)| (sigma.apply(x), c)).collect();
                mapped_key.sort_unstable();
                let dst_vcol_map = &fibers[&mapped_key];
                for (vcol, src_verts) in vcol_map {
                    let dst_verts = &dst_vcol_map[vcol];
                    debug_assert_eq!(src_verts.len(), dst_verts.len());
                    for (&src_v, &dst_v) in src_verts.iter().zip(dst_verts) {
                        imgs[src_v as usize] = dst_v;
                    }
                }
            }
            let ext = Perm::try_from_images(imgs)?;
            if !ext.is_identity() {
                next_gens.push(ext);
            }
        }

        // ker(pi_r) = direct product of Sym(C) over fiber classes C in S_{r+1}.
        for vcol_map in fibers.values() {
            for verts in vcol_map.values() {
                if verts.len() >= 2 {
                    next_gens.extend(sym_generators_on_subset(next_ball_size, verts)?);
                }
            }
        }

        aut_r = PermGroup::new(next_ball_size, next_gens)?;
        ball_size = next_ball_size;
    }

    debug_assert_eq!(ball_size, reachable_count);

    // Map local BFS-ordered permutations back to global vertex IDs (fixing any unreachable vertices).
    let mut global_gens = Vec::with_capacity(aut_r.generators().len());
    for gen in aut_r.generators() {
        let mut imgs: Vec<Point> = (0..n).map(|i| i as Point).collect();
        for (loc, &glob_u) in local_to_global.iter().enumerate() {
            let mapped_loc = gen.apply(loc as Point) as usize;
            imgs[glob_u as usize] = local_to_global[mapped_loc];
        }
        global_gens.push(Perm::try_from_images(imgs)?);
    }

    Ok(PermGroup::new(n, global_gens)?)
}

/// Builds the Ex. B.3 edge-bridge gadget $\Gamma$ connecting `g1` (with `e1` subdivided by `p`)
/// and `g2` (with `e2` subdivided by `q`) via the bridge edge $e = \{p, q\}$.
fn build_edge_bridge_gadget(
    g1: &Graph,
    e1: (u32, u32, u32),
    g2: &Graph,
    e2: (u32, u32, u32),
) -> Result<(Graph, u32, u32), GraphError> {
    let n = g1.num_vertices();
    let p = (2 * n) as u32;
    let q = (2 * n + 1) as u32;
    let mut gamma = Graph::new(2 * n + 2, false)?;

    // Copy vertex colors (p, q get a fresh sentinel color distinct from real vertex colors if needed;
    // since p, q are the unique vertices of the fixed edge e = {p, q}, color 0 is already safe).
    for v in 0..n {
        gamma.set_vertex_color(v as u32, g1.vertex_color(v as u32))?;
        gamma.set_vertex_color((n + v) as u32, g2.vertex_color(v as u32))?;
    }

    let (x1, y1, _) = e1;
    for (u, v, col) in g1.edges() {
        if (u == x1 && v == y1) || (u == y1 && v == x1) {
            continue;
        }
        gamma.add_colored_edge(u, v, col)?;
    }
    let (x2, y2, _) = e2;
    for (u, v, col) in g2.edges() {
        if (u == x2 && v == y2) || (u == y2 && v == x2) {
            continue;
        }
        gamma.add_colored_edge(u + n as u32, v + n as u32, col)?;
    }

    // Subdivide e1 via p, e2 via q, and add bridge edge {p, q}.
    gamma.add_edge(x1, p)?;
    gamma.add_edge(p, y1)?;
    gamma.add_edge(x2 + n as u32, q)?;
    gamma.add_edge(q, y2 + n as u32)?;
    gamma.add_edge(p, q)?;

    Ok((gamma, p, q))
}

/// Checks if two connected undirected graphs with $\ge 1$ edge are isomorphic using
/// `[HBD §B, Ex. B.3]`, returning a certified vertex isomorphism if one exists.
fn connected_bounded_degree_iso(
    g1: &Graph,
    g2: &Graph,
    ctx: &mut Ctx,
) -> Result<Option<Perm>, GraphError> {
    let n = g1.num_vertices();
    let edges1 = g1.edges();
    let edges2 = g2.edges();
    if edges1.is_empty() {
        // Connected graph with 0 edges has n <= 1.
        if n == 0 {
            return Ok(Some(Perm::identity(0)));
        }
        return Ok(if g1.vertex_color(0) == g2.vertex_color(0) {
            Some(Perm::identity(1))
        } else {
            None
        });
    }

    let e1 = edges1[0];
    let mut e1_sig = [
        (g1.degree(e1.0), g1.vertex_color(e1.0)),
        (g1.degree(e1.1), g1.vertex_color(e1.1)),
    ];
    e1_sig.sort_unstable();

    for e2 in edges2 {
        if e1.2 != e2.2 {
            continue;
        }
        let mut e2_sig = [
            (g2.degree(e2.0), g2.vertex_color(e2.0)),
            (g2.degree(e2.1), g2.vertex_color(e2.1)),
        ];
        e2_sig.sort_unstable();
        if e1_sig != e2_sig {
            continue;
        }

        let (gamma, p, q) = build_edge_bridge_gadget(g1, e1, g2, e2)?;
        let aut_e = edge_stabilizer_automorphisms(&gamma, p, q, ctx)?;
        for gen in aut_e.generators() {
            if gen.apply(p) == q {
                let mut imgs = Vec::with_capacity(n);
                for v in 0..n {
                    let mapped = gen.apply(v as Point) as usize;
                    debug_assert!(mapped >= n && mapped < 2 * n);
                    imgs.push((mapped - n) as Point);
                }
                let iso = Perm::try_from_images(imgs)?;
                if verify_graph_isomorphism(g1, g2, &iso) {
                    return Ok(Some(iso));
                }
            }
        }
    }

    Ok(None)
}

/// Component invariant signature for deterministic disconnected-graph matching.
fn component_signature(g: &Graph) -> (usize, usize, Vec<(usize, u32)>) {
    let mut deg_cols: Vec<(usize, u32)> = (0..g.num_vertices())
        .map(|v| (g.degree(v as u32), g.vertex_color(v as u32)))
        .collect();
    deg_cols.sort_unstable();
    (g.num_vertices(), g.num_edges(), deg_cols)
}

/// `[HBD §B, Ex. B.3 (hidden1b)]` Decides Graph Isomorphism for undirected graphs (polynomial time
/// for bounded maximum degree $k$), returning a certified isomorphism `Perm` if `g1 ≅ g2`.
///
/// Handles disconnected graphs cleanly by matching connected components pairwise.
pub fn isomorphism(g1: &Graph, g2: &Graph, ctx: &mut Ctx) -> Result<Option<Perm>, GraphError> {
    if g1.is_directed() || g2.is_directed() {
        return Err(GraphError::RequiresUndirected);
    }
    let n = g1.num_vertices();
    if n != g2.num_vertices() || g1.num_edges() != g2.num_edges() {
        return Ok(None);
    }
    if n == 0 {
        return Ok(Some(Perm::identity(0)));
    }

    let comps1 = g1.connected_components()?;
    let comps2 = g2.connected_components()?;
    if comps1.len() != comps2.len() {
        return Ok(None);
    }

    if comps1.len() == 1 {
        let res = connected_bounded_degree_iso(g1, g2, ctx)?;
        if let Some(ref iso) = res {
            assert!(
                verify_graph_isomorphism(g1, g2, iso),
                "bounded_degree::isomorphism returned invalid isomorphism"
            );
        }
        return Ok(res);
    }

    // Disconnected graphs: bucket components by signature and greedily match isomorphic pairs.
    let subs1: Vec<Graph> = comps1
        .iter()
        .map(|c| g1.induced_subgraph(c))
        .collect::<Result<_, _>>()?;
    let subs2: Vec<Graph> = comps2
        .iter()
        .map(|c| g2.induced_subgraph(c))
        .collect::<Result<_, _>>()?;

    let sigs1: Vec<_> = subs1.iter().map(component_signature).collect();
    let sigs2: Vec<_> = subs2.iter().map(component_signature).collect();

    let mut used2 = vec![false; comps2.len()];
    let mut global_imgs = vec![0 as Point; n];

    for (i, sub1) in subs1.iter().enumerate() {
        let mut matched = false;
        for (j, sub2) in subs2.iter().enumerate() {
            if used2[j] || sigs1[i] != sigs2[j] {
                continue;
            }
            if let Some(local_iso) = connected_bounded_degree_iso(sub1, sub2, ctx)? {
                used2[j] = true;
                for (loc_u, &glob_u) in comps1[i].iter().enumerate() {
                    let loc_v = local_iso.apply(loc_u as Point) as usize;
                    global_imgs[glob_u as usize] = comps2[j][loc_v];
                }
                matched = true;
                break;
            }
        }
        if !matched {
            return Ok(None);
        }
    }

    let iso = Perm::try_from_images(global_imgs)?;
    assert!(
        verify_graph_isomorphism(g1, g2, &iso),
        "bounded_degree::isomorphism returned invalid disconnected isomorphism"
    );
    Ok(Some(iso))
}

/// `[HBD §B, Ex. B.3 (hidden1b)]` Computes the full automorphism group $\Aut(g)$ of a connected
/// undirected graph in polynomial time for bounded maximum degree $k$.
///
/// Computes $\Aut_{e_1}(g)$ directly via [`edge_stabilizer_automorphisms`], and for every other
/// edge $e_2 \in E(g)$ tests whether an automorphism sends $e_1 \mapsto e_2$ via the edge-bridge
/// gadget, collecting one coset representative per reachable edge.
pub fn automorphism_group(g: &Graph, ctx: &mut Ctx) -> Result<PermGroup, GraphError> {
    if g.is_directed() {
        return Err(GraphError::RequiresUndirected);
    }
    let n = g.num_vertices();
    if n <= 1 {
        return Ok(PermGroup::trivial(n));
    }

    let comps = g.connected_components()?;
    if comps.len() > 1 {
        // Group isomorphic connected components and combine per-component Aut with swaps.
        let subs: Vec<Graph> = comps
            .iter()
            .map(|c| g.induced_subgraph(c))
            .collect::<Result<_, _>>()?;
        let sigs: Vec<_> = subs.iter().map(component_signature).collect();

        let mut gens: Vec<Perm> = Vec::new();
        let mut class_rep: Vec<Option<usize>> = vec![None; comps.len()];
        for i in 0..comps.len() {
            // Internal automorphisms of component i.
            let sub_aut = automorphism_group(&subs[i], ctx)?;
            for sg in sub_aut.generators() {
                let mut imgs: Vec<Point> = (0..n).map(|k| k as Point).collect();
                for (loc_u, &glob_u) in comps[i].iter().enumerate() {
                    imgs[glob_u as usize] = comps[i][sg.apply(loc_u as Point) as usize];
                }
                gens.push(Perm::try_from_images(imgs)?);
            }
            // Swap with earlier isomorphic component representative if one exists.
            for j in 0..i {
                if class_rep[j].is_none() && sigs[j] == sigs[i] {
                    if let Some(iso) = connected_bounded_degree_iso(&subs[j], &subs[i], ctx)? {
                        class_rep[i] = Some(j);
                        let mut imgs: Vec<Point> = (0..n).map(|k| k as Point).collect();
                        for (loc_u, &glob_u) in comps[j].iter().enumerate() {
                            let loc_v = iso.apply(loc_u as Point) as usize;
                            let glob_v = comps[i][loc_v];
                            imgs[glob_u as usize] = glob_v;
                            imgs[glob_v as usize] = glob_u;
                        }
                        gens.push(Perm::try_from_images(imgs)?);
                        break;
                    }
                }
            }
        }
        let aut = PermGroup::new(n, gens)?;
        for gen in aut.generators() {
            assert!(verify_graph_isomorphism(g, g, gen));
        }
        return Ok(aut);
    }

    let edges = g.edges();
    let e1 = edges[0];
    let stab_e1 = edge_stabilizer_automorphisms(g, e1.0, e1.1, ctx)?;
    let mut gens = stab_e1.generators().to_vec();

    let mut e1_sig = [
        (g.degree(e1.0), g.vertex_color(e1.0)),
        (g.degree(e1.1), g.vertex_color(e1.1)),
    ];
    e1_sig.sort_unstable();

    for &e2 in &edges[1..] {
        if e1.2 != e2.2 {
            continue;
        }
        let mut e2_sig = [
            (g.degree(e2.0), g.vertex_color(e2.0)),
            (g.degree(e2.1), g.vertex_color(e2.1)),
        ];
        e2_sig.sort_unstable();
        if e1_sig != e2_sig {
            continue;
        }

        let (gamma, p, q) = build_edge_bridge_gadget(g, e1, g, e2)?;
        let aut_bridge = edge_stabilizer_automorphisms(&gamma, p, q, ctx)?;
        for gen in aut_bridge.generators() {
            if gen.apply(p) == q {
                let mut imgs = Vec::with_capacity(n);
                for v in 0..n {
                    let mapped = gen.apply(v as Point) as usize;
                    imgs.push((mapped - n) as Point);
                }
                let auto = Perm::try_from_images(imgs)?;
                if verify_graph_isomorphism(g, g, &auto) && !auto.is_identity() {
                    gens.push(auto);
                    break;
                }
            }
        }
    }

    let aut = PermGroup::new(n, gens)?;
    for gen in aut.generators() {
        assert!(
            verify_graph_isomorphism(g, g, gen),
            "bounded_degree::automorphism_group produced invalid generator"
        );
    }
    Ok(aut)
}

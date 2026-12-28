// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §3.1, Theorem 3.1]` Constructive Cartesian power decomposition $R \cong \Gamma_0^s$
//! ($s \ge 2$) of connected regular undirected orbital graphs $\Upsilon$ (such as
//! $K_m^{\square s}$ and $J(m, k)^{\square s}$).
//!
//! Uses the exact square-vs-factor edge equivalence relation:
//! for every vertex $x$ and distinct neighbors $y, z \in N_\Upsilon(x)$,
//! - if $(y, z) \notin \Upsilon$ and $N_\Upsilon(y) \cap N_\Upsilon(z) = \{x, w\}$ has size $2$,
//!   then $(x, y, w, z)$ is a unique Cartesian square, so opposite edges $\{x, y\} \sim \{z, w\}$
//!   and $\{x, z\} \sim \{y, w\}$ belong to the same factor;
//! - otherwise (triangle $(y, z) \in \Upsilon$, or $|N_\Upsilon(y) \cap N_\Upsilon(z)| \ne 2$,
//!   e.g. $= 4$ in any Johnson graph $J(m, k)$ for $k \ge 2$), the incident edges $\{x, y\}$ and
//!   $\{x, z\}$ belong to the same factor.
//!
//! Every returned [`CartesianDecomposition`] is certified by verifying the full bijection
//! $R \xrightarrow{\sim} \{0, \dots, m'-1\}^s$ and exact edge-factor preservation.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::blocks::BlockSystem;
use crate::point::Point;

/// `[HBD §3.1, Theorem 3.1]` Certified Cartesian power decomposition of an undirected connected
/// regular graph $\Upsilon$ on $n = (m')^s$ vertices ($s \ge 2, m' \ge 2$).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CartesianDecomposition {
    /// Single-factor vertex count $m' = |\Gamma_0| \ge 2$.
    pub factor_size: usize,
    /// Number of Cartesian factors $s \ge 2$ with $(m')^s = n$.
    pub num_factors: usize,
    /// Bijection $\Phi : V \xrightarrow{\sim} \{0, \dots, m'-1\}^s$, where `coords[v][r]` is the
    /// coordinate of vertex $v$ in factor $r$ (matching `coord_blocks[r].block_of(v)`).
    pub coords: Vec<Vec<u32>>,
    /// Edge partition $E_0, \dots, E_{s-1}$ (each a sorted list of undirected edges `(u, v)` with
    /// `u < v`), ordered canonically by smallest edge.
    pub edge_factors: Vec<Vec<(u32, u32)>>,
    /// Coordinate hyperplane block systems $\mathscr{B}_0, \dots, \mathscr{B}_{s-1}$ on `0..n`,
    /// where $\mathscr{B}_r$ has $m'$ blocks of size $(m')^{s-1}$ given by constant $r$-th coordinate.
    pub coord_blocks: Vec<BlockSystem>,
}

/// Simple deterministic disjoint-set (Union-Find) over `0..size` using path compression and
/// canonical smaller-root union.
struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(size: usize) -> Self {
        Self {
            parent: (0..size).collect(),
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            let p = self.parent[x];
            self.parent[x] = self.parent[p];
            x = p;
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            if ra < rb {
                self.parent[rb] = ra;
            } else {
                self.parent[ra] = rb;
            }
        }
    }
}

/// Counts common neighbors of `y` and `z` using sorted adjacency lists `adj_y`, `adj_z`.
///
/// Short-circuits once the count reaches 3 (since we only distinguish `== 2` from `!= 2`),
/// returning `(count_capped_at_3, other_corner_if_count_is_2)`.
fn common_neighbors_check_two(adj_y: &[u32], adj_z: &[u32], x: u32) -> (usize, Option<u32>) {
    let (mut i, mut j) = (0usize, 0usize);
    let mut count = 0usize;
    let mut other = None;
    while i < adj_y.len() && j < adj_z.len() {
        match adj_y[i].cmp(&adj_z[j]) {
            std::cmp::Ordering::Equal => {
                let w = adj_y[i];
                count += 1;
                if w != x {
                    other = Some(w);
                }
                if count >= 3 {
                    return (3, None);
                }
                i += 1;
                j += 1;
            }
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
        }
    }
    (count, if count == 2 { other } else { None })
}

/// Canonical ordered pair `(min(u, v), max(u, v))`.
#[inline]
fn canon_edge(u: u32, v: u32) -> (u32, u32) {
    if u < v {
        (u, v)
    } else {
        (v, u)
    }
}

/// `[HBD §3.1, Theorem 3.1]` Attempts to decompose an undirected connected regular graph
/// $\Upsilon$ on `0..n` (given by adjacency lists `adj`) into a non-trivial Cartesian power
/// $R \cong \Gamma_0^s$ ($s \ge 2, |\Gamma_0| = m' \ge 2, (m')^s = n$).
///
/// Returns `None` if `adj` is not a valid simple undirected connected regular graph or does not
/// admit a certified Cartesian power decomposition with $s \ge 2$ equal-sized factors.
#[must_use]
pub fn cartesian_power_decomposition(n: usize, adj: &[Vec<u32>]) -> Option<CartesianDecomposition> {
    if n < 4 || adj.len() != n {
        return None;
    }

    // 1. Validate simple, regular, undirected adjacency lists and normalize sorted unique neighbors.
    let mut sorted_adj: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut degree: Option<usize> = None;
    for (u, nbrs) in adj.iter().enumerate() {
        let mut row = nbrs.clone();
        row.sort_unstable();
        row.dedup();
        for &v in &row {
            if v as usize >= n || v as usize == u {
                return None;
            }
        }
        match degree {
            None => degree = Some(row.len()),
            Some(d) if d != row.len() => return None,
            Some(_) => {}
        }
        sorted_adj.push(row);
    }
    let deg = degree?;
    if deg < 2 {
        return None;
    }

    // Verify symmetry and index all undirected edges canonically.
    let mut edges: Vec<(u32, u32)> = Vec::with_capacity(n * deg / 2);
    for (u, row) in sorted_adj.iter().enumerate() {
        for &v in row {
            if sorted_adj[v as usize].binary_search(&(u as u32)).is_err() {
                return None;
            }
            if (u as u32) < v {
                edges.push((u as u32, v));
            }
        }
    }

    // Verify connectivity via BFS from vertex 0.
    let mut visited = vec![false; n];
    let mut queue = VecDeque::new();
    visited[0] = true;
    queue.push_back(0usize);
    let mut seen_count = 1usize;
    while let Some(u) = queue.pop_front() {
        for &v in &sorted_adj[u] {
            if !visited[v as usize] {
                visited[v as usize] = true;
                seen_count += 1;
                queue.push_back(v as usize);
            }
        }
    }
    if seen_count != n {
        return None;
    }

    // Map each canonical edge (u, v) -> edge index, and store (neighbor, edge_idx) per vertex.
    let mut edge_to_idx: BTreeMap<(u32, u32), usize> = BTreeMap::new();
    for (idx, &e) in edges.iter().enumerate() {
        edge_to_idx.insert(e, idx);
    }
    let mut adj_edges: Vec<Vec<(u32, usize)>> = Vec::with_capacity(n);
    for (u, row) in sorted_adj.iter().enumerate() {
        let u32_u = u as u32;
        let pairs = row
            .iter()
            .map(|&v| (v, edge_to_idx[&canon_edge(u32_u, v)]))
            .collect();
        adj_edges.push(pairs);
    }

    // 2. Partition edges via incident same-factor & unique-square opposite-edge rules.
    let mut uf = UnionFind::new(edges.len());
    for (x_idx, nbrs) in adj_edges.iter().enumerate() {
        let x = x_idx as u32;
        for a in 0..nbrs.len() {
            let (y, e_xy) = nbrs[a];
            for &(z, e_xz) in &nbrs[(a + 1)..] {
                let yz_adjacent = sorted_adj[y as usize].binary_search(&z).is_ok();
                if yz_adjacent {
                    uf.union(e_xy, e_xz);
                    continue;
                }
                let (common_cnt, opt_w) =
                    common_neighbors_check_two(&sorted_adj[y as usize], &sorted_adj[z as usize], x);
                if common_cnt == 2 {
                    if let Some(w) = opt_w {
                        let e_yw = edge_to_idx[&canon_edge(y, w)];
                        let e_zw = edge_to_idx[&canon_edge(z, w)];
                        uf.union(e_xy, e_zw);
                        uf.union(e_xz, e_yw);
                    } else {
                        uf.union(e_xy, e_xz);
                    }
                } else {
                    uf.union(e_xy, e_xz);
                }
            }
        }
    }

    // Collect edge classes canonically ordered by their smallest edge.
    let mut class_map: BTreeMap<usize, Vec<(u32, u32)>> = BTreeMap::new();
    for (idx, &e) in edges.iter().enumerate() {
        let root = uf.find(idx);
        class_map.entry(root).or_default().push(e);
    }
    let mut edge_factors: Vec<Vec<(u32, u32)>> = class_map.into_values().collect();
    for ef in &mut edge_factors {
        ef.sort_unstable();
    }
    edge_factors.sort_by_key(|ef| ef[0]);

    let s = edge_factors.len();
    if s < 2 {
        return None;
    }

    // Map each edge index to its factor id in 0..s.
    let mut edge_factor_id = vec![0usize; edges.len()];
    for (fid, ef) in edge_factors.iter().enumerate() {
        for &e in ef {
            edge_factor_id[edge_to_idx[&e]] = fid;
        }
    }

    // 3. For each factor r, connected components of (V, E \ E_r) are the coordinate-r hyperplanes.
    let mut coord_blocks: Vec<BlockSystem> = Vec::with_capacity(s);
    let mut factor_size: Option<usize> = None;

    for r in 0..s {
        let mut comp_visited = vec![false; n];
        let mut raw_blocks: Vec<Vec<Point>> = Vec::new();
        for start in 0..n {
            if comp_visited[start] {
                continue;
            }
            comp_visited[start] = true;
            let mut comp = vec![start as Point];
            let mut q = VecDeque::new();
            q.push_back(start);
            while let Some(u) = q.pop_front() {
                for &(v, e_idx) in &adj_edges[u] {
                    if edge_factor_id[e_idx] != r && !comp_visited[v as usize] {
                        comp_visited[v as usize] = true;
                        comp.push(v as Point);
                        q.push_back(v as usize);
                    }
                }
            }
            raw_blocks.push(comp);
        }

        let bs = BlockSystem::from_blocks(n, raw_blocks).ok()?;
        let m_prime = bs.num_blocks();
        if m_prime < 2 {
            return None;
        }
        match factor_size {
            None => factor_size = Some(m_prime),
            Some(expected) if expected != m_prime => return None,
            Some(_) => {}
        }
        coord_blocks.push(bs);
    }

    let m_prime = factor_size?;
    let expected_n = (m_prime as u128).checked_pow(s as u32)?;
    if expected_n != n as u128 {
        return None;
    }

    // 4. Build and certify the coordinate bijection Phi : V -> {0..m'-1}^s.
    let mut coords: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut distinct_tuples: BTreeSet<Vec<u32>> = BTreeSet::new();
    for v in 0..n {
        let tuple: Vec<u32> = (0..s)
            .map(|r| coord_blocks[r].block_of(v as Point).unwrap() as u32)
            .collect();
        if !distinct_tuples.insert(tuple.clone()) {
            return None;
        }
        coords.push(tuple);
    }
    if distinct_tuples.len() != n {
        return None;
    }

    // 5. Certify exact Cartesian product edge preservation for every factor r in 0..s.
    let fiber_count = (m_prime as u128).checked_pow((s - 1) as u32)? as usize;
    for (r, ef) in edge_factors.iter().enumerate() {
        let mut proj_edges: BTreeSet<(u32, u32)> = BTreeSet::new();
        for &(u, v) in ef {
            let cu = &coords[u as usize];
            let cv = &coords[v as usize];
            for j in 0..s {
                if j != r && cu[j] != cv[j] {
                    return None;
                }
            }
            if cu[r] == cv[r] {
                return None;
            }
            proj_edges.insert(canon_edge(cu[r], cv[r]));
        }
        if proj_edges.is_empty() {
            return None;
        }
        // Every edge in E_r lies in one of `fiber_count` parallel fibers and projects into
        // `proj_edges`, so exact equality certifies E_r == fibers x proj_edges!
        if ef.len() != fiber_count.checked_mul(proj_edges.len())? {
            return None;
        }
    }

    Some(CartesianDecomposition {
        factor_size: m_prime,
        num_factors: s,
        coords,
        edge_factors,
        coord_blocks,
    })
}

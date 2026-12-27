// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.7–§2.8, pp. 13–14 & §B, Ex. B.15]` Constructive Johnson scheme identification
//! $\mathscr{J}(m, k)$ for **all** $m \ge 2k + 1, k \ge 2$, handling both the Babai–Luks–Seress
//! $B(x, y) / C(x, y)$ regime ($m \ge 3k$, including `Ex. B.15` $(m, k) = (6, 2)$) and the small-$m$
//! regime ($2k + 1 \le m < 3k$, e.g. $J(5, 2)$ and $J(7, 3)$) via exact Type-A maximal-clique
//! star reduction.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::coherent::{ClassicalCoherentConfig, ClassicalConfig};
use crate::Color;

/// `[HBD §2.7–§2.8]` Certified explicit isomorphism between a classical association scheme on
/// $\Gamma$ ($|\Gamma| = \binom{m}{k}$) and the Johnson scheme $\mathscr{J}(m, k)$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JohnsonEmbedding {
    /// Ground set size $m = |\Lambda|$.
    pub m: usize,
    /// Subset cardinality $k \ge 2$ ($|\Gamma| = \binom{m}{k}$).
    pub k: usize,
    /// Ordered ground-set stars $\Lambda = [\Lambda_0, \dots, \Lambda_{m-1}]$, where each
    /// `ground_sets[lambda]` is the sorted list of vertices $\omega \in \Gamma$ with
    /// $\lambda \in \iota(\omega)$.
    pub ground_sets: Vec<Vec<u32>>,
    /// Bijection $\iota : \Gamma \to \binom{\{0,\dots,m-1\}}{k}$ (each `subsets[omega]` sorted ascending).
    pub subsets: Vec<Vec<u32>>,
    /// Mapping from Johnson distance $j \in \{0, \dots, k\}$ (`|S_1 \ S_2| == j`) to the color ID
    /// in the source association scheme (`distance_to_color[0]` is the diagonal color).
    pub distance_to_color: Vec<Color>,
}

/// Checked binomial coefficient $\binom{n}{k}$ as `u128`.
#[must_use]
pub fn binom_u128(n: usize, k: usize) -> Option<u128> {
    if k > n {
        return Some(0);
    }
    let k = k.min(n - k);
    let mut acc: u128 = 1;
    for i in 0..k {
        acc = acc.checked_mul((n - i) as u128)?;
        acc /= (i + 1) as u128;
    }
    Some(acc)
}

/// Finds the unique integer $m \ge 2k + 1$ with $\binom{m}{k} = n$, if one exists.
fn find_johnson_m(n: usize, k: usize) -> Option<usize> {
    if k < 2 {
        return None;
    }
    let target = n as u128;
    let mut m = 2 * k + 1;
    loop {
        let val = binom_u128(m, k)?;
        if val == target {
            return Some(m);
        }
        if val > target {
            return None;
        }
        m += 1;
    }
}

/// Verifies whether `r1_col` is a valid candidate for $R_1$ in $\mathscr{J}(m, k)$ via BFS
/// distance spheres from vertex `0`, returning `[diag, R_1, R_2, ..., R_k]` if all distance
/// spheres are monochromatic, distinct, and have exact Johnson valencies $\binom{k}{j}\binom{m-k}{j}$.
fn match_johnson_distances(
    cfg: &ClassicalCoherentConfig,
    m: usize,
    k: usize,
    r1_col: Color,
) -> Option<Vec<Color>> {
    let n = cfg.domain_size();
    let diag_col = cfg.color(0, 0);

    // Check R_1 valency and triangle count gamma(R_1, R_1, R_1) == m - 2.
    let expected_v1 = (k * (m - k)) as u32;
    if cfg.gamma(r1_col, r1_col, diag_col) != expected_v1 {
        return None;
    }
    if cfg.gamma(r1_col, r1_col, r1_col) != (m - 2) as u32 {
        return None;
    }

    // BFS from vertex 0 along edges of color r1_col.
    let mut dist: Vec<Option<usize>> = vec![None; n];
    let mut queue = VecDeque::new();
    dist[0] = Some(0);
    queue.push_back(0usize);
    while let Some(u) = queue.pop_front() {
        let d = dist[u].unwrap();
        for (v, slot) in dist.iter_mut().enumerate().take(n) {
            if slot.is_none() && cfg.color(u, v) == r1_col {
                *slot = Some(d + 1);
                queue.push_back(v);
            }
        }
    }

    let mut dist_to_col: Vec<Option<Color>> = vec![None; k + 1];
    let mut col_to_dist: Vec<Option<usize>> = vec![None; cfg.num_colors()];

    for (v, opt_d) in dist.iter().enumerate().take(n) {
        let d = (*opt_d)?;
        if d > k {
            return None;
        }
        let c = cfg.color(0, v);
        match dist_to_col[d] {
            None => dist_to_col[d] = Some(c),
            Some(prev) if prev != c => return None,
            Some(_) => {}
        }
        match col_to_dist[c as usize] {
            None => col_to_dist[c as usize] = Some(d),
            Some(prev) if prev != d => return None,
            Some(_) => {}
        }
    }

    let mut result = Vec::with_capacity(k + 1);
    for (j, opt_c) in dist_to_col.into_iter().enumerate() {
        let c = opt_c?;
        // Verify exact Johnson valency binom(k, j) * binom(m - k, j).
        let expected_val = binom_u128(k, j)?.checked_mul(binom_u128(m - k, j)?)?;
        if u128::from(cfg.gamma(c, c, diag_col)) != expected_val {
            return None;
        }
        result.push(c);
    }

    Some(result)
}

/// Validates and assembles a [`JohnsonEmbedding`] from candidate ground-set stars `lambda_sets`
/// (each a sorted `Vec<u32>` of vertices in `0..n`), verifying exact bijection onto $\binom{[m]}{k}$
/// and exact preservation of every entry of `cfg`.
fn build_and_verify_embedding(
    cfg: &ClassicalCoherentConfig,
    m: usize,
    k: usize,
    distance_to_color: Vec<Color>,
    mut lambda_sets: Vec<Vec<u32>>,
) -> Option<JohnsonEmbedding> {
    let n = cfg.domain_size();
    lambda_sets.sort();
    lambda_sets.dedup();
    if lambda_sets.len() != m {
        return None;
    }

    let mut subsets: Vec<Vec<u32>> = vec![Vec::with_capacity(k); n];
    for (lam_idx, star) in lambda_sets.iter().enumerate() {
        for &omega in star {
            subsets[omega as usize].push(lam_idx as u32);
        }
    }

    // Verify every subset has size k and all n subsets are pairwise distinct (bijection onto C(m, k)).
    let mut distinct: BTreeSet<&Vec<u32>> = BTreeSet::new();
    for s in &subsets {
        if s.len() != k || !distinct.insert(s) {
            return None;
        }
    }
    if distinct.len() != n {
        return None;
    }

    // Verify exact color preservation for ALL ordered pairs (u, v) in Gamma^2!
    for (u, su) in subsets.iter().enumerate().take(n) {
        for (v, sv) in subsets.iter().enumerate().take(n) {
            // |su \ sv| = k - |su \cap sv|.
            let mut inter = 0usize;
            let (mut i, mut j) = (0usize, 0usize);
            while i < k && j < k {
                match su[i].cmp(&sv[j]) {
                    std::cmp::Ordering::Equal => {
                        inter += 1;
                        i += 1;
                        j += 1;
                    }
                    std::cmp::Ordering::Less => i += 1,
                    std::cmp::Ordering::Greater => j += 1,
                }
            }
            let dist = k - inter;
            if distance_to_color[dist] != cfg.color(u, v) {
                return None;
            }
        }
    }

    Some(JohnsonEmbedding {
        m,
        k,
        ground_sets: lambda_sets,
        subsets,
        distance_to_color,
    })
}

/// `[HBD §2.8, ll. 852–883]` Babai–Luks–Seress $B(x, y) / C(x, y)$ reconstruction for $m \ge 3k$.
fn reconstruct_via_b_c(
    cfg: &ClassicalCoherentConfig,
    m: usize,
    k: usize,
    distance_to_color: Vec<Color>,
) -> Option<JohnsonEmbedding> {
    let n = cfg.domain_size();
    let r1 = distance_to_color[1];
    let rk = distance_to_color[k];

    // Precompute R_k neighbor lists for fast C(x, y) marking.
    let mut rk_nbrs: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (z, nbrs) in rk_nbrs.iter_mut().enumerate().take(n) {
        for r in 0..n {
            if cfg.color(z, r) == rk {
                nbrs.push(r);
            }
        }
    }

    let mut lambda_set: BTreeSet<Vec<u32>> = BTreeSet::new();
    let mut excluded = vec![false; n];

    for x in 0..n {
        for y in 0..n {
            if cfg.color(x, y) != r1 {
                continue;
            }
            // B(x, y) = { z : (x, z) != R_k and (y, z) == R_k }.
            // C(x, y) = Gamma \ union_{z in B(x, y)} { r : (z, r) == R_k }.
            excluded.fill(false);
            for &z in &rk_nbrs[y] {
                if cfg.color(x, z) != rk {
                    for &r in &rk_nbrs[z] {
                        excluded[r] = true;
                    }
                }
            }
            let c_xy: Vec<u32> = (0..n).filter(|&r| !excluded[r]).map(|r| r as u32).collect();
            lambda_set.insert(c_xy);
            if lambda_set.len() > m {
                return None;
            }
        }
    }

    let lambda_sets: Vec<Vec<u32>> = lambda_set.into_iter().collect();
    build_and_verify_embedding(cfg, m, k, distance_to_color, lambda_sets)
}

/// `[HBD §2.7–§2.8]` Small-$m$ reconstruction ($2k + 1 \le m < 3k$, e.g. $J(5, 2)$ and $J(7, 3)$)
/// via exact Type-A maximal-clique stars of $R_1$.
///
/// For any edge $(x, y) \in R_1$, the induced subgraph of $R_1$ on $N_1(x) \cap N_1(y)$ is the
/// disjoint union of two cliques: Type A of size $m - k - 1$ (star of a $(k-1)$-subset $A$) and
/// Type B of size $k - 1$. Because $m \ge 2k + 1 \implies m - k - 1 \ge k > k - 1$, Type A is
/// uniquely identified as the strictly larger connected component!
/// - When $k = 2$: the distinct Type-A stars ARE the $m$ ground-element stars $\Lambda$.
/// - When $k \ge 3$: the intersection graph of the Type-A stars is $\mathscr{J}(m, k - 1)$;
///   recursively identifying it recovers $\iota_{k-1} : \mathcal{A} \to \binom{[m]}{k-1}$,
///   and $\iota(\omega) = \bigcup \{ \iota_{k-1}(A) : \omega \in K_A \}$!
fn reconstruct_via_type_a_stars(
    cfg: &ClassicalCoherentConfig,
    m: usize,
    k: usize,
    distance_to_color: Vec<Color>,
) -> Option<JohnsonEmbedding> {
    let n = cfg.domain_size();
    let r1 = distance_to_color[1];
    let target_a_comp = m - k - 1;
    let target_b_comp = k - 1;
    debug_assert!(target_a_comp > target_b_comp);

    let mut star_set: BTreeSet<Vec<u32>> = BTreeSet::new();

    for x in 0..n {
        for y in (x + 1)..n {
            if cfg.color(x, y) != r1 {
                continue;
            }
            let common: Vec<usize> = (0..n)
                .filter(|&z| z != x && z != y && cfg.color(x, z) == r1 && cfg.color(y, z) == r1)
                .collect();
            if common.len() != target_a_comp + target_b_comp {
                return None;
            }

            // Partition `common` into connected components in R_1; must be exactly 2 cliques of sizes m-k-1 and k-1.
            let mut visited = vec![false; common.len()];
            let mut larger_comp: Option<Vec<u32>> = None;
            let mut comp_sizes = Vec::new();
            for start in 0..common.len() {
                if visited[start] {
                    continue;
                }
                visited[start] = true;
                let mut q = VecDeque::new();
                q.push_back(start);
                let mut comp = vec![common[start] as u32];
                while let Some(ci) = q.pop_front() {
                    let u = common[ci];
                    for (cj, &v) in common.iter().enumerate() {
                        if !visited[cj] && cfg.color(u, v) == r1 {
                            visited[cj] = true;
                            comp.push(v as u32);
                            q.push_back(cj);
                        }
                    }
                }
                comp_sizes.push(comp.len());
                if comp.len() == target_a_comp {
                    larger_comp = Some(comp);
                }
            }
            comp_sizes.sort_unstable();
            if comp_sizes != vec![target_b_comp, target_a_comp] {
                return None;
            }
            let mut star = larger_comp?;
            star.push(x as u32);
            star.push(y as u32);
            star.sort_unstable();
            star_set.insert(star);
        }
    }

    let stars: Vec<Vec<u32>> = star_set.into_iter().collect();
    if k == 2 {
        return build_and_verify_embedding(cfg, m, 2, distance_to_color, stars);
    }

    // k >= 3: Type-A stars form J(m, k - 1), where two stars are R_1-adjacent iff they share exactly 1 vertex!
    let num_stars = stars.len();
    if num_stars as u128 != binom_u128(m, k - 1)? {
        return None;
    }

    // Build vertex -> incident stars index for fast intersection counting.
    let mut stars_of_vertex: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (s_idx, star) in stars.iter().enumerate() {
        for &v in star {
            stars_of_vertex[v as usize].push(s_idx);
        }
    }

    // Build adjacency of R_1 on stars (two distinct stars intersect in 1 vertex iff |A_1 \cap A_2| = k - 2),
    // compute exact BFS distances on the star graph to form the classical scheme J(m, k - 1)!
    let mut star_adj: Vec<Vec<usize>> = vec![Vec::new(); num_stars];
    for incident in &stars_of_vertex {
        // Every vertex omega belongs to exactly k stars, pairwise adjacent in J(m, k - 1)!
        if incident.len() != k {
            return None;
        }
        for i in 0..incident.len() {
            for j in (i + 1)..incident.len() {
                let a = incident[i];
                let b = incident[j];
                star_adj[a].push(b);
                star_adj[b].push(a);
            }
        }
    }
    for nbrs in &mut star_adj {
        nbrs.sort_unstable();
        nbrs.dedup();
    }

    // Compute exact all-pairs BFS distance matrix on the star graph -> J(m, k - 1)!
    let mut star_colors = vec![0 as Color; num_stars * num_stars];
    let mut q = VecDeque::new();
    let mut dist = vec![u32::MAX; num_stars];
    for s in 0..num_stars {
        dist.fill(u32::MAX);
        dist[s] = 0;
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            let d = dist[u];
            for &v in &star_adj[u] {
                if dist[v] == u32::MAX {
                    dist[v] = d + 1;
                    q.push_back(v);
                }
            }
        }
        for (t, &d) in dist.iter().enumerate() {
            if d as usize >= k {
                return None;
            }
            star_colors[s * num_stars + t] = d as Color;
        }
    }

    let star_cfg = ClassicalConfig::from_matrix(num_stars, star_colors).ok()?;
    let star_coh = star_cfg.into_coherent().ok()?;
    let sub_emb = identify_johnson_scheme(&star_coh)?;
    if sub_emb.m != m || sub_emb.k != k - 1 {
        return None;
    }

    // Recover ground-element stars on original vertices: omega belongs to lambda iff
    // lambda appears in the union of sub_emb.subsets[s] over all stars s containing omega.
    let mut ground_sets: Vec<Vec<u32>> = vec![Vec::new(); m];
    for (omega, inc) in stars_of_vertex.iter().enumerate().take(n) {
        let mut elems: BTreeSet<u32> = BTreeSet::new();
        for &s_idx in inc {
            for &lam in &sub_emb.subsets[s_idx] {
                elems.insert(lam);
            }
        }
        if elems.len() != k {
            return None;
        }
        for lam in elems {
            ground_sets[lam as usize].push(omega as u32);
        }
    }

    build_and_verify_embedding(cfg, m, k, distance_to_color, ground_sets)
}

/// `[HBD §2.7–§2.8 & §B, Ex. B.15]` Deterministically tests whether a classical coherent
/// configuration `cfg` is isomorphic to a Johnson scheme $\mathscr{J}(m, k)$ ($m \ge 2k + 1, k \ge 2$),
/// returning a fully verified [`JohnsonEmbedding`] or `None`.
///
/// Handles all $(m, k)$ with $m \ge 2k + 1, k \ge 2$:
/// - Identifies the unique $m \ge 2k + 1$ with $\binom{m}{k} = |\Gamma|$;
/// - Matches $R_1, \dots, R_k$ by BFS distance spheres and exact Johnson valencies/triangle counts
///   (immune to small-$m$ valency inversions/ties such as `Ex. B.15` $(6, 2)$ and $(7, 2)$);
/// - Reconstructs $\Lambda$ via Babai–Luks–Seress $B(x, y) / C(x, y)$ when $m \ge 3k$, and via
///   exact Type-A star reduction when $2k + 1 \le m < 3k$;
/// - Verifies full matrix isomorphism before returning `Some` (zero false positives, e.g. rejects
///   all 3 Chang graphs `SRG(28, 12, 6, 4)` while accepting $T(8) = \mathscr{J}(8, 2)$).
#[must_use]
pub fn identify_johnson_scheme(cfg: &ClassicalCoherentConfig) -> Option<JohnsonEmbedding> {
    let n = cfg.domain_size();
    if n < 3 || !cfg.is_homogeneous() {
        return None;
    }
    // Must be a symmetric association scheme.
    for r in 0..cfg.num_colors() {
        if cfg.transpose_color(r as Color) != r as Color {
            return None;
        }
    }

    let k = cfg.num_colors().checked_sub(1)?;
    if k < 2 {
        return None;
    }
    let m = find_johnson_m(n, k)?;
    let diag_col = cfg.color(0, 0);

    // Try every off-diagonal color whose distance spheres match J(m, k).
    for r_cand in 0..cfg.num_colors() {
        let r_col = r_cand as Color;
        if r_col == diag_col {
            continue;
        }
        let Some(dist_to_col) = match_johnson_distances(cfg, m, k, r_col) else {
            continue;
        };
        let emb = if m >= 3 * k {
            reconstruct_via_b_c(cfg, m, k, dist_to_col)
        } else {
            reconstruct_via_type_a_stars(cfg, m, k, dist_to_col)
        };
        if emb.is_some() {
            return emb;
        }
    }

    None
}

/// Helper: constructs the canonical Johnson scheme $\mathscr{J}(m, k)$ on $\binom{m}{k}$ vertices
/// (subsets ordered lexicographically) as a verified [`ClassicalCoherentConfig`].
#[must_use]
pub fn build_johnson_scheme(m: usize, k: usize) -> ClassicalCoherentConfig {
    fn gen_subsets(
        m: usize,
        k: usize,
        start: usize,
        cur: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        let need = k - cur.len();
        for x in start..=(m - need) {
            cur.push(x);
            gen_subsets(m, k, x + 1, cur, out);
            cur.pop();
        }
    }

    let mut subs = Vec::new();
    let mut cur = Vec::new();
    gen_subsets(m, k, 0, &mut cur, &mut subs);
    let n = subs.len();
    let mut raw = vec![0 as Color; n * n];
    for i in 0..n {
        for j in 0..n {
            let inter = subs[i].iter().filter(|x| subs[j].contains(x)).count();
            raw[i * n + j] = (k - inter) as Color;
        }
    }
    ClassicalConfig::from_matrix(n, raw)
        .expect("valid Johnson matrix")
        .into_coherent()
        .expect("Johnson scheme is coherent")
}

/// Helper: builds a [`JohnsonEmbedding`] directly from explicit distinct $k$-subsets of `[0..m)`
/// (used by Bipartite Split-or-Johnson when the hypergraph $\mathscr{H}$ on $V_2$ is complete).
#[must_use]
pub fn johnson_embedding_from_complete_hypergraph(
    m: usize,
    k: usize,
    subsets: Vec<Vec<u32>>,
) -> JohnsonEmbedding {
    let mut ground_sets: Vec<Vec<u32>> = vec![Vec::new(); m];
    for (omega, sub) in subsets.iter().enumerate() {
        debug_assert_eq!(sub.len(), k);
        for &lam in sub {
            ground_sets[lam as usize].push(omega as u32);
        }
    }
    // Canonical order of ground_sets preserves the 0..m indexing directly;
    // distance_to_color is the identity 0..=k.
    let distance_to_color: Vec<Color> = (0..=k).map(|d| d as Color).collect();
    // Sanity-check distinctness in debug mode.
    debug_assert_eq!(subsets.iter().collect::<BTreeSet<_>>().len(), subsets.len());
    // Keep exact mapping: map[lam] = ground_sets[lam]
    let _ = BTreeMap::<usize, usize>::new();
    JohnsonEmbedding {
        m,
        k,
        ground_sets,
        subsets,
        distance_to_color,
    }
}

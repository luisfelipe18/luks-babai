// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.4, Def. 2.8–2.14, Rem. 2.9, Ex. 2.11–2.16]` Classical ($k = 2$) configurations,
//! classical coherent configurations, intersection numbers $\gamma(r_1, r_2, j)$, homogeneity,
//! primitivity, uniprimitivity, Schurian orbital configurations, and reddest disconnected relation.

use std::collections::{BTreeMap, VecDeque};

use lb_perm::{Perm, PermGroup, Point};

use crate::error::CombError;
use crate::indexer::canonical_index;
use crate::kconfig::KConfig;
use crate::Color;

/// `[HBD §5.2, l. 1421]` A disconnected off-diagonal color together with its equal-sized
/// weakly connected components in a homogeneous coherent configuration.
pub type DisconnectedRelation = (Color, Vec<Vec<u32>>);

/// `[HBD §2.3–§2.4]` Contiguous $m \times m$ classical ($k = 2$) partition structure / configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassicalConfig {
    domain_size: usize,
    /// Flat row-major $m \times m$ matrix where `colors[x * m + y] = c(x, y)`.
    colors: Vec<Color>,
    num_colors: usize,
}

impl ClassicalConfig {
    /// Constructs a `ClassicalConfig` from a flat $m \times m$ color matrix, monotonically
    /// canonicalizing color IDs to contiguous `0..r`.
    pub fn from_matrix(domain_size: usize, raw_colors: Vec<Color>) -> Result<Self, CombError> {
        let expected =
            domain_size
                .checked_mul(domain_size)
                .ok_or_else(|| CombError::ResourceLimit {
                    reason: format!("{domain_size}^2 overflows usize"),
                })?;
        if raw_colors.len() != expected {
            return Err(CombError::DomainMismatch {
                expected,
                actual: raw_colors.len(),
            });
        }
        let indexed = canonical_index(&raw_colors);
        Ok(Self {
            domain_size,
            num_colors: indexed.palette.len(),
            colors: indexed.colors,
        })
    }

    /// Internal constructor when colors are already canonically indexed in `0..num_colors`.
    pub(crate) fn from_indexed(domain_size: usize, colors: Vec<Color>, num_colors: usize) -> Self {
        debug_assert_eq!(colors.len(), domain_size * domain_size);
        Self {
            domain_size,
            colors,
            num_colors,
        }
    }

    /// `[HBD §2.4]` Converts a 2-ary [`KConfig`] into a [`ClassicalConfig`].
    pub fn from_kconfig(cfg: &KConfig) -> Result<Self, CombError> {
        if cfg.arity() != 2 {
            return Err(CombError::InvalidArity {
                expected: "2",
                actual: cfg.arity(),
            });
        }
        Ok(Self {
            domain_size: cfg.domain_size(),
            colors: cfg.colors().to_vec(),
            num_colors: cfg.num_colors(),
        })
    }

    /// Converts this `ClassicalConfig` back to a 2-ary [`KConfig`].
    #[must_use]
    pub fn to_kconfig(&self) -> KConfig {
        KConfig::from_indexed(self.domain_size, 2, self.colors.clone(), self.num_colors)
    }

    /// `[HBD Ex. B.11–B.12]` Builds the standard 3-color `{0=vertex, 1=edge, 2=non-edge}`
    /// configuration of an undirected simple graph on `0..domain_size`.
    ///
    /// Colors are monotonically canonicalized (so $K_m$ and $\overline{K_m}$ cleanly have 2 colors).
    #[must_use]
    pub fn from_undirected_adj<F>(domain_size: usize, mut has_edge: F) -> Self
    where
        F: FnMut(usize, usize) -> bool,
    {
        let mut raw = vec![0 as Color; domain_size * domain_size];
        for x in 0..domain_size {
            raw[x * domain_size + x] = 0;
            for y in (x + 1)..domain_size {
                let c = if has_edge(x, y) { 1 } else { 2 };
                raw[x * domain_size + y] = c;
                raw[y * domain_size + x] = c;
            }
        }
        Self::from_matrix(domain_size, raw).expect("matrix length equals m*m")
    }

    /// Domain size $m = |\Gamma|$.
    #[inline]
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    /// Number of non-empty colors $r = |\mathscr{C}|$.
    #[inline]
    #[must_use]
    pub fn num_colors(&self) -> usize {
        self.num_colors
    }

    /// Contiguous row-major $m \times m$ color array.
    #[inline]
    #[must_use]
    pub fn colors(&self) -> &[Color] {
        &self.colors
    }

    /// Returns $c(x, y)$.
    #[inline]
    #[must_use]
    pub fn color(&self, x: usize, y: usize) -> Color {
        self.colors[x * self.domain_size + y]
    }

    /// `[HBD §2.3, Def. 2.5]` Verifies classical ($k = 2$) configuration axioms:
    /// - Diagonal colors and off-diagonal colors are disjoint;
    /// - $c(x, y)$ uniquely determines $c(y, x)$, $c(x, x)$, and $c(y, y)$.
    #[must_use]
    pub fn is_valid_configuration(&self) -> bool {
        let m = self.domain_size;
        let r = self.num_colors;
        if m == 0 {
            return r == 0;
        }
        let mut is_diag: Vec<Option<bool>> = vec![None; r];
        let mut trans: Vec<Option<Color>> = vec![None; r];
        let mut src_col: Vec<Option<Color>> = vec![None; r];
        let mut dst_col: Vec<Option<Color>> = vec![None; r];

        for x in 0..m {
            let cxx = self.color(x, x);
            for y in 0..m {
                let cxy = self.color(x, y);
                let ci = cxy as usize;
                if ci >= r {
                    return false;
                }
                let diag = x == y;
                match is_diag[ci] {
                    None => is_diag[ci] = Some(diag),
                    Some(prev) if prev != diag => return false,
                    Some(_) => {}
                }
                let cyx = self.color(y, x);
                match trans[ci] {
                    None => trans[ci] = Some(cyx),
                    Some(prev) if prev != cyx => return false,
                    Some(_) => {}
                }
                match src_col[ci] {
                    None => src_col[ci] = Some(cxx),
                    Some(prev) if prev != cxx => return false,
                    Some(_) => {}
                }
                let cyy = self.color(y, y);
                match dst_col[ci] {
                    None => dst_col[ci] = Some(cyy),
                    Some(prev) if prev != cyy => return false,
                    Some(_) => {}
                }
            }
        }
        true
    }

    /// `[HBD §2.4, Def. 2.8]` Verifies whether this classical configuration is coherent:
    /// valid per Definition 2.5 AND for every color $j$, all $(x, y)$ with $c(x, y) = j$ share the
    /// exact same intersection counts $|\{z \in \Gamma : c(z, y) = r_1 \text{ and } c(x, z) = r_2\}|$.
    #[must_use]
    pub fn verify_coherence(&self) -> bool {
        self.clone().into_coherent().is_ok()
    }

    /// `[HBD §2.4, Def. 2.8]` Verifies coherence and upgrades into a [`ClassicalCoherentConfig`]
    /// with precomputed metadata and intersection numbers $\gamma(r_1, r_2, j)$.
    pub fn into_coherent(self) -> Result<ClassicalCoherentConfig, CombError> {
        if !self.is_valid_configuration() {
            return Err(CombError::NotConfiguration {
                reason: "violates classical configuration axioms (Def. 2.5)",
            });
        }
        let m = self.domain_size;
        let r = self.num_colors;
        let mut is_diag = vec![false; r];
        let mut transpose = vec![0 as Color; r];
        let mut src_vcol = vec![0 as Color; r];
        let mut dst_vcol = vec![0 as Color; r];
        let mut seen_color = vec![false; r];

        for x in 0..m {
            let cxx = self.color(x, x);
            for y in 0..m {
                let cxy = self.color(x, y);
                let ci = cxy as usize;
                if !seen_color[ci] {
                    seen_color[ci] = true;
                    is_diag[ci] = x == y;
                    transpose[ci] = self.color(y, x);
                    src_vcol[ci] = cxx;
                    dst_vcol[ci] = self.color(y, y);
                }
            }
        }

        let mut expected_hist: Vec<Option<BTreeMap<(Color, Color), u32>>> = vec![None; r];
        let mut pair_buf: Vec<(Color, Color)> = Vec::with_capacity(m);

        for x in 0..m {
            let row_x = &self.colors[x * m..(x + 1) * m];
            for y in 0..m {
                let j = row_x[y] as usize;
                pair_buf.clear();
                for z in 0..m {
                    // [HBD Def. 2.8, l. 513 & Ex. B.12, l. 2704]:
                    // r_1 = c(x^1(z)) = c(z, y), r_2 = c(x^2(z)) = c(x, z).
                    let r1 = self.colors[z * m + y];
                    let r2 = row_x[z];
                    pair_buf.push((r1, r2));
                }
                pair_buf.sort_unstable();
                let mut hist: BTreeMap<(Color, Color), u32> = BTreeMap::new();
                for &pair in &pair_buf {
                    *hist.entry(pair).or_insert(0) += 1;
                }
                match &expected_hist[j] {
                    None => expected_hist[j] = Some(hist),
                    Some(prev) if prev != &hist => return Err(CombError::NotCoherent),
                    Some(_) => {}
                }
            }
        }

        let mut gamma_map: BTreeMap<(Color, Color, Color), u32> = BTreeMap::new();
        for (j, opt_hist) in expected_hist.into_iter().enumerate() {
            if let Some(hist) = opt_hist {
                for ((r1, r2), cnt) in hist {
                    gamma_map.insert((r1, r2, j as Color), cnt);
                }
            }
        }

        Ok(ClassicalCoherentConfig {
            config: self,
            is_diag,
            transpose,
            src_vcol,
            dst_vcol,
            gamma_map,
        })
    }

    /// `[HBD §2.3, l. 475]` Computes the induced substructure $\mathfrak{X}[\Gamma']$ on `subset`.
    pub fn induce_subset(&self, subset: &[u32]) -> Result<Self, CombError> {
        let mut seen = vec![false; self.domain_size];
        for &v in subset {
            if (v as usize) >= self.domain_size {
                return Err(CombError::ElementOutOfBounds {
                    element: v,
                    domain_size: self.domain_size,
                });
            }
            if seen[v as usize] {
                return Err(CombError::InvalidPartition {
                    reason: "duplicate element in induced subset",
                });
            }
            seen[v as usize] = true;
        }
        let ms = subset.len();
        let mut raw = Vec::with_capacity(ms * ms);
        for &x in subset {
            for &y in subset {
                raw.push(self.color(x as usize, y as usize));
            }
        }
        Self::from_matrix(ms, raw)
    }

    /// `[HBD §2.3]` Relabels the domain $\Gamma$ by permutation `perm` ($x \mapsto x^{\text{perm}}$).
    pub fn relabel(&self, perm: &Perm) -> Result<Self, CombError> {
        if perm.degree() != self.domain_size {
            return Err(CombError::DomainMismatch {
                expected: self.domain_size,
                actual: perm.degree(),
            });
        }
        let m = self.domain_size;
        let mut out = vec![0 as Color; m * m];
        for x in 0..m {
            let px = perm.apply(x as Point) as usize;
            for y in 0..m {
                let py = perm.apply(y as Point) as usize;
                out[px * m + py] = self.color(x, y);
            }
        }
        Ok(Self {
            domain_size: m,
            colors: out,
            num_colors: self.num_colors,
        })
    }
}

/// `[HBD §2.4, Def. 2.8–2.14]` Verified classical ($k = 2$) coherent configuration with
/// precomputed intersection tensor $\gamma(r_1, r_2, j)$, transpose map $r \mapsto r^{-1}$,
/// and vertex-color / primitivity queries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassicalCoherentConfig {
    config: ClassicalConfig,
    is_diag: Vec<bool>,
    transpose: Vec<Color>,
    src_vcol: Vec<Color>,
    dst_vcol: Vec<Color>,
    /// Sparse intersection number table `(r1, r2, j) -> gamma(r1, r2, j)` (non-zero entries only).
    gamma_map: BTreeMap<(Color, Color, Color), u32>,
}

impl ClassicalCoherentConfig {
    /// Upgrades a 2-ary [`KConfig`] into a verified [`ClassicalCoherentConfig`].
    pub fn from_kconfig(cfg: &KConfig) -> Result<Self, CombError> {
        ClassicalConfig::from_kconfig(cfg)?.into_coherent()
    }

    /// Underlying [`ClassicalConfig`].
    #[inline]
    #[must_use]
    pub fn config(&self) -> &ClassicalConfig {
        &self.config
    }

    /// Domain size $m = |\Gamma|$.
    #[inline]
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.config.domain_size()
    }

    /// Number of colors $r = |\mathscr{C}|$.
    #[inline]
    #[must_use]
    pub fn num_colors(&self) -> usize {
        self.config.num_colors()
    }

    /// Returns $c(x, y)$.
    #[inline]
    #[must_use]
    pub fn color(&self, x: usize, y: usize) -> Color {
        self.config.color(x, y)
    }

    /// Flat $m \times m$ color array.
    #[inline]
    #[must_use]
    pub fn colors(&self) -> &[Color] {
        self.config.colors()
    }

    /// `[HBD §2.4, Def. 2.8]` Intersection number
    /// $\gamma(r_1, r_2, j) = |\{z \in \Gamma : c(z, y) = r_1 \text{ and } c(x, z) = r_2\}|$
    /// for any pair $(x, y)$ with $c(x, y) = j$.
    #[inline]
    #[must_use]
    pub fn gamma(&self, r1: Color, r2: Color, j: Color) -> u32 {
        self.gamma_map.get(&(r1, r2, j)).copied().unwrap_or(0)
    }

    /// Full sparse non-zero intersection-number map `(r1, r2, j) -> gamma(r1, r2, j)`.
    #[inline]
    #[must_use]
    pub fn intersection_table(&self) -> &BTreeMap<(Color, Color, Color), u32> {
        &self.gamma_map
    }

    /// Returns `true` iff `r` is a diagonal (vertex) color.
    #[inline]
    #[must_use]
    pub fn is_diagonal_color(&self, r: Color) -> bool {
        self.is_diag[r as usize]
    }

    /// Returns the transpose (inverse) color $r^{-1}$ such that $c(x, y) = r \iff c(y, x) = r^{-1}$.
    #[inline]
    #[must_use]
    pub fn transpose_color(&self, r: Color) -> Color {
        self.transpose[r as usize]
    }

    /// Returns the unique source vertex color $c(x, x)$ for pairs $(x, y)$ of color `r`.
    #[inline]
    #[must_use]
    pub fn source_vertex_color(&self, r: Color) -> Color {
        self.src_vcol[r as usize]
    }

    /// Returns the unique target vertex color $c(y, y)$ for pairs $(x, y)$ of color `r`.
    #[inline]
    #[must_use]
    pub fn target_vertex_color(&self, r: Color) -> Color {
        self.dst_vcol[r as usize]
    }

    /// `[HBD §2.4]` Verifies coherence (always `true` for a constructed `ClassicalCoherentConfig`).
    #[must_use]
    pub fn verify_coherence(&self) -> bool {
        self.config.verify_coherence()
    }

    /// `[HBD §2.4]` Returns all vertex color classes `(vertex_color, sorted_vertices)` ordered by color ID.
    #[must_use]
    pub fn vertex_color_classes(&self) -> Vec<(Color, Vec<u32>)> {
        let mut by_col: BTreeMap<Color, Vec<u32>> = BTreeMap::new();
        for x in 0..self.domain_size() {
            by_col.entry(self.color(x, x)).or_default().push(x as u32);
        }
        by_col.into_iter().collect()
    }

    /// `[HBD §2.4, Def. 2.14]` Returns `true` iff all vertices share the same diagonal color.
    #[must_use]
    pub fn is_homogeneous(&self) -> bool {
        self.vertex_color_classes().len() <= 1
    }

    /// `[HBD §2.4, Def. 2.10]` Returns `true` iff the configuration is a clique (trivial):
    /// $|\Gamma| \le 1$, or homogeneous with a single off-diagonal color (`num_colors == 2`).
    #[must_use]
    pub fn is_clique(&self) -> bool {
        self.domain_size() <= 1 || (self.is_homogeneous() && self.num_colors() == 2)
    }

    /// `[HBD §2.4, Def. 2.14]` Computes the weakly connected components of the color graph
    /// $\mathscr{G}_r = \{(x, y) : c(x, y) = r\}$ (sorted vertices per component, components
    /// ordered by smallest vertex).
    #[must_use]
    pub fn color_graph_components(&self, r: Color) -> Vec<Vec<u32>> {
        let m = self.domain_size();
        let r_inv = self.transpose_color(r);
        let mut visited = vec![false; m];
        let mut comps = Vec::new();
        let mut queue = VecDeque::new();

        for start in 0..m {
            if visited[start] {
                continue;
            }
            visited[start] = true;
            queue.push_back(start);
            let mut comp = vec![start as u32];
            while let Some(u) = queue.pop_front() {
                for (v, vis) in visited.iter_mut().enumerate().take(m) {
                    if !*vis {
                        let c = self.color(u, v);
                        if c == r || c == r_inv {
                            *vis = true;
                            comp.push(v as u32);
                            queue.push_back(v);
                        }
                    }
                }
            }
            comp.sort_unstable();
            comps.push(comp);
        }
        comps
    }

    /// `[HBD §2.4, Def. 2.14]` Returns `true` iff the configuration is **primitive**:
    /// homogeneous and every off-diagonal color graph $\mathscr{G}_r$ is connected.
    #[must_use]
    pub fn is_primitive(&self) -> bool {
        if !self.is_homogeneous() {
            return false;
        }
        if self.domain_size() <= 1 {
            return true;
        }
        for r in 0..self.num_colors() {
            if self.is_diag[r] {
                continue;
            }
            if self.color_graph_components(r as Color).len() > 1 {
                return false;
            }
        }
        true
    }

    /// `[HBD §2.4, Def. 2.14]` Returns `true` iff the configuration is **uniprimitive**:
    /// primitive and non-trivial (not a clique, $|\Gamma| \ge 2$).
    #[must_use]
    pub fn is_uniprimitive(&self) -> bool {
        self.domain_size() >= 2 && self.is_primitive() && !self.is_clique()
    }

    /// `[HBD §5.2, l. 1421 & Ex. 2.16(b)]` For a homogeneous coherent configuration, returns the
    /// lowest-ID ("reddest") off-diagonal color `r` whose color graph $\mathscr{G}_r$ is
    /// disconnected, together with its connected components.
    ///
    /// Asserts that all components have equal size $\ge 2$ (`[HBD Ex. 2.16(b)]`).
    /// Returns `Ok(None)` if the configuration is primitive.
    pub fn reddest_disconnected_relation(&self) -> Result<Option<DisconnectedRelation>, CombError> {
        if !self.is_homogeneous() {
            return Err(CombError::NotHomogeneous);
        }
        for r in 0..self.num_colors() {
            if self.is_diag[r] {
                continue;
            }
            let comps = self.color_graph_components(r as Color);
            if comps.len() >= 2 {
                let sz = comps[0].len();
                debug_assert!(
                    sz >= 2 && comps.iter().all(|c| c.len() == sz),
                    "[HBD Ex. 2.16(b)] all components of G_r must have equal size >= 2"
                );
                return Ok(Some((r as Color, comps)));
            }
        }
        Ok(None)
    }

    /// `[HBD §2.3, l. 475 & Ex. 2.12]` Computes the induced classical configuration on `subset`.
    /// (Guaranteed coherent if `subset` is a vertex color class per `Ex. 2.12`.)
    pub fn induce_subset(&self, subset: &[u32]) -> Result<ClassicalConfig, CombError> {
        self.config.induce_subset(subset)
    }

    /// `[HBD §2.4, Rem. 2.9]` Constructs the **Schurian** coherent configuration of a permutation
    /// group $G \le \Sym(\Gamma)$ by partitioning $\Gamma^2$ into its $G$-orbitals (orbits on
    /// ordered pairs), canonically ordering diagonal orbitals first then off-diagonal orbitals.
    pub fn schurian_from_group(g: &PermGroup) -> Result<Self, CombError> {
        let m = g.degree();
        let total = m.checked_mul(m).ok_or_else(|| CombError::ResourceLimit {
            reason: format!("{m}^2 overflows usize"),
        })?;
        let mut visited = vec![false; total];
        let mut orbitals: Vec<(bool, usize, Vec<usize>)> = Vec::new();
        let mut queue = VecDeque::new();

        for x in 0..m {
            for y in 0..m {
                let start = x * m + y;
                if visited[start] {
                    continue;
                }
                visited[start] = true;
                queue.push_back((x, y));
                let mut orb = vec![start];
                while let Some((u, v)) = queue.pop_front() {
                    for gen in g.generators() {
                        let nu = gen.apply(u as Point) as usize;
                        let nv = gen.apply(v as Point) as usize;
                        let idx = nu * m + nv;
                        if !visited[idx] {
                            visited[idx] = true;
                            orb.push(idx);
                            queue.push_back((nu, nv));
                        }
                    }
                }
                orb.sort_unstable();
                let is_off_diag = x != y;
                let min_pair = orb[0];
                orbitals.push((is_off_diag, min_pair, orb));
            }
        }

        // Canonical deterministic orbital ordering: diagonal first, then off-diagonal by (size, min_pair).
        orbitals.sort_by_key(|(is_off_diag, min_pair, orb)| (*is_off_diag, orb.len(), *min_pair));

        let mut colors = vec![0 as Color; total];
        for (col_id, (_, _, orb)) in orbitals.iter().enumerate() {
            for &idx in orb {
                colors[idx] = col_id as Color;
            }
        }

        let cfg = ClassicalConfig::from_indexed(m, colors, orbitals.len());
        cfg.into_coherent()
    }
}

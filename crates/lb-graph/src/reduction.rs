// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1, p. 2]` Faithful reduction from Graph Isomorphism (directed/undirected, vertex- and
//! edge-colored) to String Isomorphism on $V \sqcup \binom{V}{2}$ or $V \sqcup (V \times V)$.

use lb_core::{luks_string_isomorphism, Ctx, Str, Symbol};
use lb_perm::{Perm, PermGroup, Point};

use crate::graph::{Graph, GraphError};

/// `[HBD §1, p. 2]` Domain encoding mapping vertices and vertex pairs into $\Omega$:
///
/// - Points `0..num_vertices` encode vertices (carrying vertex colors).
/// - For undirected graphs: points `num_vertices .. num_vertices + num_vertices*(num_vertices-1)/2`
///   encode unordered pairs `{i, j}` ($0 \le i < j < v$) in colexicographic order.
/// - For directed graphs: points `num_vertices .. num_vertices + num_vertices*num_vertices`
///   encode ordered pairs `(i, j)` in row-major order `num_vertices + i*v + j`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairEncoding {
    num_vertices: usize,
    directed: bool,
    domain_size: usize,
}

impl PairEncoding {
    /// Creates the encoding metadata for a graph with `num_vertices` and `directed`.
    pub fn new(num_vertices: usize, directed: bool) -> Result<Self, GraphError> {
        let pair_count = if directed {
            num_vertices
                .checked_mul(num_vertices)
                .ok_or(GraphError::SizeLimit {
                    num_vertices,
                    reason: "directed pair domain overflows usize",
                })?
        } else {
            num_vertices
                .checked_mul(num_vertices.saturating_sub(1))
                .map(|v| v / 2)
                .ok_or(GraphError::SizeLimit {
                    num_vertices,
                    reason: "undirected pair domain overflows usize",
                })?
        };
        let domain_size = num_vertices
            .checked_add(pair_count)
            .ok_or(GraphError::SizeLimit {
                num_vertices,
                reason: "SI domain size overflows usize",
            })?;
        if u32::try_from(domain_size).is_err() {
            return Err(GraphError::SizeLimit {
                num_vertices,
                reason: "SI domain size exceeds u32::MAX",
            });
        }
        Ok(Self {
            num_vertices,
            directed,
            domain_size,
        })
    }

    /// Number of vertices $v = |V|$.
    #[inline]
    #[must_use]
    pub fn num_vertices(&self) -> usize {
        self.num_vertices
    }

    /// Whether the encoded graph is directed.
    #[inline]
    #[must_use]
    pub fn is_directed(&self) -> bool {
        self.directed
    }

    /// Total SI domain size $|\Omega|$.
    #[inline]
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    /// Index in $\Omega$ of unordered pair `{u, v}` ($u \ne v$).
    #[inline]
    #[must_use]
    pub fn unordered_pair_index(&self, u: usize, v: usize) -> usize {
        debug_assert!(!self.directed && u != v);
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        self.num_vertices + b * (b - 1) / 2 + a
    }

    /// Index in $\Omega$ of ordered pair `(u, v)`.
    #[inline]
    #[must_use]
    pub fn ordered_pair_index(&self, u: usize, v: usize) -> usize {
        debug_assert!(self.directed);
        self.num_vertices + u * self.num_vertices + v
    }

    /// Induces a permutation of $\Omega$ from a vertex permutation `vertex_perm` in $\Sym(v)$.
    pub fn induce_perm(&self, vertex_perm: &Perm) -> Result<Perm, GraphError> {
        let v = self.num_vertices;
        let mut imgs = vec![0 as Point; self.domain_size];
        imgs[..v].copy_from_slice(vertex_perm.images());
        if self.directed {
            for i in 0..v {
                let pi_i = vertex_perm.apply(i as Point) as usize;
                for j in 0..v {
                    let pi_j = vertex_perm.apply(j as Point) as usize;
                    let src = self.ordered_pair_index(i, j);
                    let dst = self.ordered_pair_index(pi_i, pi_j);
                    imgs[src] = dst as Point;
                }
            }
        } else {
            for j in 1..v {
                let pi_j = vertex_perm.apply(j as Point) as usize;
                for i in 0..j {
                    let pi_i = vertex_perm.apply(i as Point) as usize;
                    let src = self.unordered_pair_index(i, j);
                    let dst = self.unordered_pair_index(pi_i, pi_j);
                    imgs[src] = dst as Point;
                }
            }
        }
        Ok(Perm::try_from_images(imgs)?)
    }

    /// Encodes `graph` as a [`Str`] over this `PairEncoding` domain.
    pub fn encode_string(&self, graph: &Graph) -> Result<Str, GraphError> {
        let v = self.num_vertices;
        if graph.num_vertices() != v || graph.is_directed() != self.directed {
            return Err(GraphError::Core(lb_core::CoreError::DomainMismatch {
                expected: v,
                actual: graph.num_vertices(),
            }));
        }
        let mut syms = vec![0 as Symbol; self.domain_size];
        syms[..v].copy_from_slice(graph.vertex_colors());
        for (u, w, col) in graph.edges() {
            let idx = if self.directed {
                self.ordered_pair_index(u as usize, w as usize)
            } else {
                self.unordered_pair_index(u as usize, w as usize)
            };
            syms[idx] = col + 1;
        }
        Ok(Str::new(syms))
    }

    /// Builds the induced symmetric group $\Sym(v)$ acting on $\Omega$.
    pub fn induced_sym_group(&self) -> Result<PermGroup, GraphError> {
        let sym_v = PermGroup::symmetric(self.num_vertices);
        let mut gens = Vec::with_capacity(sym_v.generators().len());
        for g in sym_v.generators() {
            gens.push(self.induce_perm(g)?);
        }
        Ok(PermGroup::new(self.domain_size, gens)?)
    }
}

/// `[HBD §1, p. 2]` Reduces a graph to a String Isomorphism group, string, and encoding metadata.
pub fn graph_to_si(graph: &Graph) -> Result<(PermGroup, Str, PairEncoding), GraphError> {
    let enc = PairEncoding::new(graph.num_vertices(), graph.is_directed())?;
    let group = enc.induced_sym_group()?;
    let string = enc.encode_string(graph)?;
    Ok((group, string, enc))
}

/// `[HBD §1, p. 2]` Projects an induced permutation on $\Omega$ back to its vertex permutation in $\Sym(v)$.
pub fn lift_perm_to_vertices(domain_perm: &Perm, enc: &PairEncoding) -> Result<Perm, GraphError> {
    if domain_perm.degree() != enc.domain_size() {
        return Err(GraphError::Perm(lb_perm::PermError::DegreeMismatch {
            expected: enc.domain_size(),
            actual: domain_perm.degree(),
        }));
    }
    let vertex_imgs = domain_perm.images()[..enc.num_vertices()].to_vec();
    Ok(Perm::try_from_images(vertex_imgs)?)
}

/// `[HBD §1; WORKORDER §0.4]` Always-on deterministic verifier checking whether `perm` is an
/// exact isomorphism from `g1` to `g2` ($g_1^{\text{perm}} = g_2$).
#[must_use]
pub fn verify_graph_isomorphism(g1: &Graph, g2: &Graph, perm: &Perm) -> bool {
    if g1.is_directed() != g2.is_directed()
        || g1.num_vertices() != g2.num_vertices()
        || g1.num_edges() != g2.num_edges()
        || perm.degree() != g1.num_vertices()
    {
        return false;
    }
    for u in 0..g1.num_vertices() {
        let pu = perm.apply(u as Point);
        if g1.vertex_color(u as u32) != g2.vertex_color(pu) {
            return false;
        }
    }
    for (u, v, col) in g1.edges() {
        let pu = perm.apply(u);
        let pv = perm.apply(v);
        if g2.edge_color(pu, pv) != Some(col) {
            return false;
        }
    }
    true
}

/// `[HBD §1, §2.2]` Solves Graph Isomorphism between `g1` and `g2` via the GI → SI reduction
/// and Luks's String Isomorphism algorithm, certifying any returned isomorphism and automorphism group.
///
/// Returns `Ok(None)` if non-isomorphic, or `Ok(Some((aut_g1, iso)))` where `aut_g1 = Aut(g1)`
/// (in $\Sym(v)$) and `iso` maps `g1` onto `g2`.
pub fn graph_isomorphism_luks(
    g1: &Graph,
    g2: &Graph,
    ctx: &mut Ctx,
) -> Result<Option<(PermGroup, Perm)>, GraphError> {
    if g1.is_directed() != g2.is_directed()
        || g1.num_vertices() != g2.num_vertices()
        || g1.num_edges() != g2.num_edges()
    {
        return Ok(None);
    }
    let (group, x, enc) = graph_to_si(g1)?;
    let y = enc.encode_string(g2)?;
    let Some(coset) = luks_string_isomorphism(&group, &x, &y, ctx)? else {
        return Ok(None);
    };
    let (aut_dom, rep_dom) = coset.into_parts();
    let iso = lift_perm_to_vertices(&rep_dom, &enc)?;
    let mut aut_gens = Vec::with_capacity(aut_dom.generators().len());
    for gen in aut_dom.generators() {
        aut_gens.push(lift_perm_to_vertices(gen, &enc)?);
    }
    let aut = PermGroup::new(g1.num_vertices(), aut_gens)?;

    // Always-on boundary certification ([WORKORDER §0.4]).
    assert!(
        verify_graph_isomorphism(g1, g2, &iso),
        "graph_isomorphism_luks produced invalid isomorphism"
    );
    for gen in aut.generators() {
        assert!(
            verify_graph_isomorphism(g1, g1, gen),
            "graph_isomorphism_luks produced invalid automorphism generator"
        );
    }

    Ok(Some((aut, iso)))
}

/// `[HBD §1, §2.2]` Computes $\Aut(g)$ via the GI → SI reduction and Luks SI.
pub fn graph_automorphisms_luks(g: &Graph, ctx: &mut Ctx) -> Result<PermGroup, GraphError> {
    let (aut, _) =
        graph_isomorphism_luks(g, g, ctx)?.expect("a graph is always isomorphic to itself");
    Ok(aut)
}

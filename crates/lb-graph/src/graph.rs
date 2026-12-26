// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1, p. 2]` Directed and undirected graphs with optional vertex and edge colors.

use std::collections::{BTreeMap, VecDeque};

use lb_core::CoreError;
use lb_perm::{Perm, PermError, Point};
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Errors raised by graph construction, parsing, and isomorphism routines.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum GraphError {
    /// Underlying permutation group error.
    #[error(transparent)]
    Perm(#[from] PermError),

    /// Underlying String Isomorphism core error.
    #[error(transparent)]
    Core(#[from] CoreError),

    /// Vertex index out of range `0..num_vertices`.
    #[error("vertex {vertex} out of bounds for graph with {num_vertices} vertices")]
    VertexOutOfBounds {
        /// Out-of-bounds vertex index.
        vertex: u32,
        /// Number of vertices in the graph.
        num_vertices: usize,
    },

    /// Self-loops are not supported on simple undirected graphs.
    #[error("self-loop on vertex {vertex} is not allowed in an undirected simple graph")]
    SelfLoopNotAllowed {
        /// Vertex with a self-loop.
        vertex: u32,
    },

    /// Edge color `u32::MAX` is reserved for internal absent-edge encoding.
    #[error("edge color {color} exceeds maximum supported value (u32::MAX - 1)")]
    EdgeColorOverflow {
        /// Offending edge color.
        color: u32,
    },

    /// Malformed external graph encoding (graph6, digraph6, DIMACS).
    #[error("parse error ({format}): {message}")]
    ParseError {
        /// Format name (e.g. `"graph6"`, `"digraph6"`, `"DIMACS"`).
        format: &'static str,
        /// Detailed reason for parse failure.
        message: String,
    },

    /// Operation requires an undirected simple graph (e.g. graph6 export or Ex. B.3 bounded-degree).
    #[error("operation requires an undirected simple graph")]
    RequiresUndirected,

    /// Operation requires a directed graph (e.g. digraph6 export).
    #[error("operation requires a directed graph")]
    RequiresDirected,

    /// Graph exceeds maximum vertex count supported by a format or encoding.
    #[error("graph size {num_vertices} exceeds limit: {reason}")]
    SizeLimit {
        /// Number of vertices.
        num_vertices: usize,
        /// Description of the limit.
        reason: &'static str,
    },
}

/// `[HBD §1, p. 2]` A finite graph (undirected simple or directed, with optional vertex and edge colors).
///
/// Vertices are indexed `0..num_vertices`. Default vertex color is `0`; default edge color is `0`.
/// Edge colors must be `< u32::MAX` (because `0` encodes absence in the SI string and present edge
/// color `c` encodes as `c + 1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Graph {
    num_vertices: usize,
    directed: bool,
    vertex_colors: Vec<u32>,
    /// For undirected graphs, stores both `(u, v)` and `(v, u)`; for directed graphs, stores outgoing `(u, v)`.
    adj: Vec<BTreeMap<u32, u32>>,
    num_edges: usize,
}

impl Graph {
    /// `[HBD §1]` Constructs an empty graph with `num_vertices` vertices (all colored `0`).
    pub fn new(num_vertices: usize, directed: bool) -> Result<Self, GraphError> {
        if u32::try_from(num_vertices).is_err() {
            return Err(GraphError::SizeLimit {
                num_vertices,
                reason: "vertex count exceeds u32::MAX",
            });
        }
        Ok(Self {
            num_vertices,
            directed,
            vertex_colors: vec![0; num_vertices],
            adj: vec![BTreeMap::new(); num_vertices],
            num_edges: 0,
        })
    }

    /// `[HBD §1]` Constructs a graph from an uncolored edge list `(u, v)`.
    pub fn from_edge_list(
        num_vertices: usize,
        directed: bool,
        edges: &[(u32, u32)],
    ) -> Result<Self, GraphError> {
        let mut g = Self::new(num_vertices, directed)?;
        for &(u, v) in edges {
            g.add_edge(u, v)?;
        }
        Ok(g)
    }

    /// Number of vertices $|V|$.
    #[inline]
    #[must_use]
    pub fn num_vertices(&self) -> usize {
        self.num_vertices
    }

    /// Number of edges $|E|$ (undirected pairs counted once; directed arcs counted individually).
    #[inline]
    #[must_use]
    pub fn num_edges(&self) -> usize {
        self.num_edges
    }

    /// Returns `true` if the graph is directed.
    #[inline]
    #[must_use]
    pub fn is_directed(&self) -> bool {
        self.directed
    }

    /// Returns the slice of vertex colors.
    #[inline]
    #[must_use]
    pub fn vertex_colors(&self) -> &[u32] {
        &self.vertex_colors
    }

    /// Returns the color of vertex `v`.
    ///
    /// # Panics
    /// Panics if `v as usize >= self.num_vertices()`.
    #[inline]
    #[must_use]
    pub fn vertex_color(&self, v: u32) -> u32 {
        self.vertex_colors[v as usize]
    }

    /// Sets the color of vertex `v`.
    pub fn set_vertex_color(&mut self, v: u32, color: u32) -> Result<(), GraphError> {
        if (v as usize) >= self.num_vertices {
            return Err(GraphError::VertexOutOfBounds {
                vertex: v,
                num_vertices: self.num_vertices,
            });
        }
        self.vertex_colors[v as usize] = color;
        Ok(())
    }

    /// Sets all vertex colors at once.
    pub fn set_vertex_colors(&mut self, colors: Vec<u32>) -> Result<(), GraphError> {
        if colors.len() != self.num_vertices {
            return Err(GraphError::Core(CoreError::DomainMismatch {
                expected: self.num_vertices,
                actual: colors.len(),
            }));
        }
        self.vertex_colors = colors;
        Ok(())
    }

    /// Adds an edge `(u, v)` with default color `0` (idempotent if already present with color `0`).
    pub fn add_edge(&mut self, u: u32, v: u32) -> Result<(), GraphError> {
        self.add_colored_edge(u, v, 0)
    }

    /// Adds or updates an edge `(u, v)` with `color` (`color < u32::MAX`).
    pub fn add_colored_edge(&mut self, u: u32, v: u32, color: u32) -> Result<(), GraphError> {
        if (u as usize) >= self.num_vertices {
            return Err(GraphError::VertexOutOfBounds {
                vertex: u,
                num_vertices: self.num_vertices,
            });
        }
        if (v as usize) >= self.num_vertices {
            return Err(GraphError::VertexOutOfBounds {
                vertex: v,
                num_vertices: self.num_vertices,
            });
        }
        if !self.directed && u == v {
            return Err(GraphError::SelfLoopNotAllowed { vertex: u });
        }
        if color == u32::MAX {
            return Err(GraphError::EdgeColorOverflow { color });
        }

        let prev = self.adj[u as usize].insert(v, color);
        if !self.directed {
            self.adj[v as usize].insert(u, color);
        }
        if prev.is_none() {
            self.num_edges += 1;
        }
        Ok(())
    }

    /// Removes edge `(u, v)` if present, returning its previous color.
    pub fn remove_edge(&mut self, u: u32, v: u32) -> Result<Option<u32>, GraphError> {
        if (u as usize) >= self.num_vertices {
            return Err(GraphError::VertexOutOfBounds {
                vertex: u,
                num_vertices: self.num_vertices,
            });
        }
        if (v as usize) >= self.num_vertices {
            return Err(GraphError::VertexOutOfBounds {
                vertex: v,
                num_vertices: self.num_vertices,
            });
        }
        let prev = self.adj[u as usize].remove(&v);
        if !self.directed {
            self.adj[v as usize].remove(&u);
        }
        if prev.is_some() {
            self.num_edges -= 1;
        }
        Ok(prev)
    }

    /// Returns `Some(color)` if edge `(u, v)` exists, or `None` if absent.
    #[inline]
    #[must_use]
    pub fn edge_color(&self, u: u32, v: u32) -> Option<u32> {
        self.adj
            .get(u as usize)
            .and_then(|map| map.get(&v))
            .copied()
    }

    /// Returns `true` iff edge `(u, v)` is present.
    #[inline]
    #[must_use]
    pub fn has_edge(&self, u: u32, v: u32) -> bool {
        self.edge_color(u, v).is_some()
    }

    /// Sorted outgoing neighbors `(v, color)` of vertex `u` (all incident neighbors for undirected).
    #[inline]
    #[must_use]
    pub fn neighbors(&self, u: u32) -> &BTreeMap<u32, u32> {
        &self.adj[u as usize]
    }

    /// Out-degree (or degree for undirected graphs) of vertex `u`.
    #[inline]
    #[must_use]
    pub fn degree(&self, u: u32) -> usize {
        self.adj[u as usize].len()
    }

    /// Maximum vertex degree $\Delta(G)$ (0 if no vertices).
    #[must_use]
    pub fn max_degree(&self) -> usize {
        self.adj.iter().map(BTreeMap::len).max().unwrap_or(0)
    }

    /// Returns all edges `(u, v, color)` in deterministic sorted order (`u < v` for undirected).
    #[must_use]
    pub fn edges(&self) -> Vec<(u32, u32, u32)> {
        let mut out = Vec::with_capacity(self.num_edges);
        for (u, nbrs) in self.adj.iter().enumerate() {
            let u32_u = u as u32;
            for (&v, &c) in nbrs {
                if self.directed || u32_u < v {
                    out.push((u32_u, v, c));
                }
            }
        }
        out
    }

    /// `[HBD §1]` Applies vertex permutation `pi` on the right ($v \mapsto v^\pi$), returning $G^\pi$.
    pub fn permute(&self, pi: &Perm) -> Result<Self, GraphError> {
        if pi.degree() != self.num_vertices {
            return Err(GraphError::Perm(PermError::DegreeMismatch {
                expected: self.num_vertices,
                actual: pi.degree(),
            }));
        }
        let mut out = Self::new(self.num_vertices, self.directed)?;
        for (u, &col) in self.vertex_colors.iter().enumerate() {
            out.vertex_colors[pi.apply(u as Point) as usize] = col;
        }
        for (u, v, col) in self.edges() {
            out.add_colored_edge(pi.apply(u), pi.apply(v), col)?;
        }
        Ok(out)
    }

    /// Computes connected components of an undirected graph (sorted vertices per component,
    /// components ordered by smallest vertex).
    pub fn connected_components(&self) -> Result<Vec<Vec<u32>>, GraphError> {
        if self.directed {
            return Err(GraphError::RequiresUndirected);
        }
        let mut visited = vec![false; self.num_vertices];
        let mut comps = Vec::new();
        let mut queue = VecDeque::new();

        for start in 0..self.num_vertices {
            if visited[start] {
                continue;
            }
            visited[start] = true;
            queue.push_back(start as u32);
            let mut comp = vec![start as u32];
            while let Some(u) = queue.pop_front() {
                for &v in self.adj[u as usize].keys() {
                    if !visited[v as usize] {
                        visited[v as usize] = true;
                        comp.push(v);
                        queue.push_back(v);
                    }
                }
            }
            comp.sort_unstable();
            comps.push(comp);
        }
        Ok(comps)
    }

    /// Returns the induced subgraph on `vertices` (re-indexed `0..vertices.len()` in the given order).
    pub fn induced_subgraph(&self, vertices: &[u32]) -> Result<Self, GraphError> {
        let mut pos = vec![None; self.num_vertices];
        for (idx, &v) in vertices.iter().enumerate() {
            if (v as usize) >= self.num_vertices {
                return Err(GraphError::VertexOutOfBounds {
                    vertex: v,
                    num_vertices: self.num_vertices,
                });
            }
            pos[v as usize] = Some(idx as u32);
        }

        let mut sub = Self::new(vertices.len(), self.directed)?;
        for (idx, &v) in vertices.iter().enumerate() {
            sub.vertex_colors[idx] = self.vertex_colors[v as usize];
        }
        for (u, v, col) in self.edges() {
            if let (Some(nu), Some(nv)) = (pos[u as usize], pos[v as usize]) {
                sub.add_colored_edge(nu, nv, col)?;
            }
        }
        Ok(sub)
    }
}

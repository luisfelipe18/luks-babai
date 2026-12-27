// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.6, §5.2, Ex. 2.18, Ex. 5.4–5.6]` Bipartite graphs for Split-or-Johnson
//! (`Prop. 5.7` and `Prop. 5.8`), supporting induced restrictions, complements, and
//! block contraction (`Ex. 2.18`).

use crate::error::CombError;

/// `[HBD §5.2]` A bipartite graph $X = (V_1, V_2; A)$ with flat $|V_1| \times |V_2|$
/// adjacency storage and tracked ambient vertex labels in $\Gamma$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BipartiteGraph {
    /// Ambient labels of vertices in $V_1$ (length `n1`).
    v1_labels: Vec<u32>,
    /// Ambient labels of vertices in $V_2$ (length `n2`; may hold block IDs after `Ex. 2.18` contraction).
    v2_labels: Vec<u32>,
    /// Flat row-major boolean adjacency matrix `edges[i * n2 + j]` for `i in 0..n1, j in 0..n2`.
    edges: Vec<bool>,
}

impl BipartiteGraph {
    /// Constructs a validated bipartite graph from ambient label lists and flat adjacency matrix.
    pub fn new(
        v1_labels: Vec<u32>,
        v2_labels: Vec<u32>,
        edges: Vec<bool>,
    ) -> Result<Self, CombError> {
        let expected = v1_labels
            .len()
            .checked_mul(v2_labels.len())
            .ok_or_else(|| CombError::ResourceLimit {
                reason: "bipartite adjacency matrix size overflows usize".to_owned(),
            })?;
        if edges.len() != expected {
            return Err(CombError::DomainMismatch {
                expected,
                actual: edges.len(),
            });
        }
        Ok(Self {
            v1_labels,
            v2_labels,
            edges,
        })
    }

    /// Number of vertices $|V_1|$ on the left side.
    #[inline]
    #[must_use]
    pub fn len_v1(&self) -> usize {
        self.v1_labels.len()
    }

    /// Number of vertices $|V_2|$ on the right side.
    #[inline]
    #[must_use]
    pub fn len_v2(&self) -> usize {
        self.v2_labels.len()
    }

    /// Ambient labels for vertices in $V_1$.
    #[inline]
    #[must_use]
    pub fn v1_labels(&self) -> &[u32] {
        &self.v1_labels
    }

    /// Ambient labels for vertices in $V_2$.
    #[inline]
    #[must_use]
    pub fn v2_labels(&self) -> &[u32] {
        &self.v2_labels
    }

    /// Tests whether local vertex `i` in $V_1$ is adjacent to local vertex `j` in $V_2$.
    #[inline]
    #[must_use]
    pub fn has_edge(&self, i: usize, j: usize) -> bool {
        self.edges[i * self.v2_labels.len() + j]
    }

    /// Degree of local vertex `i` in $V_1$.
    #[must_use]
    pub fn degree_v1(&self, i: usize) -> usize {
        let n2 = self.v2_labels.len();
        self.edges[i * n2..(i + 1) * n2]
            .iter()
            .filter(|&&e| e)
            .count()
    }

    /// Degree of local vertex `j` in $V_2$.
    #[must_use]
    pub fn degree_v2(&self, j: usize) -> usize {
        let n2 = self.v2_labels.len();
        (0..self.v1_labels.len())
            .filter(|&i| self.edges[i * n2 + j])
            .count()
    }

    /// Sorted local neighborhood in `0..len_v2()` of local vertex `i` in $V_1$.
    #[must_use]
    pub fn neighbors_of_v1(&self, i: usize) -> Vec<usize> {
        let n2 = self.v2_labels.len();
        let row = &self.edges[i * n2..(i + 1) * n2];
        (0..n2).filter(|&j| row[j]).collect()
    }

    /// Sorted local neighborhood in `0..len_v1()` of local vertex `j` in $V_2$.
    #[must_use]
    pub fn neighbors_of_v2(&self, j: usize) -> Vec<usize> {
        let n2 = self.v2_labels.len();
        (0..self.v1_labels.len())
            .filter(|&i| self.edges[i * n2 + j])
            .collect()
    }

    /// Returns `true` iff the bipartite graph has no edges.
    #[must_use]
    pub fn is_empty_edges(&self) -> bool {
        self.edges.iter().all(|&e| !e)
    }

    /// Returns `true` iff every pair $(v_1, v_2) \in V_1 \times V_2$ is an edge.
    #[must_use]
    pub fn is_complete(&self) -> bool {
        self.edges.iter().all(|&e| e)
    }

    /// Returns `true` iff all vertices in $V_1$ have equal degree and all vertices in $V_2$ have equal degree.
    #[must_use]
    pub fn is_semiregular(&self) -> bool {
        if self.len_v1() == 0 || self.len_v2() == 0 {
            return true;
        }
        let d1 = self.degree_v1(0);
        if !(1..self.len_v1()).all(|i| self.degree_v1(i) == d1) {
            return false;
        }
        let d2 = self.degree_v2(0);
        (1..self.len_v2()).all(|j| self.degree_v2(j) == d2)
    }

    /// `[HBD §5.2, l. 1537]` Returns the bipartite complement $(V_1, V_2; (V_1 \times V_2) \setminus A)$.
    #[must_use]
    pub fn complement(&self) -> Self {
        Self {
            v1_labels: self.v1_labels.clone(),
            v2_labels: self.v2_labels.clone(),
            edges: self.edges.iter().map(|&e| !e).collect(),
        }
    }

    /// Restricts to local index subsets `sub1 ⊆ 0..len_v1()` and `sub2 ⊆ 0..len_v2()`.
    #[must_use]
    pub fn induce_local(&self, sub1: &[usize], sub2: &[usize]) -> Self {
        let v1_labels: Vec<u32> = sub1.iter().map(|&i| self.v1_labels[i]).collect();
        let v2_labels: Vec<u32> = sub2.iter().map(|&j| self.v2_labels[j]).collect();
        let mut edges = Vec::with_capacity(sub1.len() * sub2.len());
        for &i in sub1 {
            for &j in sub2 {
                edges.push(self.has_edge(i, j));
            }
        }
        Self {
            v1_labels,
            v2_labels,
            edges,
        }
    }

    /// `[HBD Ex. 2.18 & Prop. 5.8, l. 1701]` Contracts $V_2$ along a partition `blocks` of
    /// `0..len_v2()` into blocks $B_0, \dots, B_{m-1}$: vertex $i \in V_1$ is adjacent to block $b$
    /// iff $\exists j \in B_b$ with $(i, j) \in A$.
    #[must_use]
    pub fn contract_v2_blocks(&self, blocks: &[Vec<usize>]) -> Self {
        let n1 = self.len_v1();
        let m = blocks.len();
        let v2_labels: Vec<u32> = (0..m).map(|b| b as u32).collect();
        let mut edges = Vec::with_capacity(n1 * m);
        for i in 0..n1 {
            for blk in blocks {
                let adj = blk.iter().any(|&j| self.has_edge(i, j));
                edges.push(adj);
            }
        }
        Self {
            v1_labels: self.v1_labels.clone(),
            v2_labels,
            edges,
        }
    }
}

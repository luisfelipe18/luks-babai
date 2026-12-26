// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.1.2, Ex. B.2]` Deterministic orbit decomposition and Schreier trees.

use std::collections::{BTreeMap, VecDeque};

use crate::perm::Perm;
use crate::point::{PermError, Point};

/// `[HBD §2.1.2, Ex. B.2]` Computes all orbits of $\langle \text{gens} \rangle$ on `{0, ..., degree - 1}`.
///
/// Each orbit is sorted ascending, and the list of orbits is sorted by minimum element.
/// Time complexity is $O(|A|\, n + n)$ (`[HBD §B, Solution to Ex. B.2]`).
pub fn orbits(degree: usize, gens: &[Perm]) -> Result<Vec<Vec<Point>>, PermError> {
    for g in gens {
        if g.degree() != degree {
            return Err(PermError::DegreeMismatch {
                expected: degree,
                actual: g.degree(),
            });
        }
    }
    let mut visited = vec![false; degree];
    let mut result = Vec::new();
    let mut queue = VecDeque::new();

    for start in 0..degree {
        if visited[start] {
            continue;
        }
        visited[start] = true;
        let mut orbit = vec![start as Point];
        queue.push_back(start as Point);
        while let Some(pt) = queue.pop_front() {
            for g in gens {
                let img = g.apply(pt);
                if !visited[img as usize] {
                    visited[img as usize] = true;
                    orbit.push(img);
                    queue.push_back(img);
                }
            }
        }
        orbit.sort_unstable();
        result.push(orbit);
    }

    Ok(result)
}

/// `[HBD §2.1.2, Ex. B.2]` Computes the sorted orbit of `root` under $\langle \text{gens} \rangle$.
pub fn orbit_of(degree: usize, gens: &[Perm], root: Point) -> Result<Vec<Point>, PermError> {
    if (root as usize) >= degree {
        return Err(PermError::PointOutOfBounds {
            point: root,
            degree,
        });
    }
    for g in gens {
        if g.degree() != degree {
            return Err(PermError::DegreeMismatch {
                expected: degree,
                actual: g.degree(),
            });
        }
    }
    let mut visited = vec![false; degree];
    let mut orbit = vec![root];
    let mut queue = VecDeque::new();
    visited[root as usize] = true;
    queue.push_back(root);
    while let Some(pt) = queue.pop_front() {
        for g in gens {
            let img = g.apply(pt);
            if !visited[img as usize] {
                visited[img as usize] = true;
                orbit.push(img);
                queue.push_back(img);
            }
        }
    }
    orbit.sort_unstable();
    Ok(orbit)
}

/// `[HBD §2.1.1–§2.1.2]` Deterministic BFS Schreier tree rooted at $\beta \in \Omega$.
///
/// For every point $y \in \beta^G$, stores a witness permutation $u_y \in G$ satisfying
/// $\beta^{u_y} = y$ (with $u_\beta = e$).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchreierTree {
    degree: usize,
    root: Point,
    orbit: Vec<Point>,
    transversal: BTreeMap<Point, Perm>,
}

impl SchreierTree {
    /// `[HBD §2.1.2]` Builds a deterministic BFS Schreier tree rooted at `root`.
    pub fn build(degree: usize, gens: &[Perm], root: Point) -> Result<Self, PermError> {
        if (root as usize) >= degree {
            return Err(PermError::PointOutOfBounds {
                point: root,
                degree,
            });
        }
        for g in gens {
            if g.degree() != degree {
                return Err(PermError::DegreeMismatch {
                    expected: degree,
                    actual: g.degree(),
                });
            }
        }

        let mut transversal = BTreeMap::new();
        let mut queue = VecDeque::new();
        let id = Perm::identity(degree);
        transversal.insert(root, id);
        queue.push_back(root);

        while let Some(pt) = queue.pop_front() {
            let u_pt = transversal
                .get(&pt)
                .expect("point in BFS queue must have transversal")
                .clone();
            for g in gens {
                let img = g.apply(pt);
                if let std::collections::btree_map::Entry::Vacant(slot) = transversal.entry(img) {
                    let u_img = u_pt.compose(g);
                    debug_assert_eq!(u_img.apply(root), img);
                    slot.insert(u_img);
                    queue.push_back(img);
                }
            }
        }

        let orbit: Vec<Point> = transversal.keys().copied().collect();
        Ok(Self {
            degree,
            root,
            orbit,
            transversal,
        })
    }

    /// Domain degree.
    #[inline]
    #[must_use]
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Root point $\beta$ of the Schreier tree.
    #[inline]
    #[must_use]
    pub fn root(&self) -> Point {
        self.root
    }

    /// Sorted orbit $\beta^G$.
    #[inline]
    #[must_use]
    pub fn orbit(&self) -> &[Point] {
        &self.orbit
    }

    /// Orbit length $|\beta^G|$.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.orbit.len()
    }

    /// Always false for a valid point in a non-empty domain.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.orbit.is_empty()
    }

    /// Returns `true` iff `point` lies in the orbit $\beta^G$.
    #[inline]
    #[must_use]
    pub fn contains(&self, point: Point) -> bool {
        self.transversal.contains_key(&point)
    }

    /// Returns a witness $u_y \in G$ satisfying $\beta^{u_y} = y$, or `None` if $y \notin \beta^G$.
    #[inline]
    #[must_use]
    pub fn transversal_for(&self, point: Point) -> Option<&Perm> {
        self.transversal.get(&point)
    }

    /// Returns the full transversal map $y \mapsto u_y$ keyed by orbit point.
    #[inline]
    #[must_use]
    pub fn transversal_map(&self) -> &BTreeMap<Point, Perm> {
        &self.transversal
    }
}

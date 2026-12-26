// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2, p. 3]` Finite permutations acting on the right: $(x^g)^h = x^{gh}$.

use std::fmt;
use std::ops::Mul;

use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::One;
use serde::{Deserialize, Serialize};

use crate::point::{PermError, Point};

/// `[HBD §2, p. 3]` A permutation $g \in \operatorname{Sym}(\{0, \dots, n-1\})$ acting on the right.
///
/// Algebraically:
/// - `g.apply(x)` computes $x^g$;
/// - `g.compose(h)` (and `g * h`) computes $gh$ where `x^{gh} = (x^g)^h`;
/// - `g.conjugate_by(s)` computes $g^s = s^{-1} g s$.
///
/// `Ord` orders permutations lexicographically by their image vector `[0^g, 1^g, ..., (n-1)^g]`,
/// which matches `[SW19 §9]` for canonical generating sets.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Perm {
    images: Box<[Point]>,
}

impl Perm {
    /// `[HBD §2, p. 3]` Constructs the identity permutation on `{0, ..., degree - 1}`.
    ///
    /// # Panics
    /// Panics if `degree > u32::MAX as usize`.
    #[must_use]
    pub fn identity(degree: usize) -> Self {
        assert!(
            u32::try_from(degree).is_ok(),
            "degree {degree} exceeds u32::MAX"
        );
        let images: Vec<Point> = (0..degree).map(|i| i as Point).collect();
        Self {
            images: images.into_boxed_slice(),
        }
    }

    /// `[HBD §2, p. 3]` Validates and constructs a permutation from its image vector
    /// `[0^g, 1^g, ..., (n-1)^g]`.
    pub fn try_from_images(images: Vec<Point>) -> Result<Self, PermError> {
        let degree = images.len();
        if u32::try_from(degree).is_err() {
            return Err(PermError::DegreeOverflow { degree });
        }
        let mut seen = vec![false; degree];
        for &img in &images {
            let idx = img as usize;
            if idx >= degree {
                return Err(PermError::PointOutOfBounds { point: img, degree });
            }
            if seen[idx] {
                return Err(PermError::DuplicateImage { point: img, degree });
            }
            seen[idx] = true;
        }
        Ok(Self {
            images: images.into_boxed_slice(),
        })
    }

    /// Internal constructor when the caller already guarantees `images` is a bijection on `0..n`.
    #[inline]
    pub(crate) fn from_raw_images(images: Vec<Point>) -> Self {
        debug_assert!(Self::try_from_images(images.clone()).is_ok());
        Self {
            images: images.into_boxed_slice(),
        }
    }

    /// `[HBD §2, p. 3]` Constructs a permutation of given `degree` from disjoint cycles.
    ///
    /// A cycle `[a_0, a_1, ..., a_{k-1}]` maps $a_0 \mapsto a_1 \mapsto \dots \mapsto a_{k-1} \mapsto a_0$.
    /// Empty or length-1 cycles are accepted as fixed points (provided their point is in range and
    /// not repeated in another cycle).
    pub fn from_cycles(degree: usize, cycles: &[Vec<Point>]) -> Result<Self, PermError> {
        if u32::try_from(degree).is_err() {
            return Err(PermError::DegreeOverflow { degree });
        }
        let mut images: Vec<Point> = (0..degree).map(|i| i as Point).collect();
        let mut used = vec![false; degree];
        for cycle in cycles {
            for &pt in cycle {
                let idx = pt as usize;
                if idx >= degree {
                    return Err(PermError::PointOutOfBounds { point: pt, degree });
                }
                if used[idx] {
                    return Err(PermError::DuplicateCyclePoint { point: pt });
                }
                used[idx] = true;
            }
            if cycle.len() >= 2 {
                for win in cycle.windows(2) {
                    images[win[0] as usize] = win[1];
                }
                images[cycle[cycle.len() - 1] as usize] = cycle[0];
            }
        }
        Ok(Self {
            images: images.into_boxed_slice(),
        })
    }

    /// `[HBD §2, p. 3]` Constructs a single transposition `(a b)` of given `degree`.
    pub fn transposition(degree: usize, a: Point, b: Point) -> Result<Self, PermError> {
        if (a as usize) >= degree {
            return Err(PermError::PointOutOfBounds { point: a, degree });
        }
        if (b as usize) >= degree {
            return Err(PermError::PointOutOfBounds { point: b, degree });
        }
        if a == b {
            return Ok(Self::identity(degree));
        }
        Self::from_cycles(degree, &[vec![a, b]])
    }

    /// `[HBD §2, p. 3]` Degree $n = |\Omega|$ of the permutation.
    #[inline]
    #[must_use]
    pub fn degree(&self) -> usize {
        self.images.len()
    }

    /// Returns the raw image slice `[0^g, 1^g, ..., (n-1)^g]`.
    #[inline]
    #[must_use]
    pub fn images(&self) -> &[Point] {
        &self.images
    }

    /// `[HBD §2, p. 3]` Applies this permutation on the right: returns $x^g$.
    ///
    /// # Panics
    /// Panics if `x as usize >= self.degree()`.
    #[inline]
    #[must_use]
    pub fn apply(&self, x: Point) -> Point {
        self.images[x as usize]
    }

    /// `[HBD §2, p. 3]` Checked right action returning `Err` if `x` is out of bounds.
    pub fn try_apply(&self, x: Point) -> Result<Point, PermError> {
        self.images
            .get(x as usize)
            .copied()
            .ok_or(PermError::PointOutOfBounds {
                point: x,
                degree: self.degree(),
            })
    }

    /// `[HBD §2, p. 3]` Composes `self` followed by `other` under right action:
    /// $(x^{\text{self}})^{\text{other}} = x^{\text{self} \cdot \text{other}}$.
    ///
    /// # Panics
    /// Panics if `self.degree() != other.degree()`.
    #[must_use]
    pub fn compose(&self, other: &Self) -> Self {
        assert_eq!(
            self.degree(),
            other.degree(),
            "cannot compose permutations of degrees {} and {}",
            self.degree(),
            other.degree()
        );
        let mut out = Vec::with_capacity(self.degree());
        for &img in &self.images {
            out.push(other.images[img as usize]);
        }
        Self {
            images: out.into_boxed_slice(),
        }
    }

    /// Allocation-free right composition of a raw image buffer `lhs` with `rhs` into `out`.
    #[inline]
    pub(crate) fn compose_slice_into(lhs: &[Point], rhs: &[Point], out: &mut [Point]) {
        debug_assert_eq!(lhs.len(), rhs.len());
        debug_assert_eq!(lhs.len(), out.len());
        for (dst, &img) in out.iter_mut().zip(lhs.iter()) {
            *dst = rhs[img as usize];
        }
    }

    /// `[HBD §2, p. 3]` Checked composition returning `Err(PermError::DegreeMismatch)` if degrees differ.
    pub fn try_compose(&self, other: &Self) -> Result<Self, PermError> {
        if self.degree() != other.degree() {
            return Err(PermError::DegreeMismatch {
                expected: self.degree(),
                actual: other.degree(),
            });
        }
        Ok(self.compose(other))
    }

    /// `[HBD §2, p. 3]` Computes the inverse permutation $g^{-1}$ (`inv[x^g] = x`).
    #[must_use]
    pub fn inverse(&self) -> Self {
        let mut inv = vec![0 as Point; self.degree()];
        for (x, &img) in self.images.iter().enumerate() {
            inv[img as usize] = x as Point;
        }
        Self {
            images: inv.into_boxed_slice(),
        }
    }

    /// `[Bab19 §3, p. 1238]` Computes the right conjugate $g^s = s^{-1} g s$.
    ///
    /// Satisfies $(x^s)^{g^s} = (x^g)^s$ for all $x \in \Omega$.
    ///
    /// # Panics
    /// Panics if `self.degree() != s.degree()`.
    #[must_use]
    pub fn conjugate_by(&self, s: &Self) -> Self {
        assert_eq!(
            self.degree(),
            s.degree(),
            "cannot conjugate permutation of degree {} by degree {}",
            self.degree(),
            s.degree()
        );
        // (s^{-1} g s)(x^s) = (x^g)^s, so result[s[x]] = s[g[x]].
        let mut out = vec![0 as Point; self.degree()];
        for x in 0..self.degree() {
            let sx = s.images[x] as usize;
            let gx = self.images[x] as usize;
            out[sx] = s.images[gx];
        }
        Self {
            images: out.into_boxed_slice(),
        }
    }

    /// `[HBD §2]` Computes $g^{\text{exp}}$ via binary exponentiation (supports negative exponents).
    #[must_use]
    pub fn pow(&self, exp: i64) -> Self {
        if exp == 0 {
            return Self::identity(self.degree());
        }
        let (mut base, mut e): (Self, u64) = if exp < 0 {
            (self.inverse(), exp.unsigned_abs())
        } else {
            (self.clone(), exp as u64)
        };
        let mut acc = Self::identity(self.degree());
        while e > 0 {
            if (e & 1) == 1 {
                acc = acc.compose(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.compose(&base);
            }
        }
        acc
    }

    /// `[HBD §2]` Returns true iff this permutation fixes every point in `0..degree`.
    #[must_use]
    pub fn is_identity(&self) -> bool {
        self.images
            .iter()
            .enumerate()
            .all(|(i, &img)| img as usize == i)
    }

    /// `[HBD §2]` Returns the smallest moved point, or `None` if this is the identity.
    #[must_use]
    pub fn smallest_moved_point(&self) -> Option<Point> {
        self.images
            .iter()
            .enumerate()
            .find_map(|(i, &img)| (img as usize != i).then_some(i as Point))
    }

    /// `[HBD §2]` Returns the sorted support $\{ x \in \Omega : x^g \ne x \}$.
    #[must_use]
    pub fn support(&self) -> Vec<Point> {
        self.images
            .iter()
            .enumerate()
            .filter_map(|(i, &img)| (img as usize != i).then_some(i as Point))
            .collect()
    }

    /// `[HBD §2]` Returns the canonical disjoint cycle decomposition (non-trivial cycles of length ≥ 2).
    ///
    /// Each cycle starts at its minimum element, and cycles are ordered by their minimum element.
    #[must_use]
    pub fn cycles(&self) -> Vec<Vec<Point>> {
        let n = self.degree();
        let mut visited = vec![false; n];
        let mut result = Vec::new();
        for start in 0..n {
            if visited[start] {
                continue;
            }
            let first_next = self.images[start] as usize;
            if first_next == start {
                visited[start] = true;
                continue;
            }
            let mut cycle = Vec::new();
            let mut cur = start;
            while !visited[cur] {
                visited[cur] = true;
                cycle.push(cur as Point);
                cur = self.images[cur] as usize;
            }
            result.push(cycle);
        }
        result
    }

    /// `[HBD §2]` Returns the parity sign: `+1` for even permutations ($\in \Alt(\Omega)$), `-1` for odd.
    #[must_use]
    pub fn sign(&self) -> i8 {
        if self.is_even() {
            1
        } else {
            -1
        }
    }

    /// `[HBD §2]` Returns `true` iff this permutation is even (belongs to $\Alt(\Omega)$).
    #[must_use]
    pub fn is_even(&self) -> bool {
        let mut odd_swaps = false;
        for cycle in self.cycles() {
            if (cycle.len() - 1) % 2 == 1 {
                odd_swaps = !odd_swaps;
            }
        }
        !odd_swaps
    }

    /// `[HBD §2]` Computes the exact element order $\operatorname{ord}(g) = \operatorname{lcm}_c |c|$.
    #[must_use]
    pub fn order(&self) -> BigUint {
        let mut ord = BigUint::one();
        for cycle in self.cycles() {
            ord = ord.lcm(&BigUint::from(cycle.len()));
        }
        ord
    }

    /// `[HBD §2]` Applies this permutation to a subset $S \subseteq \Omega$, returning $S^g$ sorted
    /// and deduplicated.
    #[must_use]
    pub fn apply_subset(&self, set: &[Point]) -> Vec<Point> {
        let mut out: Vec<Point> = set.iter().map(|&x| self.apply(x)).collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    /// `[HBD §2, p. 3]` Applies this permutation componentwise to an ordered tuple
    /// $(x_1, \dots, x_k) \mapsto (x_1^g, \dots, x_k^g)$.
    #[must_use]
    pub fn apply_tuple(&self, tup: &[Point]) -> Vec<Point> {
        tup.iter().map(|&x| self.apply(x)).collect()
    }
}

impl Mul<&Perm> for &Perm {
    type Output = Perm;

    #[inline]
    fn mul(self, rhs: &Perm) -> Perm {
        self.compose(rhs)
    }
}

impl Mul<Perm> for Perm {
    type Output = Perm;

    #[inline]
    fn mul(self, rhs: Perm) -> Perm {
        self.compose(&rhs)
    }
}

impl Mul<&Perm> for Perm {
    type Output = Perm;

    #[inline]
    fn mul(self, rhs: &Perm) -> Perm {
        self.compose(rhs)
    }
}

impl Mul<Perm> for &Perm {
    type Output = Perm;

    #[inline]
    fn mul(self, rhs: Perm) -> Perm {
        self.compose(&rhs)
    }
}

impl fmt::Display for Perm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let cycles = self.cycles();
        if cycles.is_empty() {
            return f.write_str("()");
        }
        for cycle in cycles {
            f.write_str("(")?;
            for (i, pt) in cycle.iter().enumerate() {
                if i > 0 {
                    f.write_str(" ")?;
                }
                write!(f, "{pt}")?;
            }
            f.write_str(")")?;
        }
        Ok(())
    }
}

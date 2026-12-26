// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.1.1, Algorithm 1, Ex. 2.1(a)]` Deterministic Schreier–Sims and BSGS data structure.
//!
//! See `docs/notes/0001-right-action-and-schreier-sims.md` for the right-action sifting
//! convention ($\gamma \gets \gamma \cdot h^{-1}$) and the reverse-induction proof that
//! `[HBD Alg. 1, l. 204]` closes $C_{L-1} \cdots C_0$ into an exact strong generating set.

use std::collections::{BTreeMap, VecDeque};

use num_bigint::BigUint;
use num_traits::One;

use crate::perm::Perm;
use crate::point::{PermError, Point};

/// `[HBD §2.1.1, Algorithm 1]` One stabilizer level $C_i \subset G_i$ in a BSGS chain.
///
/// Here $G_i = G_{(\beta_0, \dots, \beta_{i-1})}$ and $C_i$ is a complete set of right coset
/// representatives of $G_{i+1}$ in $G_i$ ($G_i = \bigsqcup_{h \in C_i} G_{i+1} h$), indexed by
/// image $y = \beta_i^h$. Both $h$ and $h^{-1}$ are cached for $O(n)$ right-action sifting.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BsgsLevel {
    base_point: Point,
    transversal: BTreeMap<Point, (Perm, Perm)>,
}

impl BsgsLevel {
    /// Base point $\beta_i$ stabilized at this level.
    #[inline]
    #[must_use]
    pub fn base_point(&self) -> Point {
        self.base_point
    }

    /// Size $|C_i| = |G_i : G_{i+1}| = |\beta_i^{G_i}|$ of the basic orbit at this level.
    #[inline]
    #[must_use]
    pub fn orbit_len(&self) -> usize {
        self.transversal.len()
    }

    /// Returns the stored transversal element $h \in C_i$ mapping $\beta_i \mapsto y$, if present.
    #[inline]
    #[must_use]
    pub fn representative(&self, image: Point) -> Option<&Perm> {
        self.transversal.get(&image).map(|(h, _)| h)
    }

    /// Returns both `(h, h^{-1})` for the transversal element mapping $\beta_i \mapsto y$.
    #[inline]
    #[must_use]
    pub fn representative_with_inverse(&self, image: Point) -> Option<(&Perm, &Perm)> {
        self.transversal.get(&image).map(|(h, h_inv)| (h, h_inv))
    }

    /// Full ordered map `y -> (h, h^{-1})` for all $y \in \beta_i^{G_i}$.
    #[inline]
    #[must_use]
    pub fn transversal_map(&self) -> &BTreeMap<Point, (Perm, Perm)> {
        &self.transversal
    }

    /// Internal constructor used by `subgroups` and `hom` when building verified BSGS levels.
    pub(crate) fn from_transversal(
        base_point: Point,
        transversal: BTreeMap<Point, (Perm, Perm)>,
    ) -> Self {
        debug_assert!(transversal.contains_key(&base_point));
        Self {
            base_point,
            transversal,
        }
    }
}

/// `[HBD §2.1.1, Algorithm 1]` Base and Strong Generating Set (BSGS) of a permutation group $G \le \Sym(\Omega)$.
///
/// Represents the stabilizer chain
/// $G = G_0 \ge G_1 \ge \dots \ge G_L = \{e\}$,
/// where $G_i = G_{(\beta_0, \dots, \beta_{i-1})}$ and every $g \in G$ factors uniquely as
/// $g = h_{L-1} \cdots h_1 h_0$ with $h_i \in C_i$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Bsgs {
    degree: usize,
    levels: Vec<BsgsLevel>,
}

/// Internal fast level representation used during `schreier_sims` construction (`O(1)` lookup).
pub(crate) struct WorkingLevel {
    pub(crate) base_point: Point,
    /// `lookup[y]` is `Some(idx)` into `reps` if `y` is in the basic orbit.
    pub(crate) lookup: Vec<Option<usize>>,
    /// Stored `(image, h, h_inv)` entries in insertion order; index 0 is always `(base_point, e, e)`.
    pub(crate) reps: Vec<(Point, Perm, Perm)>,
}

impl WorkingLevel {
    pub(crate) fn new(degree: usize, base_point: Point) -> Self {
        let id = Perm::identity(degree);
        let mut lookup = vec![None; degree];
        lookup[base_point as usize] = Some(0);
        let reps = vec![(base_point, id.clone(), id)];
        Self {
            base_point,
            lookup,
            reps,
        }
    }

    pub(crate) fn insert(&mut self, image: Point, h: Perm) {
        debug_assert!(self.lookup[image as usize].is_none());
        debug_assert_eq!(h.apply(self.base_point), image);
        let idx = self.reps.len();
        let h_inv = h.inverse();
        self.lookup[image as usize] = Some(idx);
        self.reps.push((image, h, h_inv));
    }

    pub(crate) fn into_bsgs_level(self) -> BsgsLevel {
        let mut transversal = BTreeMap::new();
        for (img, h, h_inv) in self.reps {
            transversal.insert(img, (h, h_inv));
        }
        BsgsLevel {
            base_point: self.base_point,
            transversal,
        }
    }
}

/// `[HBD §2.1.1, Algorithm 1 — Filter]` Sifts `g` through `levels` using right-action
/// reduction $\gamma \gets \gamma \cdot h^{-1}$.
///
/// Returns `None` if $g$ reduces completely to $e$ (so $g \in C_{L-1} \cdots C_0$).
/// Returns `Some((level_idx, residual))` where either:
/// - `level_idx < levels.len()` and `beta_{level_idx}^{residual}` is missing from `C_{level_idx}`, or
/// - `level_idx == levels.len()` and `residual != e` fixes all current base points (requiring base extension).
pub(crate) fn sift_working(
    g: &Perm,
    levels: &[WorkingLevel],
    buf_cur: &mut [Point],
    buf_next: &mut [Point],
) -> Option<(usize, Perm)> {
    buf_cur.copy_from_slice(g.images());

    for (i, lvl) in levels.iter().enumerate() {
        let y = buf_cur[lvl.base_point as usize];
        if let Some(rep_idx) = lvl.lookup[y as usize] {
            if rep_idx != 0 {
                let h_inv = &lvl.reps[rep_idx].2;
                Perm::compose_slice_into(buf_cur, h_inv.images(), buf_next);
                buf_cur.copy_from_slice(buf_next);
            }
        } else {
            return Some((i, Perm::from_raw_images(buf_cur.to_vec())));
        }
    }

    let is_id = buf_cur
        .iter()
        .enumerate()
        .all(|(i, &img)| img as usize == i);
    if is_id {
        None
    } else {
        Some((levels.len(), Perm::from_raw_images(buf_cur.to_vec())))
    }
}

/// `[HBD §2.1.1, Algorithm 1]` Deterministic Schreier–Sims using the natural base `(0, 1, ..., n-1)`
/// (dynamically extending only along points moved by the group).
pub fn schreier_sims(degree: usize, gens: &[Perm]) -> Result<Bsgs, PermError> {
    schreier_sims_with_base(degree, gens, &[])
}

/// `[HBD §2.1.1, Algorithm 1]` Deterministic Schreier–Sims with a prescribed base prefix `initial_base`.
///
/// Every point in `initial_base` (deduplicated preserving order) appears first in the stabilizer
/// chain even if its basic orbit has size 1, so slicing `levels[prefix_len..]` yields an exact
/// BSGS of the pointwise stabilizer $G_{(\text{initial\_base})}$.
pub fn schreier_sims_with_base(
    degree: usize,
    gens: &[Perm],
    initial_base: &[Point],
) -> Result<Bsgs, PermError> {
    if u32::try_from(degree).is_err() {
        return Err(PermError::DegreeOverflow { degree });
    }
    for g in gens {
        if g.degree() != degree {
            return Err(PermError::DegreeMismatch {
                expected: degree,
                actual: g.degree(),
            });
        }
    }

    let mut in_base = vec![false; degree];
    let mut levels: Vec<WorkingLevel> = Vec::new();
    for &b in initial_base {
        if (b as usize) >= degree {
            return Err(PermError::PointOutOfBounds { point: b, degree });
        }
        if !in_base[b as usize] {
            in_base[b as usize] = true;
            levels.push(WorkingLevel::new(degree, b));
        }
    }

    let mut queue: VecDeque<Perm> = VecDeque::new();
    for g in gens {
        if !g.is_identity() {
            queue.push_back(g.clone());
        }
    }

    let mut buf_cur = vec![0 as Point; degree];
    let mut buf_next = vec![0 as Point; degree];

    while let Some(g) = queue.pop_front() {
        let Some((level_idx, gamma)) = sift_working(&g, &levels, &mut buf_cur, &mut buf_next)
        else {
            continue;
        };

        let i = if level_idx == levels.len() {
            // Extend base with the smallest point moved by `gamma`.
            let new_base = gamma
                .smallest_moved_point()
                .expect("non-identity residual must move at least one point");
            debug_assert!(!in_base[new_base as usize]);
            in_base[new_base as usize] = true;
            levels.push(WorkingLevel::new(degree, new_base));
            level_idx
        } else {
            level_idx
        };

        let img = gamma.apply(levels[i].base_point);
        levels[i].insert(img, gamma.clone());

        // [HBD Alg. 1, l. 204] Close C_{L-1} ... C_0 under multiplication:
        // push C_j * gamma for all j <= i, and gamma * C_j for all j >= i (skipping e).
        // Note: for j == i and c == gamma, `gamma * gamma` is pushed once.
        for lvl in &levels[..=i] {
            for (_, c, _) in &lvl.reps[1..] {
                queue.push_back(c.compose(&gamma));
            }
        }
        for (offset, lvl) in levels[i..].iter().enumerate() {
            let skip_last = offset == 0; // `gamma` is the last element of levels[i].reps
            let end = if skip_last {
                lvl.reps.len() - 1
            } else {
                lvl.reps.len()
            };
            for (_, c, _) in &lvl.reps[1..end] {
                queue.push_back(gamma.compose(c));
            }
        }
    }

    let final_levels = levels
        .into_iter()
        .map(WorkingLevel::into_bsgs_level)
        .collect();
    Ok(Bsgs {
        degree,
        levels: final_levels,
    })
}

impl Bsgs {
    /// `[HBD §2.1.1]` Constructs the trivial BSGS of `{e}` on `0..degree`.
    #[must_use]
    pub fn trivial(degree: usize) -> Self {
        Self {
            degree,
            levels: Vec::new(),
        }
    }

    /// Internal constructor used by `subgroups` and `hom` when levels are verified.
    pub(crate) fn from_levels(degree: usize, levels: Vec<BsgsLevel>) -> Self {
        Self { degree, levels }
    }

    /// Domain degree $n = |\Omega|$.
    #[inline]
    #[must_use]
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Stabilizer levels $C_0, \dots, C_{L-1}$.
    #[inline]
    #[must_use]
    pub fn levels(&self) -> &[BsgsLevel] {
        &self.levels
    }

    /// Base points $(\beta_0, \dots, \beta_{L-1})$.
    #[must_use]
    pub fn base(&self) -> Vec<Point> {
        self.levels.iter().map(BsgsLevel::base_point).collect()
    }

    /// `[HBD §2.1.1, Ex. 2.1(a)]` Computes exact group order $|G| = \prod_i |C_i|$.
    #[must_use]
    pub fn order(&self) -> BigUint {
        let mut ord = BigUint::one();
        for lvl in &self.levels {
            ord *= BigUint::from(lvl.orbit_len());
        }
        ord
    }

    /// Returns `true` iff $|G| = 1$.
    #[must_use]
    pub fn is_trivial(&self) -> bool {
        self.levels.iter().all(|lvl| lvl.orbit_len() <= 1)
    }

    /// `[HBD §2.1.1, Alg. 1 — Filter]` Sifts `g` through this BSGS.
    ///
    /// Returns `None` iff `g` belongs to the group (reduces to $e$).
    /// Otherwise returns `Some((level_idx, residual))`.
    ///
    /// # Panics
    /// Panics if `g.degree() != self.degree()`.
    #[must_use]
    pub fn sift(&self, g: &Perm) -> Option<(usize, Perm)> {
        assert_eq!(
            g.degree(),
            self.degree,
            "cannot sift permutation of degree {} against BSGS of degree {}",
            g.degree(),
            self.degree
        );
        let mut cur = g.images().to_vec();
        let mut next = vec![0 as Point; self.degree];

        for (i, lvl) in self.levels.iter().enumerate() {
            let y = cur[lvl.base_point as usize];
            if let Some((_, h_inv)) = lvl.representative_with_inverse(y) {
                if y != lvl.base_point {
                    Perm::compose_slice_into(&cur, h_inv.images(), &mut next);
                    cur.copy_from_slice(&next);
                }
            } else {
                return Some((i, Perm::from_raw_images(cur)));
            }
        }

        if cur.iter().enumerate().all(|(i, &img)| img as usize == i) {
            None
        } else {
            Some((self.levels.len(), Perm::from_raw_images(cur)))
        }
    }

    /// `[HBD §2.1.1, Ex. 2.1(a)]` Tests membership $g \in G$ via `Filter` sifting.
    #[must_use]
    pub fn contains(&self, g: &Perm) -> bool {
        if g.degree() != self.degree {
            return false;
        }
        self.sift(g).is_none()
    }

    /// `[HBD §2.1.1]` Factors `g` uniquely as $g = h_{L-1} \cdots h_1 h_0$ ($h_i \in C_i$),
    /// returning `[h_0, h_1, ..., h_{L-1}]` if $g \in G$, or `None` if $g \notin G$.
    #[must_use]
    pub fn factorize(&self, g: &Perm) -> Option<Vec<Perm>> {
        if g.degree() != self.degree {
            return None;
        }
        let mut cur = g.images().to_vec();
        let mut next = vec![0 as Point; self.degree];
        let mut factors = Vec::with_capacity(self.levels.len());

        for lvl in &self.levels {
            let y = cur[lvl.base_point as usize];
            let (h, h_inv) = lvl.representative_with_inverse(y)?;
            factors.push(h.clone());
            if y != lvl.base_point {
                Perm::compose_slice_into(&cur, h_inv.images(), &mut next);
                cur.copy_from_slice(&next);
            }
        }

        if cur.iter().enumerate().all(|(i, &img)| img as usize == i) {
            Some(factors)
        } else {
            None
        }
    }

    /// `[HBD §2.1.1]` Returns all non-identity strong generators $\bigcup_i (C_i \setminus \{e\})$,
    /// ordered deterministically by `(level_index, image_point)`.
    #[must_use]
    pub fn strong_generators(&self) -> Vec<Perm> {
        let mut gens = Vec::new();
        for lvl in &self.levels {
            for (&img, (h, _)) in &lvl.transversal {
                if img != lvl.base_point {
                    gens.push(h.clone());
                }
            }
        }
        gens
    }

    /// `[HBD §2.1.1]` Slices the stabilizer chain starting at `level_offset`, giving the exact
    /// BSGS of $G_{(\beta_0, \dots, \beta_{\text{level\_offset}-1})}$.
    #[must_use]
    pub fn stabilizer_from_level(&self, level_offset: usize) -> Self {
        let levels = if level_offset >= self.levels.len() {
            Vec::new()
        } else {
            self.levels[level_offset..].to_vec()
        };
        Self {
            degree: self.degree,
            levels,
        }
    }

    /// Enumerates all elements of $G = C_{L-1} \cdots C_0$ in deterministic order.
    ///
    /// Intended only for small groups (base cases and tests).
    #[must_use]
    pub fn elements(&self) -> Vec<Perm> {
        let mut acc = vec![Perm::identity(self.degree)];
        for lvl in self.levels.iter().rev() {
            let mut next = Vec::with_capacity(acc.len() * lvl.orbit_len());
            for prefix in &acc {
                for (h, _) in lvl.transversal.values() {
                    next.push(prefix.compose(h));
                }
            }
            acc = next;
        }
        acc
    }
}

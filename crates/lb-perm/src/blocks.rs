// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.1.2, §A.1–A.2]` Window-aware block systems of imprimitivity, minimal (primitive-quotient)
//! block systems, and the [`BlockTower`] with potential $\rho = \sum (2 \lfloor \log_2 r_i \rfloor - 1)$.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::group::PermGroup;
use crate::hom::HomBsgs;
use crate::perm::Perm;
use crate::point::{PermError, Point};

/// `[HBD §2.1.2, p. 6]` A $G$-invariant partition of an active window $W \subseteq \Omega$ into
/// equal-sized blocks $B_0, \dots, B_{b-1}$.
///
/// Canonical ordering invariant:
/// - Each block `blocks[i]` is strictly increasing (`Point` ascending).
/// - Blocks are ordered by their smallest element `blocks[0][0] < blocks[1][0] < ...`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockSystem {
    domain_degree: usize,
    blocks: Vec<Vec<Point>>,
    block_of: Vec<Option<usize>>,
}

impl BlockSystem {
    /// `[HBD §2.1.2]` Constructs a validated [`BlockSystem`] on ambient degree `domain_degree`.
    ///
    /// Normalizes each block to sorted ascending order and orders blocks by their smallest element.
    /// Enforces that blocks are non-empty, pairwise disjoint, in bounds, and equal-sized.
    pub fn from_blocks(
        domain_degree: usize,
        raw_blocks: Vec<Vec<Point>>,
    ) -> Result<Self, PermError> {
        let mut block_of = vec![None; domain_degree];
        let mut blocks: Vec<Vec<Point>> = Vec::with_capacity(raw_blocks.len());
        let mut expected_size: Option<usize> = None;

        for mut blk in raw_blocks {
            if blk.is_empty() {
                return Err(PermError::InvalidBlockSystem {
                    reason: "block cannot be empty",
                });
            }
            blk.sort_unstable();
            for win in blk.windows(2) {
                if win[0] == win[1] {
                    return Err(PermError::InvalidBlockSystem {
                        reason: "duplicate point inside a block",
                    });
                }
            }
            for &pt in &blk {
                if (pt as usize) >= domain_degree {
                    return Err(PermError::PointOutOfBounds {
                        point: pt,
                        degree: domain_degree,
                    });
                }
            }
            match expected_size {
                None => expected_size = Some(blk.len()),
                Some(sz) if sz != blk.len() => {
                    return Err(PermError::InvalidBlockSystem {
                        reason: "blocks must have equal size",
                    });
                }
                Some(_) => {}
            }
            blocks.push(blk);
        }

        blocks.sort_by_key(|b| b[0]);

        for (blk_idx, blk) in blocks.iter().enumerate() {
            for &pt in blk {
                if block_of[pt as usize].is_some() {
                    return Err(PermError::InvalidBlockSystem {
                        reason: "blocks overlap on a shared point",
                    });
                }
                block_of[pt as usize] = Some(blk_idx);
            }
        }

        Ok(Self {
            domain_degree,
            blocks,
            block_of,
        })
    }

    /// `[HBD §2.1.2, §A.1]` Constructs the discrete singleton block system on `window`.
    pub fn discrete(domain_degree: usize, window: &[Point]) -> Result<Self, PermError> {
        let mut pts = window.to_vec();
        pts.sort_unstable();
        for win in pts.windows(2) {
            if win[0] == win[1] {
                return Err(PermError::InvalidSubset {
                    reason: "duplicate point in window",
                });
            }
        }
        let raw_blocks = pts.into_iter().map(|p| vec![p]).collect();
        Self::from_blocks(domain_degree, raw_blocks)
    }

    /// `[HBD §A.1]` Constructs the indiscrete 1-block system $\{W\}$ on `window` (empty if `window` is empty).
    pub fn indiscrete(domain_degree: usize, window: &[Point]) -> Result<Self, PermError> {
        if window.is_empty() {
            return Self::from_blocks(domain_degree, Vec::new());
        }
        let mut pts = window.to_vec();
        pts.sort_unstable();
        for win in pts.windows(2) {
            if win[0] == win[1] {
                return Err(PermError::InvalidSubset {
                    reason: "duplicate point in window",
                });
            }
        }
        Self::from_blocks(domain_degree, vec![pts])
    }

    /// Ambient permutation domain degree $|\Omega|$.
    #[inline]
    #[must_use]
    pub fn domain_degree(&self) -> usize {
        self.domain_degree
    }

    /// Sorted blocks $B_0, \dots, B_{b-1}$.
    #[inline]
    #[must_use]
    pub fn blocks(&self) -> &[Vec<Point>] {
        &self.blocks
    }

    /// Number of blocks $b = |\mathscr{B}|$.
    #[inline]
    #[must_use]
    pub fn num_blocks(&self) -> usize {
        self.blocks.len()
    }

    /// Common block size $|B_i|$ (0 if the covered window is empty).
    #[inline]
    #[must_use]
    pub fn block_size(&self) -> usize {
        self.blocks.first().map_or(0, Vec::len)
    }

    /// Lookup `block_of[x]` returning `Some(i)` if $x \in B_i$, or `None` if $x \notin W$.
    #[inline]
    #[must_use]
    pub fn block_of(&self, point: Point) -> Option<usize> {
        self.block_of.get(point as usize).copied().flatten()
    }

    /// Returns the sorted list of all points covered by this block system.
    #[must_use]
    pub fn window(&self) -> Vec<Point> {
        let mut pts = Vec::with_capacity(self.num_blocks() * self.block_size());
        for blk in &self.blocks {
            pts.extend_from_slice(blk);
        }
        pts.sort_unstable();
        pts
    }

    /// Returns `true` iff `self` refines `coarser` (same covered window, and every block of `self`
    /// is a subset of a single block of `coarser`).
    #[must_use]
    pub fn refines(&self, coarser: &Self) -> bool {
        if self.domain_degree != coarser.domain_degree {
            return false;
        }
        if self.window() != coarser.window() {
            return false;
        }
        for blk in &self.blocks {
            let Some(target) = coarser.block_of(blk[0]) else {
                return false;
            };
            if !blk.iter().all(|&p| coarser.block_of(p) == Some(target)) {
                return false;
            }
        }
        true
    }

    /// `[HBD §2.1.2, §A.1]` Builds the induced action homomorphism $\phi : G \to \Sym(\{0, \dots, b-1\})$
    /// on the blocks of `self`, verifying that every generator of `g` preserves the block partition.
    pub fn action_hom(&self, g: &PermGroup) -> Result<HomBsgs, PermError> {
        if g.degree() != self.domain_degree {
            return Err(PermError::DegreeMismatch {
                expected: self.domain_degree,
                actual: g.degree(),
            });
        }
        let b = self.num_blocks();
        HomBsgs::from_action(g, b, |gen| {
            let mut imgs = Vec::with_capacity(b);
            for blk in &self.blocks {
                let first_mapped = gen.apply(blk[0]);
                let Some(target_blk) = self.block_of(first_mapped) else {
                    return Err(PermError::InvalidBlockSystem {
                        reason: "group generator maps block outside covered window",
                    });
                };
                for &pt in &blk[1..] {
                    if self.block_of(gen.apply(pt)) != Some(target_blk) {
                        return Err(PermError::InvalidBlockSystem {
                            reason: "group generator does not preserve block system",
                        });
                    }
                }
                imgs.push(target_blk as Point);
            }
            Perm::try_from_images(imgs)
        })
    }

    /// `[HBD §3.1, §A.1]` Coarsens `self` according to a block system `quotient` on `0..self.num_blocks()`.
    pub fn lift_coarsening(&self, quotient: &Self) -> Result<Self, PermError> {
        debug_assert_eq!(quotient.domain_degree(), self.num_blocks());
        let mut merged_blocks = Vec::with_capacity(quotient.num_blocks());
        for q_blk in quotient.blocks() {
            let mut combined = Vec::with_capacity(q_blk.len() * self.block_size());
            for &b_idx in q_blk {
                combined.extend_from_slice(&self.blocks[b_idx as usize]);
            }
            merged_blocks.push(combined);
        }
        Self::from_blocks(self.domain_degree, merged_blocks)
    }

    /// Intersects every block with `sorted_orbit`, discarding empty intersections.
    fn restrict_to_sorted_subset(&self, sorted_orbit: &[Point]) -> Result<Self, PermError> {
        let mut in_orbit = vec![false; self.domain_degree];
        for &pt in sorted_orbit {
            if (pt as usize) >= self.domain_degree {
                return Err(PermError::PointOutOfBounds {
                    point: pt,
                    degree: self.domain_degree,
                });
            }
            in_orbit[pt as usize] = true;
        }
        let mut new_blocks = Vec::new();
        for blk in &self.blocks {
            let restricted: Vec<Point> = blk
                .iter()
                .copied()
                .filter(|&p| in_orbit[p as usize])
                .collect();
            if !restricted.is_empty() {
                new_blocks.push(restricted);
            }
        }
        Self::from_blocks(self.domain_degree, new_blocks)
    }
}

/// Union-Find with path compression for Atkinson's congruence closure
/// (provably identical to connected components of the orbital graph $\Gamma(a, b)$
/// in `[HBD §2.1.2, l. 260]`).
struct DisjointSet {
    parent: Vec<usize>,
    components: usize,
}

impl DisjointSet {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            components: n,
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

    /// Merges the classes of `x` and `y`; returns `Some((old_root, new_root))` if merged.
    fn union(&mut self, x: usize, y: usize) -> Option<(usize, usize)> {
        let rx = self.find(x);
        let ry = self.find(y);
        if rx == ry {
            return None;
        }
        if rx < ry {
            self.parent[ry] = rx;
            self.components -= 1;
            Some((ry, rx))
        } else {
            self.parent[rx] = ry;
            self.components -= 1;
            Some((rx, ry))
        }
    }
}

/// `[HBD §2.1.2, l. 260]` Computes the smallest $G$-invariant block system on `0..deg`
/// placing `0` and `b` in the same block (equivalent to connected components of the orbital
/// graph with edge set $\{\{0, b\}^g : g \in G\}$).
///
/// Returns `None` if `0` and `b` collapse the entire domain into a single trivial block.
fn smallest_block_system_merging(deg: usize, gens: &[Perm], b: usize) -> Option<BlockSystem> {
    let mut dsu = DisjointSet::new(deg);
    let mut queue = VecDeque::new();
    if let Some(edge) = dsu.union(0, b) {
        queue.push_back(edge);
    }

    while let Some((u, v)) = queue.pop_front() {
        if dsu.components == 1 {
            return None;
        }
        for gen in gens {
            let ug = gen.apply(u as Point) as usize;
            let vg = gen.apply(v as Point) as usize;
            if let Some(edge) = dsu.union(ug, vg) {
                if dsu.components == 1 {
                    return None;
                }
                queue.push_back(edge);
            }
        }
    }

    if dsu.components <= 1 || dsu.components == deg {
        return None;
    }

    let mut groups: BTreeMap<usize, Vec<Point>> = BTreeMap::new();
    for x in 0..deg {
        let r = dsu.find(x);
        groups.entry(r).or_default().push(x as Point);
    }
    let blocks: Vec<Vec<Point>> = groups.into_values().collect();
    BlockSystem::from_blocks(deg, blocks).ok()
}

/// Computes the induced permutations of `gens` on `0..system.num_blocks()` (assuming `system` is preserved).
fn induced_generators_on_blocks(
    system: &BlockSystem,
    gens: &[Perm],
) -> Result<Vec<Perm>, PermError> {
    let b = system.num_blocks();
    let mut out = Vec::with_capacity(gens.len());
    for gen in gens {
        let mut imgs = Vec::with_capacity(b);
        for blk in system.blocks() {
            let mapped = gen.apply(blk[0]);
            let Some(target) = system.block_of(mapped) else {
                return Err(PermError::InvalidBlockSystem {
                    reason: "generator maps block outside window",
                });
            };
            imgs.push(target as Point);
        }
        out.push(Perm::try_from_images(imgs)?);
    }
    Ok(out)
}

/// Checks whether `gens` act transitively on `0..deg`.
fn gens_are_transitive(deg: usize, gens: &[Perm]) -> bool {
    if deg == 0 {
        return false;
    }
    if deg == 1 {
        return true;
    }
    let mut visited = vec![false; deg];
    let mut queue = VecDeque::new();
    visited[0] = true;
    queue.push_back(0usize);
    let mut count = 1usize;
    while let Some(u) = queue.pop_front() {
        for gen in gens {
            let v = gen.apply(u as Point) as usize;
            if !visited[v] {
                visited[v] = true;
                count += 1;
                queue.push_back(v);
            }
        }
    }
    count == deg
}

/// `[HBD §2.1.2, p. 6]` Computes a **minimal** block system (minimal number of blocks $\ge 2$,
/// i.e., maximal block size $< |W|$, so that the quotient action of $G$ on the blocks is primitive)
/// for a transitive action of `g` on `window`.
///
/// If `g` already acts primitively on `window`, returns the discrete singleton system on `window`.
pub fn minimal_block_system_on_window(
    g: &PermGroup,
    window: &[Point],
) -> Result<BlockSystem, PermError> {
    if window.is_empty() {
        return Err(PermError::NotTransitive);
    }
    let mut current = BlockSystem::discrete(g.degree(), window)?;
    let mut cur_gens = induced_generators_on_blocks(&current, g.generators())?;
    if !gens_are_transitive(current.num_blocks(), &cur_gens) {
        return Err(PermError::NotTransitive);
    }

    while current.num_blocks() > 2 {
        let deg = current.num_blocks();
        let mut found: Option<BlockSystem> = None;
        for b in 1..deg {
            if let Some(coarser) = smallest_block_system_merging(deg, &cur_gens, b) {
                found = Some(coarser);
                break;
            }
        }
        let Some(quotient) = found else {
            // Induced action on `current` is already primitive!
            break;
        };
        current = current.lift_coarsening(&quotient)?;
        cur_gens = induced_generators_on_blocks(&current, g.generators())?;
    }

    Ok(current)
}

/// `[HBD §2.1.2, p. 6]` Computes a minimal (primitive-quotient) block system for a transitive group
/// `g` on its full domain `0..g.degree()`.
pub fn minimal_block_system(g: &PermGroup) -> Result<BlockSystem, PermError> {
    let window: Vec<Point> = (0..g.degree()).map(|i| i as Point).collect();
    minimal_block_system_on_window(g, &window)
}

/// `[HBD §2.1.2]` Enumerates **all** distinct minimal (primitive-quotient) block systems for a
/// transitive action of `g` on `window`, in deterministic sorted order.
pub fn all_minimal_coarsenings_on_window(
    g: &PermGroup,
    window: &[Point],
) -> Result<Vec<BlockSystem>, PermError> {
    if window.is_empty() {
        return Err(PermError::NotTransitive);
    }
    let start = BlockSystem::discrete(g.degree(), window)?;
    let start_gens = induced_generators_on_blocks(&start, g.generators())?;
    if !gens_are_transitive(start.num_blocks(), &start_gens) {
        return Err(PermError::NotTransitive);
    }

    let mut visited: BTreeSet<Vec<Vec<Point>>> = BTreeSet::new();
    let mut queue: VecDeque<BlockSystem> = VecDeque::new();
    let mut minimal_systems: Vec<BlockSystem> = Vec::new();

    visited.insert(start.blocks().to_vec());
    queue.push_back(start);

    while let Some(cur) = queue.pop_front() {
        let deg = cur.num_blocks();
        if deg <= 2 {
            minimal_systems.push(cur);
            continue;
        }
        let cur_gens = induced_generators_on_blocks(&cur, g.generators())?;
        let mut has_coarsening = false;
        for b in 1..deg {
            if let Some(quotient) = smallest_block_system_merging(deg, &cur_gens, b) {
                has_coarsening = true;
                let lifted = cur.lift_coarsening(&quotient)?;
                if visited.insert(lifted.blocks().to_vec()) {
                    queue.push_back(lifted);
                }
            }
        }
        if !has_coarsening {
            minimal_systems.push(cur);
        }
    }

    minimal_systems.sort_by(|a, b| a.blocks().cmp(b.blocks()));
    Ok(minimal_systems)
}

/// `[HBD §2.1.2]` Enumerates all distinct minimal (primitive-quotient) block systems for a
/// transitive group `g` on its full domain `0..g.degree()`.
pub fn all_minimal_coarsenings(g: &PermGroup) -> Result<Vec<BlockSystem>, PermError> {
    let window: Vec<Point> = (0..g.degree()).map(|i| i as Point).collect();
    all_minimal_coarsenings_on_window(g, &window)
}

/// `[HBD §A.1–A.2, pp. 36–37]` Tower of strictly refining block systems
/// $\mathscr{B}_0 \prec \mathscr{B}_1 \prec \dots \prec \mathscr{B}_{t-1}$ on an active window $W$:
///
/// - For $|W| \ge 2$: $\mathscr{B}_0$ is the discrete singleton partition ($|W|$ blocks of size 1)
///   and $\mathscr{B}_{t-1} = \{W\}$ is the trivial 1-block partition, with ratios
///   $r_i = |\mathscr{B}_i| / |\mathscr{B}_{i+1}| \ge 2$.
///   The active coarsest non-trivial system (called $\mathscr{B}$ in `[HBD §A.1]`) is $\mathscr{B}_{t-2}$.
/// - For $|W| \le 1$: a single level (`t = 1`) with potential $\rho = 0$.
///
/// The recursion potential
/// $\rho = \sum_{i=0}^{t-2} (2 \lfloor \log_2 r_i \rfloor - 1)$
/// strictly decreases by at least $1$ whenever any gap $r_i = s_1 s_2$ ($s_1, s_2 \ge 2$) is split
/// by inserting a block system, or when restricting to an orbit of the top kernel $N$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockTower {
    domain_degree: usize,
    levels: Vec<BlockSystem>,
}

impl BlockTower {
    /// `[HBD §A.1, l. 1973]` Initializes the base tower on the full domain `0..degree`.
    #[must_use]
    pub fn trivial_on_domain(degree: usize) -> Self {
        let window: Vec<Point> = (0..degree).map(|i| i as Point).collect();
        Self::new_on_window(degree, &window).expect("0..degree is a valid window")
    }

    /// `[HBD §A.1]` Initializes the base tower on an active `window` $W \subseteq \Omega$.
    pub fn new_on_window(domain_degree: usize, window: &[Point]) -> Result<Self, PermError> {
        let discrete = BlockSystem::discrete(domain_degree, window)?;
        let levels = if discrete.num_blocks() <= 1 {
            vec![discrete]
        } else {
            let top = BlockSystem::indiscrete(domain_degree, window)?;
            vec![discrete, top]
        };
        Ok(Self {
            domain_degree,
            levels,
        })
    }

    /// Ambient permutation domain degree $|\Omega|$.
    #[inline]
    #[must_use]
    pub fn domain_degree(&self) -> usize {
        self.domain_degree
    }

    /// All tower levels $\mathscr{B}_0 \prec \dots \prec \mathscr{B}_{t-1}$ (including the
    /// bottom discrete level and, when $|W| \ge 2$, the top indiscrete $\{W\}$ level).
    #[inline]
    #[must_use]
    pub fn levels(&self) -> &[BlockSystem] {
        &self.levels
    }

    /// `[HBD §A.1]` The coarsest non-trivial block system $\mathscr{B} = \mathscr{B}_{t-2}$
    /// (or $\mathscr{B}_0$ when $|W| \le 1$).
    #[inline]
    #[must_use]
    pub fn active_system(&self) -> &BlockSystem {
        if self.levels.len() >= 2 {
            &self.levels[self.levels.len() - 2]
        } else {
            &self.levels[0]
        }
    }

    /// Returns the sorted list of points covered by this tower.
    #[must_use]
    pub fn window(&self) -> Vec<Point> {
        self.levels[0].window()
    }

    /// `[HBD §A.2, l. 2018]` Computes the potential
    /// $\rho = \sum_{i=0}^{t-2} (2 \lfloor \log_2 r_i \rfloor - 1)$
    /// where $r_i = |\mathscr{B}_i| / |\mathscr{B}_{i+1}| \ge 2$.
    #[must_use]
    pub fn rho(&self) -> u32 {
        let mut total: u32 = 0;
        for pair in self.levels.windows(2) {
            let fine = pair[0].num_blocks();
            let coarse = pair[1].num_blocks();
            debug_assert!(coarse > 0 && fine % coarse == 0);
            let r = fine / coarse;
            debug_assert!(r >= 2);
            total += 2 * r.ilog2() - 1;
        }
        total
    }

    /// `[HBD §A.1, l. 1975]` Ensures that `g` acts primitively on [`Self::active_system`]:
    /// if the action on the current active system $\mathscr{B}$ is imprimitive, finds a minimal
    /// (primitive-quotient) coarsening $\mathscr{B}'$ with $\mathscr{B} \prec \mathscr{B}' \prec \{W\}$,
    /// inserts it into the tower, and returns the action homomorphism $G \to \Sym(\mathscr{B}')$.
    pub fn refine_to_primitive_top(&mut self, g: &PermGroup) -> Result<HomBsgs, PermError> {
        let active = self.active_system();
        if active.num_blocks() <= 1 {
            return active.action_hom(g);
        }

        let active_hom = active.action_hom(g)?;
        let img_group = active_hom.image();
        let quotient = minimal_block_system(&img_group)?;
        if quotient.num_blocks() == active.num_blocks() {
            // Already primitive on the current active system!
            return Ok(active_hom);
        }

        let new_active = active.lift_coarsening(&quotient)?;
        let insert_pos = self.levels.len() - 1;
        self.levels.insert(insert_pos, new_active);
        self.active_system().action_hom(g)
    }

    /// `[HBD §A.1, ll. 1979–1984]` Inserts a block system `new_blocks` into the tower at its unique
    /// refinement slot $\mathscr{B}_i \prec \text{new\_blocks} \prec \mathscr{B}_{i+1}$ (used for
    /// Cameron $\mathscr{B}'$ and wreath $\Alt_{s_1} \wr \Alt_{s_2}$ reductions).
    ///
    /// If `new_blocks` is already equal to an existing level (as can happen when $M = G$ in
    /// `[HBD Thm. 3.1(b)]`), this is a no-op.
    pub fn insert_intermediate_or_top(&mut self, new_blocks: BlockSystem) -> Result<(), PermError> {
        if new_blocks.domain_degree() != self.domain_degree {
            return Err(PermError::DegreeMismatch {
                expected: self.domain_degree,
                actual: new_blocks.domain_degree(),
            });
        }
        if new_blocks.window() != self.window() {
            return Err(PermError::InvalidBlockSystem {
                reason: "inserted block system covers a different window",
            });
        }
        if self.levels.iter().any(|lvl| lvl == &new_blocks) {
            return Ok(());
        }
        for i in 0..self.levels.len().saturating_sub(1) {
            if self.levels[i].refines(&new_blocks) && new_blocks.refines(&self.levels[i + 1]) {
                debug_assert!(
                    self.levels[i].num_blocks() > new_blocks.num_blocks()
                        && new_blocks.num_blocks() > self.levels[i + 1].num_blocks()
                );
                self.levels.insert(i + 1, new_blocks);
                return Ok(());
            }
        }
        Err(PermError::InvalidBlockSystem {
            reason: "block system does not fit into the refinement chain of the tower",
        })
    }

    /// Alias for [`Self::insert_intermediate_or_top`].
    pub fn push_coarsening(&mut self, new_blocks: BlockSystem) -> Result<(), PermError> {
        self.insert_intermediate_or_top(new_blocks)
    }

    /// `[HBD §A.1, l. 1977; §A.2, l. 2019]` Restricts the tower to an `orbit` $\Delta \subseteq W$
    /// of a subgroup $H \le G$ preserving the tower, deduplicating consecutive identical levels.
    pub fn restrict_to_orbit(&self, orbit: &[Point]) -> Result<Self, PermError> {
        let mut sorted = orbit.to_vec();
        sorted.sort_unstable();
        for win in sorted.windows(2) {
            if win[0] == win[1] {
                return Err(PermError::InvalidSubset {
                    reason: "duplicate point in orbit restriction",
                });
            }
        }
        let mut restricted_levels: Vec<BlockSystem> = Vec::with_capacity(self.levels.len());
        for lvl in &self.levels {
            let r = lvl.restrict_to_sorted_subset(&sorted)?;
            if restricted_levels.last() != Some(&r) {
                restricted_levels.push(r);
            }
        }
        if restricted_levels.is_empty() {
            restricted_levels.push(BlockSystem::discrete(self.domain_degree, &[])?);
        }
        Ok(Self {
            domain_degree: self.domain_degree,
            levels: restricted_levels,
        })
    }
}

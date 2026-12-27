// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.3, ll. 484–500]` Colored partitions and colored $\alpha$-partitions of a domain $\Gamma$.

use std::collections::BTreeMap;

use crate::error::CombError;
use crate::Color;

/// `[HBD §2.3, l. 499]` One color class inside a [`ColoredPartition`], partitioned into
/// disjoint parts of equal size $s \ge 1$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ColorClassPartition {
    /// Canonical color identifier of this color class.
    pub color: Color,
    /// Disjoint equal-sized blocks partitioning the vertices of this color class
    /// (each part sorted ascending; parts sorted by their minimum element).
    pub parts: Vec<Vec<u32>>,
}

impl ColorClassPartition {
    /// Common size $s = |B|$ of every part in this color class (0 if empty).
    #[inline]
    #[must_use]
    pub fn part_size(&self) -> usize {
        self.parts.first().map_or(0, Vec::len)
    }

    /// Total number of vertices in this color class ($|\text{parts}| \cdot s$).
    #[inline]
    #[must_use]
    pub fn total_vertices(&self) -> usize {
        self.parts.len() * self.part_size()
    }
}

/// `[HBD §2.3, ll. 484–500]` A colored partition of $\Gamma = \{0, \dots, m-1\}$:
/// a vertex coloring together with a partition of each color class into equal-sized parts.
///
/// - When every part has size $s = 1$, this represents a pure vertex coloring (an $\alpha$-coloring
///   if every color class has size $\le \alpha m$).
/// - When every part has size $s \ge 2$, the colored partition is **admissible**; if additionally
///   every part $B$ satisfies $|B| \le \alpha m$, it is a **colored $\alpha$-partition**.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ColoredPartition {
    domain_size: usize,
    vertex_classes: Vec<ColorClassPartition>,
}

impl ColoredPartition {
    /// `[HBD §2.3]` Constructs a validated [`ColoredPartition`] from color classes.
    ///
    /// Normalizes each part to sorted ascending order, sorts parts by minimum element, and sorts
    /// classes by `color`. Enforces exact disjoint coverage of `0..domain_size` and equal part
    /// sizes within each color class.
    pub fn from_classes(
        domain_size: usize,
        raw_classes: Vec<ColorClassPartition>,
    ) -> Result<Self, CombError> {
        let mut seen = vec![false; domain_size];
        let mut seen_colors = Vec::with_capacity(raw_classes.len());
        let mut classes = Vec::with_capacity(raw_classes.len());

        for mut cls in raw_classes {
            if cls.parts.is_empty() {
                return Err(CombError::InvalidPartition {
                    reason: "color class cannot have zero parts",
                });
            }
            let mut expected_sz: Option<usize> = None;
            for part in &mut cls.parts {
                if part.is_empty() {
                    return Err(CombError::InvalidPartition {
                        reason: "partition block cannot be empty",
                    });
                }
                part.sort_unstable();
                for &v in part.iter() {
                    if (v as usize) >= domain_size {
                        return Err(CombError::ElementOutOfBounds {
                            element: v,
                            domain_size,
                        });
                    }
                    if seen[v as usize] {
                        return Err(CombError::InvalidPartition {
                            reason: "element appears in multiple parts",
                        });
                    }
                    seen[v as usize] = true;
                }
                match expected_sz {
                    None => expected_sz = Some(part.len()),
                    Some(sz) if sz != part.len() => {
                        return Err(CombError::InvalidPartition {
                            reason: "parts within a color class must have equal size",
                        });
                    }
                    Some(_) => {}
                }
            }
            cls.parts.sort_by_key(|p| p[0]);
            seen_colors.push(cls.color);
            classes.push(cls);
        }

        if seen.iter().any(|&b| !b) {
            return Err(CombError::InvalidPartition {
                reason: "colored partition does not cover entire domain",
            });
        }

        classes.sort_by_key(|c| c.color);
        for win in classes.windows(2) {
            if win[0].color == win[1].color {
                return Err(CombError::InvalidPartition {
                    reason: "duplicate color class ID",
                });
            }
        }

        Ok(Self {
            domain_size,
            vertex_classes: classes,
        })
    }

    /// `[HBD §2.3]` Constructs a pure coloring (every part is a singleton `{v}`) from `vertex_colors`.
    pub fn from_coloring(domain_size: usize, vertex_colors: &[Color]) -> Result<Self, CombError> {
        if vertex_colors.len() != domain_size {
            return Err(CombError::DomainMismatch {
                expected: domain_size,
                actual: vertex_colors.len(),
            });
        }
        let mut by_color: BTreeMap<Color, Vec<Vec<u32>>> = BTreeMap::new();
        for (v, &c) in vertex_colors.iter().enumerate() {
            by_color.entry(c).or_default().push(vec![v as u32]);
        }
        let classes = by_color
            .into_iter()
            .map(|(color, parts)| ColorClassPartition { color, parts })
            .collect();
        Self::from_classes(domain_size, classes)
    }

    /// `[HBD §2.3]` Constructs a monochromatic colored partition from equal-sized parts (e.g.
    /// connected components of a disconnected relation in a homogeneous coherent configuration).
    pub fn from_monochromatic_parts(
        domain_size: usize,
        parts: Vec<Vec<u32>>,
    ) -> Result<Self, CombError> {
        if domain_size == 0 && parts.is_empty() {
            return Ok(Self {
                domain_size: 0,
                vertex_classes: Vec::new(),
            });
        }
        Self::from_classes(domain_size, vec![ColorClassPartition { color: 0, parts }])
    }

    /// Domain size $m = |\Gamma|$.
    #[inline]
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    /// Ordered color classes of this colored partition.
    #[inline]
    #[must_use]
    pub fn vertex_classes(&self) -> &[ColorClassPartition] {
        &self.vertex_classes
    }

    /// Largest single block size $\max_B |B|$.
    #[must_use]
    pub fn max_part_size(&self) -> usize {
        self.vertex_classes
            .iter()
            .map(ColorClassPartition::part_size)
            .max()
            .unwrap_or(0)
    }

    /// Largest color class size $\max_C |C|$.
    #[must_use]
    pub fn max_color_class_size(&self) -> usize {
        self.vertex_classes
            .iter()
            .map(ColorClassPartition::total_vertices)
            .max()
            .unwrap_or(0)
    }

    /// `[HBD §2.3, l. 489]` Returns `true` iff every part $B$ has size $|B| \ge 2$.
    #[must_use]
    pub fn is_admissible(&self) -> bool {
        !self.vertex_classes.is_empty()
            && self.vertex_classes.iter().all(|cls| cls.part_size() >= 2)
    }

    /// `[HBD §2.3, l. 490]` Tests whether this is a valid **colored $\alpha$-partition**
    /// (with rational threshold $\alpha = \text{alpha\_num} / \text{alpha\_den}$):
    /// admissible ($|B| \ge 2$ for every part $B$) AND $|B| \le \frac{\text{alpha\_num}}{\text{alpha\_den}} |\Gamma|$.
    #[must_use]
    pub fn is_valid_alpha_partition(&self, alpha_num: usize, alpha_den: usize) -> bool {
        if alpha_den == 0 || !self.is_admissible() {
            return false;
        }
        self.max_part_size().saturating_mul(alpha_den) <= self.domain_size.saturating_mul(alpha_num)
    }

    /// `[HBD §5.1]` Tests whether every vertex color class satisfies $|C| \le \frac{\text{alpha\_num}}{\text{alpha\_den}} |\Gamma|$.
    #[must_use]
    pub fn is_valid_alpha_coloring(&self, alpha_num: usize, alpha_den: usize) -> bool {
        if alpha_den == 0 {
            return false;
        }
        self.max_color_class_size().saturating_mul(alpha_den)
            <= self.domain_size.saturating_mul(alpha_num)
    }

    /// `[HBD §5.2–§5.3]` Tests whether this is a valid **Split** output of Split-or-Johnson at
    /// threshold $\alpha = \text{alpha\_num}/\text{alpha\_den}$: for every color class `cls`,
    /// EITHER `cls.total_vertices() <= alpha * m` (small color class)
    /// OR `2 <= cls.part_size() <= alpha * m` (large color class partitioned into non-trivial
    /// equal-sized blocks of size $\le \alpha m$).
    #[must_use]
    pub fn is_valid_split(&self, alpha_num: usize, alpha_den: usize) -> bool {
        if alpha_den == 0 || self.vertex_classes.is_empty() {
            return false;
        }
        let rhs = (self.domain_size as u128) * (alpha_num as u128);
        let den = alpha_den as u128;
        self.vertex_classes.iter().all(|cls| {
            let small_class = (cls.total_vertices() as u128) * den <= rhs;
            let partitioned_class = cls.part_size() >= 2 && (cls.part_size() as u128) * den <= rhs;
            small_class || partitioned_class
        })
    }

    /// `[HBD §5.2]` Relabels all vertices by permutation `perm` ($v \mapsto v^{\text{perm}}$),
    /// preserving color class IDs and re-normalizing block order.
    pub fn relabel(&self, perm: &lb_perm::Perm) -> Result<Self, CombError> {
        if perm.degree() != self.domain_size {
            return Err(CombError::DomainMismatch {
                expected: self.domain_size,
                actual: perm.degree(),
            });
        }
        let classes = self
            .vertex_classes
            .iter()
            .map(|cls| ColorClassPartition {
                color: cls.color,
                parts: cls
                    .parts
                    .iter()
                    .map(|p| p.iter().map(|&v| perm.apply(v)).collect())
                    .collect(),
            })
            .collect();
        Self::from_classes(self.domain_size, classes)
    }
}

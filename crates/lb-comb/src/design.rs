// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §5.1, Prop. 5.1 & Lemma 5.2]` The Design Lemma for $k$-ary coherent configurations,
//! using exact rational thresholds $\alpha = \text{num}/\text{den} \in [1/2, 1)$.

use std::collections::BTreeMap;

use crate::coherent::ClassicalCoherentConfig;
use crate::error::CombError;
use crate::kconfig::KConfig;
use crate::twins::twin_classes_kconfig;
use crate::Color;

/// Exact positive rational threshold $\alpha = \text{num} / \text{den}$ (no floating-point drift).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rational {
    /// Numerator.
    pub num: usize,
    /// Denominator (strictly positive).
    pub den: usize,
}

impl Rational {
    /// Creates a new rational `num / den`.
    ///
    /// # Panics
    /// Panics if `den == 0`.
    #[must_use]
    pub const fn new(num: usize, den: usize) -> Self {
        assert!(den > 0, "Rational denominator must be positive");
        Self { num, den }
    }

    /// Returns `true` iff `size > (num / den) * total` (strict dominance, `[HBD §5.1, ll. 1391, 1407]`).
    #[inline]
    #[must_use]
    pub fn is_strictly_dominant(self, size: usize, total: usize) -> bool {
        (size as u128) * (self.den as u128) > (total as u128) * (self.num as u128)
    }

    /// Returns `true` iff `size <= (num / den) * total`.
    #[inline]
    #[must_use]
    pub fn is_within_bound(self, size: usize, total: usize) -> bool {
        (size as u128) * (self.den as u128) <= (total as u128) * (self.num as u128)
    }

    /// Returns `true` iff `1/2 <= num/den < 1`.
    #[inline]
    #[must_use]
    pub fn is_valid_design_alpha(self) -> bool {
        self.den > 0 && self.num * 2 >= self.den && self.num < self.den
    }
}

/// `[HBD §5.1, Prop. 5.1]` Output of the Design Lemma on a $k$-ary coherent configuration
/// $\mathfrak{X} = (\Gamma, c)$ at a pinned tuple $\vec{x} \in \Gamma^\ell$ ($0 \le \ell < k$).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DesignOutcome {
    /// Option 1 (`Prop. 5.1(1)`): $\mathfrak{X}_{\vec{x}}^{(1)}$ has NO $\alpha$-dominant color
    /// class (every color class has size $\le \alpha |\Gamma|$).
    AlphaColoring {
        /// Pinned prefix $\vec{x} \in \Gamma^\ell$ ($0 \le \ell < k$).
        pinned: Vec<u32>,
        /// Canonical vertex coloring $\mathfrak{X}_{\vec{x}}^{(1)}$ of $\Gamma$.
        coloring: Vec<Color>,
    },
    /// Option 2 (`Prop. 5.1(2)`): $\mathfrak{X}_{\vec{x}}^{(1)}$ has a unique $\alpha$-dominant
    /// color class $C$ ($|C| > \alpha |\Gamma|$), and the induced 2-skeleton
    /// $\mathfrak{X}_{\vec{x}}^{(2)}[C]$ is a **non-clique** classical coherent configuration.
    NonCliqueDominant {
        /// Pinned prefix $\vec{x} \in \Gamma^\ell$ ($0 \le \ell < k - 1$).
        pinned: Vec<u32>,
        /// Canonical vertex coloring $\mathfrak{X}_{\vec{x}}^{(1)}$ of $\Gamma$.
        vertex_coloring: Vec<Color>,
        /// Color ID of the unique $\alpha$-dominant vertex class.
        dominant_color: Color,
        /// Sorted vertices of the dominant class $C \subseteq \Gamma$.
        dominant_set: Vec<u32>,
        /// Verified non-clique homogeneous classical coherent configuration $\mathfrak{X}_{\vec{x}}^{(2)}[C]$.
        induced_2config: ClassicalCoherentConfig,
    },
}

impl DesignOutcome {
    /// Returns the pinned tuple $\vec{x}$ that produced this outcome.
    #[must_use]
    pub fn pinned(&self) -> &[u32] {
        match self {
            Self::AlphaColoring { pinned, .. } | Self::NonCliqueDominant { pinned, .. } => pinned,
        }
    }
}

/// `[HBD §5.1, Prop. 5.1]` Evaluates the Design Lemma condition at a specific candidate pinned
/// tuple `pinned` $\vec{x} \in \Gamma^\ell$ ($0 \le \ell < k$).
///
/// Exposed separately from [`design_lemma`] so SI alignment (`WO-07`) and Canonization (`WO-10`)
/// can replay the exact same evaluation map across all tuples $\vec{y} \in \Gamma^\ell$.
pub fn design_lemma_at(
    cfg: &KConfig,
    pinned: &[u32],
    alpha: Rational,
) -> Result<Option<DesignOutcome>, CombError> {
    let m = cfg.domain_size();
    let k = cfg.arity();
    let ell = pinned.len();
    if ell >= k {
        return Err(CombError::InvalidArity {
            expected: "pinned length < arity",
            actual: ell,
        });
    }

    let pointed = if ell == 0 {
        cfg.clone()
    } else {
        cfg.point_prefix(pinned)?
    };
    let skel1 = pointed.skeleton(1)?;
    let coloring = skel1.colors().to_vec();

    // Group vertices by 1-skeleton color to check for an alpha-dominant class (|C| > alpha * m).
    let mut classes: BTreeMap<Color, Vec<u32>> = BTreeMap::new();
    for (v, &c) in coloring.iter().enumerate() {
        classes.entry(c).or_default().push(v as u32);
    }

    let dominant = classes
        .into_iter()
        .find(|(_, verts)| alpha.is_strictly_dominant(verts.len(), m));

    let Some((dominant_color, dominant_set)) = dominant else {
        return Ok(Some(DesignOutcome::AlphaColoring {
            pinned: pinned.to_vec(),
            coloring,
        }));
    };

    // Option 2 requires ell < k - 1 so pointed has arity k - ell >= 2.
    if ell + 2 <= k {
        let skel2 = pointed.skeleton(2)?;
        let induced_k = skel2.induce_subset(&dominant_set)?;
        let induced_2config = ClassicalCoherentConfig::from_kconfig(&induced_k)?;
        if !induced_2config.is_clique() {
            return Ok(Some(DesignOutcome::NonCliqueDominant {
                pinned: pinned.to_vec(),
                vertex_coloring: coloring,
                dominant_color,
                dominant_set,
                induced_2config,
            }));
        }
    }

    Ok(None)
}

/// `[HBD §5.1, Prop. 5.1]` Executes the Design Lemma on a $k$-ary coherent configuration
/// $\mathfrak{X} = (\Gamma, c)$ ($2 \le k \le |\Gamma|/2$, $1/2 \le \alpha < 1$) with no twin
/// class of size $> \alpha |\Gamma|$.
///
/// Enumerates $\ell = 0, 1, \dots, k - 1$ and tuples $\vec{x} \in \Gamma^\ell$ in deterministic
/// lexicographic order, returning the first tuple satisfying Proposition 5.1(1) or 5.1(2).
pub fn design_lemma(cfg: &KConfig, alpha: Rational) -> Result<DesignOutcome, CombError> {
    let m = cfg.domain_size();
    let k = cfg.arity();
    if k < 2 || 2 * k > m {
        return Err(CombError::InvalidArity {
            expected: "2 <= k <= |Gamma| / 2",
            actual: k,
        });
    }
    if !alpha.is_valid_design_alpha() {
        return Err(CombError::InvalidPartition {
            reason: "Design Lemma requires 1/2 <= alpha < 1",
        });
    }
    debug_assert!(
        cfg.verify_coherence(),
        "Design Lemma requires a k-ary coherent configuration"
    );
    debug_assert!(
        twin_classes_kconfig(cfg)
            .iter()
            .all(|cls| alpha.is_within_bound(cls.len(), m)),
        "Design Lemma requires max twin class size <= alpha * |Gamma|"
    );

    // ell = 0 (empty tuple).
    if let Some(outcome) = design_lemma_at(cfg, &[], alpha)? {
        return Ok(outcome);
    }

    // Enumerate ell = 1..k in ascending length and lexicographic tuple order.
    for ell in 1..k {
        let mut tuple = vec![0u32; ell];
        loop {
            if let Some(outcome) = design_lemma_at(cfg, &tuple, alpha)? {
                return Ok(outcome);
            }
            // Increment tuple in base m.
            let mut pos = ell;
            while pos > 0 {
                pos -= 1;
                tuple[pos] += 1;
                if (tuple[pos] as usize) < m {
                    break;
                }
                tuple[pos] = 0;
                if pos == 0 {
                    // Exhausted all tuples of length ell.
                    pos = usize::MAX;
                    break;
                }
            }
            if pos == usize::MAX {
                break;
            }
        }
    }

    // Unreachable when the twin-class hypothesis of Prop. 5.1 holds!
    Err(CombError::InvalidPartition {
        reason: "Design Lemma found no valid tuple (check twin class bound <= alpha * |Gamma|)",
    })
}

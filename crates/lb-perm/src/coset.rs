// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.2, Thm. 2.4; Bab19 §4–§5]` Distinct `RightCoset` ($H\sigma$) and `LeftCoset` ($\sigma H$)
//! types to prevent left/right coset confusion between `[HBD]` isomorphism sets (right cosets)
//! and `[Bab19]` canonical placement cosets (left cosets).

use crate::group::PermGroup;
use crate::perm::Perm;
use crate::point::PermError;

/// `[HBD §2.2, Def. 2.2]` A right coset $H \sigma = \{ h \sigma : h \in H \}$ in $\Sym(\Omega)$.
///
/// Under our right-action convention $(x^g)^h = x^{gh}$, string isomorphism sets
/// $\Iso_G^W(x, y) = \{ g \in G : x^g =_W y \}$ are either empty or right cosets
/// $\Aut_G^W(x) \cdot \sigma$.
///
/// Equality (`PartialEq` / `Eq`) compares mathematical equality of right cosets:
/// $H_1 \sigma_1 = H_2 \sigma_2 \iff H_1 = H_2 \text{ and } \sigma_1 \sigma_2^{-1} \in H_1$.
#[derive(Debug, Clone)]
pub struct RightCoset {
    group: PermGroup,
    rep: Perm,
}

impl RightCoset {
    /// `[HBD §2.2]` Constructs the right coset $H \sigma$, validating equal degrees.
    pub fn new(group: PermGroup, rep: Perm) -> Result<Self, PermError> {
        if group.degree() != rep.degree() {
            return Err(PermError::DegreeMismatch {
                expected: group.degree(),
                actual: rep.degree(),
            });
        }
        Ok(Self { group, rep })
    }

    /// `[HBD §2.2]` Constructs the coset $H = H \cdot e$ from a group.
    #[must_use]
    pub fn from_group(group: PermGroup) -> Self {
        let rep = Perm::identity(group.degree());
        Self { group, rep }
    }

    /// Domain degree $n = |\Omega|$.
    #[inline]
    #[must_use]
    pub fn degree(&self) -> usize {
        self.group.degree()
    }

    /// Left-multiplying subgroup $H$ in $H \sigma$.
    #[inline]
    #[must_use]
    pub fn group(&self) -> &PermGroup {
        &self.group
    }

    /// Chosen representative $\sigma$ in $H \sigma$.
    #[inline]
    #[must_use]
    pub fn rep(&self) -> &Perm {
        &self.rep
    }

    /// Consumes the coset and returns `(H, σ)`.
    #[must_use]
    pub fn into_parts(self) -> (PermGroup, Perm) {
        (self.group, self.rep)
    }

    /// `[HBD §2.2]` Tests membership $x \in H \sigma \iff x \sigma^{-1} \in H$.
    #[must_use]
    pub fn contains(&self, x: &Perm) -> bool {
        if x.degree() != self.degree() {
            return false;
        }
        let shifted = x.compose(&self.rep.inverse());
        self.group.contains(&shifted)
    }

    /// `[HBD §2.2, Eq. (1)]` Right multiplication $(H \sigma) \tau = H (\sigma \tau)$.
    pub fn mul_right(&self, tau: &Perm) -> Result<Self, PermError> {
        if tau.degree() != self.degree() {
            return Err(PermError::DegreeMismatch {
                expected: self.degree(),
                actual: tau.degree(),
            });
        }
        Ok(Self {
            group: self.group.clone(),
            rep: self.rep.compose(tau),
        })
    }

    /// `[HBD §2.2]` Left multiplication $\tau (H \sigma) = (\tau H \tau^{-1}) (\tau \sigma)$.
    pub fn mul_left(&self, tau: &Perm) -> Result<Self, PermError> {
        if tau.degree() != self.degree() {
            return Err(PermError::DegreeMismatch {
                expected: self.degree(),
                actual: tau.degree(),
            });
        }
        let tau_inv = tau.inverse();
        let conj_group = self.group.conjugate_by(&tau_inv)?;
        Ok(Self {
            group: conj_group,
            rep: tau.compose(&self.rep),
        })
    }

    /// `[HBD §2.2; Bab19 §4]` Converts $H \sigma$ to the identical set written as a left coset
    /// $\sigma (\sigma^{-1} H \sigma) = \sigma H^\sigma$.
    #[must_use]
    pub fn to_left_coset(&self) -> LeftCoset {
        let right_group = self
            .group
            .conjugate_by(&self.rep)
            .expect("RightCoset invariants guarantee matching degrees");
        LeftCoset {
            rep: self.rep.clone(),
            right_group,
        }
    }

    /// `[HBD §2.2]` Inverse set $(H \sigma)^{-1} = \sigma^{-1} H$ as a [`LeftCoset`].
    #[must_use]
    pub fn inverse_as_left(&self) -> LeftCoset {
        LeftCoset {
            rep: self.rep.inverse(),
            right_group: self.group.clone(),
        }
    }

    /// `[HBD §2.2]` Inverse set $(H \sigma)^{-1} = (\sigma^{-1} H \sigma) \sigma^{-1}$ as a [`RightCoset`].
    #[must_use]
    pub fn inverse(&self) -> Self {
        self.inverse_as_left().to_right_coset()
    }

    /// `[HBD §2.2, Thm. 2.4, p. 7]` Combines a non-empty family of right cosets
    /// $H \rho_1, \dots, H \rho_s$ of the **same** subgroup $H$ whose union is a single right coset
    /// into $K \rho_1$ with $K = \langle H \cup \{ \rho_j \rho_1^{-1} : j \ge 2 \} \rangle$.
    ///
    /// Returns `Ok(None)` when `reps` is empty.
    pub fn union_same_left_group(h: &PermGroup, reps: &[Perm]) -> Result<Option<Self>, PermError> {
        let Some((first, rest)) = reps.split_first() else {
            return Ok(None);
        };
        let deg = h.degree();
        if first.degree() != deg {
            return Err(PermError::DegreeMismatch {
                expected: deg,
                actual: first.degree(),
            });
        }
        let first_inv = first.inverse();
        let mut gens = h.generators().to_vec();
        for rho in rest {
            if rho.degree() != deg {
                return Err(PermError::DegreeMismatch {
                    expected: deg,
                    actual: rho.degree(),
                });
            }
            let diff = rho.compose(&first_inv);
            if !diff.is_identity() {
                gens.push(diff);
            }
        }
        let combined = PermGroup::new(deg, gens)?;
        Ok(Some(Self {
            group: combined,
            rep: first.clone(),
        }))
    }

    /// `[HBD §2.2, Thm. 2.4]` Combines a non-empty list of right cosets
    /// $H_1 \rho_1, \dots, H_s \rho_s$ whose union is a single right coset $K \rho_1$,
    /// where $K = \langle \bigcup_j H_j \cup \{ \rho_j \rho_1^{-1} : j \ge 2 \} \rangle$.
    ///
    /// Returns `Ok(None)` when `cosets` is empty.
    pub fn union_right_cosets(cosets: &[Self]) -> Result<Option<Self>, PermError> {
        let Some((first, rest)) = cosets.split_first() else {
            return Ok(None);
        };
        let deg = first.degree();
        let first_inv = first.rep.inverse();
        let mut gens = first.group.generators().to_vec();
        for coset in rest {
            if coset.degree() != deg {
                return Err(PermError::DegreeMismatch {
                    expected: deg,
                    actual: coset.degree(),
                });
            }
            gens.extend(coset.group.generators().iter().cloned());
            let diff = coset.rep.compose(&first_inv);
            if !diff.is_identity() {
                gens.push(diff);
            }
        }
        let combined = PermGroup::new(deg, gens)?;
        Ok(Some(Self {
            group: combined,
            rep: first.rep.clone(),
        }))
    }

    /// Enumerates all elements of $H \sigma$ (for small cosets and tests).
    #[must_use]
    pub fn elements(&self) -> Vec<Perm> {
        self.group
            .elements()
            .into_iter()
            .map(|h| h.compose(&self.rep))
            .collect()
    }
}

impl PartialEq for RightCoset {
    fn eq(&self, other: &Self) -> bool {
        if self.degree() != other.degree() {
            return false;
        }
        self.contains(&other.rep) && self.group == other.group
    }
}

impl Eq for RightCoset {}

/// `[Bab19 §4–§5, Def. 5.1]` A left coset $\sigma H = \{ \sigma h : h \in H \}$ in $\Sym(\Omega)$.
///
/// Canonical placement cosets $\operatorname{CP}_C^W(x)$ in Babai (STOC 2019) are naturally left
/// cosets $\sigma H$ where $H$ acts on the canonical target side.
///
/// Equality (`PartialEq` / `Eq`) compares mathematical equality of left cosets:
/// $\sigma_1 H_1 = \sigma_2 H_2 \iff H_1 = H_2 \text{ and } \sigma_1^{-1} \sigma_2 \in H_1$.
#[derive(Debug, Clone)]
pub struct LeftCoset {
    rep: Perm,
    right_group: PermGroup,
}

impl LeftCoset {
    /// `[Bab19 §4]` Constructs the left coset $\sigma H$, validating equal degrees.
    pub fn new(rep: Perm, right_group: PermGroup) -> Result<Self, PermError> {
        if rep.degree() != right_group.degree() {
            return Err(PermError::DegreeMismatch {
                expected: right_group.degree(),
                actual: rep.degree(),
            });
        }
        Ok(Self { rep, right_group })
    }

    /// `[Bab19 §4]` Constructs the coset $e \cdot H = H$ from a group.
    #[must_use]
    pub fn from_group(right_group: PermGroup) -> Self {
        let rep = Perm::identity(right_group.degree());
        Self { rep, right_group }
    }

    /// Domain degree $n = |\Omega|$.
    #[inline]
    #[must_use]
    pub fn degree(&self) -> usize {
        self.right_group.degree()
    }

    /// Chosen representative $\sigma$ in $\sigma H$.
    #[inline]
    #[must_use]
    pub fn rep(&self) -> &Perm {
        &self.rep
    }

    /// Right-multiplying subgroup $H$ in $\sigma H$.
    #[inline]
    #[must_use]
    pub fn right_group(&self) -> &PermGroup {
        &self.right_group
    }

    /// Consumes the coset and returns `(σ, H)`.
    #[must_use]
    pub fn into_parts(self) -> (Perm, PermGroup) {
        (self.rep, self.right_group)
    }

    /// `[Bab19 §4]` Tests membership $x \in \sigma H \iff \sigma^{-1} x \in H$.
    #[must_use]
    pub fn contains(&self, x: &Perm) -> bool {
        if x.degree() != self.degree() {
            return false;
        }
        let shifted = self.rep.inverse().compose(x);
        self.right_group.contains(&shifted)
    }

    /// `[Bab19 §4]` Left multiplication $\tau (\sigma H) = (\tau \sigma) H$.
    pub fn mul_left(&self, tau: &Perm) -> Result<Self, PermError> {
        if tau.degree() != self.degree() {
            return Err(PermError::DegreeMismatch {
                expected: self.degree(),
                actual: tau.degree(),
            });
        }
        Ok(Self {
            rep: tau.compose(&self.rep),
            right_group: self.right_group.clone(),
        })
    }

    /// `[Bab19 §4]` Right multiplication $(\sigma H) \tau = (\sigma \tau) (\tau^{-1} H \tau)$.
    pub fn mul_right(&self, tau: &Perm) -> Result<Self, PermError> {
        if tau.degree() != self.degree() {
            return Err(PermError::DegreeMismatch {
                expected: self.degree(),
                actual: tau.degree(),
            });
        }
        let conj_group = self.right_group.conjugate_by(tau)?;
        Ok(Self {
            rep: self.rep.compose(tau),
            right_group: conj_group,
        })
    }

    /// `[Bab19 §4]` Converts $\sigma H$ to the identical set written as a right coset
    /// $(\sigma H \sigma^{-1}) \sigma = H^{\sigma^{-1}} \sigma$.
    #[must_use]
    pub fn to_right_coset(&self) -> RightCoset {
        let rep_inv = self.rep.inverse();
        let left_group = self
            .right_group
            .conjugate_by(&rep_inv)
            .expect("LeftCoset invariants guarantee matching degrees");
        RightCoset {
            group: left_group,
            rep: self.rep.clone(),
        }
    }

    /// `[Bab19 §4]` Inverse set $(\sigma H)^{-1} = H \sigma^{-1}$ as a [`RightCoset`].
    #[must_use]
    pub fn inverse_as_right(&self) -> RightCoset {
        RightCoset {
            group: self.right_group.clone(),
            rep: self.rep.inverse(),
        }
    }

    /// `[Bab19 §4]` Inverse set $(\sigma H)^{-1} = \sigma^{-1} (\sigma H \sigma^{-1})$ as a [`LeftCoset`].
    #[must_use]
    pub fn inverse(&self) -> Self {
        self.inverse_as_right().to_left_coset()
    }

    /// `[Bab19 §4, p. 1239]` Combines a non-empty list of left cosets
    /// $c_1 H_1, \dots, c_s H_s$ whose union is a single left coset into
    /// $c_1 \cdot \langle \bigcup_j H_j \cup \{ c_1^{-1} c_j : j \ge 2 \} \rangle$.
    ///
    /// Returns `Ok(None)` when `subcosets` is empty.
    pub fn union_subcosets(subcosets: &[Self]) -> Result<Option<Self>, PermError> {
        let Some((first, rest)) = subcosets.split_first() else {
            return Ok(None);
        };
        let deg = first.degree();
        let first_inv = first.rep.inverse();
        let mut gens = first.right_group.generators().to_vec();
        for coset in rest {
            if coset.degree() != deg {
                return Err(PermError::DegreeMismatch {
                    expected: deg,
                    actual: coset.degree(),
                });
            }
            gens.extend(coset.right_group.generators().iter().cloned());
            let diff = first_inv.compose(&coset.rep);
            if !diff.is_identity() {
                gens.push(diff);
            }
        }
        let combined = PermGroup::new(deg, gens)?;
        Ok(Some(Self {
            rep: first.rep.clone(),
            right_group: combined,
        }))
    }

    /// Enumerates all elements of $\sigma H$ (for small cosets and tests).
    #[must_use]
    pub fn elements(&self) -> Vec<Perm> {
        self.right_group
            .elements()
            .into_iter()
            .map(|h| self.rep.compose(&h))
            .collect()
    }
}

impl PartialEq for LeftCoset {
    fn eq(&self, other: &Self) -> bool {
        if self.degree() != other.degree() {
            return false;
        }
        self.contains(&other.rep) && self.right_group == other.right_group
    }
}

impl Eq for LeftCoset {}

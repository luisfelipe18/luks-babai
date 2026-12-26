// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1, p. 2; §2.2, Def. 2.2; §6.1.2]` Strings $\mathbf{x} : \Omega \to \Sigma$
//! under the right-action convention $\mathbf{x}^p(r^p) = \mathbf{x}(r)$.

use lb_perm::{Perm, Point};
use serde::{Deserialize, Serialize};

use crate::error::CoreError;

/// `[HBD §1, p. 2]` Alphabet symbol identifier for strings $\mathbf{x} : \Omega \to \Sigma$.
pub type Symbol = u32;

/// `[HBD §1, p. 2]` A finite string $\mathbf{x} : \{0, \dots, n-1\} \to \Sigma$.
///
/// Right-action law (`WORKORDER.md §0.2`):
/// `x.apply(p)` returns $\mathbf{x}^p$ defined by $\mathbf{x}^p(r^p) = \mathbf{x}(r)$
/// (equivalently $\mathbf{x}^p(u) = \mathbf{x}(u^{p^{-1}})$).
/// Consequently:
/// - `(x.apply(p)).apply(q) == x.apply(&(p * q))`, and
/// - `x.apply(p) == y` iff $\forall r,\, \mathbf{x}(r) = \mathbf{y}(r^p)$.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Str {
    symbols: Vec<Symbol>,
}

impl Str {
    /// `[HBD §1, p. 2]` Constructs a string from its symbol vector.
    #[must_use]
    pub fn new(symbols: Vec<Symbol>) -> Self {
        Self { symbols }
    }

    /// Length $n = |\Omega|$ of the string domain.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.symbols.len()
    }

    /// Returns `true` iff the string domain is empty.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.symbols.is_empty()
    }

    /// Underlying symbol slice.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[Symbol] {
        &self.symbols
    }

    /// Returns $\mathbf{x}(r)$.
    ///
    /// # Panics
    /// Panics if `r as usize >= self.len()`.
    #[inline]
    #[must_use]
    pub fn get(&self, r: Point) -> Symbol {
        self.symbols[r as usize]
    }

    /// `[HBD §1, p. 2]` Applies permutation `p` on the right, returning $\mathbf{x}^p$
    /// where `x_p[p.apply(r)] = x[r]`.
    pub fn apply(&self, p: &Perm) -> Result<Self, CoreError> {
        if p.degree() != self.symbols.len() {
            return Err(CoreError::DomainMismatch {
                expected: self.symbols.len(),
                actual: p.degree(),
            });
        }
        let mut out = vec![0 as Symbol; self.symbols.len()];
        for (r, &sym) in self.symbols.iter().enumerate() {
            out[p.apply(r as Point) as usize] = sym;
        }
        Ok(Self { symbols: out })
    }

    /// `[HBD §2.2, Def. 2.2]` Tests whether `self` and `other` agree pointwise on `window`:
    /// $\forall w \in W,\, \mathbf{x}(w) = \mathbf{y}(w)$.
    #[must_use]
    pub fn agrees_on(&self, other: &Self, window: &[Point]) -> bool {
        if self.len() != other.len() {
            return false;
        }
        window
            .iter()
            .all(|&w| self.symbols[w as usize] == other.symbols[w as usize])
    }

    /// `[HBD §2.2, Def. 2.2]` Tests directly whether $\mathbf{x}^p =_W \mathbf{y}$
    /// (i.e., $\forall w \in W,\, \mathbf{x}(w) = \mathbf{y}(w^p)$) without allocating $\mathbf{x}^p$.
    #[must_use]
    pub fn maps_to_on(&self, other: &Self, p: &Perm, window: &[Point]) -> bool {
        if self.len() != other.len() || p.degree() != self.len() {
            return false;
        }
        window
            .iter()
            .all(|&w| self.symbols[w as usize] == other.symbols[p.apply(w) as usize])
    }

    /// `[HBD §6.1.2]` Masks all positions outside `window` to `sentinel`, keeping symbols on `window`.
    #[must_use]
    pub fn mask_outside(&self, window: &[Point], sentinel: Symbol) -> Self {
        let mut out = vec![sentinel; self.symbols.len()];
        for &w in window {
            out[w as usize] = self.symbols[w as usize];
        }
        Self { symbols: out }
    }

    /// Returns `Some(sym)` if `self` is constant on `window` (and `window` is non-empty), else `None`.
    #[must_use]
    pub fn constant_on(&self, window: &[Point]) -> Option<Symbol> {
        let &first = window.first()?;
        let val = self.symbols[first as usize];
        if window[1..].iter().all(|&w| self.symbols[w as usize] == val) {
            Some(val)
        } else {
            None
        }
    }

    /// Returns the sorted symbol multiset of `self` restricted to `window`.
    #[must_use]
    pub fn sorted_symbols_on(&self, window: &[Point]) -> Vec<Symbol> {
        let mut syms: Vec<Symbol> = window.iter().map(|&w| self.symbols[w as usize]).collect();
        syms.sort_unstable();
        syms
    }
}

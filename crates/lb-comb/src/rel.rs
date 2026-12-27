// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.3, Alg. 2]` $k$-ary relational structures, flat base-$m$ tuple indexing,
//! canonical lexicographic bitsets, and functor $F_1$ (relational structure → partition structure).

use std::cmp::Ordering;

use crate::error::CombError;
use crate::indexer::canonical_index;
use crate::Color;

/// Default safety ceiling on flat $m^k$ tuple tables (64M entries) to guard against accidental OOM.
pub const MAX_TUPLE_TABLE_LEN: usize = 64_000_000;

/// `[HBD §2.3]` Checked computation of $|\Gamma|^k$ with overflow and resource-limit guards.
pub fn checked_tuple_count(domain_size: usize, arity: usize) -> Result<usize, CombError> {
    if arity == 0 {
        return Err(CombError::InvalidArity {
            expected: "arity >= 1",
            actual: 0,
        });
    }
    let exp = u32::try_from(arity).map_err(|_| CombError::ResourceLimit {
        reason: format!("arity {arity} overflows u32"),
    })?;
    let total = domain_size
        .checked_pow(exp)
        .ok_or_else(|| CombError::ResourceLimit {
            reason: format!("{domain_size}^{arity} overflows usize"),
        })?;
    if total > MAX_TUPLE_TABLE_LEN {
        return Err(CombError::ResourceLimit {
            reason: format!(
                "tuple table size {domain_size}^{arity} = {total} exceeds limit {MAX_TUPLE_TABLE_LEN}"
            ),
        });
    }
    Ok(total)
}

/// Encodes tuple `(x_0, ..., x_{k-1})` in big-endian base `m`.
#[inline]
#[must_use]
pub fn tuple_to_index(domain_size: usize, tuple: &[u32]) -> usize {
    let mut idx = 0usize;
    for &x in tuple {
        idx = idx * domain_size + x as usize;
    }
    idx
}

/// Decodes flat index `idx` into big-endian base `m` tuple `out` (of length `k`).
#[inline]
pub fn index_to_tuple(domain_size: usize, mut idx: usize, out: &mut [u32]) {
    for slot in out.iter_mut().rev() {
        *slot = (idx % domain_size) as u32;
        idx /= domain_size;
    }
}

/// Precomputes base-$m$ strides `[m^{k-1}, m^{k-2}, ..., m^0]` for $O(1)$ coordinate updates.
#[must_use]
pub fn tuple_strides(domain_size: usize, arity: usize) -> Vec<usize> {
    let mut strides = vec![1usize; arity];
    for j in (0..arity.saturating_sub(1)).rev() {
        strides[j] = strides[j + 1] * domain_size;
    }
    strides
}

/// `[HBD §2.3, Alg. 2 & Ex. B.9]` Compact bitset over relation indices `0..num_bits`, ordered
/// lexicographically as a `0/1` string from bit `0` to bit `num_bits - 1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitSet {
    num_bits: usize,
    words: Vec<u64>,
}

impl BitSet {
    /// Creates an empty bitset of capacity `num_bits`.
    #[must_use]
    pub fn zeros(num_bits: usize) -> Self {
        let num_words = num_bits.div_ceil(64);
        Self {
            num_bits,
            words: vec![0u64; num_words],
        }
    }

    /// Number of relation slots tracked by this bitset.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.num_bits
    }

    /// Returns `true` iff `self.len() == 0`.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.num_bits == 0
    }

    /// Sets bit `i` to `true`.
    #[inline]
    pub fn set(&mut self, i: usize) {
        debug_assert!(i < self.num_bits);
        self.words[i / 64] |= 1u64 << (i % 64);
    }

    /// Reads bit `i`.
    #[inline]
    #[must_use]
    pub fn get(&self, i: usize) -> bool {
        debug_assert!(i < self.num_bits);
        ((self.words[i / 64] >> (i % 64)) & 1) != 0
    }

    /// Returns the sorted list of set bit indices.
    #[must_use]
    pub fn active_relations(&self) -> Vec<usize> {
        (0..self.num_bits).filter(|&i| self.get(i)).collect()
    }
}

impl Ord for BitSet {
    /// Lexicographic ordering on bit string `(b_0, b_1, ..., b_{num_bits-1})`, matching `[HBD Ex. B.9]`.
    fn cmp(&self, other: &Self) -> Ordering {
        let max_len = self.num_bits.max(other.num_bits);
        for i in 0..max_len {
            let a = i < self.num_bits && self.get(i);
            let b = i < other.num_bits && other.get(i);
            match a.cmp(&b) {
                Ordering::Equal => {}
                non_eq => return non_eq,
            }
        }
        self.num_bits.cmp(&other.num_bits)
    }
}

impl PartialOrd for BitSet {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `[HBD §2.3, p. 8]` A $k$-ary relational structure $\mathfrak{X} = (\Gamma, (R_i)_{i \in \mathscr{C}})$
/// where relations $R_i \subseteq \Gamma^k$ may overlap or leave tuples uncovered.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelStructure {
    domain_size: usize,
    arity: usize,
    num_relations: usize,
    /// `membership[flat_tuple_idx]` stores the bitset of relations containing that tuple.
    membership: Vec<BitSet>,
}

impl RelStructure {
    /// `[HBD §2.3]` Creates an empty $k$-ary relational structure on `0..domain_size` with `num_relations` relations.
    pub fn new(domain_size: usize, arity: usize, num_relations: usize) -> Result<Self, CombError> {
        let total = checked_tuple_count(domain_size, arity)?;
        let membership = vec![BitSet::zeros(num_relations); total];
        Ok(Self {
            domain_size,
            arity,
            num_relations,
            membership,
        })
    }

    /// Size $m = |\Gamma|$ of the domain.
    #[inline]
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    /// Arity $k \ge 1$.
    #[inline]
    #[must_use]
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// Number of relations $|\mathscr{C}|$.
    #[inline]
    #[must_use]
    pub fn num_relations(&self) -> usize {
        self.num_relations
    }

    /// Adds `tuple` to relation `rel_id`.
    pub fn add_tuple(&mut self, rel_id: usize, tuple: &[u32]) -> Result<(), CombError> {
        if rel_id >= self.num_relations {
            return Err(CombError::ElementOutOfBounds {
                element: rel_id as u32,
                domain_size: self.num_relations,
            });
        }
        if tuple.len() != self.arity {
            return Err(CombError::InvalidArity {
                expected: "matching structure arity",
                actual: tuple.len(),
            });
        }
        for &x in tuple {
            if (x as usize) >= self.domain_size {
                return Err(CombError::ElementOutOfBounds {
                    element: x,
                    domain_size: self.domain_size,
                });
            }
        }
        let idx = tuple_to_index(self.domain_size, tuple);
        self.membership[idx].set(rel_id);
        Ok(())
    }

    /// Tests whether `tuple` belongs to relation `rel_id`.
    #[must_use]
    pub fn contains(&self, rel_id: usize, tuple: &[u32]) -> bool {
        if rel_id >= self.num_relations || tuple.len() != self.arity {
            return false;
        }
        if tuple.iter().any(|&x| (x as usize) >= self.domain_size) {
            return false;
        }
        let idx = tuple_to_index(self.domain_size, tuple);
        self.membership[idx].get(rel_id)
    }

    /// `[HBD §2.3]` Relabels the domain $\Gamma$ by permutation `perm` ($x \mapsto x^{\text{perm}}$).
    pub fn relabel(&self, perm: &lb_perm::Perm) -> Result<Self, CombError> {
        if perm.degree() != self.domain_size {
            return Err(CombError::DomainMismatch {
                expected: self.domain_size,
                actual: perm.degree(),
            });
        }
        let total = self.membership.len();
        let mut new_membership = vec![BitSet::zeros(self.num_relations); total];
        let mut tuple = vec![0u32; self.arity];
        let mut mapped = vec![0u32; self.arity];
        for (idx, bits) in self.membership.iter().enumerate() {
            index_to_tuple(self.domain_size, idx, &mut tuple);
            for (dst, &src) in mapped.iter_mut().zip(&tuple) {
                *dst = perm.apply(src);
            }
            let new_idx = tuple_to_index(self.domain_size, &mapped);
            new_membership[new_idx] = bits.clone();
        }
        Ok(Self {
            domain_size: self.domain_size,
            arity: self.arity,
            num_relations: self.num_relations,
            membership: new_membership,
        })
    }
}

/// `[HBD §2.3, p. 8]` A $k$-ary partition structure $\mathfrak{X} = (\Gamma, c)$ where
/// $c : \Gamma^k \to \{0, \dots, r-1\}$ is surjective (every color class is non-empty).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KPartition {
    domain_size: usize,
    arity: usize,
    colors: Vec<Color>,
    num_colors: usize,
}

impl KPartition {
    /// Constructs a validated $k$-ary partition structure (re-indexing monotonically if colors are non-contiguous).
    pub fn new(
        domain_size: usize,
        arity: usize,
        raw_colors: Vec<Color>,
    ) -> Result<Self, CombError> {
        let expected = checked_tuple_count(domain_size, arity)?;
        if raw_colors.len() != expected {
            return Err(CombError::DomainMismatch {
                expected,
                actual: raw_colors.len(),
            });
        }
        let indexed = canonical_index(&raw_colors);
        Ok(Self {
            domain_size,
            arity,
            num_colors: indexed.palette.len(),
            colors: indexed.colors,
        })
    }

    /// Size $m = |\Gamma|$ of the domain.
    #[inline]
    #[must_use]
    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    /// Arity $k \ge 1$.
    #[inline]
    #[must_use]
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// Number of non-empty color classes $r = |\mathscr{C}|$.
    #[inline]
    #[must_use]
    pub fn num_colors(&self) -> usize {
        self.num_colors
    }

    /// Flat array of colors indexed in base-$m$ order (`len == m^k`).
    #[inline]
    #[must_use]
    pub fn colors(&self) -> &[Color] {
        &self.colors
    }

    /// Returns $c(\vec{x})$ for tuple `tuple` of length $k$.
    #[inline]
    #[must_use]
    pub fn color_of(&self, tuple: &[u32]) -> Color {
        debug_assert_eq!(tuple.len(), self.arity);
        self.colors[tuple_to_index(self.domain_size, tuple)]
    }
}

/// `[HBD §2.3, Algorithm 2 & Ex. B.9]` Functor $F_1$: refines a $k$-ary relational structure into
/// the coarsest $k$-ary partition structure with canonical lexicographic color ordering.
///
/// Returns `(partition, palette)` where `palette[col]` is the [`BitSet`] of original relations
/// corresponding to canonical color `col`.
pub fn f1_to_partition_structure(
    rel: &RelStructure,
) -> Result<(KPartition, Vec<BitSet>), CombError> {
    let indexed = canonical_index(&rel.membership);
    let num_colors = indexed.palette.len();
    let part = KPartition {
        domain_size: rel.domain_size,
        arity: rel.arity,
        colors: indexed.colors,
        num_colors,
    };
    Ok((part, indexed.palette))
}

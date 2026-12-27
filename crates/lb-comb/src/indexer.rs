// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.3, Alg. 2 & §B, Ex. B.9]` Canonical lexicographic color indexing.
//!
//! Never assigns colors in tuple-encounter order: always sorts unique semantic keys
//! lexicographically so isomorphic structures produce identical palettes and identical
//! induced color IDs (`0..palette.len()`).

use crate::Color;

/// `[HBD Alg. 2 & Ex. B.9]` Result of canonical lexicographic re-indexing:
/// `colors[i]` is the index of `keys[i]` inside the strictly increasing `palette`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalIndex<K> {
    /// Canonical color IDs in `0..palette.len()`, one per input item.
    pub colors: Vec<Color>,
    /// Sorted deduplicated table of semantic keys explaining each color ID.
    pub palette: Vec<K>,
}

/// `[HBD Alg. 2 & Ex. B.9]` Canonically indexes `keys` by sorting unique keys lexicographically.
///
/// Sorts indices rather than cloning every input key, cloning only one representative per
/// distinct color in `palette`.
#[must_use]
pub fn canonical_index<K: Ord + Clone>(keys: &[K]) -> CanonicalIndex<K> {
    if keys.is_empty() {
        return CanonicalIndex {
            colors: Vec::new(),
            palette: Vec::new(),
        };
    }

    let mut order: Vec<usize> = (0..keys.len()).collect();
    order.sort_by(|&a, &b| keys[a].cmp(&keys[b]));

    let mut colors = vec![0 as Color; keys.len()];
    let mut palette: Vec<K> = Vec::new();
    let mut prev_idx: Option<usize> = None;

    for idx in order {
        let is_new = match prev_idx {
            None => true,
            Some(p) => keys[idx] != keys[p],
        };
        if is_new {
            palette.push(keys[idx].clone());
            prev_idx = Some(idx);
        }
        colors[idx] = (palette.len() - 1) as Color;
    }

    CanonicalIndex { colors, palette }
}

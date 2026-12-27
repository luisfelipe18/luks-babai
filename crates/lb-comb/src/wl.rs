// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.5, Algorithm 3 & §B, Ex. B.9]` Functor $F_3$: $k$-ary Weisfeiler–Leman refinement
//! (`weisfeiler_leman_k`) and cache-friendly classical 2-WL (`wl_2`), both using canonical
//! lexicographic color indexing.

use crate::coherent::{ClassicalCoherentConfig, ClassicalConfig};
use crate::error::CombError;
use crate::indexer::canonical_index;
use crate::kconfig::KConfig;
use crate::rel::{index_to_tuple, tuple_strides};
use crate::Color;

/// `[HBD §2.5, Alg. 3, l. 669 & Ex. B.9]` Canonical sparse WL signature for a $k$-tuple $\vec{x}$:
/// `(old_color, counts)` where `counts` is the sorted run-length encoded multiset (at most $m$
/// non-zero entries) of $k$-color tuples $(c(\vec{x}^1(z)), \dots, c(\vec{x}^k(z)))$ over $z \in \Gamma$.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct WlSignature {
    /// Color $c_{i-1}(\vec{x})$ from the previous iteration.
    pub old_color: Color,
    /// Sorted run-length encoded `(color_tuple, multiplicity)` entries ($\sum \text{mult} = m$).
    pub counts: Vec<(Vec<Color>, u32)>,
}

/// `[HBD §2.5, Alg. 3]` Specialized sparse 2-WL signature for an ordered pair $(x, y)$:
/// `(old_color, counts)` where `counts` is the sorted run-length encoded multiset of
/// `(c(z, y), c(x, z))` over $z \in \Gamma$ (matching `[HBD Def. 2.8, l. 513]`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Wl2Signature {
    /// Color $c_{i-1}(x, y)$ from the previous iteration.
    pub old_color: Color,
    /// Sorted run-length encoded `((c(z, y), c(x, z)), multiplicity)` entries.
    pub counts: Vec<((Color, Color), u32)>,
}

/// `[HBD §2.5, Algorithm 3 & Ex. B.9]` General $k$-ary Weisfeiler–Leman canonical refinement ($F_3$).
///
/// Requires `cfg` to satisfy Configuration axioms (`[HBD Def. 2.5]`). Iteratively computes
/// sparse WL signatures and re-indexes lexicographically until color classes stabilize.
/// Returns `(coherent_config, round_palettes)` where `round_palettes[t]` is the canonical sorted
/// signature palette produced in iteration `t` (including the final stabilizing round).
pub fn weisfeiler_leman_k(cfg: &KConfig) -> Result<(KConfig, Vec<Vec<WlSignature>>), CombError> {
    if !cfg.is_valid_configuration() {
        return Err(CombError::NotConfiguration {
            reason: "weisfeiler_leman_k requires a valid k-ary configuration (Def. 2.5)",
        });
    }

    let m = cfg.domain_size();
    let k = cfg.arity();
    let total = cfg.colors().len();
    if total == 0 {
        return Ok((cfg.clone(), Vec::new()));
    }

    let strides = tuple_strides(m, k);
    let mut cur_colors = cfg.colors().to_vec();
    let mut cur_num_colors = cfg.num_colors();
    let mut round_palettes: Vec<Vec<WlSignature>> = Vec::new();

    let mut tuple = vec![0u32; k];
    let mut local_tuples: Vec<Vec<Color>> = Vec::with_capacity(m);

    loop {
        let mut sigs = Vec::with_capacity(total);

        for (idx, &old_color) in cur_colors.iter().enumerate() {
            index_to_tuple(m, idx, &mut tuple);
            local_tuples.clear();

            for z in 0..m {
                let mut col_tuple = Vec::with_capacity(k);
                for j in 0..k {
                    let xj = tuple[j] as usize;
                    let sub_idx = idx + z * strides[j] - xj * strides[j];
                    col_tuple.push(cur_colors[sub_idx]);
                }
                local_tuples.push(col_tuple);
            }

            local_tuples.sort_unstable();
            let mut counts: Vec<(Vec<Color>, u32)> = Vec::new();
            for ct in &local_tuples {
                if let Some((last_ct, cnt)) = counts.last_mut() {
                    if last_ct == ct {
                        *cnt += 1;
                        continue;
                    }
                }
                counts.push((ct.clone(), 1));
            }

            sigs.push(WlSignature { old_color, counts });
        }

        let indexed = canonical_index(&sigs);
        let new_num_colors = indexed.palette.len();
        round_palettes.push(indexed.palette);

        if new_num_colors == cur_num_colors {
            break;
        }
        cur_colors = indexed.colors;
        cur_num_colors = new_num_colors;
    }

    let result = KConfig::from_indexed(m, k, cur_colors, cur_num_colors);
    debug_assert!(result.verify_coherence());
    Ok((result, round_palettes))
}

/// `[HBD §2.5, Algorithm 3]` Dedicated cache-friendly classical 2-WL refinement ($k = 2$).
///
/// Uses contiguous $m \times m$ layout and flat pair sorting for $O(m^3 \log m)$ per round,
/// producing the **exact same** canonical color numbering as [`weisfeiler_leman_k`] for $k = 2$.
/// Returns `(coherent_config, round_palettes)` where `round_palettes.len() - 1` is the number of
/// refinement rounds that actually split color classes (`0` if input was already coherent).
pub fn wl_2(
    cfg: &ClassicalConfig,
) -> Result<(ClassicalCoherentConfig, Vec<Vec<Wl2Signature>>), CombError> {
    if !cfg.is_valid_configuration() {
        return Err(CombError::NotConfiguration {
            reason: "wl_2 requires a valid classical configuration (Def. 2.5)",
        });
    }

    let m = cfg.domain_size();
    let total = m * m;
    if total == 0 {
        let coh = cfg.clone().into_coherent()?;
        return Ok((coh, Vec::new()));
    }

    let mut cur_colors = cfg.colors().to_vec();
    let mut cur_num_colors = cfg.num_colors();
    let mut round_palettes: Vec<Vec<Wl2Signature>> = Vec::new();
    let mut pair_buf: Vec<(Color, Color)> = Vec::with_capacity(m);

    loop {
        let mut sigs = Vec::with_capacity(total);

        for x in 0..m {
            let row_x = &cur_colors[x * m..(x + 1) * m];
            for y in 0..m {
                let old_color = row_x[y];
                pair_buf.clear();
                for z in 0..m {
                    // [HBD Alg. 3 & Def. 2.8]: x^1(z) = (z, y), x^2(z) = (x, z).
                    let r1 = cur_colors[z * m + y];
                    let r2 = row_x[z];
                    pair_buf.push((r1, r2));
                }
                pair_buf.sort_unstable();
                let mut counts: Vec<((Color, Color), u32)> = Vec::new();
                for &pair in &pair_buf {
                    if let Some((last_pair, cnt)) = counts.last_mut() {
                        if *last_pair == pair {
                            *cnt += 1;
                            continue;
                        }
                    }
                    counts.push((pair, 1));
                }
                sigs.push(Wl2Signature { old_color, counts });
            }
        }

        let indexed = canonical_index(&sigs);
        let new_num_colors = indexed.palette.len();
        round_palettes.push(indexed.palette);

        if new_num_colors == cur_num_colors {
            break;
        }
        cur_colors = indexed.colors;
        cur_num_colors = new_num_colors;
    }

    let final_cfg = ClassicalConfig::from_indexed(m, cur_colors, cur_num_colors);
    let coherent = final_cfg.into_coherent()?;
    Ok((coherent, round_palettes))
}

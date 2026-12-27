// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §5.1, l. 1352; §5.2, Ex. 5.4–5.6]` Exact twin equivalence classes for $k$-ary
//! configurations, classical configurations, and bipartite graphs.

use std::collections::BTreeMap;

use crate::bipartite::BipartiteGraph;
use crate::coherent::ClassicalConfig;
use crate::kconfig::KConfig;
use crate::rel::{index_to_tuple, tuple_to_index};
use crate::Color;

/// Tests whether transposition `(u, v)` is an automorphism of `cfg` on all of $\Gamma^k$.
fn are_twins_kconfig(cfg: &KConfig, u: u32, v: u32) -> bool {
    if u == v {
        return true;
    }
    let m = cfg.domain_size();
    let k = cfg.arity();
    let colors = cfg.colors();
    let mut tuple = vec![0u32; k];
    let mut swapped = vec![0u32; k];

    for (idx, &col) in colors.iter().enumerate() {
        index_to_tuple(m, idx, &mut tuple);
        let mut touched = false;
        for (dst, &src) in swapped.iter_mut().zip(&tuple) {
            if src == u {
                *dst = v;
                touched = true;
            } else if src == v {
                *dst = u;
                touched = true;
            } else {
                *dst = src;
            }
        }
        if touched && colors[tuple_to_index(m, &swapped)] != col {
            return false;
        }
    }
    true
}

/// `[HBD §5.1, l. 1352]` Computes the exact twin equivalence classes of a $k$-ary configuration
/// `cfg`, where $\gamma_1 \sim \gamma_2 \iff (\gamma_1\,\gamma_2) \in \Aut(\mathfrak{X})$.
///
/// Each twin class is sorted ascending, and classes are ordered by their smallest element.
#[must_use]
pub fn twin_classes_kconfig(cfg: &KConfig) -> Vec<Vec<u32>> {
    let m = cfg.domain_size();
    if m == 0 {
        return Vec::new();
    }
    let k = cfg.arity();

    // Fast pre-bucketing by diagonal color c(x, ..., x): twins must share the same 1-skeleton color.
    let mut diag_buckets: BTreeMap<Color, Vec<u32>> = BTreeMap::new();
    let mut diag_tuple = vec![0u32; k];
    for x in 0..m as u32 {
        diag_tuple.fill(x);
        let c = cfg.color_of(&diag_tuple);
        diag_buckets.entry(c).or_default().push(x);
    }

    let mut classes: Vec<Vec<u32>> = Vec::new();
    for bucket in diag_buckets.into_values() {
        let mut local_classes: Vec<Vec<u32>> = Vec::new();
        for x in bucket {
            let mut placed = false;
            for cls in &mut local_classes {
                if are_twins_kconfig(cfg, cls[0], x) {
                    cls.push(x);
                    placed = true;
                    break;
                }
            }
            if !placed {
                local_classes.push(vec![x]);
            }
        }
        classes.extend(local_classes);
    }

    for cls in &mut classes {
        cls.sort_unstable();
    }
    classes.sort_by_key(|c| c[0]);
    classes
}

/// `[HBD §5.1, l. 1352]` Fast $O(m^2)$ twin equivalence classes for a classical ($k = 2$) configuration.
#[must_use]
pub fn twin_classes_classical(cfg: &ClassicalConfig) -> Vec<Vec<u32>> {
    let m = cfg.domain_size();
    if m == 0 {
        return Vec::new();
    }

    let mut diag_buckets: BTreeMap<Color, Vec<usize>> = BTreeMap::new();
    for x in 0..m {
        diag_buckets.entry(cfg.color(x, x)).or_default().push(x);
    }

    let mut classes: Vec<Vec<u32>> = Vec::new();
    for bucket in diag_buckets.into_values() {
        let mut local_classes: Vec<Vec<usize>> = Vec::new();
        for x in bucket {
            let mut placed = false;
            for cls in &mut local_classes {
                let u = cls[0];
                let mut is_twin = cfg.color(u, x) == cfg.color(x, u);
                if is_twin {
                    for w in 0..m {
                        if w == u || w == x {
                            continue;
                        }
                        if cfg.color(u, w) != cfg.color(x, w) || cfg.color(w, u) != cfg.color(w, x)
                        {
                            is_twin = false;
                            break;
                        }
                    }
                }
                if is_twin {
                    cls.push(x);
                    placed = true;
                    break;
                }
            }
            if !placed {
                local_classes.push(vec![x]);
            }
        }
        for cls in local_classes {
            classes.push(cls.into_iter().map(|v| v as u32).collect());
        }
    }

    for cls in &mut classes {
        cls.sort_unstable();
    }
    classes.sort_by_key(|c| c[0]);
    classes
}

/// `[HBD §5.2, Ex. 5.4–5.5]` Groups local vertices of $V_1$ (`0..bg.len_v1()`) into exact twin
/// classes (identical neighborhood in $V_2$) in $O(|V_1| |V_2| \log |V_1|)$ time.
///
/// Each class is sorted ascending, and classes are ordered by their smallest local index.
#[must_use]
pub fn bipartite_v1_twins(bg: &BipartiteGraph) -> Vec<Vec<usize>> {
    let mut by_nbrs: BTreeMap<Vec<usize>, Vec<usize>> = BTreeMap::new();
    for i in 0..bg.len_v1() {
        by_nbrs.entry(bg.neighbors_of_v1(i)).or_default().push(i);
    }
    let mut classes: Vec<Vec<usize>> = by_nbrs.into_values().collect();
    classes.sort_by_key(|c| c[0]);
    classes
}

/// `[HBD §5.2, Ex. 5.5]` Groups local vertices of $V_2$ (`0..bg.len_v2()`) into exact twin
/// classes (identical neighborhood in $V_1$).
#[must_use]
pub fn bipartite_v2_twins(bg: &BipartiteGraph) -> Vec<Vec<usize>> {
    let mut by_nbrs: BTreeMap<Vec<usize>, Vec<usize>> = BTreeMap::new();
    for j in 0..bg.len_v2() {
        by_nbrs.entry(bg.neighbors_of_v2(j)).or_default().push(j);
    }
    let mut classes: Vec<Vec<usize>> = by_nbrs.into_values().collect();
    classes.sort_by_key(|c| c[0]);
    classes
}

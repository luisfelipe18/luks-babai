// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §5.3.1–§5.3.3, pp. 29–31; §A.1]` Unified structure-based reductions from canonical
//! $k$-ary coherent configurations, $\alpha$-colorings, colored $\alpha$-partitions, and
//! embedded Johnson schemes on $\Gamma$ (reused by both the primitive giant case `§5` and the
//! imprimitive giant case `§6`).

use std::collections::BTreeMap;

use lb_comb::{
    design_lemma, design_lemma_at, split_or_johnson_all_candidates, split_or_johnson_search,
    ClassicalCoherentConfig, Color, ColorClassPartition, ColoredPartition, DesignOutcome, KConfig,
    Rational, SojOutcome,
};
use lb_perm::{BlockTower, HomBsgs, Perm, PermGroup, Point, RightCoset};

use crate::align::{
    align_colored_partitions_in_alt, align_colorings_in_alt, align_johnson_schemes_in_alt,
    align_tuples_in_alt,
};
use crate::ctx::Ctx;
use crate::dispatch::babai_group_iso;
use crate::error::CoreError;
use crate::str_type::Str;

/// Records normalized Split-or-Johnson branch spans from `lb-comb` into `ctx` (preserving both
/// detailed `soj.*` tags and the canonical `PLAN.md §11.2` coverage tags).
fn record_soj_branches(ctx: &mut Ctx, trace: &[&'static str]) {
    for &label in trace {
        ctx.record_branch(label);
        match label {
            "soj.bipartite.small_v1" | "soj.bipartite.small_v2" => {
                ctx.record_branch("soj.bipartite.small");
            }
            "soj.bipartite.complete_johnson" => {
                ctx.record_branch("soj.bipartite.johnson");
            }
            "soj.bipartite.v2_twins_reduce"
            | "soj.bipartite.design_alpha_coloring"
            | "soj.bipartite.design_non_clique" => {
                ctx.record_branch("soj.bipartite.twin_reduce");
            }
            "soj.coherent.c1_imprim" => {}
            "soj.coherent.c2_imprim_violet" | "soj.coherent.c2_imprim_green_contract" => {
                ctx.record_branch("soj.coherent.c2_imprim");
            }
            "soj.coherent.c2_prim_upcc_fix" => {
                ctx.record_branch("soj.coherent.both_prim");
            }
            _ => {}
        }
    }
}

/// Relabels a vertex coloring `col` under right action by `perm`: `out[v^perm] = col[v]`.
fn relabel_coloring(col: &[Color], perm: &Perm) -> Vec<Color> {
    let mut out = vec![0 as Color; col.len()];
    for (v, &c) in col.iter().enumerate() {
        out[perm.apply(v as Point) as usize] = c;
    }
    out
}

/// Embeds a [`ColoredPartition`] `part_c` defined on local indices `0..dom_set.len()` (representing
/// dominant class `dom_set` $\subseteq \Gamma$) together with `vcol` on $\Gamma \setminus \text{dom\_set}$
/// into a full [`ColoredPartition`] on $\Gamma = \{0, \dots, m-1\}$.
fn embed_dominant_partition_in_gamma(
    m: usize,
    dom_set: &[u32],
    part_c: &ColoredPartition,
    vcol: &[Color],
) -> Result<ColoredPartition, CoreError> {
    let mut in_c = vec![false; m];
    for &v in dom_set {
        in_c[v as usize] = true;
    }

    // Reserve color IDs 0..offset for classes outside dom_set, and offset + cls.color inside dom_set.
    let mut outside_by_color: BTreeMap<Color, Vec<Vec<u32>>> = BTreeMap::new();
    for (v, &c) in vcol.iter().enumerate() {
        if !in_c[v] {
            outside_by_color.entry(c).or_default().push(vec![v as u32]);
        }
    }
    let offset: Color = outside_by_color
        .keys()
        .next_back()
        .map_or(0, |&max_c| max_c + 1);

    let mut classes: Vec<ColorClassPartition> = Vec::new();
    for (color, parts) in outside_by_color {
        classes.push(ColorClassPartition { color, parts });
    }
    for cls in part_c.vertex_classes() {
        let mapped_parts: Vec<Vec<u32>> = cls
            .parts
            .iter()
            .map(|p| {
                let mut amb: Vec<u32> = p.iter().map(|&loc| dom_set[loc as usize]).collect();
                amb.sort_unstable();
                amb
            })
            .collect();
        classes.push(ColorClassPartition {
            color: offset + cls.color,
            parts: mapped_parts,
        });
    }

    Ok(ColoredPartition::from_classes(m, classes)?)
}

/// Generates all tuples `tup_y` $\in \{0, \dots, m-1\}^\ell$ matching the exact equality pattern
/// of `tup_x`, yielding `(tup_y, sigma_alt)` where `sigma_alt` $\in \Alt(m)$ satisfies
/// `tup_y[i]^{sigma_alt} == tup_x[i]`.
fn matching_tuples_in_alt(m: usize, tup_x: &[u32]) -> Vec<(Vec<u32>, Perm)> {
    let ell = tup_x.len();
    if ell == 0 {
        return vec![(Vec::new(), Perm::identity(m))];
    }

    // Compress tup_x into distinct slots: distinct_pos[i] = index of first occurrence of tup_x[i].
    let mut first_idx_of: BTreeMap<u32, usize> = BTreeMap::new();
    let mut slot_of: Vec<usize> = Vec::with_capacity(ell);
    for &v in tup_x {
        let next_slot = first_idx_of.len();
        let slot = *first_idx_of.entry(v).or_insert(next_slot);
        slot_of.push(slot);
    }
    let num_distinct = first_idx_of.len();

    let mut out = Vec::new();
    let mut chosen = Vec::with_capacity(num_distinct);
    let mut used = vec![false; m];

    fn backtrack(
        m: usize,
        num_distinct: usize,
        slot_of: &[usize],
        tup_x: &[u32],
        used: &mut [bool],
        chosen: &mut Vec<u32>,
        out: &mut Vec<(Vec<u32>, Perm)>,
    ) {
        if chosen.len() == num_distinct {
            let tup_y: Vec<u32> = slot_of.iter().map(|&s| chosen[s]).collect();
            if let Some(sigma) = align_tuples_in_alt(m, tup_x, &tup_y) {
                out.push((tup_y, sigma));
            }
            return;
        }
        for v in 0..m as u32 {
            if !used[v as usize] {
                used[v as usize] = true;
                chosen.push(v);
                backtrack(m, num_distinct, slot_of, tup_x, used, chosen, out);
                chosen.pop();
                used[v as usize] = false;
            }
        }
    }

    backtrack(
        m,
        num_distinct,
        &slot_of,
        tup_x,
        &mut used,
        &mut chosen,
        &mut out,
    );
    out
}

/// `[HBD §5.3.2–§5.3.3]` Reduces $\Iso_G^W(\mathbf{x}, \mathbf{y})$ from an already-computed
/// Split-or-Johnson outcome `outcome_x` on `dom_set` $\subseteq \Gamma$ and its matching candidate
/// outcomes `cands_y` on $\mathfrak{Y}$ (aligned to the same `dom_set`, `vcol_x`, and `pinned_x`).
#[allow(clippy::too_many_arguments)]
pub fn reduce_from_soj_candidates(
    g: &PermGroup,
    phi: &HomBsgs,
    dom_set: &[u32],
    outcome_x: &SojOutcome,
    cands_y: &[SojOutcome],
    vcol_x: &[Color],
    pinned_x: &[u32],
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    if cands_y.is_empty() {
        return Ok(None);
    }
    let m = phi.image_degree();
    let mut base_h: Option<PermGroup> = None;
    let mut valid_reps: Vec<Perm> = Vec::new();

    match outcome_x {
        SojOutcome::Split(part_cx) => {
            let full_part_x = embed_dominant_partition_in_gamma(m, dom_set, part_cx, vcol_x)?;
            let mut cached_h_g: Option<PermGroup> = None;

            for cand in cands_y {
                let SojOutcome::Split(part_cy) = cand else {
                    continue;
                };
                let full_part_y = embed_dominant_partition_in_gamma(m, dom_set, part_cy, vcol_x)?;
                let Some((tau_alt, aut_gens_alt)) =
                    align_colored_partitions_in_alt(m, &full_part_x, &full_part_y, pinned_x)
                else {
                    continue;
                };
                let tau_tilde = phi
                    .lift(&tau_alt)
                    .expect("tau_alt in Alt(Gamma) must lift through surjective phi");
                let y_aligned = y.apply(&tau_tilde)?;

                let h_g = match &cached_h_g {
                    Some(existing) => existing.clone(),
                    None => {
                        let h_gamma = PermGroup::new(m, aut_gens_alt)?;
                        let lifted = phi.preimage_subgroup(&h_gamma)?;
                        cached_h_g = Some(lifted.clone());
                        lifted
                    }
                };
                debug_assert!(
                    h_g.order() < g.order(),
                    "Split reduction must strictly shrink G"
                );

                if let Some(sub) = babai_group_iso(&h_g, window, tower, x, &y_aligned, ctx)? {
                    let (h_sub, rho) = sub.into_parts();
                    let rep = rho.compose(&tau_tilde.inverse());
                    if base_h.is_none() {
                        base_h = Some(h_sub);
                    }
                    valid_reps.push(rep);
                }
            }
        }
        SojOutcome::Johnson {
            subset: sub_loc_x,
            embedding: emb_x,
        } => {
            let amb_sub_x: Vec<u32> = sub_loc_x.iter().map(|&loc| dom_set[loc as usize]).collect();
            let mut cached_h_g: Option<PermGroup> = None;

            for cand in cands_y {
                let SojOutcome::Johnson {
                    subset: sub_loc_y,
                    embedding: emb_y,
                } = cand
                else {
                    continue;
                };
                if emb_y.m != emb_x.m || emb_y.k != emb_x.k || sub_loc_y.len() != sub_loc_x.len() {
                    continue;
                }
                let amb_sub_y: Vec<u32> =
                    sub_loc_y.iter().map(|&loc| dom_set[loc as usize]).collect();
                let Some((tau_alt, aut_gens_alt)) = align_johnson_schemes_in_alt(
                    m, &amb_sub_x, emb_x, &amb_sub_y, emb_y, vcol_x, vcol_x, pinned_x,
                ) else {
                    continue;
                };
                let tau_tilde = phi
                    .lift(&tau_alt)
                    .expect("tau_alt in Alt(Gamma) must lift through surjective phi");
                let y_aligned = y.apply(&tau_tilde)?;

                let h_g = match &cached_h_g {
                    Some(existing) => existing.clone(),
                    None => {
                        let h_gamma = PermGroup::new(m, aut_gens_alt)?;
                        let lifted = phi.preimage_subgroup(&h_gamma)?;
                        cached_h_g = Some(lifted.clone());
                        lifted
                    }
                };
                debug_assert!(
                    h_g.order() < g.order(),
                    "Johnson reduction must strictly shrink G"
                );

                if let Some(sub) = babai_group_iso(&h_g, window, tower, x, &y_aligned, ctx)? {
                    let (h_sub, rho) = sub.into_parts();
                    let rep = rho.compose(&tau_tilde.inverse());
                    if base_h.is_none() {
                        base_h = Some(h_sub);
                    }
                    valid_reps.push(rep);
                }
            }
        }
    }

    let Some(h) = base_h else {
        return Ok(None);
    };
    Ok(RightCoset::union_same_left_group(&h, &valid_reps)?)
}

/// `[HBD §5.3.2–§5.3.3]` Given an aligned non-clique homogeneous classical coherent configuration
/// pair `(cfg_x, cfg_y)` on the SAME subset `dom_set` $\subseteq \Gamma$ (with common vertex
/// coloring `vcol_x` on $\Gamma$ and pointwise fixed tuple `pinned_x`), executes Split-or-Johnson
/// on `cfg_x`, replays all matching candidates on `cfg_y`, aligns each matching split or Johnson
/// scheme inside $\Alt(\Gamma)_{(\text{pinned\_x})}$, lifts the reduced subgroup via $\phi^{-1}$,
/// and recurses into [`babai_group_iso`].
#[allow(clippy::too_many_arguments)]
pub fn reduce_from_classical_non_clique(
    g: &PermGroup,
    phi: &HomBsgs,
    dom_set: &[u32],
    cfg_x: &ClassicalCoherentConfig,
    cfg_y: &ClassicalCoherentConfig,
    vcol_x: &[Color],
    pinned_x: &[u32],
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    alpha: Rational,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    let soj_x = split_or_johnson_search(cfg_x, alpha)?;
    record_soj_branches(ctx, &soj_x.branch_trace);

    let cands_y = split_or_johnson_all_candidates(cfg_y, alpha, &soj_x.pin_steps)?;
    reduce_from_soj_candidates(
        g,
        phi,
        dom_set,
        &soj_x.outcome,
        &cands_y,
        vcol_x,
        pinned_x,
        window,
        tower,
        x,
        y,
        ctx,
    )
}

/// `[HBD §5.1, §5.3.1–§5.3.3]` Runs the Design Lemma on `coh_x` with threshold `alpha`, loops
/// over all tuples $\vec{y} \in \Gamma^\ell$ matching the equality pattern of $\vec{x}$, aligns
/// either the resulting $\alpha$-coloring (`§5.3.1`) or the dominant non-clique coherent
/// configuration via Split-or-Johnson (`§5.3.2–§5.3.3`), and recurses into [`babai_group_iso`].
#[allow(clippy::too_many_arguments)]
pub fn reduce_from_coherent_kconfig(
    g: &PermGroup,
    phi: &HomBsgs,
    coh_x: &KConfig,
    coh_y: &KConfig,
    window: &[Point],
    tower: &BlockTower,
    x: &Str,
    y: &Str,
    alpha: Rational,
    ctx: &mut Ctx,
) -> Result<Option<RightCoset>, CoreError> {
    let m = phi.image_degree();
    debug_assert_eq!(coh_x.domain_size(), m);
    debug_assert_eq!(coh_y.domain_size(), m);

    let design_x = design_lemma(coh_x, alpha)?;
    let pinned_x = design_x.pinned().to_vec();
    let candidates = matching_tuples_in_alt(m, &pinned_x);

    let mut base_h: Option<PermGroup> = None;
    let mut valid_reps: Vec<Perm> = Vec::new();

    match &design_x {
        DesignOutcome::AlphaColoring {
            coloring: col_x, ..
        } => {
            ctx.record_branch("design.no_dominant");
            let mut cached_h_g: Option<PermGroup> = None;

            for (pinned_y, sigma_tup) in candidates {
                let Some(DesignOutcome::AlphaColoring {
                    coloring: col_y, ..
                }) = design_lemma_at(coh_y, &pinned_y, alpha)?
                else {
                    continue;
                };
                let col_y_shifted = relabel_coloring(&col_y, &sigma_tup);
                let Some((tau_col, aut_gens_alt)) =
                    align_colorings_in_alt(m, col_x, &col_y_shifted, &pinned_x)
                else {
                    continue;
                };

                let total_alt = sigma_tup.compose(&tau_col);
                let total_tilde = phi
                    .lift(&total_alt)
                    .expect("total_alt in Alt(Gamma) must lift");
                let y_aligned = y.apply(&total_tilde)?;

                let h_g = match &cached_h_g {
                    Some(existing) => existing.clone(),
                    None => {
                        let h_gamma = PermGroup::new(m, aut_gens_alt)?;
                        let lifted = phi.preimage_subgroup(&h_gamma)?;
                        cached_h_g = Some(lifted.clone());
                        lifted
                    }
                };
                debug_assert!(
                    h_g.order() < g.order(),
                    "AlphaColoring reduction must strictly shrink G"
                );

                if let Some(sub) = babai_group_iso(&h_g, window, tower, x, &y_aligned, ctx)? {
                    let (h_sub, rho) = sub.into_parts();
                    let rep = rho.compose(&total_tilde.inverse());
                    if base_h.is_none() {
                        base_h = Some(h_sub);
                    }
                    valid_reps.push(rep);
                }
            }
        }
        DesignOutcome::NonCliqueDominant {
            vertex_coloring: vcol_x,
            dominant_color: dom_col_x,
            dominant_set: dom_set_x,
            induced_2config: ind_x,
            ..
        } => {
            ctx.record_branch("design.non_clique");

            // Precompute position lookup inside dom_set_x (sorted ascending).
            let mut pos_in_cx = vec![None; m];
            for (loc, &v) in dom_set_x.iter().enumerate() {
                pos_in_cx[v as usize] = Some(loc as Point);
            }

            for (pinned_y, sigma_tup) in candidates {
                let Some(DesignOutcome::NonCliqueDominant {
                    vertex_coloring: vcol_y,
                    dominant_color: dom_col_y,
                    dominant_set: dom_set_y,
                    induced_2config: ind_y,
                    ..
                }) = design_lemma_at(coh_y, &pinned_y, alpha)?
                else {
                    continue;
                };
                if dom_col_y != *dom_col_x || dom_set_y.len() != dom_set_x.len() {
                    continue;
                }

                let vcol_y_shifted = relabel_coloring(&vcol_y, &sigma_tup);
                let Some((tau_v, _)) =
                    align_colorings_in_alt(m, vcol_x, &vcol_y_shifted, &pinned_x)
                else {
                    continue;
                };

                let total_v_alt = sigma_tup.compose(&tau_v);
                let total_v_tilde = phi
                    .lift(&total_v_alt)
                    .expect("total_v_alt in Alt(Gamma) must lift");
                let y_v_aligned = y.apply(&total_v_tilde)?;

                // Induce local bijection dom_set_y (0..|C|) -> dom_set_x (0..|C|) under total_v_alt.
                let c_len = dom_set_x.len();
                let mut local_imgs = Vec::with_capacity(c_len);
                for &vy in &dom_set_y {
                    let mapped_amb = total_v_alt.apply(vy) as usize;
                    let loc_x = pos_in_cx[mapped_amb].expect(
                        "vertex coloring alignment must map dominant set onto dominant set",
                    );
                    local_imgs.push(loc_x);
                }
                let local_perm = Perm::try_from_images(local_imgs)?;
                let ind_y_aligned = ind_y.config().relabel(&local_perm)?.into_coherent()?;

                if let Some(sub) = reduce_from_classical_non_clique(
                    g,
                    phi,
                    dom_set_x,
                    ind_x,
                    &ind_y_aligned,
                    vcol_x,
                    &pinned_x,
                    window,
                    tower,
                    x,
                    &y_v_aligned,
                    Rational::new(2, 3),
                    ctx,
                )? {
                    let (h_sub, rho) = sub.into_parts();
                    let rep = rho.compose(&total_v_tilde.inverse());
                    if base_h.is_none() {
                        base_h = Some(h_sub);
                    }
                    valid_reps.push(rep);
                }
            }
        }
    }

    let Some(h) = base_h else {
        return Ok(None);
    };
    Ok(RightCoset::union_same_left_group(&h, &valid_reps)?)
}

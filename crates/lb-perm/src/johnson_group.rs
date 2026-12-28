// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.8, pp. 13–14; §3.1]` Explicit $\Alt_m^{(k)}$ / $\Sym_m^{(k)}$ group homomorphisms,
//! Johnson action verification, and standard Johnson / Cartesian wreath-product constructors.

use std::collections::BTreeMap;

use crate::giant::is_giant;
use crate::group::PermGroup;
use crate::hom::HomBsgs;
use crate::perm::Perm;
use crate::point::{PermError, Point};

/// `[HBD §2.8, pp. 13–14]` Certified explicit isomorphism between a permutation group
/// $M_0 \le \Sym(\Gamma_0)$ ($|\Gamma_0| = \binom{m}{k}$) and $\Alt_m^{(k)}$ or $\Sym_m^{(k)}$
/// acting on the $k$-element subsets of $\Lambda = \{0, \dots, m-1\}$.
#[derive(Debug, Clone)]
pub struct JohnsonAction {
    /// Ground set size $m = |\Lambda|$.
    pub m: usize,
    /// Subset cardinality $k \ge 1$ ($|\Gamma_0| = \binom{m}{k}$).
    pub k: usize,
    /// Ordered ground-set stars $\Lambda_0, \dots, \Lambda_{m-1} \subseteq \Gamma_0$.
    pub ground_sets: Vec<Vec<u32>>,
    /// Bijection $\iota : \Gamma_0 \xrightarrow{\sim} \binom{\{0, \dots, m-1\}}{k}$
    /// (each `subsets[omega]` sorted strictly ascending).
    pub subsets: Vec<Vec<u32>>,
    /// Explicit isomorphism $\phi : M_0 \xrightarrow{\sim} \operatorname{im}(\phi) \in \{\Alt(\Lambda), \Sym(\Lambda)\}$
    /// satisfying $\iota(\omega^g) = \iota(\omega)^{\phi(g)}$ for all $\omega \in \Gamma_0, g \in M_0$.
    pub hom: HomBsgs,
}

/// `[HBD §2.8]` Enumerates all $k$-element subsets of `{0, ..., m-1}` in lexicographic order.
#[must_use]
pub fn k_subset_list(m: usize, k: usize) -> Vec<Vec<u32>> {
    if k == 0 {
        return vec![Vec::new()];
    }
    if k > m {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut cur: Vec<u32> = (0..k).map(|i| i as u32).collect();
    loop {
        out.push(cur.clone());
        let mut i = k;
        while i > 0 {
            i -= 1;
            if (cur[i] as usize) < m - (k - i) {
                cur[i] += 1;
                for j in (i + 1)..k {
                    cur[j] = cur[j - 1] + 1;
                }
                break;
            }
            if i == 0 {
                return out;
            }
        }
    }
}

/// `[HBD §2.8]` Induces the permutation of $\binom{[m]}{k}$ (indexed lexicographically via
/// [`k_subset_list`]) corresponding to `g` $\in \Sym(m)$.
pub fn induce_k_subset_perm(m: usize, k: usize, g: &Perm) -> Result<Perm, PermError> {
    if g.degree() != m {
        return Err(PermError::DegreeMismatch {
            expected: m,
            actual: g.degree(),
        });
    }
    let subsets = k_subset_list(m, k);
    let mut index_of: BTreeMap<&[u32], Point> = BTreeMap::new();
    for (idx, s) in subsets.iter().enumerate() {
        index_of.insert(s.as_slice(), idx as Point);
    }
    let mut images = Vec::with_capacity(subsets.len());
    let mut mapped = vec![0u32; k];
    for s in &subsets {
        for (slot, &x) in mapped.iter_mut().zip(s.iter()) {
            *slot = g.apply(x);
        }
        mapped.sort_unstable();
        images.push(index_of[mapped.as_slice()]);
    }
    Perm::try_from_images(images)
}

/// `[HBD §2.8]` Constructs the Johnson group $\Alt_m^{(k)}$ acting on $\binom{[m]}{k}$
/// (lexicographically indexed).
pub fn alt_k_subsets(m: usize, k: usize) -> Result<PermGroup, PermError> {
    let subsets = k_subset_list(m, k);
    let alt_m = PermGroup::alternating(m);
    let gens: Result<Vec<Perm>, PermError> = alt_m
        .generators()
        .iter()
        .map(|g| induce_k_subset_perm(m, k, g))
        .collect();
    PermGroup::new(subsets.len(), gens?)
}

/// `[HBD §2.8]` Constructs the symmetric Johnson group $\Sym_m^{(k)}$ acting on $\binom{[m]}{k}$
/// (lexicographically indexed).
pub fn sym_k_subsets(m: usize, k: usize) -> Result<PermGroup, PermError> {
    let subsets = k_subset_list(m, k);
    let sym_m = PermGroup::symmetric(m);
    let gens: Result<Vec<Perm>, PermError> = sym_m
        .generators()
        .iter()
        .map(|g| induce_k_subset_perm(m, k, g))
        .collect();
    PermGroup::new(subsets.len(), gens?)
}

/// `[HBD §3.1, Theorem 3.1]` Constructs the wreath product $B \wr T$ in **product action**
/// on $\Gamma_0^s$ ($|\Gamma_0| = m' = \text{base.degree}()$, $s = \text{top.degree}()$),
/// indexing tuples $(c_0, \dots, c_{s-1})$ in base-$m'$ lexicographic order.
///
/// Right action:
/// - Base generator $b \in B$ acting on coordinate $0$ maps $(c_0, c_1, \dots) \mapsto (c_0^b, c_1, \dots)$.
/// - Top generator $t \in T \le \Sym(s)$ permutes coordinates via $(c_0, \dots, c_{s-1})^t = (c_{0^{t^{-1}}}, \dots, c_{(s-1)^{t^{-1}}})$
///   so that coordinate $j$ moves to position $j^t$ (proper right action: $(v^{t_1})^{t_2} = v^{t_1 t_2}$!).
pub fn wreath_product_action(base: &PermGroup, top: &PermGroup) -> Result<PermGroup, PermError> {
    let m_prime = base.degree();
    let s = top.degree();
    if m_prime == 0 || s == 0 {
        return Err(PermError::InvalidSubset {
            reason: "wreath product action requires non-empty base and top domains",
        });
    }
    let total_u128 = (m_prime as u128)
        .checked_pow(s as u32)
        .ok_or(PermError::DegreeOverflow { degree: usize::MAX })?;
    let total = usize::try_from(total_u128)
        .map_err(|_| PermError::DegreeOverflow { degree: usize::MAX })?;
    if u32::try_from(total).is_err() {
        return Err(PermError::DegreeOverflow { degree: total });
    }

    // Precompute strides for base-m' lexicographic encoding.
    let mut strides = vec![1usize; s];
    for j in (0..(s - 1)).rev() {
        strides[j] = strides[j + 1] * m_prime;
    }

    let decode = |idx: usize, out: &mut [usize]| {
        let mut rem = idx;
        for j in 0..s {
            out[j] = rem / strides[j];
            rem %= strides[j];
        }
    };
    let encode = |coords: &[usize]| -> usize {
        coords
            .iter()
            .zip(strides.iter())
            .map(|(&c, &st)| c * st)
            .sum()
    };

    let mut gens = Vec::new();
    let mut cur = vec![0usize; s];
    let mut nxt = vec![0usize; s];

    // Base generators acting on each coordinate j in 0..s (sufficient even if top is not transitive).
    for j in 0..s {
        for g in base.generators() {
            let mut images = Vec::with_capacity(total);
            for v in 0..total {
                decode(v, &mut cur);
                cur[j] = g.apply(cur[j] as Point) as usize;
                images.push(encode(&cur) as Point);
            }
            gens.push(Perm::try_from_images(images)?);
        }
    }

    // Top generators permuting the s coordinates with proper right action:
    // coordinate at position j moves to position j^t, i.e., nxt[j^t] = cur[j].
    for t in top.generators() {
        let mut images = Vec::with_capacity(total);
        for v in 0..total {
            decode(v, &mut cur);
            for (j, &val) in cur.iter().enumerate() {
                let dst = t.apply(j as Point) as usize;
                nxt[dst] = val;
            }
            images.push(encode(&nxt) as Point);
        }
        gens.push(Perm::try_from_images(images)?);
    }

    PermGroup::new(total, gens)
}

/// `[HBD §2.8, §3.1]` Handles the $k = 1$ giant case: checks whether `group` $\ge \Alt(\Gamma_0)$
/// (`is_giant`) and returns the certified identity [`JohnsonAction`] with $m = |\Gamma_0|, k = 1$.
pub fn identify_giant_k1(group: &PermGroup) -> Result<Option<JohnsonAction>, PermError> {
    let m = group.degree();
    if m < 3 || !is_giant(group) {
        return Ok(None);
    }
    let pairs: Vec<(Perm, Perm)> = group
        .generators()
        .iter()
        .map(|g| (g.clone(), g.clone()))
        .collect();
    let hom = HomBsgs::from_pairs(m, m, &pairs)?;
    let ground_sets: Vec<Vec<u32>> = (0..m).map(|i| vec![i as u32]).collect();
    let subsets: Vec<Vec<u32>> = (0..m).map(|i| vec![i as u32]).collect();
    Ok(Some(JohnsonAction {
        m,
        k: 1,
        ground_sets,
        subsets,
        hom,
    }))
}

/// `[HBD §2.8, ll. 865–885]` Given a group `group` $\le \Sym(\Gamma_0)$ and a candidate Johnson
/// scheme embedding `(m, k, ground_sets, subsets)` ($|\Gamma_0| = \binom{m}{k}$, $k \ge 2$),
/// computes the induced permutation $\bar{g} \in \Sym(\Lambda)$ for every generator $g$ of `group`
/// from its action on the stars $\Lambda = \{C(x, y)\}$, certifies
/// $\iota(\omega^g) = \iota(\omega)^{\bar{g}}$ for all $\omega \in \Gamma_0$, constructs
/// [`HomBsgs`], and certifies $\operatorname{im}(\phi) \ge \Alt(\Lambda)$!
pub fn verify_and_build_johnson_hom(
    group: &PermGroup,
    m: usize,
    k: usize,
    ground_sets: Vec<Vec<u32>>,
    subsets: Vec<Vec<u32>>,
) -> Result<Option<JohnsonAction>, PermError> {
    let dom_deg = group.degree();
    if k < 2 || ground_sets.len() != m || subsets.len() != dom_deg {
        return Ok(None);
    }

    // Index each sorted ground-set star to its label in 0..m.
    let mut star_to_idx: BTreeMap<&[u32], Point> = BTreeMap::new();
    for (idx, star) in ground_sets.iter().enumerate() {
        star_to_idx.insert(star.as_slice(), idx as Point);
    }
    if star_to_idx.len() != m {
        return Ok(None);
    }

    let mut pairs: Vec<(Perm, Perm)> = Vec::with_capacity(group.generators().len());
    let mut mapped_star: Vec<u32> = Vec::new();
    let mut mapped_subset: Vec<u32> = Vec::with_capacity(k);

    for g in group.generators() {
        let mut bar_images = Vec::with_capacity(m);
        for star in &ground_sets {
            mapped_star.clear();
            mapped_star.extend(star.iter().map(|&w| g.apply(w)));
            mapped_star.sort_unstable();
            let Some(&target_lam) = star_to_idx.get(mapped_star.as_slice()) else {
                return Ok(None);
            };
            bar_images.push(target_lam);
        }
        let Ok(g_bar) = Perm::try_from_images(bar_images) else {
            return Ok(None);
        };

        // Certify exact equivariance iota(omega^g) == iota(omega)^{g_bar} for all omega in Gamma_0.
        for (omega, sub) in subsets.iter().enumerate() {
            mapped_subset.clear();
            mapped_subset.extend(sub.iter().map(|&lam| g_bar.apply(lam)));
            mapped_subset.sort_unstable();
            let target_omega = g.apply(omega as Point) as usize;
            if subsets[target_omega] != mapped_subset {
                return Ok(None);
            }
        }

        pairs.push((g.clone(), g_bar));
    }

    let hom = match HomBsgs::from_pairs(dom_deg, m, &pairs) {
        Ok(h) => h,
        Err(PermError::InvalidHomomorphism) => return Ok(None),
        Err(e) => return Err(e),
    };

    if !is_giant(&hom.image()) {
        return Ok(None);
    }
    debug_assert!(
        hom.kernel().is_trivial(),
        "faithful action on k-subsets must have trivial kernel"
    );

    Ok(Some(JohnsonAction {
        m,
        k,
        ground_sets,
        subsets,
        hom,
    }))
}

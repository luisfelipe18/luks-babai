// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §2.1.1, Ex. 2.1(c); §6.1.1]` Group homomorphisms $\phi : G \to \Sym(\Omega')$
//! backed by paired direct-product BSGSs on $\Omega \sqcup \Omega'$.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use crate::bsgs::{schreier_sims_with_base, Bsgs, BsgsLevel};
use crate::giant::{alt_generators_on_subset, is_giant, is_symmetric, sym_generators_on_subset};
use crate::group::PermGroup;
use crate::perm::Perm;
use crate::point::{PermError, Point};
use crate::subgroups::subgroup_by_predicate;

/// Combines $(g, \bar{g}) \in \Sym(\Omega) \times \Sym(\Omega')$ into a single permutation
/// on $\Omega \sqcup \Omega'$ of degree `dom_deg + img_deg`.
fn embed_pair(dom_deg: usize, g: &Perm, img: &Perm) -> Perm {
    let img_deg = img.degree();
    let offset = dom_deg as Point;
    let mut combined = Vec::with_capacity(dom_deg + img_deg);
    combined.extend_from_slice(g.images());
    combined.extend(img.images().iter().map(|&y| y + offset));
    Perm::from_raw_images(combined)
}

/// Projects a combined permutation on `0..dom_deg + img_deg` onto the domain `0..dom_deg`.
fn project_dom(comb: &Perm, dom_deg: usize) -> Perm {
    Perm::from_raw_images(comb.images()[..dom_deg].to_vec())
}

/// Projects a combined permutation on `0..dom_deg + img_deg` onto the image `0..img_deg`.
fn project_img(comb: &Perm, dom_deg: usize, img_deg: usize) -> Perm {
    let offset = dom_deg as Point;
    let slice = &comb.images()[dom_deg..dom_deg + img_deg];
    let images: Vec<Point> = slice.iter().map(|&y| y - offset).collect();
    Perm::from_raw_images(images)
}

/// Projects `levels` whose base points and images lie in `0..dom_deg` into a `Bsgs` of degree `dom_deg`.
fn project_levels_to_dom(levels: &[BsgsLevel], dom_deg: usize) -> Bsgs {
    let mut proj_levels = Vec::with_capacity(levels.len());
    for lvl in levels {
        let mut map = BTreeMap::new();
        for (&img, (h, h_inv)) in lvl.transversal_map() {
            map.insert(img, (project_dom(h, dom_deg), project_dom(h_inv, dom_deg)));
        }
        proj_levels.push(BsgsLevel::from_transversal(lvl.base_point(), map));
    }
    Bsgs::from_levels(dom_deg, proj_levels)
}

/// Projects `levels` whose base points and images lie in `dom_deg..dom_deg+img_deg` into a `Bsgs` of degree `img_deg`.
fn project_levels_to_img(levels: &[BsgsLevel], dom_deg: usize, img_deg: usize) -> Bsgs {
    let offset = dom_deg as Point;
    let mut proj_levels = Vec::with_capacity(levels.len());
    for lvl in levels {
        let base_pt = lvl.base_point() - offset;
        let mut map = BTreeMap::new();
        for (&img, (h, h_inv)) in lvl.transversal_map() {
            map.insert(
                img - offset,
                (
                    project_img(h, dom_deg, img_deg),
                    project_img(h_inv, dom_deg, img_deg),
                ),
            );
        }
        proj_levels.push(BsgsLevel::from_transversal(base_pt, map));
    }
    Bsgs::from_levels(img_deg, proj_levels)
}

/// `[HBD §2.1.1, Ex. 2.1(c); §B, p. 39]` Exact permutation group homomorphism
/// $\phi : G \to \Sym(\Omega')$ represented via paired direct-product BSGSs on $\Omega \sqcup \Omega'$.
///
/// - `dom_first_bsgs` uses base prefix `[0..dom_deg)`, validating well-definedness (trivial
///   stabilizer past level `dom_deg`) and supporting $O(n^2 + n n')$ evaluation via [`Self::apply`].
/// - `img_first_bsgs` (lazily built on demand) uses base prefix `[dom_deg..dom_deg + img_deg)`,
///   yielding exact BSGSs for [`Self::image`] (levels `0..img_deg`) and [`Self::kernel`]
///   (levels `img_deg..`), plus $O(n'^2 + n n')$ preimage lifting via [`Self::lift`].
#[derive(Debug)]
pub struct HomBsgs {
    dom_deg: usize,
    img_deg: usize,
    /// Original paired generators `(g_i, phi(g_i))` embedded on `0..dom_deg + img_deg`.
    combined_gens: Vec<Perm>,
    /// BSGS of the graph $\Gamma_\phi \le \Sym(\Omega) \times \Sym(\Omega')$ with base prefix `0..dom_deg`.
    dom_first_bsgs: Bsgs,
    /// Lazy BSGS of $\Gamma_\phi$ with base prefix `dom_deg..dom_deg + img_deg`.
    img_first_bsgs: OnceLock<Bsgs>,
}

impl Clone for HomBsgs {
    fn clone(&self) -> Self {
        let img_first_bsgs = OnceLock::new();
        if let Some(existing) = self.img_first_bsgs.get() {
            let _ = img_first_bsgs.set(existing.clone());
        }
        Self {
            dom_deg: self.dom_deg,
            img_deg: self.img_deg,
            combined_gens: self.combined_gens.clone(),
            dom_first_bsgs: self.dom_first_bsgs.clone(),
            img_first_bsgs,
        }
    }
}

impl HomBsgs {
    /// `[HBD §2.1.1, Ex. 2.1(c)]` Constructs $\phi : G \to \Sym(\Omega')$ from generator pairs
    /// `[(g_1, \bar{g}_1), ..., (g_r, \bar{g}_r)]`.
    ///
    /// Validates that the pairs induce a well-defined group homomorphism (i.e., no word equal to
    /// $e_\Omega$ in the domain evaluates to a non-identity permutation in the image).
    pub fn from_pairs(
        dom_deg: usize,
        img_deg: usize,
        pairs: &[(Perm, Perm)],
    ) -> Result<Self, PermError> {
        let total_deg = dom_deg
            .checked_add(img_deg)
            .ok_or(PermError::DegreeOverflow { degree: usize::MAX })?;
        if u32::try_from(total_deg).is_err() {
            return Err(PermError::DegreeOverflow { degree: total_deg });
        }

        let mut combined_gens = Vec::with_capacity(pairs.len());
        for (g, img) in pairs {
            if g.degree() != dom_deg {
                return Err(PermError::DegreeMismatch {
                    expected: dom_deg,
                    actual: g.degree(),
                });
            }
            if img.degree() != img_deg {
                return Err(PermError::DegreeMismatch {
                    expected: img_deg,
                    actual: img.degree(),
                });
            }
            if g.is_identity() && !img.is_identity() {
                return Err(PermError::InvalidHomomorphism);
            }
            if !g.is_identity() {
                combined_gens.push(embed_pair(dom_deg, g, img));
            }
        }

        let dom_base: Vec<Point> = (0..dom_deg).map(|i| i as Point).collect();
        let dom_first_bsgs = schreier_sims_with_base(total_deg, &combined_gens, &dom_base)?;

        // Well-definedness: the subgroup fixing all of Omega must also fix all of Omega'.
        if !dom_first_bsgs.stabilizer_from_level(dom_deg).is_trivial() {
            return Err(PermError::InvalidHomomorphism);
        }

        Ok(Self {
            dom_deg,
            img_deg,
            combined_gens,
            dom_first_bsgs,
            img_first_bsgs: OnceLock::new(),
        })
    }

    /// `[HBD §2.1.1, Ex. 2.1(c)]` Constructs a homomorphism on `g` by evaluating an action map `f`
    /// on each generator of `g`.
    pub fn from_action<F>(g: &PermGroup, img_deg: usize, mut f: F) -> Result<Self, PermError>
    where
        F: FnMut(&Perm) -> Result<Perm, PermError>,
    {
        let mut pairs = Vec::with_capacity(g.generators().len());
        for gen in g.generators() {
            let img = f(gen)?;
            pairs.push((gen.clone(), img));
        }
        Self::from_pairs(g.degree(), img_deg, &pairs)
    }

    /// `[HBD §2.1, §2.2]` Constructs the restriction homomorphism $\phi : G \to \Sym(\{0, \dots, |W|-1\})$
    /// induced by the action of `g` on a $G$-invariant subset `subset` $W = [w_0, \dots, w_{m-1}] \subseteq \Omega$.
    ///
    /// Point $k \in \{0, \dots, m-1\}$ corresponds to `subset[k]`.
    pub fn restriction_to_invariant_subset(
        g: &PermGroup,
        subset: &[Point],
    ) -> Result<Self, PermError> {
        let dom_deg = g.degree();
        let mut pos_in_subset = vec![None; dom_deg];
        for (idx, &pt) in subset.iter().enumerate() {
            if (pt as usize) >= dom_deg {
                return Err(PermError::PointOutOfBounds {
                    point: pt,
                    degree: dom_deg,
                });
            }
            if pos_in_subset[pt as usize].is_some() {
                return Err(PermError::InvalidSubset {
                    reason: "duplicate point in invariant subset",
                });
            }
            pos_in_subset[pt as usize] = Some(idx as Point);
        }

        let m = subset.len();
        Self::from_action(g, m, |gen| {
            let mut imgs = Vec::with_capacity(m);
            for &w in subset {
                let mapped = gen.apply(w);
                let Some(pos) = pos_in_subset[mapped as usize] else {
                    return Err(PermError::InvalidSubset {
                        reason: "subset is not invariant under group action",
                    });
                };
                imgs.push(pos);
            }
            Perm::try_from_images(imgs)
        })
    }

    /// Domain degree $n = |\Omega|$.
    #[inline]
    #[must_use]
    pub fn domain_degree(&self) -> usize {
        self.dom_deg
    }

    /// Image degree $n' = |\Omega'|$.
    #[inline]
    #[must_use]
    pub fn image_degree(&self) -> usize {
        self.img_deg
    }

    /// Lazily computes the image-first BSGS on `0..dom_deg + img_deg`.
    fn img_first_bsgs(&self) -> &Bsgs {
        self.img_first_bsgs.get_or_init(|| {
            let total_deg = self.dom_deg + self.img_deg;
            let img_base: Vec<Point> = (self.dom_deg..total_deg).map(|i| i as Point).collect();
            schreier_sims_with_base(total_deg, &self.combined_gens, &img_base)
                .expect("HomBsgs invariants guarantee valid image-first BSGS")
        })
    }

    /// `[HBD §2.1.1, Ex. 2.1(c)]` Returns the domain group $G \le \Sym(\Omega)$ with its exact BSGS.
    #[must_use]
    pub fn domain(&self) -> PermGroup {
        let levels = &self.dom_first_bsgs.levels()[..self.dom_deg];
        PermGroup::from_bsgs(project_levels_to_dom(levels, self.dom_deg))
    }

    /// `[HBD §2.1.1, Ex. 2.1(c)]` Returns the image group $\operatorname{im}(\phi) \le \Sym(\Omega')$
    /// with its exact BSGS.
    #[must_use]
    pub fn image(&self) -> PermGroup {
        let levels = &self.img_first_bsgs().levels()[..self.img_deg];
        PermGroup::from_bsgs(project_levels_to_img(levels, self.dom_deg, self.img_deg))
    }

    /// `[HBD §2.1.1, Ex. 2.1(c)]` Returns the kernel $\ker(\phi) \trianglelefteq G$
    /// with its exact BSGS.
    #[must_use]
    pub fn kernel(&self) -> PermGroup {
        let img_bsgs = self.img_first_bsgs();
        let levels = &img_bsgs.levels()[self.img_deg..];
        PermGroup::from_bsgs(project_levels_to_dom(levels, self.dom_deg))
    }

    /// `[HBD §2.1.1, Ex. 2.1(c)]` Evaluates $\phi(g)$ for $g \in G$, returning `None` if $g \notin G$.
    ///
    /// Factors $g = h_{n-1} \cdots h_0$ by right-action sifting through `dom_first_bsgs`,
    /// accumulating $\phi(g) = \phi(h_{n-1}) \cdots \phi(h_0)$.
    #[must_use]
    pub fn apply(&self, g: &Perm) -> Option<Perm> {
        if g.degree() != self.dom_deg {
            return None;
        }
        let mut cur_dom = g.images().to_vec();
        let mut next_dom = vec![0 as Point; self.dom_deg];
        let mut acc_img = Perm::identity(self.img_deg);

        for i in 0..self.dom_deg {
            let lvl = &self.dom_first_bsgs.levels()[i];
            debug_assert_eq!(lvl.base_point() as usize, i);
            let y = cur_dom[i];
            let (h_comb, h_comb_inv) = lvl.representative_with_inverse(y)?;
            if y as usize != i {
                Perm::compose_slice_into(
                    &cur_dom,
                    &h_comb_inv.images()[..self.dom_deg],
                    &mut next_dom,
                );
                cur_dom.copy_from_slice(&next_dom);
                let h_img = project_img(h_comb, self.dom_deg, self.img_deg);
                acc_img = h_img.compose(&acc_img);
            }
        }

        debug_assert!(cur_dom
            .iter()
            .enumerate()
            .all(|(idx, &img)| img as usize == idx));
        Some(acc_img)
    }

    /// `[HBD §2.1.1, Ex. 2.1(c)]` Computes a preimage $g \in G$ with $\phi(g) = y$, or `None` if
    /// $y \notin \operatorname{im}(\phi)$.
    ///
    /// Factors $y = \bar{h}_{n'-1} \cdots \bar{h}_0$ through `img_first_bsgs`, accumulating
    /// $g = h_{n'-1} \cdots h_0$.
    #[must_use]
    pub fn lift(&self, y: &Perm) -> Option<Perm> {
        if y.degree() != self.img_deg {
            return None;
        }
        let img_bsgs = self.img_first_bsgs();
        let mut cur_img = y.images().to_vec();
        let mut next_img = vec![0 as Point; self.img_deg];
        let mut acc_dom = Perm::identity(self.dom_deg);
        let offset = self.dom_deg as Point;

        for j in 0..self.img_deg {
            let lvl = &img_bsgs.levels()[j];
            debug_assert_eq!(lvl.base_point() as usize, self.dom_deg + j);
            let z = cur_img[j];
            let (h_comb, h_comb_inv) = lvl.representative_with_inverse(z + offset)?;
            if z as usize != j {
                let h_img_inv = project_img(h_comb_inv, self.dom_deg, self.img_deg);
                Perm::compose_slice_into(&cur_img, h_img_inv.images(), &mut next_img);
                cur_img.copy_from_slice(&next_img);
                let h_dom = project_dom(h_comb, self.dom_deg);
                acc_dom = h_dom.compose(&acc_dom);
            }
        }

        debug_assert!(cur_img
            .iter()
            .enumerate()
            .all(|(idx, &img)| img as usize == idx));
        debug_assert_eq!(self.apply(&acc_dom).as_ref(), Some(y));
        Some(acc_dom)
    }

    /// `[HBD §2.1.1, Ex. 2.1(c)]` Computes the full preimage subgroup
    /// $\phi^{-1}(H) = \{ g \in G : \phi(g) \in H \}$.
    ///
    /// When $H \le \operatorname{im}(\phi)$, lifts the generators of $H$ directly and combines
    /// them with $\ker(\phi)$ in polynomial time. Otherwise computes $\operatorname{im}(\phi) \cap H$
    /// first via [`subgroup_by_predicate`].
    pub fn preimage_subgroup(&self, sub_in_image: &PermGroup) -> Result<PermGroup, PermError> {
        if sub_in_image.degree() != self.img_deg {
            return Err(PermError::DegreeMismatch {
                expected: self.img_deg,
                actual: sub_in_image.degree(),
            });
        }
        let target = if sub_in_image.is_subgroup_of(&self.image()) {
            sub_in_image.clone()
        } else {
            subgroup_by_predicate(&self.image(), |x| sub_in_image.contains(x)).0
        };

        let mut gens = self.kernel().strong_generators();
        for h in target.generators() {
            let lifted = self
                .lift(h)
                .expect("element of target <= im(phi) must lift");
            if !lifted.is_identity() {
                gens.push(lifted);
            }
        }
        PermGroup::new(self.dom_deg, gens)
    }

    /// `[HBD §2.1.1]` Restricts $\phi$ to a subgroup $H \le G$.
    pub fn restrict_domain(&self, sub_in_domain: &PermGroup) -> Result<Self, PermError> {
        if sub_in_domain.degree() != self.dom_deg {
            return Err(PermError::DegreeMismatch {
                expected: self.dom_deg,
                actual: sub_in_domain.degree(),
            });
        }
        let mut pairs = Vec::with_capacity(sub_in_domain.generators().len());
        for gen in sub_in_domain.generators() {
            let Some(img) = self.apply(gen) else {
                return Err(PermError::InvalidHomomorphism);
            };
            pairs.push((gen.clone(), img));
        }
        Self::from_pairs(self.dom_deg, self.img_deg, &pairs)
    }

    /// `[HBD §2.1.1]` Composes $\phi : G \to \Sym(\Omega')$ followed by $\psi : H \to \Sym(\Omega'')$
    /// (requiring $\operatorname{im}(\phi) \le H$), returning $\psi \circ \phi : G \to \Sym(\Omega'')$.
    pub fn compose(&self, other: &Self) -> Result<Self, PermError> {
        if self.img_deg != other.dom_deg {
            return Err(PermError::DegreeMismatch {
                expected: self.img_deg,
                actual: other.dom_deg,
            });
        }
        let mut pairs = Vec::with_capacity(self.combined_gens.len());
        for comb in &self.combined_gens {
            let g = project_dom(comb, self.dom_deg);
            let mid = project_img(comb, self.dom_deg, self.img_deg);
            let Some(out) = other.apply(&mid) else {
                return Err(PermError::InvalidHomomorphism);
            };
            pairs.push((g, out));
        }
        Self::from_pairs(self.dom_deg, other.img_deg, &pairs)
    }

    /// `[HBD §6.1.1; Bab19 §10]` Computes the setwise stabilizer $G_T = \phi^{-1}(\operatorname{im}(\phi)_T)$
    /// in polynomial time when $\operatorname{im}(\phi) \ge \Alt(\Gamma)$ is a giant!
    ///
    /// Directly constructs explicit generators of $\Sym(\Gamma)_T \cap \operatorname{im}(\phi)$
    /// in $O(|\Gamma|)$ time and pulls back via [`Self::preimage_subgroup`], completely avoiding
    /// the $\binom{|\Gamma|}{|T|}$ index cost of predicate sifting.
    pub fn setwise_stabilizer_via_giant(&self, t_set: &[Point]) -> Result<PermGroup, PermError> {
        let img_group = self.image();
        if !is_giant(&img_group) {
            return Err(PermError::NotGiant);
        }

        let m = self.img_deg;
        let mut in_t = vec![false; m];
        for &pt in t_set {
            if (pt as usize) >= m {
                return Err(PermError::PointOutOfBounds {
                    point: pt,
                    degree: m,
                });
            }
            in_t[pt as usize] = true;
        }

        let t_points: Vec<Point> = (0..m).filter(|&i| in_t[i]).map(|i| i as Point).collect();
        let u_points: Vec<Point> = (0..m).filter(|&i| !in_t[i]).map(|i| i as Point).collect();

        let mut stab_gens = Vec::new();
        if is_symmetric(&img_group) {
            stab_gens.extend(sym_generators_on_subset(m, &t_points)?);
            stab_gens.extend(sym_generators_on_subset(m, &u_points)?);
        } else {
            // im(phi) == Alt(Gamma): stabilizer is (Sym(T) x Sym(U)) \cap Alt(Gamma).
            stab_gens.extend(alt_generators_on_subset(m, &t_points)?);
            stab_gens.extend(alt_generators_on_subset(m, &u_points)?);
            if t_points.len() >= 2 && u_points.len() >= 2 {
                let double_swap = Perm::from_cycles(
                    m,
                    &[
                        vec![t_points[0], t_points[1]],
                        vec![u_points[0], u_points[1]],
                    ],
                )?;
                debug_assert!(double_swap.is_even());
                stab_gens.push(double_swap);
            }
        }

        let img_stab = PermGroup::new(m, stab_gens)?;
        self.preimage_subgroup(&img_stab)
    }
}

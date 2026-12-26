// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §4.2, §6.1.1, l. 1836]` Alternating/symmetric generators on subsets and deterministic
//! giant recognition ($G \ge \Alt(\Omega)$).

use crate::group::PermGroup;
use crate::perm::Perm;
use crate::point::{PermError, Point};

/// Validates that `points` are in `0..degree` with no duplicates.
fn validate_distinct_subset(degree: usize, points: &[Point]) -> Result<(), PermError> {
    let mut seen = vec![false; degree];
    for &p in points {
        let idx = p as usize;
        if idx >= degree {
            return Err(PermError::PointOutOfBounds { point: p, degree });
        }
        if seen[idx] {
            return Err(PermError::InvalidSubset {
                reason: "duplicate point in subset",
            });
        }
        seen[idx] = true;
    }
    Ok(())
}

/// `[HBD §6.1.1, l. 1836]` Constructs the standard deterministic generating set (size $\le 2$)
/// for $\Alt(\text{points})$ embedded in $\Sym(\{0, \dots, \text{degree}-1\})$, fixing all points
/// outside `points`.
///
/// - $|S| \le 2$: empty generating set (trivial group).
/// - $|S| = 3$: single 3-cycle $(p_0\,p_1\,p_2)$.
/// - $|S| \ge 4$: $(p_0\,p_1\,p_2)$ together with the odd-length cycle
///   $(p_0\,p_1\,\dots\,p_{m-1})$ when $m$ is odd, or $(p_1\,p_2\,\dots\,p_{m-1})$ when $m$ is even.
pub fn alt_generators_on_subset(degree: usize, points: &[Point]) -> Result<Vec<Perm>, PermError> {
    if u32::try_from(degree).is_err() {
        return Err(PermError::DegreeOverflow { degree });
    }
    validate_distinct_subset(degree, points)?;

    let m = points.len();
    if m <= 2 {
        return Ok(Vec::new());
    }
    let three_cycle = Perm::from_cycles(degree, &[vec![points[0], points[1], points[2]]])?;
    if m == 3 {
        return Ok(vec![three_cycle]);
    }
    let start = usize::from(m % 2 == 0);
    let long_cycle = Perm::from_cycles(degree, &[points[start..].to_vec()])?;
    debug_assert!(three_cycle.is_even() && long_cycle.is_even());
    Ok(vec![three_cycle, long_cycle])
}

/// `[HBD §6.1.1]` Constructs the standard deterministic generating set (size $\le 2$)
/// for $\Sym(\text{points})$ embedded in $\Sym(\{0, \dots, \text{degree}-1\})$, fixing all points
/// outside `points`.
pub fn sym_generators_on_subset(degree: usize, points: &[Point]) -> Result<Vec<Perm>, PermError> {
    if u32::try_from(degree).is_err() {
        return Err(PermError::DegreeOverflow { degree });
    }
    validate_distinct_subset(degree, points)?;

    let m = points.len();
    if m <= 1 {
        return Ok(Vec::new());
    }
    let swap = Perm::transposition(degree, points[0], points[1])?;
    if m == 2 {
        return Ok(vec![swap]);
    }
    let long_cycle = Perm::from_cycles(degree, &[points.to_vec()])?;
    Ok(vec![swap, long_cycle])
}

/// `[HBD §6.1.1, l. 1836]` Tests whether `g` is a **giant**, i.e., $G \ge \Alt(\Omega)$.
///
/// For $m = |\Omega| \le 2$, $\Alt(m) = \{e\}$ so every subgroup is a giant.
/// For $m \ge 3$, checks transitivity first as a fast $O(|S| m)$ reject, then verifies
/// membership of the 2 canonical generators of $\Alt(m)$ via BSGS sifting.
#[must_use]
pub fn is_giant(g: &PermGroup) -> bool {
    let m = g.degree();
    if m <= 2 {
        return true;
    }
    if !g.is_transitive() {
        return false;
    }
    let all_points: Vec<Point> = (0..m).map(|i| i as Point).collect();
    let alt_gens = alt_generators_on_subset(m, &all_points)
        .expect("0..m is a valid distinct subset of degree m");
    alt_gens.iter().all(|a| g.contains(a))
}

/// `[HBD §6.1.1]` Tests whether `g` equals the full symmetric group $\Sym(\Omega)$.
#[must_use]
pub fn is_symmetric(g: &PermGroup) -> bool {
    let m = g.degree();
    if m <= 1 {
        return true;
    }
    is_giant(g) && g.generators().iter().any(|gen| !gen.is_even())
}

/// `[HBD §6.1.1]` Tests whether `g` contains the pointwise-fixing subgroup $\Alt(\text{subset})$.
pub fn contains_alt_on_subset(g: &PermGroup, subset: &[Point]) -> Result<bool, PermError> {
    let alt_gens = alt_generators_on_subset(g.degree(), subset)?;
    Ok(alt_gens.iter().all(|a| g.contains(a)))
}

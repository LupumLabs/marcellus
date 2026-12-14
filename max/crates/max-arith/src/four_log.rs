//! Exact replay of four-log identities, saturated planes and weighted minima.
//!
//! A nonzero minor certifies independence. Gcd one or an integral left
//! inverse certifies saturation. Minimality needs additional cost comparisons.

use crate::CertVerdict;
use crate::diophantine_reduce::{abs_i128_u128, gcd_u128};

/// Proposed decomposition `c = x*u + y*v` with no auxiliary rows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FourLogTerms<'a> {
    /// First exponent direction.
    pub u: &'a [i128; 4],
    /// Second exponent direction.
    pub v: &'a [i128; 4],
    /// Signed exponent of the first derived base.
    pub x: i128,
    /// Signed exponent of the second derived base.
    pub y: i128,
}

/// Proposed decomposition `c = x*u + y*v` and integral coordinate maps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FourLogWitness {
    /// First exponent direction.
    pub u: [i128; 4],
    /// Second exponent direction.
    pub v: [i128; 4],
    /// Must pair with `(u, v)` to give `(1, 0)`.
    pub dual_u: [i128; 4],
    /// Must pair with `(u, v)` to give `(0, 1)`.
    pub dual_v: [i128; 4],
    /// Signed exponent of the first derived base.
    pub x: i128,
    /// Signed exponent of the second derived base.
    pub y: i128,
}

/// Caller-supplied bounds for a two-log estimate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FourLogBudget {
    /// Independent upper bounds on the four original heights at a common scale.
    pub base_heights: [u128; 4],
    /// Inclusive cap on both absolute derived exponents.
    pub max_exponent: u128,
    /// Inclusive product cap at the square of the base-height scale.
    pub max_height_product: u128,
}

/// A rank-two identity and its checked budget. The span may have finite index.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedFourLogIdentity<'a> {
    relation: &'a [i128; 4],
    terms: FourLogTerms<'a>,
    budget: &'a FourLogBudget,
    u_height: u128,
    v_height: u128,
}

impl<'a> VerifiedFourLogIdentity<'a> {
    /// Original relation, reconstructed in all four coordinates.
    pub const fn relation(&self) -> &'a [i128; 4] {
        self.relation
    }

    /// Independent directions and coprime nonzero coordinates.
    pub const fn terms(&self) -> FourLogTerms<'a> {
        self.terms
    }

    /// The exact budget used for replay.
    pub const fn budget(&self) -> &'a FourLogBudget {
        self.budget
    }

    /// Weighted sums of absolute exponents for the derived bases.
    pub const fn height_bounds(&self) -> (u128, u128) {
        (self.u_height, self.v_height)
    }
}

/// A checked identity whose directions span their entire integral plane.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedFourLogPlane<'a> {
    identity: VerifiedFourLogIdentity<'a>,
}

impl<'a> VerifiedFourLogPlane<'a> {
    /// Identity checked on this basis.
    pub const fn identity(&self) -> VerifiedFourLogIdentity<'a> {
        self.identity
    }
}

/// A saturated basis attaining both successive weighted minima.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReducedFourLogPlane<'a> {
    plane: VerifiedFourLogPlane<'a>,
}

impl<'a> ReducedFourLogPlane<'a> {
    /// Saturated identity with height bounds equal to the two minima.
    pub const fn plane(&self) -> VerifiedFourLogPlane<'a> {
        self.plane
    }
}

/// A saturated descent with the supplied integral coordinate maps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedFourLogDescent<'a> {
    plane: VerifiedFourLogPlane<'a>,
    witness: &'a FourLogWitness,
}

impl<'a> VerifiedFourLogDescent<'a> {
    /// Original relation, reconstructed in all four coordinates.
    pub const fn relation(&self) -> &'a [i128; 4] {
        self.plane.identity.relation
    }

    /// Saturated basis, left inverse and coprime nonzero coordinates.
    pub const fn witness(&self) -> &'a FourLogWitness {
        self.witness
    }

    /// The budget against which this witness was checked.
    pub const fn budget(&self) -> &'a FourLogBudget {
        self.plane.identity.budget
    }

    /// Weighted sums of absolute exponents for the two derived bases.
    pub const fn height_bounds(&self) -> (u128, u128) {
        self.plane.identity.height_bounds()
    }

    /// Reuse the checked plane for weighted reduction.
    pub const fn plane(&self) -> VerifiedFourLogPlane<'a> {
        self.plane
    }
}

const fn pair(x: i128, u: i128, y: i128, v: i128) -> Option<i128> {
    let Some(a) = x.checked_mul(u) else {
        return None;
    };
    let Some(b) = y.checked_mul(v) else {
        return None;
    };
    a.checked_add(b)
}

const fn dot(a: &[i128; 4], b: &[i128; 4]) -> Option<i128> {
    let Some(lo) = pair(a[0], b[0], a[1], b[1]) else {
        return None;
    };
    let Some(hi) = pair(a[2], b[2], a[3], b[3]) else {
        return None;
    };
    lo.checked_add(hi)
}

const fn height_pair(x: i128, h: u128, y: i128, k: u128) -> Option<u128> {
    let Some(a) = abs_i128_u128(x).checked_mul(h) else {
        return None;
    };
    let Some(b) = abs_i128_u128(y).checked_mul(k) else {
        return None;
    };
    a.checked_add(b)
}

const fn height(a: &[i128; 4], h: &[u128; 4]) -> Option<u128> {
    let Some(lo) = height_pair(a[0], h[0], a[1], h[1]) else {
        return None;
    };
    let Some(hi) = height_pair(a[2], h[2], a[3], h[3]) else {
        return None;
    };
    lo.checked_add(hi)
}

// Fixed arity keeps the early exits explicit in the extracted program.
const fn reconstructs(w: FourLogTerms<'_>, c: &[i128; 4]) -> Option<bool> {
    let Some(c0) = pair(w.x, w.u[0], w.y, w.v[0]) else {
        return None;
    };
    if c0 != c[0] {
        return Some(false);
    }
    let Some(c1) = pair(w.x, w.u[1], w.y, w.v[1]) else {
        return None;
    };
    if c1 != c[1] {
        return Some(false);
    }
    let Some(c2) = pair(w.x, w.u[2], w.y, w.v[2]) else {
        return None;
    };
    if c2 != c[2] {
        return Some(false);
    }
    let Some(c3) = pair(w.x, w.u[3], w.y, w.v[3]) else {
        return None;
    };
    Some(c3 == c[3])
}

const fn minor(w: FourLogTerms<'_>, i: usize, j: usize) -> Option<u128> {
    let Some(a) = w.u[i].checked_mul(w.v[j]) else {
        return None;
    };
    let Some(b) = w.u[j].checked_mul(w.v[i]) else {
        return None;
    };
    let Some(d) = a.checked_sub(b) else {
        return None;
    };
    Some(abs_i128_u128(d))
}

const fn primitive_minors(w: FourLogTerms<'_>) -> Option<bool> {
    let Some(d01) = minor(w, 0, 1) else {
        return None;
    };
    let Some(d02) = minor(w, 0, 2) else {
        return None;
    };
    let Some(d03) = minor(w, 0, 3) else {
        return None;
    };
    let Some(d12) = minor(w, 1, 2) else {
        return None;
    };
    let Some(d13) = minor(w, 1, 3) else {
        return None;
    };
    let Some(d23) = minor(w, 2, 3) else {
        return None;
    };
    let first = gcd_u128(gcd_u128(d01, d02), d03);
    let last = gcd_u128(gcd_u128(d12, d13), d23);
    Some(gcd_u128(first, last) == 1)
}

const fn left_inverse(w: FourLogTerms<'_>, a: &[i128; 4], b: &[i128; 4]) -> Option<bool> {
    let Some(uu) = dot(a, w.u) else {
        return None;
    };
    let Some(uv) = dot(a, w.v) else {
        return None;
    };
    let Some(vu) = dot(b, w.u) else {
        return None;
    };
    let Some(vv) = dot(b, w.v) else {
        return None;
    };
    Some(uu == 1 && uv == 0 && vu == 0 && vv == 1)
}

enum Evidence<'a> {
    Pivot(usize, usize),
    Minors,
    Dual(&'a [i128; 4], &'a [i128; 4]),
}

const fn check_rank(w: FourLogTerms<'_>, evidence: Evidence<'_>) -> Option<bool> {
    match evidence {
        Evidence::Pivot(i, j) => {
            if i >= j || j >= 4 {
                return Some(false);
            }
            match minor(w, i, j) {
                Some(d) => Some(d != 0),
                None => None,
            }
        }
        Evidence::Minors => primitive_minors(w),
        Evidence::Dual(a, b) => left_inverse(w, a, b),
    }
}

const fn check<'a>(
    relation: &'a [i128; 4],
    w: FourLogTerms<'a>,
    budget: &'a FourLogBudget,
    evidence: Evidence<'_>,
) -> CertVerdict<VerifiedFourLogIdentity<'a>> {
    let x = abs_i128_u128(w.x);
    let y = abs_i128_u128(w.y);
    if x == 0 || y == 0 || x > budget.max_exponent || y > budget.max_exponent {
        return CertVerdict::Reject;
    }
    if gcd_u128(x, y) != 1 {
        return CertVerdict::Reject;
    }

    match reconstructs(w, relation) {
        Some(true) => {}
        Some(false) => return CertVerdict::Reject,
        None => return CertVerdict::Overflow,
    }

    match check_rank(w, evidence) {
        Some(true) => {}
        Some(false) => return CertVerdict::Reject,
        None => return CertVerdict::Overflow,
    }

    let Some(u_height) = height(w.u, &budget.base_heights) else {
        return CertVerdict::Overflow;
    };
    let Some(v_height) = height(w.v, &budget.base_heights) else {
        return CertVerdict::Overflow;
    };
    let Some(product) = u_height.checked_mul(v_height) else {
        return CertVerdict::Overflow;
    };
    if product > budget.max_height_product {
        return CertVerdict::Reject;
    }
    CertVerdict::Accept(VerifiedFourLogIdentity {
        relation,
        terms: w,
        budget,
        u_height,
        v_height,
    })
}

/// Check one independent decomposition using a nonzero minor at `i < j < 4`.
///
/// Checks coprime nonzero exponents, reconstruction and both inclusive caps.
/// Neither saturation nor ambient primitivity follows from this check.
#[must_use]
pub const fn verify_four_log_identity<'a>(
    relation: &'a [i128; 4],
    terms: FourLogTerms<'a>,
    budget: &'a FourLogBudget,
    i: usize,
    j: usize,
) -> CertVerdict<VerifiedFourLogIdentity<'a>> {
    check(relation, terms, budget, Evidence::Pivot(i, j))
}

/// Check a primitive descent by the gcd of all six signed minors.
///
/// Every product and difference must fit `i128`, even after an earlier unit
/// minor. A supplied left inverse can cover different intermediate ranges.
#[must_use]
pub const fn verify_four_log_plane<'a>(
    relation: &'a [i128; 4],
    terms: FourLogTerms<'a>,
    budget: &'a FourLogBudget,
) -> CertVerdict<VerifiedFourLogPlane<'a>> {
    match check(relation, terms, budget, Evidence::Minors) {
        CertVerdict::Accept(identity) => CertVerdict::Accept(VerifiedFourLogPlane { identity }),
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

/// Checks a primitive two-log descent without taking roots or dividing by a pivot.
///
/// Rejects zero coordinates (the one-log case), common factors, reconstruction
/// or left-inverse failures and exceeded caps. Any unrepresentable intermediate
/// returns `Overflow`, even if later cancellation could have brought it into range.
/// Height conclusions require independent bounds on the original nonzero bases.
/// This certifies the plane spanned by the witness. Membership in a particular
/// projection kernel and minimality of the directions are separate obligations.
#[must_use]
pub const fn verify_four_log_descent<'a>(
    relation: &'a [i128; 4],
    w: &'a FourLogWitness,
    budget: &'a FourLogBudget,
) -> CertVerdict<VerifiedFourLogDescent<'a>> {
    let terms = FourLogTerms {
        u: &w.u,
        v: &w.v,
        x: w.x,
        y: w.y,
    };
    match check(
        relation,
        terms,
        budget,
        Evidence::Dual(&w.dual_u, &w.dual_v),
    ) {
        CertVerdict::Accept(identity) => CertVerdict::Accept(VerifiedFourLogDescent {
            plane: VerifiedFourLogPlane { identity },
            witness: w,
        }),
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

const fn neighbor(w: FourLogTerms<'_>, h: &[u128; 4], sign: i128) -> Option<u128> {
    let Some(a) = pair(1, w.u[0], sign, w.v[0]) else {
        return None;
    };
    let Some(b) = pair(1, w.u[1], sign, w.v[1]) else {
        return None;
    };
    let Some(c) = pair(1, w.u[2], sign, w.v[2]) else {
        return None;
    };
    let Some(d) = pair(1, w.u[3], sign, w.v[3]) else {
        return None;
    };
    height(&[a, b, c, d], h)
}

/// Certify successive minima for the positive weighted absolute-value norm.
///
/// Requires `C(u) <= C(v) <= min(C(u+v), C(u-v))` at the checked weights.
/// The two neighbors use checked signed arithmetic, including negation.
/// This does not optimize the full logarithmic objective.
#[must_use]
pub const fn verify_four_log_reduction(
    plane: VerifiedFourLogPlane<'_>,
) -> CertVerdict<ReducedFourLogPlane<'_>> {
    let id = plane.identity;
    let h = &id.budget.base_heights;
    if h[0] == 0 || h[1] == 0 || h[2] == 0 || h[3] == 0 || id.u_height > id.v_height {
        return CertVerdict::Reject;
    }
    let Some(plus) = neighbor(id.terms, h, 1) else {
        return CertVerdict::Overflow;
    };
    let Some(minus) = neighbor(id.terms, h, -1) else {
        return CertVerdict::Overflow;
    };
    if id.v_height > plus || id.v_height > minus {
        return CertVerdict::Reject;
    }
    CertVerdict::Accept(ReducedFourLogPlane { plane })
}

#[cfg(test)]
mod tests {
    use super::*;
    use CertVerdict::{Accept, Overflow, Reject};

    // Nonzero coordinate minors are 4, 6, 6 and 9. No pivot is unimodular.
    const BASIS: FourLogWitness = FourLogWitness {
        u: [2, 3, 0, 0],
        v: [0, 0, 2, 3],
        dual_u: [-1, 1, 0, 0],
        dual_v: [0, 0, -1, 1],
        x: -2,
        y: 3,
    };
    const RELATION: [i128; 4] = [-4, -6, 6, 9];
    const BUDGET: FourLogBudget = FourLogBudget {
        base_heights: [2, 3, 5, 7],
        max_exponent: 3,
        max_height_product: 403,
    };

    #[test]
    fn saturated_without_a_unit_minor_at_both_caps() {
        let Accept(proof) = verify_four_log_descent(&RELATION, &BASIS, &BUDGET) else {
            panic!("valid integral left inverse");
        };
        assert_eq!(proof.relation(), &RELATION);
        assert_eq!(proof.witness(), &BASIS);
        assert_eq!(proof.budget(), &BUDGET);
        assert_eq!(proof.height_bounds(), (13, 31));
        for budget in [
            FourLogBudget {
                max_height_product: 402,
                ..BUDGET
            },
            FourLogBudget {
                max_exponent: 2,
                ..BUDGET
            },
        ] {
            assert_eq!(verify_four_log_descent(&RELATION, &BASIS, &budget), Reject);
        }
    }

    #[test]
    fn every_coordinate_and_both_dual_rows_are_bound() {
        for i in 0..4 {
            let mut relation = RELATION;
            relation[i] += 1;
            assert_eq!(verify_four_log_descent(&relation, &BASIS, &BUDGET), Reject);
            let mut w = BASIS;
            w.dual_u[i] += 1;
            assert_eq!(verify_four_log_descent(&RELATION, &w, &BUDGET), Reject);
            let mut w = BASIS;
            w.dual_v[i] -= 1;
            assert_eq!(verify_four_log_descent(&RELATION, &w, &BUDGET), Reject);
        }
    }

    #[test]
    fn exact_reconstruction_alone_is_insufficient() {
        for (w, relation) in [
            (FourLogWitness { x: 0, ..BASIS }, [0, 0, 6, 9]),
            (FourLogWitness { y: 0, ..BASIS }, [-4, -6, 0, 0]),
            (FourLogWitness { y: 2, ..BASIS }, [-4, -6, 4, 6]),
            (
                FourLogWitness {
                    v: BASIS.u,
                    ..BASIS
                },
                [2, 3, 0, 0],
            ),
            (
                FourLogWitness {
                    u: [2, 0, 0, 0],
                    ..BASIS
                },
                [-4, 0, 6, 9],
            ),
        ] {
            assert_eq!(verify_four_log_descent(&relation, &w, &BUDGET), Reject);
        }
    }

    #[test]
    fn bounded_arithmetic_is_distinct_from_refutation() {
        let mut w = BASIS;
        w.x = i128::MIN;
        assert_eq!(verify_four_log_descent(&RELATION, &w, &BUDGET), Reject);
        let mut budget = FourLogBudget {
            max_exponent: 1 << 127,
            ..BUDGET
        };
        assert_eq!(verify_four_log_descent(&RELATION, &w, &budget), Overflow);
        w = BASIS;
        w.dual_u[0] = i128::MAX;
        assert_eq!(verify_four_log_descent(&RELATION, &w, &budget), Overflow);
        for h in [u128::MAX, u128::MAX / 4] {
            budget.base_heights[0] = h;
            assert_eq!(
                verify_four_log_descent(&RELATION, &BASIS, &budget),
                Overflow
            );
        }
    }

    #[test]
    fn signed_graph_planes_match_exact_weighted_costs() {
        for a in -6i128..=6 {
            for b in -6i128..=6 {
                let w = FourLogWitness {
                    u: [1, 0, a, b],
                    v: [0, 1, b, -a],
                    dual_u: [1, 0, 0, 0],
                    dual_v: [0, 1, 0, 0],
                    ..BASIS
                };
                let c = [-2, 3, 3 * b - 2 * a, -2 * b - 3 * a];
                let hu = 2 + 5 * a.unsigned_abs() + 7 * b.unsigned_abs();
                let hv = 3 + 5 * b.unsigned_abs() + 7 * a.unsigned_abs();
                let mut budget = FourLogBudget {
                    max_height_product: hu * hv,
                    ..BUDGET
                };
                let Accept(proof) = verify_four_log_descent(&c, &w, &budget) else {
                    panic!("graph plane {a}, {b}");
                };
                assert_eq!(proof.height_bounds(), (hu, hv));
                budget.max_height_product -= 1;
                assert_eq!(verify_four_log_descent(&c, &w, &budget), Reject);
            }
        }
    }

    fn terms(w: &FourLogWitness) -> FourLogTerms<'_> {
        FourLogTerms {
            u: &w.u,
            v: &w.v,
            x: w.x,
            y: w.y,
        }
    }

    const UNIT: FourLogBudget = FourLogBudget {
        base_heights: [1; 4],
        max_exponent: 1,
        max_height_product: u128::MAX,
    };

    #[test]
    fn primitive_relation_and_primitive_columns_can_have_index_two() {
        let w = FourLogTerms {
            u: &[1, 0, 0, 0],
            v: &[1, 2, 0, 0],
            x: 1,
            y: 2,
        };
        let c = [3, 4, 0, 0];
        let budget = FourLogBudget {
            max_height_product: 16,
            ..BUDGET
        };
        let Accept(id) = verify_four_log_identity(&c, w, &budget, 0, 1) else {
            panic!("the minor is two");
        };
        assert_eq!(id.relation(), &c);
        assert_eq!(id.terms(), w);
        assert_eq!(id.budget(), &budget);
        assert_eq!(id.height_bounds(), (2, 8));
        assert_eq!(verify_four_log_plane(&c, w, &budget), Reject);
        for (i, j) in [(0, 2), (1, 0), (2, 2), (0, 4), (4, usize::MAX)] {
            assert_eq!(verify_four_log_identity(&c, w, &budget, i, j), Reject);
        }
    }

    #[test]
    fn gcd_and_dual_replay_have_different_word_limits() {
        let n = (1i128 << 43) + 1;
        let a = [(2 - n * n + n) / 2, (1 - n * n) / 2, n * (n - 1) / 2, 0];
        let w = FourLogWitness {
            u: [n, 2 - n, 1, 0],
            v: [0, n, n + 1, 0],
            x: 1,
            y: 1,
            dual_u: a,
            dual_v: [a[0] - 1, a[1] - 1, a[2] + 1, 0],
        };
        let c = [n, 2, n + 2, 0];
        assert_eq!(verify_four_log_descent(&c, &w, &UNIT), Overflow);
        let Accept(plane) = verify_four_log_plane(&c, terms(&w), &UNIT) else {
            panic!("small minors admit exact replay");
        };
        assert_eq!(
            plane.identity().height_bounds(),
            ((2 * n - 1) as u128, (2 * n + 1) as u128)
        );

        let n = i128::MAX.isqrt() + 1;
        let w = FourLogWitness {
            u: [n, 1, 0, 0],
            v: [0, 0, n, 1],
            x: 1,
            y: 1,
            dual_u: [0, 1, 0, 0],
            dual_v: [0, 0, 0, 1],
        };
        let c = [n, 1, n, 1];
        assert_eq!(verify_four_log_plane(&c, terms(&w), &UNIT), Overflow);
        let Accept(dual) = verify_four_log_descent(&c, &w, &UNIT) else {
            panic!("coordinate rows suffice");
        };
        assert_eq!(
            verify_four_log_identity(&c, terms(&w), &UNIT, 1, 3),
            Accept(dual.plane().identity())
        );
        assert!(matches!(verify_four_log_reduction(dual.plane()), Accept(_)));
    }

    #[test]
    fn saturation_does_not_imply_weighted_reduction() {
        for v in [[1, 1, 0, 0], [-1, 1, 0, 0], [0, 1, 0, 0]] {
            let w = FourLogTerms {
                u: &[1, 0, 0, 0],
                v: &v,
                x: 1,
                y: 1,
            };
            let c = [1 + v[0], 1, 0, 0];
            let Accept(plane) = verify_four_log_plane(&c, w, &UNIT) else {
                panic!("unimodular shear");
            };
            if v[0] == 0 {
                let Accept(reduced) = verify_four_log_reduction(plane) else {
                    panic!("coordinate basis is reduced");
                };
                assert_eq!(reduced.plane(), plane);
            } else {
                assert_eq!(verify_four_log_reduction(plane), Reject);
            }
            for i in 0..4 {
                let mut budget = UNIT;
                budget.base_heights[i] = 0;
                let Accept(plane) = verify_four_log_plane(&c, w, &budget) else {
                    panic!("height bounds allow zero weights");
                };
                assert_eq!(verify_four_log_reduction(plane), Reject);
            }
        }
        let w = FourLogTerms {
            u: &[1, 0, 0, 0],
            v: &[i128::MAX, 1, 0, 0],
            x: -1,
            y: 1,
        };
        let c = [i128::MAX - 1, 1, 0, 0];
        let Accept(plane) = verify_four_log_plane(&c, w, &UNIT) else {
            panic!("reconstruction is in range");
        };
        assert_eq!(verify_four_log_reduction(plane), Overflow);
    }

    #[test]
    fn ternary_columns_match_independent_dual_search_and_short_combinations() {
        let rows: [[i128; 4]; 81] = core::array::from_fn(|mut i| {
            core::array::from_fn(|_| {
                let entry = (i % 3) as i128 - 1;
                i /= 3;
                entry
            })
        });
        let dot = |a: &[i128; 4], b: &[i128; 4]| (0..4).map(|i| a[i] * b[i]).sum::<i128>();
        let mut saturated = 0;
        for u in &rows {
            for v in &rows {
                let w = FourLogTerms { u, v, x: 1, y: 1 };
                let c = core::array::from_fn(|i| u[i] + v[i]);
                let dual = |x, y| rows.iter().any(|a| dot(a, u) == x && dot(a, v) == y);
                let result = verify_four_log_plane(&c, w, &BUDGET);
                if !dual(1, 0) || !dual(0, 1) {
                    assert_eq!(result, Reject, "{w:?}");
                    continue;
                }
                saturated += 1;
                let Accept(plane) = result else {
                    panic!("missing {w:?}")
                };
                let cost = |x: i128, y: i128| {
                    (0..4)
                        .map(|i| (x * u[i] + y * v[i]).unsigned_abs() * BUDGET.base_heights[i])
                        .sum::<u128>()
                };
                let reduced = cost(1, 0) <= cost(0, 1)
                    && (-4..=4).all(|x| (1..=4).all(|y| cost(x, y) >= cost(0, 1)));
                assert_eq!(
                    matches!(verify_four_log_reduction(plane), Accept(_)),
                    reduced,
                    "{w:?}"
                );
            }
        }
        assert_eq!(saturated, 5776);
    }
}

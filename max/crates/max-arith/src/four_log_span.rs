//! Bind a saturated four-log certificate to a pair of rational spanning directions.

use crate::CertVerdict;
use crate::four_log::VerifiedFourLogPlane;
use crate::wide_uint::S384;

/// A certified basis for all integral points in the rational span of the inputs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedFourLogSpan<'a> {
    plane: VerifiedFourLogPlane<'a>,
    first: &'a [i128; 4],
    second: &'a [i128; 4],
}

impl<'a> VerifiedFourLogSpan<'a> {
    /// The checked basis, relation and budget.
    pub const fn plane(&self) -> VerifiedFourLogPlane<'a> {
        self.plane
    }

    /// Original spanning directions, which can generate a proper sublattice.
    pub const fn generators(&self) -> (&'a [i128; 4], &'a [i128; 4]) {
        (self.first, self.second)
    }
}

const fn minor(p: &[i128; 4], q: &[i128; 4], i: usize, j: usize) -> Option<S384> {
    let Some(a) = S384::from_i128(p[i]).checked_mul(S384::from_i128(q[j])) else {
        return None;
    };
    let Some(b) = S384::from_i128(p[j]).checked_mul(S384::from_i128(q[i])) else {
        return None;
    };
    a.checked_sub(b)
}

// A signed minor has magnitude at most 2^255. Three products with i128
// entries sum to at most 3 * 2^382, within the 384-bit magnitude.
const fn vanishes(a: S384, b: S384, c: S384, x: i128, y: i128, z: i128) -> Option<bool> {
    let Some(ax) = a.checked_mul(S384::from_i128(x)) else {
        return None;
    };
    let Some(by) = b.checked_mul(S384::from_i128(y)) else {
        return None;
    };
    let Some(cz) = c.checked_mul(S384::from_i128(z)) else {
        return None;
    };
    let Some(partial) = ax.checked_add(by) else {
        return None;
    };
    let Some(total) = partial.checked_add(cz) else {
        return None;
    };
    Some(total.mag().is_zero())
}

const fn contains_basis(
    first: &[i128; 4],
    second: &[i128; 4],
    i: usize,
    j: usize,
    pivot: S384,
    u: &[i128; 4],
    v: &[i128; 4],
) -> Option<bool> {
    let mut k = 0;
    while k < 4 {
        if k != i && k != j {
            let Some(b) = minor(first, second, j, k) else {
                return None;
            };
            let Some(c) = minor(first, second, k, i) else {
                return None;
            };
            let Some(left) = vanishes(pivot, b, c, u[k], u[i], u[j]) else {
                return None;
            };
            let Some(right) = vanishes(pivot, b, c, v[k], v[i], v[j]) else {
                return None;
            };
            if !left || !right {
                return Some(false);
            }
        }
        k += 1;
    }
    Some(true)
}

/// Verify that a saturated basis belongs to the intended rational plane.
///
/// Clear each input direction's denominators independently. Choose any
/// nonzero minor of the inputs at `i < j < 4`. A bad pivot rejects only
/// this replay. Neither a unit minor nor a saturated input pair is required.
/// The original plane certificate retains its own word and budget checks.
#[must_use]
pub const fn verify_four_log_span<'a>(
    plane: VerifiedFourLogPlane<'a>,
    first: &'a [i128; 4],
    second: &'a [i128; 4],
    i: usize,
    j: usize,
) -> CertVerdict<VerifiedFourLogSpan<'a>> {
    if i >= j || j >= 4 {
        return CertVerdict::Reject;
    }
    let Some(pivot) = minor(first, second, i, j) else {
        return CertVerdict::Overflow;
    };
    if pivot.mag().is_zero() {
        return CertVerdict::Reject;
    }
    let terms = plane.identity().terms();
    match contains_basis(first, second, i, j, pivot, terms.u, terms.v) {
        None => CertVerdict::Overflow,
        Some(false) => CertVerdict::Reject,
        Some(true) => CertVerdict::Accept(VerifiedFourLogSpan {
            plane,
            first,
            second,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        FourLogBudget, FourLogTerms, FourLogWitness, verify_four_log_descent, verify_four_log_plane,
    };
    use CertVerdict::{Accept, Reject};

    const BUDGET: FourLogBudget = FourLogBudget {
        base_heights: [2, 3, 5, 7],
        max_exponent: 3,
        max_height_product: 403,
    };

    fn plane() -> VerifiedFourLogPlane<'static> {
        let terms = FourLogTerms {
            u: &[2, 3, 0, 0],
            v: &[0, 0, 2, 3],
            x: -2,
            y: 3,
        };
        let Accept(plane) = verify_four_log_plane(&[-4, -6, 6, 9], terms, &BUDGET) else {
            panic!("expected saturated basis");
        };
        plane
    }

    #[test]
    fn index_six_inputs_without_a_unit_minor() {
        let first = [4, 6, 0, 0];
        let second = [2, 3, 6, 9];
        let basis = plane();
        for (p, q) in [(&first, &second), (&second, &first)] {
            for i in 0..2 {
                for j in 2..4 {
                    let Accept(span) = verify_four_log_span(basis, p, q, i, j) else {
                        panic!("valid pivot {i} {j}");
                    };
                    assert_eq!(span.plane(), basis);
                    assert_eq!(span.generators(), (p, q));
                }
            }
        }
        for (i, j) in [(0, 1), (2, 3), (2, 0), (2, 2), (1, 4), (0, usize::MAX)] {
            assert_eq!(verify_four_log_span(basis, &first, &second, i, j), Reject);
        }
    }

    #[test]
    fn a_shared_relation_does_not_identify_the_plane() {
        let basis = plane();
        let c = basis.identity().relation();
        assert_eq!(verify_four_log_span(basis, c, c, 0, 2), Reject);
        for other in [[1, 0, 0, 0], [0, 0, 1, 0]] {
            assert_eq!(verify_four_log_span(basis, c, &other, 0, 2), Reject);
        }
    }

    #[test]
    fn wide_pivots_and_cancellation_after_dual_replay() {
        let n = i128::MAX;
        let w = FourLogWitness {
            u: [1, 0, n, n],
            v: [0, 1, n, 0],
            dual_u: [1, 0, 0, 0],
            dual_v: [0, 1, 0, 0],
            x: 1,
            y: -1,
        };
        let budget = FourLogBudget {
            base_heights: [1, 1, 0, 0],
            ..BUDGET
        };
        let relation = [1, -1, 0, n];
        let Accept(descent) = verify_four_log_descent(&relation, &w, &budget) else {
            panic!("expected coordinate duals");
        };
        let basis = descent.plane();
        assert!(matches!(
            verify_four_log_span(basis, &w.u, &w.v, 2, 3),
            Accept(_)
        ));
        let p = [i128::MIN, n, n, n];
        let q = [n, n, i128::MIN, n];
        assert_eq!(verify_four_log_span(basis, &p, &q, 0, 1), Reject);
    }

    #[test]
    fn all_ternary_generators_and_pivots_match_coordinate_membership() {
        let terms = FourLogTerms {
            u: &[1, 0, 0, 0],
            v: &[0, 1, 0, 0],
            x: 1,
            y: 1,
        };
        let Accept(basis) = verify_four_log_plane(&[1, 1, 0, 0], terms, &BUDGET) else {
            panic!("coordinate basis");
        };
        let vectors: [[i128; 4]; 81] = core::array::from_fn(|mut n| {
            core::array::from_fn(|_| {
                let v = (n % 3) as i128 - 1;
                n /= 3;
                v
            })
        });
        for p in &vectors {
            for q in &vectors {
                for i in 0..4 {
                    for j in i + 1..4 {
                        let expected = i == 0
                            && j == 1
                            && p[2..] == [0, 0]
                            && q[2..] == [0, 0]
                            && p[0] * q[1] != p[1] * q[0];
                        match verify_four_log_span(basis, p, q, i, j) {
                            Accept(_) => assert!(expected),
                            Reject => assert!(!expected),
                            CertVerdict::Overflow => panic!("small determinant overflow"),
                        }
                    }
                }
            }
        }
    }
}

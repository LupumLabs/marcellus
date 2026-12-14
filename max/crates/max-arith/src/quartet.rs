//! Exact moment cancellation for four weighted profile values.

/// One term of the moment sum, with signed integer weight and profile value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct QuartetTerm {
    /// Coefficient multiplying each power of the profile.
    pub weight: i64,
    /// Equal values belong to the same group.
    pub profile: i64,
}

impl QuartetTerm {
    fn contribution(self, profile: i64) -> i128 {
        if self.profile == profile {
            i128::from(self.weight)
        } else {
            0
        }
    }
}

/// Reason a quartet failed the nonzero-weight moment test.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QuartetError {
    /// A missing term would allow a singleton group.
    ZeroWeight,
    /// At least one group has nonzero total weight.
    Unbalanced,
}

fn balanced(a: QuartetTerm, b: QuartetTerm, c: QuartetTerm, d: QuartetTerm, profile: i64) -> bool {
    // Four widened contributions have total magnitude at most 2^65.
    a.contribution(profile)
        + b.contribution(profile)
        + c.contribution(profile)
        + d.contribution(profile)
        == 0
}

/// Check nonzero weights and vanishing moments of degrees zero through three.
///
/// Grouping by profile gives a Vandermonde system of order at most four.
/// Each group must cancel separately, so no powers need to fit a machine word.
/// A constant profile is allowed. Otherwise each of two groups is a pair
/// with opposite weights. This test makes no assertion of an equilibrium.
pub fn verify_quartet(
    a: QuartetTerm,
    b: QuartetTerm,
    c: QuartetTerm,
    d: QuartetTerm,
) -> Result<(), QuartetError> {
    if a.weight == 0 || b.weight == 0 || c.weight == 0 || d.weight == 0 {
        return Err(QuartetError::ZeroWeight);
    }
    if !balanced(a, b, c, d, a.profile)
        || !balanced(a, b, c, d, b.profile)
        || !balanced(a, b, c, d, c.profile)
        || !balanced(a, b, c, d, d.profile)
    {
        return Err(QuartetError::Unbalanced);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{QuartetError, QuartetTerm, verify_quartet};

    const fn term(weight: i64, profile: i64) -> QuartetTerm {
        QuartetTerm { weight, profile }
    }

    #[test]
    fn cubic_separates_a_third_difference() {
        assert_eq!(
            verify_quartet(term(-1, 0), term(3, 1), term(-3, 2), term(1, 3)),
            Err(QuartetError::Unbalanced)
        );
    }

    #[test]
    fn full_width_and_constant_profiles() {
        let lo = i64::MIN;
        let hi = i64::MAX;
        let a = term(hi, lo);
        let b = term(hi, hi);
        assert_eq!(verify_quartet(a, b, term(-hi, lo), term(-hi, hi)), Ok(()));
        assert_eq!(verify_quartet(a, a, term(lo, lo), term(1 - hi, lo)), Ok(()));
        assert_eq!(verify_quartet(a, a, a, a), Err(QuartetError::Unbalanced));
        assert_eq!(
            verify_quartet(a, b, term(-hi, lo), term(0, hi)),
            Err(QuartetError::ZeroWeight)
        );
    }

    #[test]
    fn compare_with_direct_moments_on_small_quartets() {
        let terms = [-2, -1, 0, 1, 2].map(|weight| [-1, 0, 1, 2].map(|x| term(weight, x)));
        let choices = || terms.iter().flatten().copied();
        for a in choices() {
            for b in choices() {
                for c in choices() {
                    for d in choices() {
                        let rows = [a, b, c, d];
                        let expected = if rows.iter().any(|t| t.weight == 0) {
                            Err(QuartetError::ZeroWeight)
                        } else if (0..4).all(|m| {
                            rows.iter()
                                .map(|t| t.weight * t.profile.pow(m))
                                .sum::<i64>()
                                == 0
                        }) {
                            Ok(())
                        } else {
                            Err(QuartetError::Unbalanced)
                        };
                        assert_eq!(verify_quartet(a, b, c, d), expected, "{rows:?}");
                    }
                }
            }
        }
    }
}

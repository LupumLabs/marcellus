//! Exact local lower bounds for the rank-one pencil.

mod kernel;

pub use kernel::{ExclusionError, verify_exclusion};

impl core::fmt::Display for ExclusionError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidRatio => "ratio ceiling must be 1000 to 1399 thousandths",
            Self::Inconclusive => "local lower bound does not exceed the cost cap",
        })
    }
}

impl std::error::Error for ExclusionError {}

#[cfg(test)]
mod tests {
    use super::*;
    use ExclusionError::{Inconclusive, InvalidRatio};

    #[test]
    fn archived_cell_excludes_201_but_does_not_decide_202() {
        assert_eq!(verify_exclusion(1030, 200), Ok(()));
        assert_eq!(verify_exclusion(1030, 201), Ok(()));
        assert_eq!(verify_exclusion(1030, 202), Err(Inconclusive));
        assert_eq!(verify_exclusion(1040, 201), Err(Inconclusive));
    }

    #[test]
    fn every_ratio_ceiling_straddles_the_exact_dual_bound() {
        for r in 0..=u16::MAX {
            if !(1000..1400).contains(&r) {
                assert_eq!(verify_exclusion(r, 0), Err(InvalidRatio));
                continue;
            }
            // Reconstruct the unsimplified Young bound from the four residuals.
            let h_sq = [3928_u128, 3003, 2928, 169]
                .map(|x| x * x)
                .iter()
                .sum::<u128>();
            let denominator = 375 * 225 * 2500 + h_sq;
            let ratio = u128::from(r);
            let numerator = (407 - 48) * 900 * 2500 * 32 * ratio * (7000 - 5 * ratio);
            let last = u16::try_from((numerator - 1) / (denominator * 1_000_000)).unwrap();
            assert_eq!(verify_exclusion(r, last), Ok(()));
            assert_eq!(verify_exclusion(r, last + 1), Err(Inconclusive));
            assert_eq!(verify_exclusion(r, u16::MAX), Err(Inconclusive));
        }
    }
}

//! Exact replay of the Gram residual at the collision centers.

use super::wide_witness::gram;
use core::fmt;

pub use gram::{GramError, GramFactor};

impl fmt::Display for GramError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ArithmeticLimit => {
                f.write_str("exact Gram arithmetic exceeded its limb capacity")
            }
            Self::Residual => f.write_str("Gram residual exceeded its entrywise tolerance"),
        }
    }
}

impl std::error::Error for GramError {}

/// Check the entrywise residual for the given factor at the fixed centers.
///
/// The factor entries are signed numerators over 1,000,000. The checker derives
/// the Jacobian `J` and half-Hessian `M` from the coordinate and physical
/// weight centers and checks `|M + 20 JᵀJ − GᵀG − (17/4) I| ≤ 1/1000` in all
/// 49 entries with exact arithmetic. An out-of-tolerance entry returns
/// [`GramError::Residual`]. A failure of checked arithmetic returns
/// [`GramError::ArithmeticLimit`].
pub fn verify_factor(factor: GramFactor) -> Result<(), GramError> {
    gram::verify_factor(factor)
}

#[cfg(test)]
mod tests {
    use super::*;

    const ARCHIVED_FACTOR: GramFactor = [
        [
            39_502_171,
            -20_190_875,
            1_320_997,
            783_267,
            3_550_156,
            417_742,
            -3_378_840,
        ],
        [
            0, 54_437_734, -5_202_947, 10_961_582, 593_834, -139_680, -1_893_314,
        ],
        [
            0, 0, 38_121_551, -2_747_145, -2_900_615, -1_193_250, 886_529,
        ],
        [0, 0, 0, 50_037_576, -674_697, -938_658, 3_772_658],
        [0, 0, 0, 0, 2_231_464, -4_971_764, -1_598_613],
        [0, 0, 0, 0, 0, 3_032_740, -9_586_290],
        [0, 0, 0, 0, 0, 0, 2_818_676],
    ];

    #[test]
    fn archived_factor_replays_after_row_sign_change_and_permutation() {
        assert_eq!(verify_factor(ARCHIVED_FACTOR), Ok(()));
        let mut factor = ARCHIVED_FACTOR;
        for entry in &mut factor[0] {
            *entry = -*entry;
        }
        assert_eq!(verify_factor(factor), Ok(()));
        factor.swap(0, 6);
        assert_eq!(verify_factor(factor), Ok(()));
    }

    #[test]
    fn changed_entries_are_checked() {
        for (row, col, value) in [(1, 3, -10_961_582), (6, 0, 1_000), (6, 6, 0)] {
            let mut factor = ARCHIVED_FACTOR;
            factor[row][col] = value;
            assert_eq!(verify_factor(factor), Err(GramError::Residual));
        }
    }

    #[test]
    fn extreme_signed_entries_use_exact_arithmetic() {
        for value in [i128::MIN, i128::MAX] {
            let mut factor = ARCHIVED_FACTOR;
            factor[6][6] = value;
            assert_eq!(verify_factor(factor), Err(GramError::Residual));
        }
    }
}

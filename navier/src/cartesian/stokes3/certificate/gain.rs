/// Check a strict finite-amplitude energy gain threshold from outward RMS bounds.
///
/// Use the averaged RMS norm `‖·‖_av` throughout. Let `u` be the linearized
/// trajectory with `u(0) = f` and `w` the nonlinear perturbation with
/// `w(0) = a f`, where `‖f‖_av = 1` and `a ≠ 0`. Let `P_odd` be the orthogonal
/// projection onto the odd subspace of the half-period translation.
///
/// At the same observation time `T` for both trajectories, the words give
/// outward bounds.
///
/// - `linear_norm_lower × 10^-9` is a lower bound on `‖u(T)‖_av`.
/// - `odd_rms_error_upper × 10^-9` is an upper bound on the full discrepancy
///   `‖P_odd w(T) / a − u(T)‖_av`.
/// - `gain_threshold × 10^-18` is an upper bound on the target energy gain.
///
/// The check squares the norm-bound difference only when it is positive. With
/// these bounds, `true` certifies that the total gain `‖w(T)‖_av² / ‖w(0)‖_av²`
/// strictly exceeds the target. A `false` result is inconclusive.
pub fn check_finite_amplitude_gain(
    linear_norm_lower: u32,
    odd_rms_error_upper: u32,
    gain_threshold: u64,
) -> bool {
    if linear_norm_lower <= odd_rms_error_upper {
        return false;
    }
    let delta = (linear_norm_lower - odd_rms_error_upper) as u64;
    delta * delta > gain_threshold
}

#[cfg(test)]
mod tests {
    use super::check_finite_amplitude_gain;

    #[test]
    fn published_finite_amplitude_words_pass() {
        assert!(check_finite_amplitude_gain(
            1_353_121_126,
            6_957_771,
            1_812_150_000_000_000_000,
        ));
    }

    #[test]
    fn rejects_equal_energy_and_nonpositive_norm_slack() {
        assert!(!check_finite_amplitude_gain(
            1_353_121_126,
            6_957_771,
            1_812_155_778_344_856_025,
        ));
        assert!(!check_finite_amplitude_gain(100_000_000, 2_000_000_000, 0));
        assert!(!check_finite_amplitude_gain(u32::MAX, u32::MAX, 0));
    }

    #[test]
    fn widest_difference_squares_exactly() {
        let square = 18_446_744_065_119_617_025;
        assert!(check_finite_amplitude_gain(u32::MAX, 0, square - 1));
        assert!(!check_finite_amplitude_gain(u32::MAX, 0, square));
    }
}

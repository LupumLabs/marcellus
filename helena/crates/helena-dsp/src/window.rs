//! Analysis windows — one periodic-Hann definition for both spectral halves.
//!
//! [`hann`] returns the periodic (DFT-even) Hann window
//! `w[i] = 0.5 - 0.5·cos(2π i / len)` as a `Vec<f32>`. "Periodic" means the length
//! is the denominator (not `len - 1`), so the window tiles seamlessly under the
//! overlap-add the multi-resolution ladder assumes; the first tap is therefore
//! exactly zero, which is why [`crate::frame::FramePolicy::PeriodicHannBoundary`]
//! adds a boundary frame rather than starting at sample zero.
//!
//! The cosine is evaluated in `f64` and rounded to `f32` once, so the window
//! carries the full precision of the angle before the final narrowing. This is the
//! definition `helena-train`'s differentiable loss uses; `helena-eval`'s metric
//! evaluates the identical formula directly in `f32`, which differs only at the
//! last `f32` ULP. Unifying both halves onto this one definition removes even that
//! sub-ULP skew going forward.

/// The periodic Hann window of length `len`.
///
/// `w[i] = 0.5 - 0.5·cos(2π i / len)` for `i` in `0..len`. The window is a total
/// function of `len`: a length-zero request returns an empty vector, and a
/// length-one window is the single zero tap `[0.0]` (degenerate for analysis,
/// which is why [`crate::frame::MIN_WINDOW`] is two).
pub fn hann(len: usize) -> Vec<f32> {
    (0..len)
        .map(|i| (0.5 - 0.5 * (core::f64::consts::TAU * i as f64 / len as f64).cos()) as f32)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use approx::assert_abs_diff_eq;

    #[test]
    fn matches_closed_form() {
        let len = 64;
        let w = hann(len);
        for (i, &v) in w.iter().enumerate() {
            let expected =
                (0.5 - 0.5 * (core::f64::consts::TAU * i as f64 / len as f64).cos()) as f32;
            assert_abs_diff_eq!(v, expected, epsilon = 0.0);
        }
    }

    #[test]
    fn first_tap_is_zero_and_peak_is_one() {
        // Periodic Hann: w[0] = 0, and an even length peaks at exactly 1.0 at the
        // midpoint (cos(π) = -1).
        let w = hann(8);
        assert_eq!(w[0], 0.0);
        assert_abs_diff_eq!(w[4], 1.0, epsilon = 1e-6);
    }

    #[test]
    fn is_symmetric_about_the_midpoint() {
        // A periodic Hann window of even length is symmetric as w[i] == w[len - i]
        // for i in 1..len (the reflection excludes the zero tap at index 0).
        let len = 16;
        let w = hann(len);
        for i in 1..len {
            assert_abs_diff_eq!(w[i], w[len - i], epsilon = 1e-6);
        }
    }

    #[test]
    fn periodicity_matches_denominator() {
        // The defining periodicity: the length is the period. Evaluating the closed
        // form one full period on gives the same tap.
        let len = 32;
        let w = hann(len);
        for (i, &tap) in w.iter().enumerate() {
            let shifted =
                (0.5 - 0.5 * (core::f64::consts::TAU * (i + len) as f64 / len as f64).cos()) as f32;
            assert_abs_diff_eq!(tap, shifted, epsilon = 1e-6);
        }
    }

    #[test]
    fn degenerate_lengths_are_total() {
        assert!(hann(0).is_empty());
        assert_eq!(hann(1), vec![0.0]);
    }

    #[test]
    fn agrees_with_f32_internal_formula_within_ulp() {
        // `helena-eval` evaluates the same formula directly in f32. The two agree to
        // well within 1e-6 across a representative window, which is why one shared
        // definition preserves the existing 5e-3 cross-validation tolerance.
        let len = 2048;
        let f64_internal = hann(len);
        for (i, &v) in f64_internal.iter().enumerate() {
            let f32_internal = 0.5 - 0.5 * (core::f32::consts::TAU * i as f32 / len as f32).cos();
            assert_abs_diff_eq!(v, f32_internal, epsilon = 1e-6);
        }
    }
}

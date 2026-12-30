//! Host-side real-DFT bases — the numbers the differentiable half uploads.
//!
//! Each frame's spectrum is a matrix product with precomputed cosine and
//! sine bases. This module builds those matrices on the host as row-major
//! `Vec<f32>` values. [`crate::diff`] uploads the same values for autodiff.
//!
//! For a window of `W` samples the real transform keeps `B = W / 2 + 1` bins. Each
//! basis is `[W, B]` row-major (`row n`, `column k` at index `n·B + k`), so a
//! `[frames, W]` frame block times the basis yields `[frames, B]` spectral
//! components. The angle is reduced modulo the window before the cosine —
//! `2π·((n·k) mod W)/W` — which keeps the `f32` argument small and precise even
//! when `n·k` is large; the value is identical to the unreduced angle because the
//! cosine has period `2π`.
//!
//! [`spectrum`] is the matching host reference DFT of a single frame (windowing is
//! the caller's job): it applies the same bases by hand, so a test can pin the
//! matmul half and the `realfft` half against one another through it.

/// Stabilizer added before a log so `log(0)` stays finite.
///
/// Shared with `helena-eval`'s `SpectralDistance` and `helena-train`'s MR-STFT
/// loss (`1e-7` in both), so a log-magnitude computed here reads the same scale.
pub const LOG_EPS: f64 = 1e-7;

/// Floor added under a magnitude `sqrt`, applied symmetrically so identical
/// signals (silence included) cancel exactly in a log-magnitude difference.
///
/// At `1e-20` the floor is lost in `f32` against any real spectrum and against
/// [`LOG_EPS`] (`√MAG_FLOOR = 1e-10`); it exists only to keep the magnitude
/// gradient `re/√(re²+im²+ε)` finite at an exact-zero bin. Matches
/// `helena-train`'s `MAG_FLOOR`.
pub const MAG_FLOOR: f64 = 1e-20;

/// The number of real-transform bins for a window of `window` samples.
///
/// `window / 2 + 1`: the non-redundant half-spectrum plus the Nyquist bin.
pub const fn bins(window: usize) -> usize {
    window / 2 + 1
}

/// The real-DFT cosine basis `cos(2π k n / window)` as a row-major `[window, bins]`
/// matrix, paired with its `(rows, cols)` dimensions.
///
/// Row `n` (sample index), column `k` (bin) sits at flat index `n * bins + k`. The
/// phase is reduced modulo `window` before the cosine to keep the `f32` argument
/// small. Panics never occur: `window` and `bins` only size an allocation.
pub fn cos_basis(window: usize) -> (Vec<f32>, (usize, usize)) {
    let bins = bins(window);
    let mut cos = vec![0f32; window * bins];
    for n in 0..window {
        for k in 0..bins {
            let angle = core::f64::consts::TAU * ((n * k) % window) as f64 / window as f64;
            cos[n * bins + k] = angle.cos() as f32;
        }
    }
    (cos, (window, bins))
}

/// The real-DFT sine basis `sin(2π k n / window)` as a row-major `[window, bins]`
/// matrix, paired with its `(rows, cols)` dimensions.
///
/// The layout matches [`cos_basis`]. The sign convention (a plain `+sin`, i.e. the
/// imaginary part carries `+sin` rather than the physics `-sin`) is immaterial to
/// a magnitude `re² + im²` and cancels in a complex *difference* of two spectra, so
/// it matches `helena-train`'s basis exactly.
pub fn sin_basis(window: usize) -> (Vec<f32>, (usize, usize)) {
    let bins = bins(window);
    let mut sin = vec![0f32; window * bins];
    for n in 0..window {
        for k in 0..bins {
            let angle = core::f64::consts::TAU * ((n * k) % window) as f64 / window as f64;
            sin[n * bins + k] = angle.sin() as f32;
        }
    }
    (sin, (window, bins))
}

/// The host reference real DFT of one already-windowed `frame`, returning
/// `(re, im)` each of length `frame.len() / 2 + 1`.
///
/// Applies [`cos_basis`]/[`sin_basis`] directly — `re[k] = Σ_n frame[n]·cos(…)`,
/// `im[k] = Σ_n frame[n]·sin(…)` — accumulating in `f64` then narrowing, so it is
/// the exact host analogue of the matmul the differentiable half performs.
/// Windowing (multiplying by a [`crate::window::hann`]) is the caller's
/// responsibility; this is the transform alone. A total function of the frame.
pub fn spectrum(frame: &[f32]) -> (Vec<f32>, Vec<f32>) {
    let window = frame.len();
    let bins = bins(window);
    let mut re = vec![0f32; bins];
    let mut im = vec![0f32; bins];
    for k in 0..bins {
        let mut acc_re = 0f64;
        let mut acc_im = 0f64;
        for (n, &x) in frame.iter().enumerate() {
            let angle = core::f64::consts::TAU * ((n * k) % window) as f64 / window as f64;
            acc_re += x as f64 * angle.cos();
            acc_im += x as f64 * angle.sin();
        }
        re[k] = acc_re as f32;
        im[k] = acc_im as f32;
    }
    (re, im)
}

#[cfg(test)]
mod tests {
    use super::*;
    use approx::assert_abs_diff_eq;

    #[test]
    fn basis_dimensions_are_window_by_bins() {
        let (cos, dims) = cos_basis(16);
        assert_eq!(dims, (16, 9));
        assert_eq!(cos.len(), 16 * 9);
        let (sin, dims) = sin_basis(16);
        assert_eq!(dims, (16, 9));
        assert_eq!(sin.len(), 16 * 9);
    }

    #[test]
    fn dc_row_is_all_ones_for_cos_and_zero_for_sin() {
        // Bin 0 (DC): angle is 0 for every n, so cos = 1 and sin = 0 down column 0.
        let window = 32;
        let (cos, (_, bins)) = cos_basis(window);
        let (sin, _) = sin_basis(window);
        for n in 0..window {
            assert_abs_diff_eq!(cos[n * bins], 1.0, epsilon = 1e-6);
            assert_abs_diff_eq!(sin[n * bins], 0.0, epsilon = 1e-6);
        }
    }

    #[test]
    fn spectrum_dc_bin_is_the_sum() {
        // The DC bin's real part is the plain sum of the (windowed) frame.
        let frame = [1.0f32, 2.0, 3.0, 4.0];
        let (re, im) = spectrum(&frame);
        assert_abs_diff_eq!(re[0], 10.0, epsilon = 1e-5);
        assert_abs_diff_eq!(im[0], 0.0, epsilon = 1e-6);
    }

    #[test]
    fn spectrum_recovers_a_pure_bin() {
        // A cosine at exactly bin 1 has all its energy in bin 1's real part.
        let window = 16;
        let frame: Vec<f32> = (0..window)
            .map(|n| (core::f64::consts::TAU * n as f64 / window as f64).cos() as f32)
            .collect();
        let (re, _im) = spectrum(&frame);
        // Real DFT of a unit cosine at bin 1: re[1] = window/2, other bins ~0.
        assert_abs_diff_eq!(re[1], window as f32 / 2.0, epsilon = 1e-3);
        assert_abs_diff_eq!(re[0], 0.0, epsilon = 1e-3);
        assert_abs_diff_eq!(re[2], 0.0, epsilon = 1e-3);
    }

    #[test]
    fn spectrum_uses_the_published_bases() {
        // The reference DFT must be exactly the bases applied by hand, so the
        // matmul half (which uploads these bases) reproduces it.
        let frame = [0.3f32, -0.7, 0.1, 0.9, -0.2, 0.4, 0.8, -0.6];
        let window = frame.len();
        let bins = bins(window);
        let (cos, _) = cos_basis(window);
        let (sin, _) = sin_basis(window);
        let (re, im) = spectrum(&frame);
        for k in 0..bins {
            let mut er = 0f64;
            let mut ei = 0f64;
            for (n, &x) in frame.iter().enumerate() {
                er += x as f64 * cos[n * bins + k] as f64;
                ei += x as f64 * sin[n * bins + k] as f64;
            }
            assert_abs_diff_eq!(re[k], er as f32, epsilon = 1e-4);
            assert_abs_diff_eq!(im[k], ei as f32, epsilon = 1e-4);
        }
    }
}

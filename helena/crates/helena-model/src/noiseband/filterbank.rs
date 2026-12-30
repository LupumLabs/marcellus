//! Pure, total host-side DSP for the NoiseBand synthesizer.
//!
//! No Burn, no device, no I/O: log-spaced band edges, linear-phase windowed-sinc
//! band-pass FIRs, the fixed seeded-noise excitation, and the per-band filtered
//! noise it produces, all in `f64`/`f32` on the host. Keeping the deterministic
//! DSP here lets [`super::config`] assemble the result into gradient-free device
//! tensors with a thin edge, and lets the math be unit-tested without a backend.

use core::f64::consts::{PI, TAU};

use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};

/// `bands + 1` strictly increasing log-spaced edges in Hz from `low` to `high`.
/// Band `b` is the pass-band `[edges[b], edges[b + 1]]`. Log spacing matches the
/// ear's roughly geometric frequency resolution, so each band carries a similar
/// perceptual slice. Requires `0 < low < high`.
pub(super) fn log_band_edges(low: f64, high: f64, bands: usize) -> Vec<f64> {
    let ratio = (high / low).powf(1.0 / bands as f64);
    (0..=bands).map(|i| low * ratio.powi(i as i32)).collect()
}

/// A linear-phase windowed-sinc band-pass FIR of `taps` (odd) samples for the
/// pass-band `[lo, hi]` Hz at `sample_rate`.
///
/// Band-pass = the difference of two Blackman-windowed sinc low-passes (cutoffs
/// `hi` and `lo`). The kernel is symmetric about its center tap, so it is
/// zero-phase up to the bulk delay and convolution equals correlation, which lets
/// [`filter_band_into`] use the simpler correlation form.
pub(super) fn bandpass_fir(lo: f64, hi: f64, sample_rate: f64, taps: usize) -> Vec<f64> {
    let m = (taps - 1) as f64;
    let center = m / 2.0;
    // Normalized cutoffs in cycles/sample, in `(0, 0.5]`.
    let wc_lo = lo / sample_rate;
    let wc_hi = hi / sample_rate;
    (0..taps)
        .map(|n| {
            let t = n as f64 - center;
            let low_pass = |wc: f64| 2.0 * wc * sinc(2.0 * wc * t);
            (low_pass(wc_hi) - low_pass(wc_lo)) * blackman(n, m)
        })
        .collect()
}

/// Normalized sinc `sin(pi x) / (pi x)`, with the removable singularity at 0.
fn sinc(x: f64) -> f64 {
    if x == 0.0 {
        1.0
    } else {
        let px = PI * x;
        px.sin() / px
    }
}

/// Blackman window sample `n` over a span of `m = taps - 1`. ~-58 dB side-lobes,
/// chosen over Hamming for stop-band depth so a single band's noise stays in its
/// pass-band (the frequency-isolation invariant).
fn blackman(n: usize, m: f64) -> f64 {
    let a = TAU * n as f64 / m;
    0.42 - 0.5 * a.cos() + 0.08 * (2.0 * a).cos()
}

/// The fixed seeded white-noise excitation: `len` samples drawn uniform in
/// `[-1, 1)` from a `StdRng` seeded with `seed`.
///
/// Reproducible from the seed alone, so the synthesizer regenerates it at
/// construction rather than serializing it; that keeps the synth a pure function
/// of its config and out of the checkpoint entirely — the keyed weights format
/// serializes a module's trainable float leaves, and the synth is not a module.
#[cfg(test)]
pub(super) fn seeded_noise(seed: u64, len: usize) -> Vec<f64> {
    let mut noise = vec![0f64; len];
    fill_seeded_noise(seed, &mut noise);
    noise
}

/// Fill `dst` with deterministic uniform white noise in `[-1, 1)` from `seed`.
pub(super) fn fill_seeded_noise(seed: u64, dst: &mut [f64]) {
    let mut rng = StdRng::seed_from_u64(seed);
    for slot in dst.iter_mut() {
        *slot = rng.random_range(-1.0..1.0);
    }
}

/// Filter `noise` through one symmetric band-pass `fir` into `row`, scaling `row`
/// to unit RMS (or leaving it silent when RMS <= `RMS_FLOOR`).
pub(super) fn filter_band_into(noise: &[f64], fir: &[f64], row: &mut [f32]) {
    let out_len = row.len();
    debug_assert!(
        noise.len() >= out_len + fir.len().saturating_sub(1),
        "noise excitation too short for a valid convolution"
    );
    let mut sum_sq = 0f64;
    for (t, slot) in row.iter_mut().enumerate() {
        // Symmetric FIR, so this correlation equals the convolution.
        let acc: f64 = fir.iter().enumerate().map(|(k, &h)| h * noise[t + k]).sum();
        *slot = acc as f32;
        sum_sq += acc * acc;
    }
    let rms = (sum_sq / out_len as f64).sqrt();
    if rms > RMS_FLOOR {
        let inv = (1.0 / rms) as f32;
        row.iter_mut().for_each(|s| *s *= inv);
    }
}

/// Filter the shared `noise` through every band FIR into a row-major
/// `[bands * out_len]` buffer (band `b` occupies `b * out_len..(b + 1) * out_len`),
/// each band scaled to unit RMS so a unit amplitude contributes comparable energy
/// across bands and the decoder's amplitude prediction stays well-conditioned.
///
/// `noise` must hold at least `out_len + taps - 1` samples: a valid (no-pad)
/// correlation then yields exactly `out_len` per band with no boundary ramp. A
/// band whose RMS underflows is left at zero rather than amplified.
#[cfg(test)]
pub(super) fn filter_noise(noise: &[f64], firs: &[Vec<f64>], out_len: usize) -> Vec<f32> {
    let mut out = vec![0f32; firs.len() * out_len];
    for (band, fir) in firs.iter().enumerate() {
        filter_band_into(noise, fir, &mut out[band * out_len..(band + 1) * out_len]);
    }
    out
}

/// Below this RMS a band is treated as silent and left unnormalized, so a
/// degenerate (essentially empty) band cannot blow up to ±inf.
const RMS_FLOOR: f64 = 1e-12;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn band_edges_are_increasing_and_span_the_range() {
        let edges = log_band_edges(20.0, 8_000.0, 64);
        assert_eq!(edges.len(), 65);
        assert!((edges[0] - 20.0).abs() < 1e-9);
        assert!((edges[64] - 8_000.0).abs() < 1e-6);
        assert!(
            edges.windows(2).all(|w| w[1] > w[0]),
            "log edges must strictly increase"
        );
        // Log spacing: the ratio between consecutive edges is constant.
        let r0 = edges[1] / edges[0];
        assert!(edges.windows(2).all(|w| (w[1] / w[0] - r0).abs() < 1e-9));
    }

    #[test]
    fn fir_is_symmetric_and_finite() {
        let h = bandpass_fir(500.0, 1_000.0, 16_000.0, 65);
        assert_eq!(h.len(), 65);
        assert!(h.iter().all(|x| x.is_finite()));
        for k in 0..h.len() {
            assert!(
                (h[k] - h[h.len() - 1 - k]).abs() < 1e-12,
                "linear-phase FIR must be symmetric about its center"
            );
        }
    }

    #[test]
    fn bandpass_fir_sums_to_near_zero() {
        // A band-pass has no DC component: its taps sum to ~0.
        let h = bandpass_fir(500.0, 1_000.0, 16_000.0, 129);
        let dc: f64 = h.iter().sum();
        assert!(dc.abs() < 1e-2, "band-pass DC gain should vanish, got {dc}");
    }

    #[test]
    fn sinc_handles_the_origin() {
        assert!((sinc(0.0) - 1.0).abs() < 1e-12);
        assert!(sinc(1.0).abs() < 1e-12); // sinc vanishes at nonzero integers
        assert!(sinc(2.0).abs() < 1e-12);
    }

    #[test]
    fn seeded_noise_is_reproducible_and_bounded() {
        let a = seeded_noise(7, 256);
        let b = seeded_noise(7, 256);
        let c = seeded_noise(8, 256);
        assert_eq!(a, b, "same seed must reproduce the excitation");
        assert_ne!(a, c, "a different seed must change the excitation");
        assert!(a.iter().all(|x| (-1.0..1.0).contains(x)));
    }

    #[test]
    fn filtered_bands_are_unit_rms() {
        let taps = 65;
        let out_len = 2_048;
        let edges = log_band_edges(40.0, 8_000.0, 8);
        let firs: Vec<Vec<f64>> = (0..8)
            .map(|b| bandpass_fir(edges[b], edges[b + 1], 16_000.0, taps))
            .collect();
        let noise = seeded_noise(1, out_len + taps - 1);
        let bands = filter_noise(&noise, &firs, out_len);
        assert_eq!(bands.len(), 8 * out_len);
        for b in 0..8 {
            let row = &bands[b * out_len..(b + 1) * out_len];
            let rms =
                (row.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / out_len as f64).sqrt();
            assert!((rms - 1.0).abs() < 0.05, "band {b} RMS {rms} should be ~1");
        }
    }
}

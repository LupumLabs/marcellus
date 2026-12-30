//! One-bin spectral and envelope primitives for the fidelity profile.
//!
//! These are deliberately small and exact: a fidelity metric measures a
//! reconstruction's energy at *analytically known* frequencies (partial lines
//! `k·f0`, formant band centers, the tempo grid), so a single-bin correlation
//! (Goertzel-style) is both simpler and more precise than binning a full FFT.
//! Every helper is a total function of finite `f32` samples.

/// Magnitude of the one-bin DFT of `samples` at `hz`, normalized by length.
///
/// `|Σ_n x[n]·e^{-i 2π hz n / rate}| / N` — the same one-bin correlation the
/// core `probe` tests use to read spectral structure off a rendered probe. A
/// total function; an empty slice yields `0.0`.
pub(super) fn energy_at(samples: &[f32], rate: f64, hz: f64) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    let (mut re, mut im) = (0.0f64, 0.0f64);
    let step = std::f64::consts::TAU * hz / rate;
    for (n, &x) in samples.iter().enumerate() {
        let phase = step * n as f64;
        re += f64::from(x) * phase.cos();
        im -= f64::from(x) * phase.sin();
    }
    (re * re + im * im).sqrt() / samples.len() as f64
}

/// Short-window-averaged one-bin energy at `hz`.
///
/// A pitch that wanders (vibrato) smears energy off the exact carrier line over
/// a long window, so a single full-length [`energy_at`] under-reads it. This
/// splits the signal into consecutive `window`-sample blocks and averages the
/// per-block one-bin energy, which tracks the instantaneous line even as it
/// waves. With no vibrato it agrees with the whole-signal read up to the block
/// segmentation. A `window` of zero or one falls back to the whole-signal read.
pub(super) fn windowed_energy_at(samples: &[f32], rate: f64, hz: f64, window: usize) -> f64 {
    if window <= 1 || samples.len() <= window {
        return energy_at(samples, rate, hz);
    }
    let mut sum = 0.0f64;
    let mut blocks = 0usize;
    let mut start = 0usize;
    while start + window <= samples.len() {
        sum += energy_at(&samples[start..start + window], rate, hz);
        blocks += 1;
        start += window;
    }
    if blocks == 0 {
        energy_at(samples, rate, hz)
    } else {
        sum / blocks as f64
    }
}

/// A carrier-band onset envelope: the one-bin energy at `carrier_hz` over
/// consecutive `frame` samples.
///
/// A beat click is a burst of energy at the carrier frequency, re-triggered on
/// the tempo grid, so the per-frame carrier energy pulses with the beats. The
/// carrier band is (by probe construction) clear of the sustained tonal lines,
/// so this envelope isolates the beats even inside a full mix — a near-linear,
/// stratum-attributable read. Returns one value per frame; a `frame` at least
/// one and at most the signal length. An empty signal yields an empty envelope.
pub(super) fn carrier_onset_envelope(
    samples: &[f32],
    rate: f64,
    carrier_hz: f64,
    frame: usize,
) -> Vec<f64> {
    let len = samples.len();
    if len == 0 {
        return Vec::new();
    }
    let frame = frame.clamp(1, len);
    let mut env = Vec::with_capacity(len / frame + 1);
    let mut start = 0usize;
    while start < len {
        let end = (start + frame).min(len);
        env.push(energy_at(&samples[start..end], rate, carrier_hz));
        start += frame;
    }
    env
}

/// Pearson correlation between two equal-length series, clamped to `[-1, 1]`.
///
/// Returns `0.0` when either series is effectively constant (no direction to
/// correlate), matching the responsiveness/preservation convention rather than
/// yielding a `0/0` NaN. Lengths are assumed equal by the caller.
pub(super) fn correlation(a: &[f64], b: &[f64]) -> f64 {
    let n = a.len();
    if n == 0 {
        return 0.0;
    }
    let nf = n as f64;
    let mean_a = a.iter().sum::<f64>() / nf;
    let mean_b = b.iter().sum::<f64>() / nf;
    let (mut dot, mut va, mut vb) = (0.0f64, 0.0f64, 0.0f64);
    for (&x, &y) in a.iter().zip(b) {
        let dx = x - mean_a;
        let dy = y - mean_b;
        dot += dx * dy;
        va += dx * dx;
        vb += dy * dy;
    }
    let denom = (va * vb).sqrt();
    if denom <= f64::EPSILON {
        0.0
    } else {
        (dot / denom).clamp(-1.0, 1.0)
    }
}

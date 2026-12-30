use helena::{Error, Pcm, Result};
use helena_dsp::{SpectralLadder, StftAnalyzer};

use super::pcm::{channel, validated_pair};

/// Stabilizer added before the log so `log(0)` is finite.
///
/// Bit-identical to `helena-dsp`'s [`dft::LOG_EPS`](helena_dsp::dft::LOG_EPS)
/// and `helena-train`'s MR-STFT loss (`1e-7` in all three), so a log-magnitude
/// difference computed here reads the same scale as the loss.
const LOG_EPS: f64 = 1e-7;

/// Multi-resolution STFT distance between a reference and a candidate clip.
///
/// The score is the sum of two terms averaged across the ladder's resolutions:
/// spectral convergence, which emphasizes large spectral peaks, and
/// log-magnitude L1, which emphasizes quieter detail. It is not symmetric
/// because spectral convergence normalizes by the reference.
///
/// The framing, the periodic Hann window, and the FFT are `helena-dsp`'s: each
/// rung drives a [`StftAnalyzer`], so this distance and the trainer's MR-STFT
/// loss share one spectral definition (refoundation axiom A8). The reduction —
/// spectral convergence, log-magnitude L1, and the `1e-7` log floor — is
/// unchanged from the pre-migration metric.
///
/// **Numeric parity with the pre-migration metric.** The spectral-convergence
/// term is bit-identical (the framing dsp defines reproduces the old boundary
/// frames exactly). The log-magnitude term differs by at most a few parts in
/// `1e3` because dsp's [`hann`](helena_dsp::window::hann) window is evaluated in
/// `f64` and rounded once to `f32`, whereas the pre-migration metric evaluated
/// the same formula directly in `f32`; the per-tap difference is sub-`1e-6` and
/// affects only the log term's quiet-bin sum. Identity is still exactly zero
/// (a clip against itself cancels tap-for-tap regardless of the window's last
/// bit).
///
/// Validation lives in [`Pcm`] (finite samples, nonzero rate, whole frames) and
/// in [`SpectralLadder`] (at least one rung); the old non-finite/zero-rate
/// rejections are therefore unrepresentable here rather than checked.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SpectralDistance {
    spectral_convergence: f32,
    log_magnitude: f32,
}

impl SpectralDistance {
    /// Measure `candidate` against `reference` over the `ladder`'s resolutions.
    ///
    /// The clips must be non-empty and commensurate: same sample rate, channel
    /// layout, and frame count. Every rung's window must fit within the clip.
    ///
    /// # Errors
    /// Returns [`Error::Validation`] if either clip is empty, if the clips are
    /// not commensurate, or if a rung's window exceeds the clip's frame count.
    pub fn measure(reference: &Pcm, candidate: &Pcm, ladder: &SpectralLadder) -> Result<Self> {
        let (channels, frames) = validated_pair(reference, candidate)?;

        let mut sc_sum = 0.0f64;
        let mut log_sum = 0.0f64;

        for rung in ladder.rungs() {
            let window = rung.window().get();
            if window > frames {
                return Err(Error::validation(format!(
                    "STFT window of {window} samples exceeds the clip's {frames} frames"
                )));
            }
            let mut analyzer = StftAnalyzer::new(*rung).map_err(|e| {
                Error::validation(format!("STFT analyzer for window {window}: {e}"))
            })?;

            let mut diff_sq = 0.0f64;
            let mut ref_sq = 0.0f64;
            let mut log_l1 = 0.0f64;
            let mut bin_count = 0u64;

            for ch in 0..channels {
                let ref_chan = channel(reference, ch, frames);
                let cand_chan = channel(candidate, ch, frames);
                let (mag_ref, (ref_frames, bins)) = magnitudes(&mut analyzer, &ref_chan, window)?;
                let (mag_cand, _) = magnitudes(&mut analyzer, &cand_chan, window)?;
                for (mr, mc) in mag_ref.iter().zip(&mag_cand) {
                    let mr = f64::from(*mr);
                    let mc = f64::from(*mc);
                    let d = mr - mc;
                    diff_sq += d * d;
                    ref_sq += mr * mr;
                    log_l1 += ((mr + LOG_EPS).ln() - (mc + LOG_EPS).ln()).abs();
                }
                bin_count += (ref_frames * bins) as u64;
            }

            let sc = if ref_sq > 0.0 {
                (diff_sq / ref_sq).sqrt()
            } else {
                0.0
            };
            sc_sum += sc;
            log_sum += log_l1 / bin_count as f64;
        }

        let resolutions = ladder.len() as f64;
        Ok(Self {
            spectral_convergence: (sc_sum / resolutions) as f32,
            log_magnitude: (log_sum / resolutions) as f32,
        })
    }

    /// Spectral-convergence term, averaged across resolutions.
    pub fn spectral_convergence(&self) -> f32 {
        self.spectral_convergence
    }

    /// Log-magnitude L1 term, averaged across resolutions.
    pub fn log_magnitude(&self) -> f32 {
        self.log_magnitude
    }

    /// Aggregate distance: spectral convergence plus log-magnitude L1.
    pub fn total(&self) -> f32 {
        self.spectral_convergence + self.log_magnitude
    }
}

/// Per-frame magnitude spectra of one channel, mapping dsp's
/// window-exceeds-signal error into the metric's validation vocabulary.
fn magnitudes(
    analyzer: &mut StftAnalyzer,
    channel: &[f32],
    window: usize,
) -> Result<(Vec<f32>, (usize, usize))> {
    analyzer.magnitudes(channel).map_err(|e| {
        Error::validation(format!(
            "STFT of a {}-frame channel at window {window}: {e}",
            channel.len()
        ))
    })
}

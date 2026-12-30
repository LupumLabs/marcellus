use helena::{Error, Pcm, Result};
use helena_dsp::{SpectralLadder, StftAnalyzer};

use super::pcm::{channel, validated_pair};

/// Absolute floor: an all-zero series has no variation to divide by.
const VARIATION_EPS: f64 = 1e-12;

/// Relative floor: spread below this fraction of a series' scale is f32 rounding noise,
/// not signal. Set above f32 machine epsilon and far below any real acoustic variation,
/// so a genuinely fixed output (a monotone whose centroid moves only by FFT rounding)
/// reads as constant instead of yielding a spurious correlation.
const RELATIVE_VARIATION_EPS: f64 = 1e-6;

/// One axis of responsiveness: how a reconstruction's energy *or* content tracks the input.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ResponseAxis {
    tracking: f64,
    response: f64,
}

impl ResponseAxis {
    /// Pearson correlation across pairs between the target and reconstruction statistic.
    /// In `[-1, 1]`; near zero when the reconstruction ignores the input on this axis.
    pub fn tracking(&self) -> f64 {
        self.tracking
    }

    /// Reconstruction spread over target spread. Non-negative; near zero when the
    /// reconstruction is fixed on this axis, near one when it varies as much as the input.
    pub fn response(&self) -> f64 {
        self.response
    }
}

/// Whether a decoder's reconstructions track their inputs, or stay fixed regardless.
///
/// A decoder that ignores its latent emits a near-constant output: the energy and
/// spectral centroid of every reconstruction land in the same place no matter which
/// clip drove it. This compares, across a set of (target, reconstruction) pairs, how
/// much the reconstruction's energy and brightness vary and co-vary with the target's.
///
/// The two axes are kept apart on purpose: a fixed pitch whose loudness merely follows the
/// input would pass an energy-only read, so the [`spectral`](Self::spectral) axis is what
/// catches a monotone or a steady noise texture. Each axis is `None` when the *target* set
/// has no variation on it (an amplitude-normalized batch has no energy to track, a
/// same-pitch batch no centroid), so a batch informative on only one axis still yields the
/// other. It is a leading indicator that moves before full accuracy does, so a rising
/// response with a still-floored SI-SNR localizes the failure to accuracy rather than to a
/// dead latent-to-output path.
///
/// The spectral centroid is framed and windowed by `helena-dsp` (the same
/// [`SpectralLadder`] and [`StftAnalyzer`] as [`SpectralDistance`](super::SpectralDistance)),
/// so the responsiveness read and the reconstruction distance share one spectral
/// definition (refoundation axiom A8).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ReconstructionResponsiveness {
    energy: Option<ResponseAxis>,
    spectral: Option<ResponseAxis>,
}

impl ReconstructionResponsiveness {
    /// Measure responsiveness over paired `references` (targets) and `candidates`
    /// (reconstructions), scored on the `ladder`'s resolutions.
    ///
    /// Each axis of the result is `None` when the reference set has no variation on it, so a
    /// batch that varies in only one of energy or centroid still yields the other axis.
    ///
    /// # Errors
    /// Returns [`Error::Validation`] for malformed input: unequal pair counts, fewer than
    /// two pairs, or a rung's window longer than the clips. Each pair must be commensurate:
    /// same sample rate, channel layout, and frame count. `Pcm`'s finite-sample and
    /// nonzero-rate invariants make those rejections unrepresentable here.
    pub fn measure(
        references: &[Pcm],
        candidates: &[Pcm],
        ladder: &SpectralLadder,
    ) -> Result<Self> {
        if references.len() != candidates.len() {
            return Err(Error::validation(format!(
                "responsiveness needs paired references and candidates; got {} and {}",
                references.len(),
                candidates.len()
            )));
        }
        if references.len() < 2 {
            return Err(Error::validation(
                "responsiveness needs at least two pairs to measure variation across inputs",
            ));
        }

        // One planned analyzer per rung, reused across every clip.
        let mut analyzers = ladder
            .rungs()
            .iter()
            .map(|rung| {
                StftAnalyzer::new(*rung).map_err(|e| {
                    Error::validation(format!(
                        "STFT analyzer for window {}: {e}",
                        rung.window().get()
                    ))
                })
            })
            .collect::<Result<Vec<_>>>()?;

        let n = references.len();
        let mut reference_rms = Vec::with_capacity(n);
        let mut candidate_rms = Vec::with_capacity(n);
        let mut reference_centroid = Vec::with_capacity(n);
        let mut candidate_centroid = Vec::with_capacity(n);
        for (reference, candidate) in references.iter().zip(candidates) {
            let (channels, frames) = validated_pair(reference, candidate)?;
            for analyzer in &analyzers {
                let window = analyzer.spec().window().get();
                if window > frames {
                    return Err(Error::validation(format!(
                        "STFT window of {window} samples exceeds the clip's {frames} frames"
                    )));
                }
            }
            reference_rms.push(rms(reference.samples()));
            candidate_rms.push(rms(candidate.samples()));
            reference_centroid.push(centroid(&mut analyzers, reference, channels, frames)?);
            candidate_centroid.push(centroid(&mut analyzers, candidate, channels, frames)?);
        }

        Ok(Self {
            energy: axis(&reference_rms, &candidate_rms),
            spectral: axis(&reference_centroid, &candidate_centroid),
        })
    }

    /// Energy (RMS) responsiveness, or `None` when the target set has no energy variation.
    pub fn energy(&self) -> Option<ResponseAxis> {
        self.energy
    }

    /// Spectral-content (centroid) responsiveness, or `None` when the target set has no
    /// centroid variation to track.
    pub fn spectral(&self) -> Option<ResponseAxis> {
        self.spectral
    }
}

fn rms(samples: &[f32]) -> f64 {
    // validated_pair rejects empty clips at the call site.
    let sum_sq: f64 = samples.iter().map(|&s| f64::from(s) * f64::from(s)).sum();
    (sum_sq / samples.len() as f64).sqrt()
}

/// Magnitude-weighted mean bin frequency in Hz, pooled over frames and channels and
/// averaged across resolutions. Amplitude-invariant, so it isolates *where* a clip's
/// energy sits from *how much* there is.
fn centroid(
    analyzers: &mut [StftAnalyzer],
    pcm: &Pcm,
    channels: usize,
    frames: usize,
) -> Result<f64> {
    let sample_rate = f64::from(pcm.rate().get());
    let mut sum = 0.0f64;
    for analyzer in analyzers.iter_mut() {
        let window = analyzer.spec().window().get();
        let mut weighted = 0.0f64;
        let mut magnitude = 0.0f64;
        for ch in 0..channels {
            let chan = channel(pcm, ch, frames);
            let (mags, (nframes, bins)) = analyzer.magnitudes(&chan).map_err(|e| {
                Error::validation(format!(
                    "STFT of a {frames}-frame channel at window {window}: {e}"
                ))
            })?;
            for f in 0..nframes {
                for bin in 0..bins {
                    let m = f64::from(mags[f * bins + bin]);
                    weighted += bin as f64 * sample_rate / window as f64 * m;
                    magnitude += m;
                }
            }
        }
        // A silent resolution has no centroid; contribute zero (maximally dark) rather
        // than dividing by zero.
        sum += if magnitude > VARIATION_EPS {
            weighted / magnitude
        } else {
            0.0
        };
    }
    Ok(sum / analyzers.len() as f64)
}

/// One responsiveness axis, or `None` when the reference series has no variation to track.
fn axis(reference: &[f64], candidate: &[f64]) -> Option<ResponseAxis> {
    if is_effectively_constant(reference) {
        return None;
    }
    Some(ResponseAxis {
        tracking: pearson(reference, candidate),
        response: std_dev(candidate) / std_dev(reference),
    })
}

fn pearson(a: &[f64], b: &[f64]) -> f64 {
    // A series that varies only at the scale of f32 rounding has no real direction to
    // correlate with, so report zero rather than a spurious correlation of noise (or a
    // 0/0 NaN), matching the SignalPreservation convention.
    if is_effectively_constant(a) || is_effectively_constant(b) {
        return 0.0;
    }
    let n = a.len() as f64;
    let mean_a = a.iter().sum::<f64>() / n;
    let mean_b = b.iter().sum::<f64>() / n;
    let mut dot = 0.0f64;
    let mut var_a = 0.0f64;
    let mut var_b = 0.0f64;
    for (&x, &y) in a.iter().zip(b) {
        let dx = x - mean_a;
        let dy = y - mean_b;
        dot += dx * dy;
        var_a += dx * dx;
        var_b += dy * dy;
    }
    (dot / (var_a * var_b).sqrt()).clamp(-1.0, 1.0)
}

/// Whether a series varies only at the scale of f32 rounding, so its spread is not a
/// real signal. Scale-relative because centroids sit near hundreds of Hz while RMS sits
/// near zero, so a single absolute floor cannot serve both.
fn is_effectively_constant(x: &[f64]) -> bool {
    let scale = x.iter().fold(0.0f64, |m, &v| m.max(v.abs()));
    std_dev(x) <= RELATIVE_VARIATION_EPS * scale + VARIATION_EPS
}

fn std_dev(x: &[f64]) -> f64 {
    let n = x.len() as f64;
    let mean = x.iter().sum::<f64>() / n;
    (x.iter().map(|&v| (v - mean) * (v - mean)).sum::<f64>() / n).sqrt()
}

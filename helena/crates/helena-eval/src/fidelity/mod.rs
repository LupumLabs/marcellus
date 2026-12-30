//! The per-stratum fidelity profile — axis-separated reconstruction diagnostics.
//!
//! A maximum-fidelity *overfit proof* trains a model to ceiling on a
//! [`Probe`] — a stack of analytic [`Stratum`] layers with
//! *known structure* — and then asks which strata the model can and cannot yet
//! represent. This module answers that: it decomposes a reconstruction against
//! each of the probe's solo-layer references and reports, per layer, an
//! axis-appropriate fidelity read.
//!
//! **Every metric is reported separately; there is no blended score.** This is
//! the house meta-evaluation doctrine (PRD §15): harmonic line fidelity, beat
//! onset alignment, formant-band energy, and noise-floor match answer different
//! questions and can move in different directions, so combining them into one
//! number would hide exactly the per-stratum attribution the profile exists to
//! provide. A caller reads the axes it cares about and sets its own thresholds.
//!
//! **Why this is exact.** The [superposition contract](helena::Probe#the-superposition-contract)
//! makes a probe's mix render *bit-exactly* the sum of its layers' solo renders.
//! So a solo layer's reference is the ground truth for that stratum's
//! contribution, and the degraded cases are exact: a reconstruction that drops a
//! layer makes that layer's metrics collapse while the others hold, and a
//! reconstruction of only one layer reads near-zero fidelity on the other
//! strata's lines. The tests exploit this — probes reconstruct themselves for
//! perfect fidelity, and solos/mixes-minus-one for the degraded cases.
//!
//! Measurement lives on `helena-dsp`'s framing where a windowed transform is
//! needed; where a single analytically-known frequency is measured, a one-bin
//! correlation (a Goertzel-style single-bin DFT) is exact and cheaper. The
//! module is host-side, total, and I/O-free.

mod signal;

use helena::{ChannelLayout, Error, Formant, Partial, Pcm, Probe, Result, SampleRate, Stratum};
use helena::{ClipDuration, Vibrato};

use signal::{carrier_onset_envelope, correlation, energy_at, windowed_energy_at};

/// Epsilon added under an energy ratio's denominator and inside a log, so a
/// reference line with (near) zero energy yields a finite `0.0`-ish ratio
/// rather than an infinity or a NaN. Far below any rendered partial's energy.
const ENERGY_EPS: f64 = 1e-12;

/// The short analysis window for vibrato-aware line energy, in seconds. Short
/// enough that a wandering partial is near-stationary within it, long enough to
/// resolve the line — a few tens of milliseconds.
const LINE_WINDOW_SECONDS: f64 = 0.025;

/// The onset-envelope smoothing window, in seconds (~5 ms per the beat-onset
/// convention).
const ENVELOPE_WINDOW_SECONDS: f64 = 0.005;

/// The noise-floor RMS window, in seconds. A short window so the floor estimate
/// is the quietest brief stretch of the wash reference and reconstruction.
const NOISE_FLOOR_WINDOW_SECONDS: f64 = 0.02;

/// Fractional offset from a harmonic line at which the off-line neighborhood is
/// sampled for the line SNR (a quarter of the line spacing keeps the probe well
/// clear of the adjacent partial).
const OFFLINE_FRACTION: f64 = 0.25;

/// The axis-separated fidelity of one probe stratum, reconstructed.
///
/// Each variant carries only the reads that make sense for its stratum; there is
/// deliberately no common scalar. All energy *ratios* are reconstruction-over-
/// reference, so `1.0` is perfect and `0.0` is "absent from the reconstruction".
#[derive(Clone, Debug, PartialEq)]
pub enum StratumFidelity {
    /// Oscillating harmonies: how each partial line survives, and how peaked the
    /// reconstruction is on those lines.
    Harmonics {
        /// Reconstruction-over-reference energy at each partial line `k·f0`, in
        /// the probe's `partials` order. Vibrato-aware: measured with short-
        /// window averaging so a wandering line is not under-counted.
        line_energy_ratio: Vec<f32>,
        /// Ratio of on-line energy to off-line-neighborhood energy in the
        /// reconstruction, in decibels — high when the reconstruction keeps the
        /// harmonics tonal, low when it smears them into broadband energy.
        line_snr_db: f32,
    },
    /// Rhythmic beats: whether the reconstruction pulses on the tempo grid.
    Beats {
        /// Correlation of the reconstruction's rectified, smoothed onset
        /// envelope against the solo beat reference's, in `[-1, 1]`.
        onset_correlation: f32,
        /// Reconstruction-over-reference energy of the onset envelope at the
        /// tempo fundamental (`tempo_bpm / 60` Hz).
        tempo_energy_ratio: f32,
    },
    /// Vocalic resonance: whether the reconstruction keeps the formant envelope.
    Vowel {
        /// Reconstruction-over-reference energy within each formant band
        /// (`center ± bandwidth/2`), in the probe's `formants` order.
        formant_energy_ratio: Vec<f32>,
        /// RMS over formants of the absolute log-energy difference at each
        /// formant center — `0.0` when the reconstruction matches the envelope,
        /// growing as the resonances drift or flatten.
        envelope_distance: f32,
    },
    /// The textural sea: how the reconstruction's noise floor compares.
    Wash {
        /// Reconstruction-minus-reference noise floor, in decibels. `0.0` when
        /// the floors match; positive when the reconstruction is noisier,
        /// negative when it is quieter (over-smoothed) than the wash.
        noise_floor_delta_db: f32,
    },
}

/// The fidelity of one probe layer: its index and its stratum's read.
#[derive(Clone, Debug, PartialEq)]
pub struct LayerFidelity {
    /// The layer's index in the probe, in mix order.
    pub layer: usize,
    /// The axis-separated read for this layer's stratum.
    pub stratum: StratumFidelity,
}

/// A reconstruction's fidelity against a probe, one entry per probe layer.
///
/// Built by [`FidelityProfile::measure`]. The entries are in the probe's layer
/// (mix) order, so a caller joins them to the probe's [`layers`](helena::Probe::layers)
/// without re-sorting.
#[derive(Clone, Debug, PartialEq)]
pub struct FidelityProfile {
    layers: Vec<LayerFidelity>,
}

impl FidelityProfile {
    /// Measure `reconstruction` against every layer of `probe`, at `rate` for
    /// `duration`.
    ///
    /// Each layer's solo render ([`Probe::render_layer`]) is the per-stratum
    /// reference; the reconstruction's energy at that stratum's analytically
    /// known frequencies is compared against it.
    ///
    /// # Errors
    /// Returns [`Error::Validation`] if `reconstruction` is not mono (probe
    /// renders are mono), if its sample rate differs from `rate`, or if its
    /// frame count differs from the probe's render length for `duration`. The
    /// probe's own render errors (a stratum reaching Nyquist at `rate`) surface
    /// unchanged.
    pub fn measure(
        probe: &Probe,
        rate: SampleRate,
        duration: ClipDuration,
        reconstruction: &Pcm,
    ) -> Result<Self> {
        if reconstruction.layout() != ChannelLayout::Mono {
            return Err(Error::validation(format!(
                "fidelity profile measures a mono reconstruction (probe renders are mono); got {}",
                reconstruction.layout()
            )));
        }
        if reconstruction.rate() != rate {
            return Err(Error::validation(format!(
                "fidelity reconstruction rate {} does not match the measurement rate {rate}",
                reconstruction.rate()
            )));
        }
        // Render a reference layer to learn the exact frame count the probe
        // produces for this duration, and validate the reconstruction against
        // it. render_layer also runs the Nyquist check.
        let reference0 = probe.render_layer(0, rate, duration)?;
        if reconstruction.frames() != reference0.frames() {
            return Err(Error::validation(format!(
                "fidelity reconstruction has {} frames; the probe renders {} at {rate} for {}s",
                reconstruction.frames(),
                reference0.frames(),
                duration.seconds()
            )));
        }

        let sr = f64::from(rate.get());
        let recon = reconstruction.samples();
        let mut layers = Vec::with_capacity(probe.layers().len());
        for (index, layer) in probe.layers().iter().enumerate() {
            let reference = if index == 0 {
                reference0.clone()
            } else {
                probe.render_layer(index, rate, duration)?
            };
            let stratum = measure_stratum(layer.stratum(), sr, recon, reference.samples());
            layers.push(LayerFidelity {
                layer: index,
                stratum,
            });
        }
        Ok(Self { layers })
    }

    /// The per-layer fidelities, in the probe's mix order.
    pub fn layers(&self) -> &[LayerFidelity] {
        &self.layers
    }
}

/// Measure one stratum's fidelity given the reconstruction and this stratum's
/// solo reference (both mono `f32` at `sr`, equal length).
fn measure_stratum(
    stratum: &Stratum,
    sr: f64,
    recon: &[f32],
    reference: &[f32],
) -> StratumFidelity {
    match stratum {
        Stratum::Harmonics {
            f0_hz,
            partials,
            vibrato,
        } => harmonics(f64::from(*f0_hz), partials, *vibrato, sr, recon, reference),
        Stratum::Beats {
            tempo_bpm,
            carrier_hz,
            decay_seconds: _,
        } => beats(
            f64::from(*tempo_bpm),
            f64::from(*carrier_hz),
            sr,
            recon,
            reference,
        ),
        Stratum::Vowel { f0_hz, formants } => {
            vowel(f64::from(*f0_hz), formants, sr, recon, reference)
        }
        Stratum::Wash { .. } => wash(sr, recon, reference),
    }
}

fn harmonics(
    f0: f64,
    partials: &[Partial],
    vibrato: Option<Vibrato>,
    sr: f64,
    recon: &[f32],
    reference: &[f32],
) -> StratumFidelity {
    let window = seconds_to_samples(LINE_WINDOW_SECONDS, sr);
    // Widen the averaging window when vibrato is present is unnecessary: a fixed
    // short window already tracks the line; keeping one window keeps recon and
    // reference measured identically.
    let _ = vibrato;

    let mut line_energy_ratio = Vec::with_capacity(partials.len());
    let mut on_line = 0.0f64;
    let mut off_line = 0.0f64;
    for partial in partials {
        let line = f64::from(partial.harmonic) * f0;
        let recon_e = windowed_energy_at(recon, sr, line, window);
        let ref_e = windowed_energy_at(reference, sr, line, window);
        line_energy_ratio.push(ratio(recon_e, ref_e) as f32);

        on_line += recon_e;
        // Off-line neighborhood on both sides of the partial, a quarter of the
        // partial spacing (`f0`) away, read on the reconstruction — the noise
        // between the tonal lines.
        let delta = OFFLINE_FRACTION * f0;
        off_line += windowed_energy_at(recon, sr, line + delta, window);
        off_line += windowed_energy_at(recon, sr, (line - delta).max(0.0), window);
    }
    let line_snr_db = 10.0 * ((on_line + ENERGY_EPS) / (0.5 * off_line + ENERGY_EPS)).log10();

    StratumFidelity::Harmonics {
        line_energy_ratio,
        line_snr_db: line_snr_db as f32,
    }
}

fn beats(
    tempo_bpm: f64,
    carrier_hz: f64,
    sr: f64,
    recon: &[f32],
    reference: &[f32],
) -> StratumFidelity {
    // Carrier-band onset envelope: per short frame, the one-bin energy at the
    // beat carrier. A click is a burst of carrier energy on the tempo grid, and
    // the carrier band is clear of the probe's sustained tonal lines, so this
    // envelope tracks the beats even inside a full mix.
    let frame = seconds_to_samples(ENVELOPE_WINDOW_SECONDS, sr);
    let recon_env = carrier_onset_envelope(recon, sr, carrier_hz, frame);
    let ref_env = carrier_onset_envelope(reference, sr, carrier_hz, frame);
    let onset_correlation = correlation(&recon_env, &ref_env);

    // The onset envelope is sampled once per frame, so its clock is sr/frame;
    // the tempo fundamental (tempo_bpm/60 Hz) is one periodic component of it.
    let envelope_rate = sr / frame as f64;
    let tempo_hz = tempo_bpm / 60.0;
    let recon_tempo = energy_at_f64(&recon_env, envelope_rate, tempo_hz);
    let ref_tempo = energy_at_f64(&ref_env, envelope_rate, tempo_hz);
    let tempo_energy_ratio = ratio(recon_tempo, ref_tempo);

    StratumFidelity::Beats {
        onset_correlation: onset_correlation as f32,
        tempo_energy_ratio: tempo_energy_ratio as f32,
    }
}

fn vowel(
    f0: f64,
    formants: &[Formant],
    sr: f64,
    recon: &[f32],
    reference: &[f32],
) -> StratumFidelity {
    let nyquist = sr / 2.0;
    let mut formant_energy_ratio = Vec::with_capacity(formants.len());
    let mut envelope_sq = 0.0f64;
    for formant in formants {
        let center = f64::from(formant.center_hz);
        let half = f64::from(formant.bandwidth_hz) / 2.0;
        let low = (center - half).max(0.0);
        let high = (center + half).min(nyquist);

        // The vowel's energy sits on partial lines k·f0; sum the one-bin energy
        // of every line inside the band, on both the reconstruction and the
        // solo reference. Exact because the reference has energy only on those
        // lines. (A formant center rarely coincides with a partial exactly, so
        // the band energy — not the exact-center bin — is the robust read.)
        let mut recon_band = 0.0f64;
        let mut ref_band = 0.0f64;
        let mut k = 1u32;
        loop {
            let line = f64::from(k) * f0;
            if line > high {
                break;
            }
            if line >= low {
                recon_band += energy_at(recon, sr, line);
                ref_band += energy_at(reference, sr, line);
            }
            k += 1;
        }
        formant_energy_ratio.push(ratio(recon_band, ref_band) as f32);

        // Envelope distance: the log-energy gap in this band. Uses the band
        // energies (always non-zero — a band spans at least one partial) rather
        // than the exact center, so a formant that falls between partials does
        // not read a spurious −∞ log.
        let d = (recon_band + ENERGY_EPS).ln() - (ref_band + ENERGY_EPS).ln();
        envelope_sq += d * d;
    }
    let envelope_distance = if formants.is_empty() {
        0.0
    } else {
        (envelope_sq / formants.len() as f64).sqrt()
    };

    StratumFidelity::Vowel {
        formant_energy_ratio,
        envelope_distance: envelope_distance as f32,
    }
}

fn wash(sr: f64, recon: &[f32], reference: &[f32]) -> StratumFidelity {
    let window = seconds_to_samples(NOISE_FLOOR_WINDOW_SECONDS, sr).max(1);
    let recon_floor = noise_floor_rms(recon, window);
    let ref_floor = noise_floor_rms(reference, window);
    // 20·log10 of a ratio of RMS amplitudes = the dB gap between the floors.
    let delta = 20.0 * ((recon_floor + ENERGY_EPS) / (ref_floor + ENERGY_EPS)).log10();
    StratumFidelity::Wash {
        noise_floor_delta_db: delta as f32,
    }
}

/// Reconstruction-over-reference ratio with an epsilon-floored denominator, so a
/// near-silent reference line yields a finite ratio near zero rather than a NaN.
fn ratio(recon: f64, reference: f64) -> f64 {
    recon / (reference + ENERGY_EPS)
}

/// One-bin energy of an already-computed `f64` series (e.g. an envelope).
fn energy_at_f64(series: &[f64], rate: f64, hz: f64) -> f64 {
    if series.is_empty() {
        return 0.0;
    }
    let (mut re, mut im) = (0.0f64, 0.0f64);
    let step = std::f64::consts::TAU * hz / rate;
    for (n, &x) in series.iter().enumerate() {
        let phase = step * n as f64;
        re += x * phase.cos();
        im -= x * phase.sin();
    }
    (re * re + im * im).sqrt() / series.len() as f64
}

/// Lowest per-window RMS over consecutive non-overlapping `window`-sample
/// blocks — the noise-floor estimate (a high-percentile-of-quiet-frames read,
/// here the quietest window), mirroring `helena::eval::noise_floor`'s definition
/// for a mono clip.
fn noise_floor_rms(samples: &[f32], window: usize) -> f64 {
    if samples.is_empty() {
        return 0.0;
    }
    let window = window.min(samples.len());
    let blocks = samples.len() / window;
    if blocks == 0 {
        return rms(samples);
    }
    let mut floor = f64::INFINITY;
    for b in 0..blocks {
        floor = floor.min(rms(&samples[b * window..(b + 1) * window]));
    }
    floor
}

fn rms(samples: &[f32]) -> f64 {
    let sum_sq: f64 = samples.iter().map(|&s| f64::from(s) * f64::from(s)).sum();
    (sum_sq / samples.len() as f64).sqrt()
}

fn seconds_to_samples(seconds: f64, sr: f64) -> usize {
    (seconds * sr).round().max(1.0) as usize
}

#[cfg(test)]
mod tests;

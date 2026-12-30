//! Analytic acoustic probes: typed, fingerprintable capability targets.
//!
//! A maximum-fidelity *overfit proof* asks: can the model represent nuanced,
//! layered acoustics such as oscillating harmonies, vibrating melodies, rhythmic
//! beats, and vocalic resonance at once? To make that question answerable, the
//! target must have *known structure*. A [`Probe`] is that target: a stack
//! of analytic [`Stratum`] layers rendered deterministically to [`Pcm`],
//! serializable and therefore fingerprintable (a capability experiment's
//! target is reproducible from its descriptor, NFR-010).
//!
//! **The superposition contract.** A probe's render is *bit-exactly* the
//! left-fold sum of its layers' solo renders
//! ([`Probe::render_layer`]): the cumulative effect is not an emergent hope
//! but an algebraic identity, so per-stratum fidelity diagnostics can
//! decompose a reconstruction against each layer's exact reference. Gains
//! are the caller's mix; rendering never normalizes (normalization would
//! break the identity).
//!
//! Each stratum is one contrast of the island: the harmonic stack and its
//! vibrato are the sustained interior, the beat train the breaking rhythm,
//! the vowel formants the voiced resonance, and the seeded wash the sea:
//! vast, textural, and exactly reproducible.

use serde::{Deserialize, Serialize};

use crate::error::{Error, Result};
use crate::seams::ClipDuration;
use crate::signal::{ChannelLayout, Pcm};
use crate::time::SampleRate;

/// Sinusoidal frequency modulation of a stratum's fundamental, the
/// "vibrating melody" axis.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Vibrato {
    /// Modulation rate in Hz (how fast the pitch waves).
    pub rate_hz: f32,
    /// Peak deviation of the fundamental in Hz (how far it waves).
    pub depth_hz: f32,
}

/// One partial of a harmonic stack.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Partial {
    /// Harmonic number (1 = fundamental).
    pub harmonic: u32,
    /// Linear amplitude.
    pub amplitude: f32,
}

/// One vocal-tract resonance of a vowel stratum.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct Formant {
    /// Resonance center in Hz.
    pub center_hz: f32,
    /// Resonance bandwidth in Hz (full width at half maximum).
    pub bandwidth_hz: f32,
    /// Linear gain at the center.
    pub gain: f32,
}

/// One analytic layer of a probe.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stratum {
    /// Oscillating harmonies: a stack of partials over a fundamental,
    /// optionally frequency-modulated ([`Vibrato`]).
    Harmonics {
        /// Fundamental frequency in Hz.
        f0_hz: f32,
        /// The stack, as (harmonic number, amplitude) pairs.
        partials: Vec<Partial>,
        /// Optional pitch modulation.
        vibrato: Option<Vibrato>,
    },
    /// Rhythmic beats: exponentially decaying sine clicks on a tempo grid.
    Beats {
        /// Tempo in beats per minute.
        tempo_bpm: f32,
        /// Click carrier frequency in Hz.
        carrier_hz: f32,
        /// Click energy decay time constant in seconds.
        decay_seconds: f32,
    },
    /// Vocalic resonance: a voiced source whose partial amplitudes are
    /// shaped by formant resonances (additive source–filter, no IIR state,
    /// spectrally exact for diagnostics).
    Vowel {
        /// Voicing fundamental in Hz.
        f0_hz: f32,
        /// The vocal-tract resonances.
        formants: Vec<Formant>,
    },
    /// The sea: a seeded, uniformly distributed noise wash with textural
    /// contrast, exactly reproducible from its seed.
    Wash {
        /// Deterministic noise seed.
        seed: u64,
        /// Linear amplitude.
        amplitude: f32,
    },
}

impl Stratum {
    /// Validate the stratum's rate-independent invariants.
    fn validate(&self) -> Result<()> {
        let positive = |value: f32, what: &str| -> Result<()> {
            if value.is_finite() && value > 0.0 {
                Ok(())
            } else {
                Err(Error::validation(format!(
                    "probe {what} must be finite and positive, got {value}"
                )))
            }
        };
        let non_negative = |value: f32, what: &str| -> Result<()> {
            if value.is_finite() && value >= 0.0 {
                Ok(())
            } else {
                Err(Error::validation(format!(
                    "probe {what} must be finite and non-negative, got {value}"
                )))
            }
        };
        match self {
            Stratum::Harmonics {
                f0_hz,
                partials,
                vibrato,
            } => {
                positive(*f0_hz, "harmonic f0")?;
                if partials.is_empty() {
                    return Err(Error::validation("a harmonic stack needs ≥ 1 partial"));
                }
                for partial in partials {
                    if partial.harmonic == 0 {
                        return Err(Error::validation("harmonic numbers start at 1"));
                    }
                    non_negative(partial.amplitude, "partial amplitude")?;
                }
                if let Some(v) = vibrato {
                    positive(v.rate_hz, "vibrato rate")?;
                    non_negative(v.depth_hz, "vibrato depth")?;
                    if v.depth_hz >= *f0_hz {
                        return Err(Error::validation(
                            "vibrato depth must stay below f0 (frequency must stay positive)",
                        ));
                    }
                }
                Ok(())
            }
            Stratum::Beats {
                tempo_bpm,
                carrier_hz,
                decay_seconds,
            } => {
                positive(*tempo_bpm, "tempo")?;
                positive(*carrier_hz, "beat carrier")?;
                positive(*decay_seconds, "beat decay")
            }
            Stratum::Vowel { f0_hz, formants } => {
                positive(*f0_hz, "vowel f0")?;
                if formants.is_empty() {
                    return Err(Error::validation("a vowel needs ≥ 1 formant"));
                }
                for formant in formants {
                    positive(formant.center_hz, "formant center")?;
                    positive(formant.bandwidth_hz, "formant bandwidth")?;
                    non_negative(formant.gain, "formant gain")?;
                }
                Ok(())
            }
            Stratum::Wash { amplitude, .. } => non_negative(*amplitude, "wash amplitude"),
        }
    }

    /// The highest frequency this stratum emits, for the render-time Nyquist
    /// check (vibrato excursion included).
    fn max_frequency(&self) -> f32 {
        match self {
            Stratum::Harmonics {
                f0_hz,
                partials,
                vibrato,
            } => {
                let top = partials.iter().map(|p| p.harmonic).max().unwrap_or(1) as f32;
                let excursion = vibrato.map_or(0.0, |v| v.depth_hz);
                top * (f0_hz + excursion)
            }
            Stratum::Beats { carrier_hz, .. } => *carrier_hz,
            // Vowel partials above Nyquist are skipped at render; the
            // constraint is on the fundamental itself.
            Stratum::Vowel { f0_hz, .. } => *f0_hz,
            Stratum::Wash { .. } => 0.0,
        }
    }

    /// Render `len` mono samples at `rate` into a fresh f32 buffer.
    /// Deterministic: phase accumulation and noise generation are seeded,
    /// order-fixed f64 arithmetic.
    fn render(&self, rate: SampleRate, len: usize) -> Vec<f32> {
        let sr = f64::from(rate.get());
        let mut out = vec![0.0f32; len];
        match self {
            Stratum::Harmonics {
                f0_hz,
                partials,
                vibrato,
            } => {
                let f0 = f64::from(*f0_hz);
                let mut phases = vec![0.0f64; partials.len()];
                for (n, sample) in out.iter_mut().enumerate() {
                    let t = n as f64 / sr;
                    let dev = vibrato.map_or(0.0, |v| {
                        f64::from(v.depth_hz)
                            * (std::f64::consts::TAU * f64::from(v.rate_hz) * t).sin()
                    });
                    let mut acc = 0.0f64;
                    for (partial, phase) in partials.iter().zip(phases.iter_mut()) {
                        acc += f64::from(partial.amplitude) * phase.sin();
                        *phase +=
                            std::f64::consts::TAU * f64::from(partial.harmonic) * (f0 + dev) / sr;
                    }
                    *sample = acc as f32;
                }
            }
            Stratum::Beats {
                tempo_bpm,
                carrier_hz,
                decay_seconds,
            } => {
                let period = 60.0 / f64::from(*tempo_bpm);
                for (n, sample) in out.iter_mut().enumerate() {
                    let t = n as f64 / sr;
                    // Time since the most recent beat: with decay well under
                    // the period, one click is audible at a time.
                    let t_rel = t - (t / period).floor() * period;
                    let envelope = (-t_rel / f64::from(*decay_seconds)).exp();
                    *sample = (envelope
                        * (std::f64::consts::TAU * f64::from(*carrier_hz) * t_rel).sin())
                        as f32;
                }
            }
            Stratum::Vowel { f0_hz, formants } => {
                let f0 = f64::from(*f0_hz);
                let nyquist = sr / 2.0;
                // Voiced source with 1/k tilt, partial amplitudes shaped by
                // Lorentzian resonances. The spectral envelope is exact, so
                // a diagnostic can read formants straight off the partials.
                let mut stack = Vec::new();
                let mut k = 1u32;
                while f64::from(k) * f0 < nyquist {
                    let freq = f64::from(k) * f0;
                    let mut amp = 0.0f64;
                    for formant in formants {
                        let half = f64::from(formant.bandwidth_hz) / 2.0;
                        let detune = (freq - f64::from(formant.center_hz)) / half;
                        amp += f64::from(formant.gain) / (1.0 + detune * detune);
                    }
                    stack.push((freq, amp / f64::from(k)));
                    k += 1;
                }
                let mut phases = vec![0.0f64; stack.len()];
                for sample in out.iter_mut() {
                    let mut acc = 0.0f64;
                    for ((freq, amp), phase) in stack.iter().zip(phases.iter_mut()) {
                        acc += amp * phase.sin();
                        *phase += std::f64::consts::TAU * freq / sr;
                    }
                    *sample = acc as f32;
                }
            }
            Stratum::Wash { seed, amplitude } => {
                let mut state = *seed;
                for sample in out.iter_mut() {
                    // SplitMix64: tiny, seedable, dependency-free.
                    state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    let mut z = state;
                    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                    z ^= z >> 31;
                    let unit = (z >> 11) as f64 / (1u64 << 53) as f64; // [0, 1)
                    *sample = (f64::from(*amplitude) * (2.0 * unit - 1.0)) as f32;
                }
            }
        }
        out
    }
}

/// One layer of a probe: a stratum at a mix gain.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Layer {
    stratum: Stratum,
    gain: f32,
}

impl Layer {
    /// A stratum at a finite, non-negative mix gain.
    pub fn new(stratum: Stratum, gain: f32) -> Result<Self> {
        if !(gain.is_finite() && gain >= 0.0) {
            return Err(Error::validation(format!(
                "layer gain must be finite and non-negative, got {gain}"
            )));
        }
        stratum.validate()?;
        Ok(Self { stratum, gain })
    }

    /// The layer's stratum.
    pub fn stratum(&self) -> &Stratum {
        &self.stratum
    }

    /// The layer's mix gain.
    pub fn gain(&self) -> f32 {
        self.gain
    }
}

/// A layered analytic target for fidelity experiments.
///
/// Invariants (enforced at construction and re-proven on deserialization):
/// at least one layer, every layer validated. Rendering demands every
/// stratum's top frequency clear Nyquist at the chosen rate.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "ProbeRepr")]
pub struct Probe {
    layers: Vec<Layer>,
}

impl Probe {
    /// Stack layers into a probe.
    pub fn new(layers: Vec<Layer>) -> Result<Self> {
        if layers.is_empty() {
            return Err(Error::validation("a probe needs at least one layer"));
        }
        Ok(Self { layers })
    }

    /// The layers, in mix order.
    pub fn layers(&self) -> &[Layer] {
        &self.layers
    }

    /// Render one layer solo, the per-stratum reference a fidelity
    /// diagnostic decomposes against. Mono at `rate` for `duration`.
    pub fn render_layer(
        &self,
        index: usize,
        rate: SampleRate,
        duration: ClipDuration,
    ) -> Result<Pcm> {
        let layer = self.layers.get(index).ok_or_else(|| {
            Error::validation(format!(
                "probe has {} layers; no layer {index}",
                self.layers.len()
            ))
        })?;
        self.check_nyquist(rate)?;
        let len = samples_for(rate, duration);
        let mut buffer = layer.stratum.render(rate, len);
        for sample in &mut buffer {
            *sample *= layer.gain;
        }
        Pcm::new(rate, ChannelLayout::Mono, buffer)
    }

    /// Render the full stack.
    ///
    /// **Superposition contract**: this is bit-exactly the left-fold sum of
    /// [`render_layer`](Self::render_layer) over all layers, verified by
    /// this module's tests, relied on by per-stratum diagnostics.
    pub fn render(&self, rate: SampleRate, duration: ClipDuration) -> Result<Pcm> {
        self.check_nyquist(rate)?;
        let len = samples_for(rate, duration);
        let mut mix = vec![0.0f32; len];
        for layer in &self.layers {
            let buffer = layer.stratum.render(rate, len);
            for (out, sample) in mix.iter_mut().zip(buffer) {
                *out += layer.gain * sample;
            }
        }
        Pcm::new(rate, ChannelLayout::Mono, mix)
    }

    fn check_nyquist(&self, rate: SampleRate) -> Result<()> {
        let nyquist = f64::from(rate.get()) / 2.0;
        for (i, layer) in self.layers.iter().enumerate() {
            let top = f64::from(layer.stratum.max_frequency());
            if top >= nyquist {
                return Err(Error::validation(format!(
                    "layer {i} reaches {top} Hz, at or above Nyquist ({nyquist} Hz) for {rate}"
                )));
            }
        }
        Ok(())
    }
}

fn samples_for(rate: SampleRate, duration: ClipDuration) -> usize {
    (f64::from(duration.seconds()) * f64::from(rate.get())).round() as usize
}

/// Wire form, routed back through the validating constructors so a
/// hand-written probe descriptor with an illegal stratum fails closed.
#[derive(Deserialize)]
struct ProbeRepr {
    layers: Vec<LayerRepr>,
}

#[derive(Deserialize)]
struct LayerRepr {
    stratum: Stratum,
    gain: f32,
}

impl TryFrom<ProbeRepr> for Probe {
    type Error = Error;

    fn try_from(repr: ProbeRepr) -> Result<Self> {
        Probe::new(
            repr.layers
                .into_iter()
                .map(|layer| Layer::new(layer.stratum, layer.gain))
                .collect::<Result<Vec<_>>>()?,
        )
    }
}

#[cfg(test)]
mod tests;

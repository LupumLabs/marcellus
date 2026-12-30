use std::fmt;

use burn::config::{Config, config_to_json};
use burn::prelude::*;
use burn::tensor::TensorData;
use helena::{Error, Result};
use serde::{Deserialize, Serialize};

use super::filterbank;
use super::synth::NoiseBandSynth;

/// Upper bound on band count. The active rank of a RAVE-lineage latent collapses to
/// tens of dimensions; a few hundred bands is already generous for texture.
const MAX_BANDS: usize = 1 << 10;
/// Upper bound on output channels. Stereo is the immediate use case; the cap leaves
/// room for later analysis bands without allowing the noise table product to explode.
const MAX_CHANNELS: usize = 64;
/// Upper bound on FIR taps. Longer filters sharpen low-band resolution at a linear
/// precompute and per-band-latency cost; the cap fails closed on a pathological config.
const MAX_FILTER_TAPS: usize = 1 << 13;
/// Upper bound on the upsampling hop (audio samples per amplitude frame).
const MAX_HOP: usize = 1 << 14;
/// Upper bound on the per-band precomputed noise-table length.
const MAX_NOISE_LEN: usize = 1 << 22;
/// Upper bound on the resident noise table in samples (`channels * bands * noise_len`).
/// At f32 this caps the constant buffer near 256 MiB; the per-knob caps alone leave
/// the *product* unbounded, which this closes.
const MAX_NOISE_SAMPLES: usize = 1 << 26;
/// Upper bound on filterbank construction work (`channels * bands * noise_len *
/// filter_taps` FIR multiply-adds), bounding init latency to seconds. The per-knob
/// caps leave the product unbounded, which this closes.
const MAX_FILTER_WORK: usize = 1 << 34;
/// Smallest sample rate with a positive Nyquist; realistic audio rates are far higher.
const MIN_SAMPLE_RATE: u32 = 2;

/// How white-noise excitations are drawn across frequency bands inside a channel.
///
/// `Shared` (default) filters one seeded white-noise stream per output channel
/// through every band FIR, preserving prior checkpoint and recipe behavior.
/// `IndependentPerBand` draws a distinct deterministic white-noise stream per
/// `(channel, band)` pair so adjacent bands sum incoherently in power rather than
/// interfering through shared carrier phase.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NoiseBandExcitation {
    #[default]
    Shared,
    IndependentPerBand,
}

impl NoiseBandExcitation {
    /// Whether this policy uses the legacy shared per-channel white-noise stream.
    pub const fn is_shared(&self) -> bool {
        matches!(self, Self::Shared)
    }
}

/// Configuration for a [`NoiseBandSynth`].
///
/// The defaults (64 log-spaced bands, 257-tap filters, hop 256 at 16 kHz) are the
/// starting point named in the SYNTH-4b plan, not tuned constants: band count and
/// filter length are quality/compute knobs to *measure on the target textural data*,
/// per the brief's standing caveat. `sample_rate` has no default because the band
/// layout hangs off the Nyquist frequency and should track the dataset, not a guess.
///
/// Use [`new`](Self::new) and `with_*` setters outside this crate; the struct is
/// non-exhaustive so additive config fields do not become downstream source breaks.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct NoiseBandSynthConfig {
    /// Audio sample rate in Hz; sets the Nyquist frequency the top band reaches.
    pub sample_rate: u32,
    /// Output channel count. `1` is mono, `2` is stereo; each channel gets its own
    /// seeded per-band noise table and amplitude envelope.
    pub channels: usize,
    /// Number of log-spaced frequency bands.
    pub bands: usize,
    /// FIR taps per band filter. Must be odd, for a symmetric linear-phase kernel.
    pub filter_taps: usize,
    /// Audio samples synthesized per amplitude frame (the upsampling factor and the
    /// decoder's compression ratio).
    pub hop: usize,
    /// Length of the precomputed per-band noise table; looped to cover longer outputs.
    pub noise_len: usize,
    /// Lowest band edge in Hz. ~20 Hz is the bottom of human hearing.
    pub low_hz: f64,
    /// Seed for the fixed noise excitation. Regenerated from this seed at every
    /// construction, so it never needs serializing.
    pub seed: u64,
    /// Noise excitation sharing policy across bands within each output channel.
    /// Defaults to [`NoiseBandExcitation::Shared`]. Serializes as the legacy 8-field
    /// object when `Shared`, and as a tagged `{ excitation, synth }` object when
    /// `IndependentPerBand` so legacy readers fail closed instead of silently
    /// ignoring the field and reconstructing shared noise.
    pub excitation: NoiseBandExcitation,
}

fn next_bounded_field<'de, A, T>(
    map: &mut A,
    field: &'static str,
) -> std::result::Result<T, A::Error>
where
    A: serde::de::MapAccess<'de>,
    T: Deserialize<'de>,
{
    use serde::de::Error as _;

    map.next_value::<T>()
        .map_err(|_| A::Error::custom(format!("invalid value for NoiseBandSynthConfig.{field}")))
}

fn next_bounded_seq<'de, A, T>(
    seq: &mut A,
    index: usize,
    field: &'static str,
) -> std::result::Result<T, A::Error>
where
    A: serde::de::SeqAccess<'de>,
    T: Deserialize<'de>,
{
    use serde::de::Error as _;

    match seq.next_element::<T>() {
        Ok(Some(v)) => Ok(v),
        Ok(None) => Err(A::Error::invalid_length(
            index,
            &"8 NoiseBandSynthConfig parameters",
        )),
        Err(_) => Err(A::Error::custom(format!(
            "invalid value for NoiseBandSynthConfig.{field}"
        ))),
    }
}

#[derive(Serialize)]
struct NoiseBandSynthParamsWire {
    sample_rate: u32,
    channels: usize,
    bands: usize,
    filter_taps: usize,
    hop: usize,
    noise_len: usize,
    low_hz: f64,
    seed: u64,
}

impl<'de> Deserialize<'de> for NoiseBandSynthParamsWire {
    fn deserialize<D>(deserializer: D) -> std::result::Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct ParamsVisitor;

        impl<'de> serde::de::Visitor<'de> for ParamsVisitor {
            type Value = NoiseBandSynthParamsWire;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a NoiseBandSynthConfig parameter map")
            }

            fn visit_map<A>(self, mut map: A) -> std::result::Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                use serde::de::Error as _;

                let mut sample_rate: Option<u32> = None;
                let mut channels: Option<usize> = None;
                let mut bands: Option<usize> = None;
                let mut filter_taps: Option<usize> = None;
                let mut hop: Option<usize> = None;
                let mut noise_len: Option<usize> = None;
                let mut low_hz: Option<f64> = None;
                let mut seed: Option<u64> = None;

                while let Some(key) = map.next_key::<String>()? {
                    match key.as_str() {
                        "sample_rate" => {
                            if sample_rate.is_some() {
                                return Err(A::Error::duplicate_field("sample_rate"));
                            }
                            sample_rate = Some(next_bounded_field(&mut map, "sample_rate")?);
                        }
                        "channels" => {
                            if channels.is_some() {
                                return Err(A::Error::duplicate_field("channels"));
                            }
                            channels = Some(next_bounded_field(&mut map, "channels")?);
                        }
                        "bands" => {
                            if bands.is_some() {
                                return Err(A::Error::duplicate_field("bands"));
                            }
                            bands = Some(next_bounded_field(&mut map, "bands")?);
                        }
                        "filter_taps" => {
                            if filter_taps.is_some() {
                                return Err(A::Error::duplicate_field("filter_taps"));
                            }
                            filter_taps = Some(next_bounded_field(&mut map, "filter_taps")?);
                        }
                        "hop" => {
                            if hop.is_some() {
                                return Err(A::Error::duplicate_field("hop"));
                            }
                            hop = Some(next_bounded_field(&mut map, "hop")?);
                        }
                        "noise_len" => {
                            if noise_len.is_some() {
                                return Err(A::Error::duplicate_field("noise_len"));
                            }
                            noise_len = Some(next_bounded_field(&mut map, "noise_len")?);
                        }
                        "low_hz" => {
                            if low_hz.is_some() {
                                return Err(A::Error::duplicate_field("low_hz"));
                            }
                            low_hz = Some(next_bounded_field(&mut map, "low_hz")?);
                        }
                        "seed" => {
                            if seed.is_some() {
                                return Err(A::Error::duplicate_field("seed"));
                            }
                            seed = Some(next_bounded_field(&mut map, "seed")?);
                        }
                        _ => {
                            return Err(A::Error::custom("unknown field in NoiseBandSynthConfig"));
                        }
                    }
                }

                Ok(NoiseBandSynthParamsWire {
                    sample_rate: sample_rate
                        .ok_or_else(|| A::Error::missing_field("sample_rate"))?,
                    channels: channels.ok_or_else(|| A::Error::missing_field("channels"))?,
                    bands: bands.ok_or_else(|| A::Error::missing_field("bands"))?,
                    filter_taps: filter_taps
                        .ok_or_else(|| A::Error::missing_field("filter_taps"))?,
                    hop: hop.ok_or_else(|| A::Error::missing_field("hop"))?,
                    noise_len: noise_len.ok_or_else(|| A::Error::missing_field("noise_len"))?,
                    low_hz: low_hz.ok_or_else(|| A::Error::missing_field("low_hz"))?,
                    seed: seed.ok_or_else(|| A::Error::missing_field("seed"))?,
                })
            }
        }

        deserializer.deserialize_map(ParamsVisitor)
    }
}

#[derive(Serialize)]
#[serde(tag = "excitation", rename_all = "snake_case")]
enum NoiseBandSynthTaggedWire<'a> {
    IndependentPerBand { synth: &'a NoiseBandSynthParamsWire },
}

impl Serialize for NoiseBandSynthConfig {
    fn serialize<S>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let params = NoiseBandSynthParamsWire {
            sample_rate: self.sample_rate,
            channels: self.channels,
            bands: self.bands,
            filter_taps: self.filter_taps,
            hop: self.hop,
            noise_len: self.noise_len,
            low_hz: self.low_hz,
            seed: self.seed,
        };
        match self.excitation {
            NoiseBandExcitation::Shared => params.serialize(serializer),
            NoiseBandExcitation::IndependentPerBand => {
                NoiseBandSynthTaggedWire::IndependentPerBand { synth: &params }
                    .serialize(serializer)
            }
        }
    }
}

impl<'de> Deserialize<'de> for NoiseBandSynthConfig {
    fn deserialize<D>(deserializer: D) -> std::result::Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct SynthConfigVisitor;

        impl<'de> serde::de::Visitor<'de> for SynthConfigVisitor {
            type Value = NoiseBandSynthConfig;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(
                    "a legacy NoiseBandSynthConfig map or 8-element sequence, or a tagged independent_per_band synth map",
                )
            }

            fn visit_seq<A>(self, mut seq: A) -> std::result::Result<Self::Value, A::Error>
            where
                A: serde::de::SeqAccess<'de>,
            {
                use serde::de::Error as _;

                let sample_rate = next_bounded_seq(&mut seq, 0, "sample_rate")?;
                let channels = next_bounded_seq(&mut seq, 1, "channels")?;
                let bands = next_bounded_seq(&mut seq, 2, "bands")?;
                let filter_taps = next_bounded_seq(&mut seq, 3, "filter_taps")?;
                let hop = next_bounded_seq(&mut seq, 4, "hop")?;
                let noise_len = next_bounded_seq(&mut seq, 5, "noise_len")?;
                let low_hz = next_bounded_seq(&mut seq, 6, "low_hz")?;
                let seed = next_bounded_seq(&mut seq, 7, "seed")?;
                if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                    return Err(A::Error::invalid_length(9, &self));
                }
                Ok(NoiseBandSynthConfig {
                    sample_rate,
                    channels,
                    bands,
                    filter_taps,
                    hop,
                    noise_len,
                    low_hz,
                    seed,
                    excitation: NoiseBandExcitation::Shared,
                })
            }

            fn visit_map<A>(self, mut map: A) -> std::result::Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                use serde::de::Error as _;

                let mut excitation: Option<String> = None;
                let mut synth: Option<NoiseBandSynthParamsWire> = None;
                let mut sample_rate: Option<u32> = None;
                let mut channels: Option<usize> = None;
                let mut bands: Option<usize> = None;
                let mut filter_taps: Option<usize> = None;
                let mut hop: Option<usize> = None;
                let mut noise_len: Option<usize> = None;
                let mut low_hz: Option<f64> = None;
                let mut seed: Option<u64> = None;

                while let Some(key) = map.next_key::<String>()? {
                    match key.as_str() {
                        "excitation" => {
                            if excitation.is_some() {
                                return Err(A::Error::duplicate_field("excitation"));
                            }
                            excitation = Some(next_bounded_field(&mut map, "excitation")?);
                        }
                        "synth" => {
                            if synth.is_some() {
                                return Err(A::Error::duplicate_field("synth"));
                            }
                            synth = Some(next_bounded_field(&mut map, "synth")?);
                        }
                        "sample_rate" => {
                            if sample_rate.is_some() {
                                return Err(A::Error::duplicate_field("sample_rate"));
                            }
                            sample_rate = Some(next_bounded_field(&mut map, "sample_rate")?);
                        }
                        "channels" => {
                            if channels.is_some() {
                                return Err(A::Error::duplicate_field("channels"));
                            }
                            channels = Some(next_bounded_field(&mut map, "channels")?);
                        }
                        "bands" => {
                            if bands.is_some() {
                                return Err(A::Error::duplicate_field("bands"));
                            }
                            bands = Some(next_bounded_field(&mut map, "bands")?);
                        }
                        "filter_taps" => {
                            if filter_taps.is_some() {
                                return Err(A::Error::duplicate_field("filter_taps"));
                            }
                            filter_taps = Some(next_bounded_field(&mut map, "filter_taps")?);
                        }
                        "hop" => {
                            if hop.is_some() {
                                return Err(A::Error::duplicate_field("hop"));
                            }
                            hop = Some(next_bounded_field(&mut map, "hop")?);
                        }
                        "noise_len" => {
                            if noise_len.is_some() {
                                return Err(A::Error::duplicate_field("noise_len"));
                            }
                            noise_len = Some(next_bounded_field(&mut map, "noise_len")?);
                        }
                        "low_hz" => {
                            if low_hz.is_some() {
                                return Err(A::Error::duplicate_field("low_hz"));
                            }
                            low_hz = Some(next_bounded_field(&mut map, "low_hz")?);
                        }
                        "seed" => {
                            if seed.is_some() {
                                return Err(A::Error::duplicate_field("seed"));
                            }
                            seed = Some(next_bounded_field(&mut map, "seed")?);
                        }
                        _ => {
                            return Err(A::Error::custom("unknown field in NoiseBandSynthConfig"));
                        }
                    }
                }

                let has_flat_field = sample_rate.is_some()
                    || channels.is_some()
                    || bands.is_some()
                    || filter_taps.is_some()
                    || hop.is_some()
                    || noise_len.is_some()
                    || low_hz.is_some()
                    || seed.is_some();

                if let Some(tag) = excitation {
                    if tag != "independent_per_band" {
                        return Err(A::Error::custom(
                            "expected excitation \"independent_per_band\"",
                        ));
                    }
                    if has_flat_field {
                        return Err(A::Error::custom(
                            "tagged independent_per_band synth cannot mix top-level parameter fields",
                        ));
                    }
                    let synth = synth.ok_or_else(|| A::Error::missing_field("synth"))?;
                    return Ok(NoiseBandSynthConfig {
                        sample_rate: synth.sample_rate,
                        channels: synth.channels,
                        bands: synth.bands,
                        filter_taps: synth.filter_taps,
                        hop: synth.hop,
                        noise_len: synth.noise_len,
                        low_hz: synth.low_hz,
                        seed: synth.seed,
                        excitation: NoiseBandExcitation::IndependentPerBand,
                    });
                }

                if synth.is_some() {
                    return Err(A::Error::missing_field("excitation"));
                }

                Ok(NoiseBandSynthConfig {
                    sample_rate: sample_rate
                        .ok_or_else(|| A::Error::missing_field("sample_rate"))?,
                    channels: channels.ok_or_else(|| A::Error::missing_field("channels"))?,
                    bands: bands.ok_or_else(|| A::Error::missing_field("bands"))?,
                    filter_taps: filter_taps
                        .ok_or_else(|| A::Error::missing_field("filter_taps"))?,
                    hop: hop.ok_or_else(|| A::Error::missing_field("hop"))?,
                    noise_len: noise_len.ok_or_else(|| A::Error::missing_field("noise_len"))?,
                    low_hz: low_hz.ok_or_else(|| A::Error::missing_field("low_hz"))?,
                    seed: seed.ok_or_else(|| A::Error::missing_field("seed"))?,
                    excitation: NoiseBandExcitation::Shared,
                })
            }
        }

        const STRUCT_FIELDS: &[&str] = &[
            "sample_rate",
            "channels",
            "bands",
            "filter_taps",
            "hop",
            "noise_len",
            "low_hz",
            "seed",
            "excitation",
            "synth",
        ];
        deserializer.deserialize_struct("NoiseBandSynthConfig", STRUCT_FIELDS, SynthConfigVisitor)
    }
}

impl fmt::Display for NoiseBandSynthConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&config_to_json(self))
    }
}

impl Config for NoiseBandSynthConfig {}

impl NoiseBandSynthConfig {
    /// Build a synth configuration at `sample_rate` with the standard defaults.
    pub fn new(sample_rate: u32) -> Self {
        Self {
            sample_rate,
            channels: 1,
            bands: 64,
            filter_taps: 257,
            hop: 256,
            noise_len: 65_536,
            low_hz: 20.0,
            seed: 0xB17E_5EED,
            excitation: NoiseBandExcitation::Shared,
        }
    }

    pub fn with_channels(mut self, channels: usize) -> Self {
        self.channels = channels;
        self
    }

    pub fn with_bands(mut self, bands: usize) -> Self {
        self.bands = bands;
        self
    }

    pub fn with_filter_taps(mut self, filter_taps: usize) -> Self {
        self.filter_taps = filter_taps;
        self
    }

    pub fn with_hop(mut self, hop: usize) -> Self {
        self.hop = hop;
        self
    }

    pub fn with_noise_len(mut self, noise_len: usize) -> Self {
        self.noise_len = noise_len;
        self
    }

    pub fn with_low_hz(mut self, low_hz: f64) -> Self {
        self.low_hz = low_hz;
        self
    }

    pub fn with_seed(mut self, seed: u64) -> Self {
        self.seed = seed;
        self
    }

    pub fn with_excitation(mut self, excitation: NoiseBandExcitation) -> Self {
        self.excitation = excitation;
        self
    }

    /// Nyquist frequency in Hz; the top band's upper edge.
    fn nyquist(&self) -> f64 {
        self.sample_rate as f64 / 2.0
    }

    /// Check the construction invariants [`try_init`](Self::try_init) relies on, as
    /// a typed error, so a config-driven caller fails closed with
    /// [`Error::Validation`](helena::Error::Validation) at the trust boundary
    /// instead of tripping a panic deep in construction.
    pub fn validate(&self) -> Result<()> {
        if self.sample_rate < MIN_SAMPLE_RATE {
            return Err(Error::validation(format!(
                "sample_rate must be >= {MIN_SAMPLE_RATE}"
            )));
        }
        if self.channels == 0 || self.channels > MAX_CHANNELS {
            return Err(Error::validation(format!(
                "channels must be in 1..={MAX_CHANNELS}"
            )));
        }
        if self.bands == 0 || self.bands > MAX_BANDS {
            return Err(Error::validation(format!(
                "bands must be in 1..={MAX_BANDS}"
            )));
        }
        if self.filter_taps < 3 || self.filter_taps > MAX_FILTER_TAPS {
            return Err(Error::validation(format!(
                "filter_taps must be in 3..={MAX_FILTER_TAPS}"
            )));
        }
        if self.filter_taps.is_multiple_of(2) {
            return Err(Error::validation(
                "filter_taps must be odd for a symmetric linear-phase FIR",
            ));
        }
        if self.hop == 0 || self.hop > MAX_HOP {
            return Err(Error::validation(format!("hop must be in 1..={MAX_HOP}")));
        }
        // A valid (no-pad) convolution needs `noise_len + taps - 1` excitation
        // samples to yield `noise_len` per band; require at least one full band so
        // the table is never shorter than a single filter response.
        if self.noise_len < self.filter_taps || self.noise_len > MAX_NOISE_LEN {
            return Err(Error::validation(format!(
                "noise_len must be in filter_taps..={MAX_NOISE_LEN}"
            )));
        }
        if !self.low_hz.is_finite() || self.low_hz <= 0.0 || self.low_hz >= self.nyquist() {
            return Err(Error::validation(format!(
                "low_hz must be finite and in (0, {}) (the Nyquist frequency)",
                self.nyquist()
            )));
        }
        // The per-knob caps bound each dimension; these bound their *products*, so a
        // config that validates cannot allocate a multi-GiB noise table (`channels *
        // bands * noise_len` resident samples) or stall `init` for minutes (`channels *
        // bands * noise_len * filter_taps` FIR multiply-adds). `checked_mul` keeps the
        // guard itself overflow-free.
        let samples = self
            .channels
            .checked_mul(self.bands)
            .and_then(|v| v.checked_mul(self.noise_len))
            .filter(|&s| s <= MAX_NOISE_SAMPLES)
            .ok_or_else(|| {
                Error::validation(format!(
                    "channels * bands * noise_len must be <= {MAX_NOISE_SAMPLES} samples"
                ))
            })?;
        if samples
            .checked_mul(self.filter_taps)
            .is_none_or(|work| work > MAX_FILTER_WORK)
        {
            return Err(Error::validation(format!(
                "channels * bands * noise_len * filter_taps must be <= {MAX_FILTER_WORK} multiply-adds"
            )));
        }
        Ok(())
    }

    /// Validate and initialize the synthesizer on `device` (no panic path): design
    /// the log-spaced FIR filterbank, draw the seeded noise, filter it into the
    /// per-band noise table, and precompute the interpolation ramp, all as
    /// gradient-free constants.
    ///
    /// Returns [`Error::Validation`] if [`validate`](Self::validate) rejects the
    /// config; a validated config is the only thing this builds.
    pub fn try_init(&self, device: &Device) -> Result<NoiseBandSynth> {
        self.validate()?;

        let sample_rate = self.sample_rate as f64;
        let edges = filterbank::log_band_edges(self.low_hz, self.nyquist(), self.bands);
        let firs: Vec<Vec<f64>> = (0..self.bands)
            .map(|b| {
                filterbank::bandpass_fir(edges[b], edges[b + 1], sample_rate, self.filter_taps)
            })
            .collect();
        let excitation_len = self.noise_len + self.filter_taps - 1;
        let mut noise = vec![0f64; excitation_len];
        let mut bands_flat = vec![0f32; self.channels * self.bands * self.noise_len];
        for channel in 0..self.channels {
            let channel_base = channel * self.bands * self.noise_len;
            match self.excitation {
                NoiseBandExcitation::Shared => {
                    let seed = self.seed ^ (channel as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
                    filterbank::fill_seeded_noise(seed, &mut noise);
                    for (band, fir) in firs.iter().enumerate() {
                        let start = channel_base + band * self.noise_len;
                        filterbank::filter_band_into(
                            &noise,
                            fir,
                            &mut bands_flat[start..start + self.noise_len],
                        );
                    }
                }
                NoiseBandExcitation::IndependentPerBand => {
                    for (band, fir) in firs.iter().enumerate() {
                        let seed = independent_band_seed(self.seed, channel, band);
                        filterbank::fill_seeded_noise(seed, &mut noise);
                        let start = channel_base + band * self.noise_len;
                        filterbank::filter_band_into(
                            &noise,
                            fir,
                            &mut bands_flat[start..start + self.noise_len],
                        );
                    }
                }
            }
        }
        let noise_bands = Tensor::from_data(
            TensorData::new(bands_flat, [self.channels * self.bands, self.noise_len]),
            device,
        );

        let ramp: Vec<f32> = (0..self.hop).map(|j| j as f32 / self.hop as f32).collect();
        let one_minus: Vec<f32> = ramp.iter().map(|r| 1.0 - r).collect();
        let ramp = Tensor::from_data(TensorData::new(ramp, [1, 1, 1, self.hop]), device);
        let one_minus_ramp =
            Tensor::from_data(TensorData::new(one_minus, [1, 1, 1, self.hop]), device);

        let edges = edges.into_iter().map(|e| e as f32).collect();
        Ok(NoiseBandSynth::new(
            noise_bands,
            ramp,
            one_minus_ramp,
            edges,
            self.sample_rate,
            self.channels,
            self.bands,
            self.hop,
            self.noise_len,
        ))
    }
}

/// Derive a collision-free deterministic seed for `(channel, band)` via SplitMix64.
///
/// Both `channel` and `band` are validated `<= 1024`, so `(channel << 32) | band` is
/// injective; multiplying by an odd constant and applying the SplitMix64 bijection
/// guarantees distinct streams for every `(channel, band)` pair.
fn independent_band_seed(base_seed: u64, channel: usize, band: usize) -> u64 {
    let index = ((channel as u64) << 32) | (band as u64);
    let mut z = base_seed
        .wrapping_add(0xD1B5_4A32_D192_ED03)
        .wrapping_add(index.wrapping_mul(0x9E37_79B9_7F4A_7C15));
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn standard_config_validates() {
        assert!(NoiseBandSynthConfig::new(16_000).validate().is_ok());
    }

    #[test]
    fn rejects_zero_or_oversized_bands() {
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_bands(0)
                .validate()
                .is_err()
        );
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_bands(MAX_BANDS + 1)
                .validate()
                .is_err()
        );
    }

    #[test]
    fn rejects_zero_or_oversized_channels() {
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_channels(0)
                .validate()
                .is_err()
        );
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_channels(MAX_CHANNELS + 1)
                .validate()
                .is_err()
        );
    }

    #[test]
    fn rejects_even_or_tiny_filter() {
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_filter_taps(256)
                .validate()
                .is_err(),
            "even taps have no center for a symmetric FIR"
        );
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_filter_taps(1)
                .validate()
                .is_err()
        );
    }

    #[test]
    fn rejects_zero_hop() {
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_hop(0)
                .validate()
                .is_err()
        );
    }

    #[test]
    fn rejects_noise_table_shorter_than_filter() {
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_filter_taps(257)
                .with_noise_len(128)
                .validate()
                .is_err()
        );
    }

    #[test]
    fn rejects_low_edge_at_or_above_nyquist() {
        // Nyquist at 16 kHz is 8 kHz.
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_low_hz(8_000.0)
                .validate()
                .is_err()
        );
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_low_hz(0.0)
                .validate()
                .is_err()
        );
        assert!(
            NoiseBandSynthConfig::new(16_000)
                .with_low_hz(f64::NAN)
                .validate()
                .is_err()
        );
    }

    #[test]
    fn rejects_sub_minimum_sample_rate() {
        assert!(NoiseBandSynthConfig::new(1).validate().is_err());
    }

    #[test]
    fn rejects_combinatorial_buffer_blowup() {
        // Each knob is within its own cap, but `bands * noise_len` exceeds the
        // resident-table cap: a config that would allocate a multi-GiB constant.
        let cfg = NoiseBandSynthConfig::new(16_000)
            .with_bands(MAX_BANDS)
            .with_noise_len(1 << 20)
            .with_filter_taps(3);
        assert!(cfg.bands <= MAX_BANDS && cfg.noise_len <= MAX_NOISE_LEN);
        assert!(cfg.bands * cfg.noise_len > MAX_NOISE_SAMPLES);
        assert!(cfg.validate().is_err());
    }

    #[test]
    fn rejects_combinatorial_work_blowup() {
        // `bands * noise_len` stays under the buffer cap, but multiplying by the
        // (legal) tap count exceeds the construction-work cap: a config that would
        // stall `init` rather than OOM.
        let cfg = NoiseBandSynthConfig::new(16_000)
            .with_bands(32)
            .with_noise_len(1 << 20)
            .with_filter_taps(8_191);
        assert!(cfg.bands * cfg.noise_len <= MAX_NOISE_SAMPLES);
        assert!(cfg.bands * cfg.noise_len * cfg.filter_taps > MAX_FILTER_WORK);
        assert!(cfg.validate().is_err());
    }

    #[test]
    fn excitation_defaults_to_shared_and_legacy_readers_reject_independent() {
        // Exact mirror of the pre-change Burn-derived serializer/deserializer.
        #[derive(Serialize, Deserialize)]
        #[allow(dead_code)]
        struct LegacyBurnSynthConfig {
            sample_rate: u32,
            channels: usize,
            bands: usize,
            filter_taps: usize,
            hop: usize,
            noise_len: usize,
            low_hz: f64,
            seed: u64,
        }

        let shared = NoiseBandSynthConfig::new(16_000);
        assert_eq!(shared.excitation, NoiseBandExcitation::Shared);
        let legacy_mirror = LegacyBurnSynthConfig {
            sample_rate: shared.sample_rate,
            channels: shared.channels,
            bands: shared.bands,
            filter_taps: shared.filter_taps,
            hop: shared.hop,
            noise_len: shared.noise_len,
            low_hz: shared.low_hz,
            seed: shared.seed,
        };
        assert_eq!(
            serde_json::to_vec(&shared).unwrap(),
            serde_json::to_vec(&legacy_mirror).unwrap(),
            "shared serialization bytes (including field order) must match pre-change output"
        );
        let shared_json = serde_json::to_value(&shared).unwrap();
        assert!(
            shared_json.get("excitation").is_none(),
            "shared excitation must stay omitted to preserve legacy recipes"
        );
        assert!(serde_json::from_value::<LegacyBurnSynthConfig>(shared_json.clone()).is_ok());
        let reloaded_legacy: NoiseBandSynthConfig = serde_json::from_value(shared_json).unwrap();
        assert_eq!(reloaded_legacy, shared);

        let indep = shared
            .clone()
            .with_excitation(NoiseBandExcitation::IndependentPerBand);
        let indep_json = serde_json::to_value(&indep).unwrap();
        assert_eq!(indep_json["excitation"], "independent_per_band");
        assert!(indep_json["synth"].is_object());
        // Legacy readers must fail closed instead of silently dropping excitation and
        // reconstructing shared noise.
        assert!(
            serde_json::from_value::<LegacyBurnSynthConfig>(indep_json.clone()).is_err(),
            "legacy Burn-derived reader must reject independent_per_band wire format"
        );
        let reloaded_indep: NoiseBandSynthConfig = serde_json::from_value(indep_json).unwrap();
        assert_eq!(reloaded_indep, indep);

        // Ambiguous flat wire representations (including flat independent_per_band or
        // flat shared) must fail closed on direct deserialization so checkpoints cannot
        // cross-interpret between legacy and current readers.
        for flat_val in [
            serde_json::json!("independent_per_band"),
            serde_json::json!("shared"),
            serde_json::Value::Null,
            serde_json::json!("unknown_mode"),
        ] {
            let mut flat = serde_json::to_value(&shared).unwrap();
            flat["excitation"] = flat_val;
            assert!(
                serde_json::from_value::<NoiseBandSynthConfig>(flat).is_err(),
                "flat excitation wire form must be rejected at checkpoint decode boundary"
            );
        }

        // Legacy 8-element positional JSON sequence still decodes as Shared; extra elements fail.
        let seq_legacy: NoiseBandSynthConfig =
            serde_json::from_str("[16000,1,64,257,256,65536,20.0,42]").unwrap();
        assert_eq!(seq_legacy, NoiseBandSynthConfig::new(16_000).with_seed(42));
        assert!(
            serde_json::from_str::<NoiseBandSynthConfig>(
                r#"[16000,1,64,257,256,65536,20.0,42,"independent_per_band"]"#
            )
            .is_err()
        );
        assert!(
            serde_json::from_str::<NoiseBandSynthConfig>("[16000,1,64,257,256,65536,20.0]")
                .is_err()
        );

        for bad_tag in [
            serde_json::json!("shared"),
            serde_json::json!(0),
            serde_json::Value::Null,
        ] {
            let tagged_bad = serde_json::json!({
                "excitation": bad_tag,
                "synth": serde_json::to_value(&shared).unwrap()
            });
            assert!(
                serde_json::from_value::<NoiseBandSynthConfig>(tagged_bad).is_err(),
                "malformed tagged excitation must be rejected"
            );
        }

        // Malformed oversized tag or unknown key with control characters must produce
        // bounded, control-free diagnostics on both legacy and tagged maps.
        let long_ctrl = format!("bad\n\x1b[31m{}", "x".repeat(4_096));
        let mut legacy_unknown = serde_json::to_value(&shared).unwrap();
        legacy_unknown[&long_ctrl] = serde_json::json!(1);
        let mut legacy_bad_num = serde_json::to_value(&shared).unwrap();
        legacy_bad_num["sample_rate"] = serde_json::json!(&long_ctrl);
        let mut nested_unknown = serde_json::to_value(&indep).unwrap();
        nested_unknown["synth"][&long_ctrl] = serde_json::json!(1);
        let mut nested_bad_num = serde_json::to_value(&indep).unwrap();
        nested_bad_num["synth"]["sample_rate"] = serde_json::json!(&long_ctrl);
        let tagged_bad_synth = serde_json::json!({
            "excitation": "independent_per_band",
            "synth": &long_ctrl
        });
        let tagged_ctrl = serde_json::json!({
            "excitation": long_ctrl,
            "synth": serde_json::to_value(&shared).unwrap()
        });
        for malformed in [
            legacy_unknown,
            legacy_bad_num,
            nested_unknown,
            nested_bad_num,
            tagged_bad_synth,
            tagged_ctrl,
        ] {
            let err_str = serde_json::from_value::<NoiseBandSynthConfig>(malformed)
                .unwrap_err()
                .to_string();
            assert!(
                err_str.len() < 256,
                "diagnostic too long: {}",
                err_str.len()
            );
            assert!(
                !err_str.chars().any(char::is_control),
                "control char in error: {err_str:?}"
            );
        }
    }

    #[test]
    fn shared_excitation_matches_legacy_reference_bit_for_bit() {
        use rand::rngs::StdRng;
        use rand::{Rng, SeedableRng};

        let dev = crate::cpu_device();
        let cfg = NoiseBandSynthConfig::new(16_000)
            .with_channels(2)
            .with_bands(4)
            .with_filter_taps(17)
            .with_hop(4)
            .with_noise_len(128)
            .with_low_hz(20.0)
            .with_seed(42);
        let synth = cfg.try_init(&dev).unwrap();

        // Independent reference implementation of the original shared-noise path
        // (direct StdRng draws + Blackman windowed-sinc correlation + RMS scaling)
        // without calling production filterbank helpers.
        let ratio = (cfg.nyquist() / cfg.low_hz).powf(1.0 / cfg.bands as f64);
        let edges: Vec<f64> = (0..=cfg.bands)
            .map(|i| cfg.low_hz * ratio.powi(i as i32))
            .collect();
        let firs: Vec<Vec<f64>> = (0..cfg.bands)
            .map(|b| {
                filterbank::bandpass_fir(
                    edges[b],
                    edges[b + 1],
                    cfg.sample_rate as f64,
                    cfg.filter_taps,
                )
            })
            .collect();
        let mut expected_bands = Vec::with_capacity(cfg.channels * cfg.bands * cfg.noise_len);
        for channel in 0..cfg.channels {
            let seed = cfg.seed ^ (channel as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let mut rng = StdRng::seed_from_u64(seed);
            let noise: Vec<f64> = (0..cfg.noise_len + cfg.filter_taps - 1)
                .map(|_| rng.random_range(-1.0..1.0))
                .collect();
            for fir in &firs {
                let mut row = vec![0f32; cfg.noise_len];
                let mut sum_sq = 0f64;
                for (t, slot) in row.iter_mut().enumerate() {
                    let acc: f64 = fir.iter().enumerate().map(|(k, &h)| h * noise[t + k]).sum();
                    *slot = acc as f32;
                    sum_sq += acc * acc;
                }
                let rms = (sum_sq / cfg.noise_len as f64).sqrt();
                if rms > 1e-12 {
                    let inv = (1.0 / rms) as f32;
                    row.iter_mut().for_each(|s| *s *= inv);
                }
                expected_bands.extend(row);
            }
        }

        // Probe every (channel, band) row with a constant unit envelope and verify
        // exact bit-for-bit equality against the legacy reference table.
        let frames = cfg.noise_len / cfg.hop;
        for ch in 0..cfg.channels {
            for b in 0..cfg.bands {
                let mut amps = vec![0f32; cfg.channels * cfg.bands * frames];
                let row = ch * cfg.bands + b;
                amps[row * frames..(row + 1) * frames].fill(1.0);
                let t = Tensor::<3>::from_data(
                    TensorData::new(amps, [1, cfg.channels * cfg.bands, frames]),
                    &dev,
                );
                let pcm = synth
                    .forward(synth.band_amplitudes(t).unwrap())
                    .unwrap()
                    .into_data()
                    .try_to_vec::<f32>()
                    .unwrap();
                let ch_pcm = &pcm[ch * cfg.noise_len..(ch + 1) * cfg.noise_len];
                let expected = &expected_bands[row * cfg.noise_len..(row + 1) * cfg.noise_len];
                assert_eq!(
                    ch_pcm, expected,
                    "shared excitation drifted on channel {ch} band {b}"
                );
            }
        }
    }

    #[test]
    fn independent_per_band_excitation_decorrelates_low_bands_and_is_deterministic() {
        use std::collections::HashSet;

        // Bijective SplitMix64 seed derivation has zero collisions across channels and bands.
        let mut seeds = HashSet::new();
        for ch in 0..4 {
            for b in 0..64 {
                assert!(seeds.insert(independent_band_seed(0, ch, b)));
            }
        }

        let dev = crate::cpu_device();
        let base = NoiseBandSynthConfig::new(16_000)
            .with_channels(2)
            .with_bands(16)
            .with_filter_taps(63)
            .with_hop(8)
            .with_noise_len(4_096)
            .with_low_hz(20.0)
            .with_seed(7);

        let shared = base.try_init(&dev).unwrap();
        let indep_a = base
            .clone()
            .with_excitation(NoiseBandExcitation::IndependentPerBand)
            .try_init(&dev)
            .unwrap();
        let indep_b = base
            .clone()
            .with_excitation(NoiseBandExcitation::IndependentPerBand)
            .try_init(&dev)
            .unwrap();
        let indep_other_seed = base
            .with_seed(8)
            .with_excitation(NoiseBandExcitation::IndependentPerBand)
            .try_init(&dev)
            .unwrap();

        let ones = Tensor::<3>::ones([1, 32, 32], &dev);
        let y_a = indep_a
            .forward(indep_a.band_amplitudes(ones.clone()).unwrap())
            .unwrap()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();
        let y_b = indep_b
            .forward(indep_b.band_amplitudes(ones.clone()).unwrap())
            .unwrap()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();
        let y_other = indep_other_seed
            .forward(indep_other_seed.band_amplitudes(ones).unwrap())
            .unwrap()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();
        assert_eq!(
            y_a, y_b,
            "independent per-band synthesis must be deterministic"
        );
        assert_ne!(
            y_a, y_other,
            "changing the base seed must change independent per-band synthesis"
        );

        // Compare two adjacent narrow low bands (bands 0 and 1 on channel 0) over the
        // full 4,096-sample table: shared excitation correlates them strongly (>0.9),
        // while independent per-band excitation keeps their correlation small.
        let frames = 512;
        let mut amp0 = vec![0f32; 32 * frames];
        let mut amp1 = vec![0f32; 32 * frames];
        let mut amp_ch1_b0 = vec![0f32; 32 * frames];
        amp0[..frames].fill(1.0);
        amp1[frames..2 * frames].fill(1.0);
        amp_ch1_b0[16 * frames..17 * frames].fill(1.0);
        let t0 = Tensor::<3>::from_data(TensorData::new(amp0, [1, 32, frames]), &dev);
        let t1 = Tensor::<3>::from_data(TensorData::new(amp1, [1, 32, frames]), &dev);
        let t_ch1 = Tensor::<3>::from_data(TensorData::new(amp_ch1_b0, [1, 32, frames]), &dev);

        let corr_slices = |a: &[f32], b: &[f32]| -> f64 {
            let (mut dot, mut n0, mut n1) = (0.0f64, 0.0f64, 0.0f64);
            for (&x, &y) in a.iter().zip(b.iter()) {
                let (xf, yf) = (f64::from(x), f64::from(y));
                dot += xf * yf;
                n0 += xf * xf;
                n1 += yf * yf;
            }
            dot / (n0.sqrt() * n1.sqrt())
        };

        let corr = |synth: &NoiseBandSynth| -> f64 {
            let s0 = synth
                .forward(synth.band_amplitudes(t0.clone()).unwrap())
                .unwrap()
                .into_data()
                .try_to_vec::<f32>()
                .unwrap();
            let s1 = synth
                .forward(synth.band_amplitudes(t1.clone()).unwrap())
                .unwrap()
                .into_data()
                .try_to_vec::<f32>()
                .unwrap();
            let n = s0.len() / 2;
            corr_slices(&s0[..n], &s1[..n])
        };

        let shared_corr = corr(&shared).abs();
        let indep_corr = corr(&indep_a).abs();
        assert!(
            shared_corr > 0.9,
            "expected strong low-band correlation under shared noise, got {shared_corr}"
        );
        assert!(
            indep_corr < 0.25,
            "expected weak low-band correlation under independent noise, got {indep_corr}"
        );

        // Cross-channel band 0 on channel 0 vs. channel 1 must also stay decorrelated.
        let s_ch0 = indep_a
            .forward(indep_a.band_amplitudes(t0).unwrap())
            .unwrap()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();
        let s_ch1 = indep_a
            .forward(indep_a.band_amplitudes(t_ch1).unwrap())
            .unwrap()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();
        let n = s_ch0.len() / 2;
        let cross_ch_corr = corr_slices(&s_ch0[..n], &s_ch1[n..]).abs();
        assert!(
            cross_ch_corr < 0.25,
            "expected weak cross-channel band correlation under independent noise, got {cross_ch_corr}"
        );
    }
}

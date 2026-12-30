use burn::prelude::*;
use burn::tensor::activation::tanh;
use burn::tensor::{FloatDType, Int, TensorData};
use core::f64::consts::TAU;
use helena::{Error, Result};

use super::amplitudes::BandedAmplitudes;

/// A fixed-filterbank filtered-noise synthesizer: per-channel, per-band amplitude
/// envelopes in, waveform out.
///
/// The output is `Σ_b a_b(t) · n_b(t)`, the sum over bands of each band's
/// precomputed band-limited noise `n_b` scaled by its predicted, time-varying
/// amplitude `a_b`. Both the log-spaced FIR filterbank and the seeded noise
/// excitation are *fixed* (built by the `filterbank` submodule); only the
/// amplitudes are learned upstream, so this stage is a deterministic, differentiable
/// backend, not a [`Module`](burn::module::Module). It carries no trainable weights
/// and never reaches a checkpoint: a decoder reconstructs it from its config and
/// seed, the same way `helena-train`'s MR-STFT loss precomputes its DFT bases.
///
/// Gradients flow to the amplitudes (through the autodiff-backed upsample, multiply,
/// and sum); the noise bands are constants, so the synthesizer shapes *what* the
/// decoder may emit while leaving the decoder free to learn the per-channel, per-band
/// levels.
///
/// Construct via [`super::NoiseBandSynthConfig::try_init`]. The chosen decoder
/// output stage for the streaming causal VAE (roadmap SYNTH-4b); see the
/// `mod.adoc` design note for why filtered noise is the texture substrate.
pub struct NoiseBandSynth {
    /// Precomputed band-limited noise `[bands, noise_len]`, gradient-free. Looped
    /// along time to cover any requested output length.
    noise_bands: Tensor<2>,
    /// Linear-interpolation ramp `j / hop` for `j in 0..hop`, shaped `[1, 1, 1, hop]`
    /// to broadcast over `[batch, channels * bands, frames]`. Constant.
    ramp: Tensor<4>,
    /// `1 - ramp`, precomputed as the complementary interpolation weight.
    one_minus_ramp: Tensor<4>,
    /// Band edges in Hz, `bands + 1` entries; band `b` covers `[edges[b], edges[b+1]]`.
    edges: Vec<f32>,
    sample_rate: u32,
    channels: usize,
    bands: usize,
    hop: usize,
    noise_len: usize,
}

// Narrower arithmetic can round an admitted frequency to Nyquist or overflow phase.
fn validate_harmonic_precision(dtype: FloatDType) -> Result<()> {
    if !matches!(dtype, FloatDType::F32 | FloatDType::F64) {
        return Err(Error::validation(format!(
            "harmonic oscillators require F32 or F64 precision, got {dtype:?}"
        )));
    }
    Ok(())
}

impl NoiseBandSynth {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        noise_bands: Tensor<2>,
        ramp: Tensor<4>,
        one_minus_ramp: Tensor<4>,
        edges: Vec<f32>,
        sample_rate: u32,
        channels: usize,
        bands: usize,
        hop: usize,
        noise_len: usize,
    ) -> Self {
        Self {
            noise_bands,
            ramp,
            one_minus_ramp,
            edges,
            sample_rate,
            channels,
            bands,
            hop,
            noise_len,
        }
    }

    /// Device and autodiff mode shared by the fixed noise table and ramps.
    pub fn device(&self) -> Device {
        self.noise_bands.device()
    }

    /// Floating-point storage shared by the fixed noise table and ramps.
    pub fn dtype(&self) -> burn::tensor::DType {
        self.noise_bands.dtype()
    }

    /// Output channel count.
    pub fn channels(&self) -> usize {
        self.channels
    }

    /// Number of frequency bands per output channel.
    pub fn bands(&self) -> usize {
        self.bands
    }

    /// Total amplitude channels expected from the decoder: `channels * bands`.
    pub fn amplitude_channels(&self) -> usize {
        self.channels * self.bands
    }

    /// Check the materialized carrier shapes for one voice against host byte indexing.
    /// Worst-case phase-aligned slicing concatenates at most `ceil(samples / noise_len) + 1`
    /// segments into a `samples`-wide noise window (bounded above by `tiles * noise_len`).
    pub fn carrier_workspace_is_addressable(&self, samples: usize) -> bool {
        let tiles = self.noise_tiles(samples);
        let max_bytes = isize::MAX as usize;
        let segments_fit = tiles
            .checked_add(1)
            .and_then(|segments| segments.checked_mul(std::mem::size_of::<Tensor<2>>()))
            .is_some_and(|bytes| bytes <= max_bytes);
        let samples_fit = tiles
            .checked_mul(self.noise_len)
            .and_then(|samples| samples.checked_mul(self.amplitude_channels()))
            .and_then(|scalars| scalars.checked_mul(self.noise_bands.dtype().size()))
            .is_some_and(|bytes| bytes <= max_bytes);
        segments_fit && samples_fit
    }

    /// Audio samples synthesized per amplitude frame; the upsampling factor.
    pub fn hop(&self) -> usize {
        self.hop
    }

    /// Sample rate (Hz) the filterbank was designed for.
    pub fn sample_rate(&self) -> u32 {
        self.sample_rate
    }

    /// Band edges in Hz: `bands + 1` entries, band `b` spanning `[edges[b], edges[b+1]]`.
    pub fn band_edges(&self) -> &[f32] {
        &self.edges
    }

    /// Adopt nonempty, channel-major envelopes on this synth's execution device.
    pub fn band_amplitudes(&self, amplitudes: Tensor<3>) -> Result<BandedAmplitudes> {
        self.validate_placement(&amplitudes, "band amplitudes")?;
        BandedAmplitudes::new(amplitudes, self.channels, self.bands)
    }

    pub(crate) fn validate_placement(&self, tensor: &Tensor<3>, name: &str) -> Result<()> {
        crate::validate_tensor_placement(tensor, &self.device(), self.dtype(), name)
    }

    fn envelope_samples(&self, tensor: &Tensor<3>, rows: usize, name: &str) -> Result<usize> {
        self.validate_placement(tensor, name)?;
        let [batch, actual, frames] = tensor.dims();
        if actual != rows {
            return Err(Error::shape(
                vec![batch, rows, frames],
                tensor.dims().to_vec(),
            ));
        }
        self.sample_count(batch, rows, frames, name)
    }

    pub(crate) fn silent_carrier(&self, controls: &Tensor<3>) -> Result<Tensor<3>> {
        self.validate_placement(controls, "silent carrier")?;
        let [batch, _, frames] = controls.dims();
        let samples = self.sample_count(batch, self.channels, frames, "silent carrier")?;
        Ok(Tensor::zeros(
            [batch, self.channels, samples],
            (&self.device(), self.dtype()),
        ))
    }

    fn sample_count(&self, batch: usize, rows: usize, frames: usize, name: &str) -> Result<usize> {
        if batch == 0 || frames == 0 {
            return Err(Error::validation(format!("{name} must be nonempty")));
        }
        let samples = frames
            .checked_mul(self.hop)
            .ok_or_else(|| Error::validation("synth sample count overflows usize"))?;
        if batch
            .checked_mul(rows)
            .and_then(|items| items.checked_mul(samples))
            .and_then(|items| items.checked_mul(self.dtype().size()))
            .is_none_or(|bytes| bytes > isize::MAX as usize)
        {
            return Err(Error::validation(format!(
                "{name} interpolation exceeds addressable memory"
            )));
        }
        Ok(samples)
    }

    /// Synthesize a waveform from per-channel, per-band amplitude envelopes.
    ///
    /// The [`BandedAmplitudes`] carries the control-rate `[batch, channels · bands,
    /// frames]` layout; the output is `[batch, channels, frames * hop]` at the
    /// audio rate, differentiable w.r.t. the amplitudes. Each frame's amplitude is
    /// linearly interpolated across its `hop` samples, multiplied by the fixed
    /// noise for that channel/band row, and summed over bands within each channel -
    /// the channel/band split owned by [`BandedAmplitudes`], not by a bare reshape
    /// here, so a transposition of the two axes cannot slip in silently.
    ///
    /// Returns an error for incompatible layout or execution context.
    pub fn forward(&self, amplitudes: BandedAmplitudes) -> Result<Tensor<3>> {
        self.forward_from(amplitudes, 0)
    }

    /// [`forward`](Self::forward) with the noise table read from an absolute
    /// sample phase - the streaming entry point.
    ///
    /// A block-wise decoder renders amplitude frames `[s, e)` of a longer
    /// sequence; for its output to be *bit-exactly* the matching slice of the
    /// full-sequence render, the noise multiplied in must come from the same
    /// absolute table positions. `phase` is that anchor: sample `j` of this
    /// call reads noise index `(phase + j) mod noise_len`, so
    /// `forward_from(a, 0)` is exactly [`forward`](Self::forward), and a
    /// suffix render at `phase = s · hop` reproduces the full render's
    /// samples `[s · hop, …)` bit-for-bit (pinned by this module's tests).
    ///
    /// Scope: this anchors the *noise carrier* only. The fine-detail heads
    /// (the crate-internal `harmonic_residual` oscillator bank) remain
    /// phase-0-anchored; a streaming caller using them must render from the
    /// sequence start or add the analogous offset there first.
    ///
    /// Recheck placement here because another synth may have prepared the envelopes.
    pub fn forward_from(&self, amplitudes: BandedAmplitudes, phase: usize) -> Result<Tensor<3>> {
        if (amplitudes.channels(), amplitudes.bands()) != (self.channels, self.bands) {
            return Err(Error::shape(
                vec![self.channels, self.bands],
                vec![amplitudes.channels(), amplitudes.bands()],
            ));
        }
        let samples = self.envelope_samples(
            amplitudes.tensor(),
            self.amplitude_channels(),
            "synth amplitudes",
        )?;
        let frames = amplitudes.frames();
        let raw = amplitudes.tensor().clone();
        let [batch, rows, _] = raw.dims();
        let envelope = self.upsample_rows(raw, batch, rows, frames);
        let noise = self.noise_from(phase, samples);
        Ok(amplitudes
            .split_channel_bands(envelope.mul(noise))
            .sum_dim(2)
            .reshape([batch, self.channels, samples]))
    }

    /// Upsample a per-output-channel control envelope with the synth's amplitude
    /// interpolation law. The VAE decoder uses this for optional post-synth energy
    /// envelopes so carrier and residual strata share the same control-rate timing as
    /// the noise-band amplitudes.
    pub(crate) fn upsample_channel_envelope(&self, envelope: Tensor<3>) -> Result<Tensor<3>> {
        self.envelope_samples(&envelope, self.channels, "energy envelope")?;
        let [batch, rows, frames] = envelope.dims();
        Ok(self.upsample_rows(envelope, batch, rows, frames))
    }

    /// Render deterministic harmonic envelope logits into a bounded waveform residual.
    ///
    /// `envelopes` is `[batch, channels * partials, frames]` at the same control
    /// rate as the noise-band amplitudes. Each row is bounded with `tanh`, scaled by
    /// `max_abs / partials`, linearly interpolated to audio rate, multiplied by a
    /// fixed oscillator, and summed over partials per channel. By construction the
    /// absolute residual is bounded by `max_abs`.
    pub(crate) fn harmonic_residual(
        &self,
        envelopes: Tensor<3>,
        partials: usize,
        fundamental_hz: f64,
        stretch: f64,
        max_abs: f64,
    ) -> Result<Tensor<3>> {
        let rows = self
            .channels
            .checked_mul(partials)
            .filter(|&n| n > 0)
            .ok_or_else(|| Error::validation("invalid harmonic partial count"))?;
        let samples = self.envelope_samples(&envelopes, rows, "harmonic envelopes")?;
        let [batch, _, frames] = envelopes.dims();
        let device = envelopes.device();
        validate_harmonic_precision(device.settings().float_dtype)?;
        let per_partial_cap = max_abs / partials as f64;
        let envelope = tanh(envelopes).mul_scalar(per_partial_cap);
        let envelope = self.upsample_rows(envelope, batch, rows, frames);
        let oscillators =
            self.harmonic_oscillators(partials, fundamental_hz, stretch, samples, &device);
        Ok(envelope
            .mul(oscillators)
            .reshape([batch, self.channels, partials, samples])
            .sum_dim(2)
            .reshape([batch, self.channels, samples]))
    }

    /// Linear-interpolation upsample `[batch, channels * bands, frames]` to
    /// `[batch, channels * bands, frames * hop]`.
    ///
    /// Sample `f * hop + j` is `(1 - j/hop)·a[f] + (j/hop)·a[f+1]`, with the final
    /// frame held (no frame beyond the last). Implemented as a broadcast against the
    /// precomputed ramp. Every operation supports autodiff and the workspace
    /// scales with the output size.
    fn upsample_rows(
        &self,
        values: Tensor<3>,
        batch: usize,
        rows: usize,
        frames: usize,
    ) -> Tensor<3> {
        // `a_next`: amplitudes shifted one frame earlier, last frame repeated, so the
        // tail holds the final value instead of interpolating toward a phantom frame.
        let a_next = if frames == 1 {
            values.clone()
        } else {
            Tensor::cat(
                vec![
                    values.clone().narrow(2, 1, frames - 1),
                    values.clone().narrow(2, frames - 1, 1),
                ],
                2,
            )
        };

        let current: Tensor<4> = values.unsqueeze_dim(3);
        let next: Tensor<4> = a_next.unsqueeze_dim(3);
        let blended = current
            .mul(self.one_minus_ramp.clone())
            .add(next.mul(self.ramp.clone()));
        blended.reshape([batch, rows, frames * self.hop])
    }

    fn harmonic_oscillators(
        &self,
        partials: usize,
        fundamental_hz: f64,
        stretch: f64,
        samples: usize,
        device: &Device,
    ) -> Tensor<3> {
        let mut frequencies = Vec::with_capacity(self.channels * partials);
        for _channel in 0..self.channels {
            for partial in 0..partials {
                let frequency = fundamental_hz * ((partial + 1) as f64).powf(stretch);
                frequencies.push(frequency as f32);
            }
        }
        let frequencies = Tensor::<1>::from_data(
            TensorData::new(frequencies, [self.channels * partials]),
            device,
        )
        .reshape([1, self.channels * partials, 1]);
        // The upsampled envelope already holds this many addressable samples.
        let end = i64::try_from(samples).expect("addressable harmonic envelope");
        let dtype = if i32::try_from(end).is_ok() {
            burn::tensor::DType::I32
        } else {
            burn::tensor::DType::I64
        };
        let samples = Tensor::<1, Int>::arange(0..end, (device, dtype))
            .float()
            .reshape([1, 1, samples]);
        samples
            .mul(frequencies)
            .mul_scalar(TAU / self.sample_rate as f64)
            .sin()
    }

    fn noise_tiles(&self, samples: usize) -> usize {
        samples.div_ceil(self.noise_len)
    }

    /// The fixed noise bands read from absolute sample `phase`, sliced/tiled to
    /// exactly `samples` and shaped `[1, channels * bands, samples]` to broadcast
    /// over the batch. Gradient-free.
    ///
    /// Reads only the requested `[phase, phase + samples)` modular window instead of
    /// rolling the entire table: non-wrapping streaming blocks take a single narrow
    /// view, and wrapping or multi-tile reads concatenate only the exact head,
    /// intermediate full-table copies, and tail needed to reach `samples`.
    fn noise_from(&self, phase: usize, samples: usize) -> Tensor<3> {
        let start = phase % self.noise_len;
        let first_avail = self.noise_len - start;
        let covered = if samples <= first_avail {
            if start == 0 && samples == self.noise_len {
                self.noise_bands.clone()
            } else {
                self.noise_bands.clone().narrow(1, start, samples)
            }
        } else {
            let remaining = samples - first_avail;
            let full_copies = remaining / self.noise_len;
            let tail_len = remaining % self.noise_len;
            let mut segments = Vec::with_capacity(1 + full_copies + usize::from(tail_len > 0));
            if start == 0 {
                segments.push(self.noise_bands.clone());
            } else {
                segments.push(self.noise_bands.clone().narrow(1, start, first_avail));
            }
            for _ in 0..full_copies {
                segments.push(self.noise_bands.clone());
            }
            if tail_len > 0 {
                segments.push(self.noise_bands.clone().narrow(1, 0, tail_len));
            }
            Tensor::cat(segments, 1)
        };
        covered.unsqueeze_dim(0)
    }
}

#[cfg(test)]
mod tests;

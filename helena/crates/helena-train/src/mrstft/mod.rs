//! Differentiable multi-resolution STFT reconstruction loss (PRD §15.3, roadmap SYNTH-2).
//!
//! The training-side sibling of `helena-eval`'s host-side `SpectralDistance`: the
//! same two terms (spectral convergence emphasizing peaks, log-magnitude L1
//! emphasizing quiet detail), the same periodic-Hann boundary-padded framing, and
//! the same `LOG_EPS`, so the spectral objective a model trains on and the one it is
//! scored against agree numerically.
//!
//! # One spectral vocabulary (refoundation A8)
//!
//! The transform vocabulary: the periodic Hann window, the cosine/sine DFT bases,
//! framing, and the magnitude/log-magnitude/complex spectra, is no longer
//! re-derived here. It comes from [`helena_dsp::DftBasis`] over a
//! [`helena_dsp::FrameSpec`], the exact host-side definitions `helena-eval`'s FFT
//! metric also shares. Only the *reductions* (spectral convergence, log-magnitude
//! L1, complex distance, and the resolution average) stay in this crate, expressed
//! over that vocabulary. Matrix multiplication against the uploaded bases keeps
//! the path from predicted waveform to spectrum differentiable.
//!
//! ## Known numeric note
//!
//! `dsp`'s canonical Hann is `f64`-internal, where the old local window was
//! `f32`-internal. The resulting log-magnitude shift is ≤5e-3 (spectral
//! convergence is bit-identical, being a ratio of magnitude *differences*); the
//! loss tests' tolerances are pinned accordingly. The train↔eval parity test
//! (`matches_host_spectral_distance`) now agrees far tighter than the old 5e-3,
//! since both halves share one window definition.
//!
//! [`MultiResolutionStftLoss::log_magnitudes`] also exposes the per-resolution
//! log-magnitude features directly, so the interpolation-consistency smoothness
//! objective (SYNTH-6) and future spectral diagnostics measure in the same space
//! reconstruction is.

use std::num::NonZeroUsize;

use burn::tensor::{DType, Device, Tensor};
use helena::{Error, Result};
use helena_dsp::{DftBasis, DspError, FrameSpec};

fn transform_error(error: DspError) -> Error {
    Error::validation(error.to_string())
}

/// Floor under the spectral-convergence ratio `sqrt`, so the gradient is finite at
/// perfect reconstruction and the normalizer never divides by zero.
///
/// The magnitude floor (`MAG_FLOOR`) and the log stabilizer (`LOG_EPS`) live in
/// [`helena_dsp::dft`] now, shared with the eval metric, and are applied inside
/// [`DftBasis::magnitude`]/[`DftBasis::log_magnitude`]; only this convergence-ratio
/// floor is a reduction-side constant, so it stays here.
const RATIO_FLOOR: f64 = 1e-12;
// The magnitude check must also cover the convergence denominator.
const _: () = assert!(RATIO_FLOOR >= helena_dsp::dft::MAG_FLOOR);

/// The conventional three-resolution set, mirroring `SpectralLadder::standard` and
/// `SpectralDistance::standard_set`: windows 512/1024/2048 at 75% overlap
/// (`hop = window / 4`).
const STANDARD: [(usize, usize); 3] = [(512, 128), (1024, 256), (2048, 512)];

/// Maximum number of differentiable STFT bases held by one objective.
pub const MAX_MRSTFT_RESOLUTIONS: usize = 16;

/// Maximum canonical f32 payload across Hann, cosine, and sine analysis bases.
pub const MAX_MRSTFT_BASIS_BYTES: usize = 128 << 20;

/// Validate MR-STFT shape and aggregate basis allocation before device tensors exist.
pub fn validate_mrstft_resolutions(resolutions: &[(usize, usize)]) -> Result<()> {
    if resolutions.is_empty() {
        return Err(Error::validation(
            "multi-resolution STFT loss needs at least one resolution",
        ));
    }
    if resolutions.len() > MAX_MRSTFT_RESOLUTIONS {
        return Err(Error::validation(format!(
            "multi-resolution STFT loss supports at most {MAX_MRSTFT_RESOLUTIONS} resolutions, got {}",
            resolutions.len()
        )));
    }

    let mut basis_elements = 0usize;
    for &(window, hop) in resolutions {
        if window < 2 {
            return Err(Error::validation(format!(
                "STFT window must be at least 2 samples; got {window}"
            )));
        }
        if hop == 0 || hop >= window {
            return Err(Error::validation(format!(
                "STFT hop {hop} must be in 1..{window} so Hann frames overlap"
            )));
        }
        let bins = window
            .checked_div(2)
            .and_then(|half| half.checked_add(1))
            .ok_or_else(|| Error::validation("STFT bin count overflows usize"))?;
        let complex_basis = window
            .checked_mul(bins)
            .and_then(|elements| elements.checked_mul(2))
            .ok_or_else(|| Error::validation("STFT basis shape overflows usize"))?;
        basis_elements = basis_elements
            .checked_add(window)
            .and_then(|total| total.checked_add(complex_basis))
            .ok_or_else(|| Error::validation("aggregate STFT basis size overflows usize"))?;
    }
    let basis_bytes = basis_elements
        .checked_mul(std::mem::size_of::<f32>())
        .ok_or_else(|| Error::validation("aggregate STFT basis byte size overflows usize"))?;
    if basis_bytes > MAX_MRSTFT_BASIS_BYTES {
        return Err(Error::validation(format!(
            "multi-resolution STFT bases need {basis_bytes} bytes, exceeding the {MAX_MRSTFT_BASIS_BYTES}-byte limit"
        )));
    }
    Ok(())
}

/// A differentiable multi-resolution STFT reconstruction loss.
///
/// Construct once (this precomputes the per-resolution [`DftBasis`] analysis tensors
/// on the target device), then call [`Self::forward`] each step. Magnitude-based
/// methods require the floor precision of [`DftBasis::magnitude`]. Complex
/// distances do not use these floors.
pub struct MultiResolutionStftLoss {
    bands: Vec<DftBasis>,
}

impl MultiResolutionStftLoss {
    /// The standard 512/1024/2048 resolution set at 75% overlap.
    pub fn standard(device: &Device) -> Self {
        Self::new(&STANDARD, device).expect("standard resolutions are valid")
    }

    /// A loss over explicit `(window, hop)` resolutions.
    ///
    /// Each window must be at least 2 samples and each hop in `1..window`, so
    /// Hann-windowed frames overlap, matching the host metric's invariants. (The
    /// underlying [`FrameSpec`] permits `hop == window`, but the loss keeps the
    /// stricter `hop < window` its metric counterpart assumes.)
    pub fn new(resolutions: &[(usize, usize)], device: &Device) -> Result<Self> {
        validate_mrstft_resolutions(resolutions)?;
        let bands = resolutions
            .iter()
            .map(|&(window, hop)| Self::band(window, hop, device))
            .collect::<Result<Vec<_>>>()?;
        Ok(Self { bands })
    }

    /// Build one resolution's analysis basis, upholding the loss's `hop in 1..window`
    /// overlap invariant before deferring the transform vocabulary to [`DftBasis`].
    fn band(window: usize, hop: usize, device: &Device) -> Result<DftBasis> {
        if hop == 0 || hop >= window {
            return Err(Error::validation(format!(
                "STFT hop {hop} must be in 1..{window} so Hann frames overlap"
            )));
        }
        let window = NonZeroUsize::new(window)
            .ok_or_else(|| Error::validation("STFT window must be at least 2 samples; got 0"))?;
        let hop = NonZeroUsize::new(hop).expect("hop != 0 checked above");
        let spec = FrameSpec::new(window, hop)
            .map_err(|e| Error::validation(format!("invalid STFT resolution: {e}")))?;
        DftBasis::new(spec, device).map_err(transform_error)
    }

    pub(crate) fn validate_training_device(&self, device: &Device) -> Result<()> {
        self.validate_placement(device, DType::F32)
    }

    pub(crate) fn validate_placement(&self, device: &Device, dtype: DType) -> Result<()> {
        // Reduction accumulators and disabled terms use the device default.
        if dtype != DType::from(device.settings().float_dtype)
            || self.bands.iter().any(|band| {
                band.dtype() != dtype
                    || !crate::runtime::same_execution_context(&band.device(), device)
            })
        {
            return Err(Error::validation(format!(
                "STFT bases and accumulators must use {dtype:?} on the waveform device and autodiff context"
            )));
        }
        Ok(())
    }

    pub(crate) fn validate_signal<const D: usize>(&self, signal: &Tensor<D>) -> Result<()> {
        let dims = signal.dims();
        let samples = dims[D - 1];
        if dims.contains(&0) || samples < self.max_window() {
            return Err(Error::validation(format!(
                "MR-STFT requires non-empty signals with at least {} samples, got {dims:?}",
                self.max_window()
            )));
        }
        self.validate_placement(&signal.device(), signal.dtype())
    }

    pub(crate) fn validate_pair<const D: usize>(
        &self,
        predicted: &Tensor<D>,
        target: &Tensor<D>,
    ) -> Result<()> {
        if predicted.dims() != target.dims() {
            return Err(Error::shape(
                predicted.dims().to_vec(),
                target.dims().to_vec(),
            ));
        }
        self.validate_signal(predicted)?;
        helena_model::validate_tensor_placement(
            target,
            &predicted.device(),
            predicted.dtype(),
            "MR-STFT target",
        )
    }

    /// The largest analysis window and minimum signal length.
    pub fn max_window(&self) -> usize {
        self.bands
            .iter()
            .map(|band| band.spec().window().get())
            .max()
            .expect("constructed with at least one resolution")
    }

    /// Loss between `predicted` and `target`, each `[batch, samples]`.
    ///
    /// Returns the scalar mean (over resolutions) of spectral convergence plus the
    /// mean log-magnitude L1, differentiable w.r.t. `predicted`. `target` is the
    /// normalizer for spectral convergence, matching the host metric's asymmetry.
    ///
    /// Both signals must have matching shapes and share the bases' placement.
    pub fn forward(&self, predicted: Tensor<2>, target: Tensor<2>) -> Result<Tensor<1>> {
        self.validate_pair(&predicted, &target)?;
        self.magnitude_loss(predicted, target)
    }

    fn magnitude_loss(&self, predicted: Tensor<2>, target: Tensor<2>) -> Result<Tensor<1>> {
        let batch = predicted.dims()[0];
        let mut total = Tensor::<1>::zeros([1], &predicted.device());
        for band in &self.bands {
            let (sc, log) = self.distance(band, predicted.clone(), target.clone(), batch)?;
            total = total + sc + log;
        }
        Ok(total.div_scalar(self.bands.len() as f64))
    }

    /// Loss between channel-aware waveforms, each `[batch, channels, samples]`.
    ///
    /// Channels are independent observations of the same reconstruction question, so
    /// they flatten into the batch axis and reuse [`forward`](Self::forward). The
    /// returned scalar is therefore averaged over batch, channels, frames, bins, and
    /// resolutions.
    pub fn forward_channels(&self, predicted: Tensor<3>, target: Tensor<3>) -> Result<Tensor<1>> {
        self.validate_pair(&predicted, &target)?;
        self.magnitude_loss(flatten_channels(predicted), flatten_channels(target))
    }

    /// Complex-spectral L1 distance between `predicted` and `target`, each `[batch,
    /// samples]`, averaged over resolutions.
    ///
    /// The phase-aware companion to [`forward`](Self::forward): that loss compares only
    /// magnitudes (phase-invariant by construction, so a decoder can match it while
    /// scrambling phase), while this compares the full complex spectrum
    /// `mean(|Δre| + |Δim|)`, so its gradient can constrain time-domain phase.
    /// Differentiable w.r.t. `predicted`.
    ///
    /// Both signals must have matching shapes and share the bases' placement.
    pub fn complex_distance(&self, predicted: Tensor<2>, target: Tensor<2>) -> Result<Tensor<1>> {
        self.validate_pair(&predicted, &target)?;
        self.complex_loss(predicted, target)
    }

    fn complex_loss(&self, predicted: Tensor<2>, target: Tensor<2>) -> Result<Tensor<1>> {
        let mut total = Tensor::<1>::zeros([1], &predicted.device());
        for band in &self.bands {
            total = total + Self::band_complex_distance(band, predicted.clone(), target.clone())?;
        }
        Ok(total.div_scalar(self.bands.len() as f64))
    }

    /// Complex-spectral L1 distance for `[batch, channels, samples]` waveforms.
    pub fn complex_distance_channels(
        &self,
        predicted: Tensor<3>,
        target: Tensor<3>,
    ) -> Result<Tensor<1>> {
        self.validate_pair(&predicted, &target)?;
        self.complex_loss(flatten_channels(predicted), flatten_channels(target))
    }

    /// Per-resolution log-magnitude spectra of `[batch, samples]`, one `[batch, frames,
    /// bins]` per resolution in construction order.
    ///
    /// Exposes the same log-magnitude feature the reconstruction term compares (the
    /// [`DftBasis::log_magnitude`] feature), so a smoothness objective can measure
    /// interpolation in the space reconstruction is scored in. The
    /// interpolation-consistency objective (SYNTH-6) takes second differences of these
    /// across a decoded latent-interpolation triple.
    ///
    /// The signal must cover every window and share the bases' placement.
    pub fn log_magnitudes(&self, signal: Tensor<2>) -> Result<Vec<Tensor<3>>> {
        self.validate_signal(&signal)?;
        self.log_features(signal)
    }

    /// Per-resolution log-magnitude spectra for `[batch, channels, samples]`.
    pub fn log_magnitudes_channels(&self, signal: Tensor<3>) -> Result<Vec<Tensor<3>>> {
        self.validate_signal(&signal)?;
        self.log_features(flatten_channels(signal))
    }

    fn log_features(&self, signal: Tensor<2>) -> Result<Vec<Tensor<3>>> {
        self.bands
            .iter()
            .map(|band| band.log_magnitude(signal.clone()).map_err(transform_error))
            .collect()
    }

    /// `(spectral_convergence, log_magnitude_l1)` for one resolution, each `[1]`.
    ///
    /// The reduction the loss owns, over the [`DftBasis`] transform vocabulary: the
    /// floored magnitudes come from [`DftBasis::magnitude`] (both sides share the same
    /// `MAG_FLOOR`, so identical clips, silence included, cancel exactly in the log
    /// term), and the convergence normalizer reads the *unfloored*
    /// [`DftBasis::power`], so a silent target is detected exactly.
    fn distance(
        &self,
        band: &DftBasis,
        predicted: Tensor<2>,
        target: Tensor<2>,
        batch: usize,
    ) -> Result<(Tensor<1>, Tensor<1>)> {
        let mag_pred = band.magnitude(predicted).map_err(transform_error)?;
        let mag_targ = band.magnitude(target.clone()).map_err(transform_error)?;

        // Spectral convergence per item: sqrt(Σ(|R|-|C|)² / Σ|R|²), pooled over
        // frames and bins, then mean over the batch. Reduces to the host metric at
        // batch 1.
        let diff = mag_targ.clone().sub(mag_pred.clone());
        let diff_sq = diff
            .clone()
            .mul(diff)
            .sum_dim(2)
            .sum_dim(1)
            .reshape([batch]);
        // Unfloored reference power: a fully silent target gives exactly zero, so the
        // `active` mask drops its convergence term to 0, matching the host metric's
        // `ref_sq > 0 { … } else { 0.0 }` guard (silent reference scores on the log
        // term alone, no spurious convergence blow-up).
        let ref_sq = band
            .power(target)
            .map_err(transform_error)?
            .sum_dim(2)
            .sum_dim(1)
            .reshape([batch]);
        let active = ref_sq.clone().greater_elem(0.0).float();
        let sc = diff_sq
            .div(ref_sq.add_scalar(RATIO_FLOOR))
            .add_scalar(RATIO_FLOOR)
            .sqrt()
            .mul(active)
            .mean();

        // Log-magnitude L1, mean over all (batch, frame, bin) cells. Reuse the floored
        // magnitudes: log(mag + LOG_EPS) is exactly the DftBasis log-magnitude feature.
        let log_targ = mag_targ.add_scalar(helena_dsp::dft::LOG_EPS).log();
        let log_pred = mag_pred.add_scalar(helena_dsp::dft::LOG_EPS).log();
        let log_l1 = log_targ.sub(log_pred).abs().mean();

        Ok((sc, log_l1))
    }

    /// Complex-spectral L1 distance for one resolution: `mean(|Δre| + |Δim|)` over all
    /// (batch, frame, bin) cells, over the [`DftBasis::complex_parts`] spectrum.
    fn band_complex_distance(
        band: &DftBasis,
        predicted: Tensor<2>,
        target: Tensor<2>,
    ) -> Result<Tensor<1>> {
        let (re_pred, im_pred) = band.complex_parts(predicted).map_err(transform_error)?;
        let (re_targ, im_targ) = band.complex_parts(target).map_err(transform_error)?;
        let re_l1 = re_pred.sub(re_targ).abs();
        let im_l1 = im_pred.sub(im_targ).abs();
        Ok(re_l1.add(im_l1).mean())
    }
}

fn flatten_channels(signal: Tensor<3>) -> Tensor<2> {
    let [batch, channels, samples] = signal.dims();
    signal.reshape([batch * channels, samples])
}

#[cfg(test)]
mod tests;

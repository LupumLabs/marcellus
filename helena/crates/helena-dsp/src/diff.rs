//! A differentiable matmul-DFT transform on a Burn device.
//!
//! With `feature = "burn"`, the cosine and sine bases from [`crate::dft`]
//! are uploaded once. Windowing, matrix multiplication and magnitude
//! computation preserve gradients back to the input waveform.
//!
//! This module owns only the *transform vocabulary*: [`DftBasis::spectrum`],
//! [`DftBasis::power`], [`DftBasis::magnitude`], [`DftBasis::log_magnitude`], and
//! [`DftBasis::complex_parts`], each over `[batch, samples]` tensors. It does not
//! own the loss reductions. Those stay in `helena-train`.

use burn::tensor::{DType, Device, Tensor, TensorData};

use crate::dft::{LOG_EPS, MAG_FLOOR, bins as dft_bins, cos_basis, sin_basis};
use crate::error::{DspError, Result};
use crate::frame::{FramePolicy, FrameSpec};

// Subnormal values may flush to zero on accelerators.
fn validate_magnitude_dtype(dtype: DType) -> Result<()> {
    if dtype
        .finfo()
        .is_none_or(|info| MAG_FLOOR < info.min_positive)
    {
        return Err(DspError::validation(format!(
            "DFT magnitude floor {MAG_FLOOR:e} is outside the normal range of {dtype:?}"
        )));
    }
    Ok(())
}

/// One resolution's precomputed, gradient-free DFT analysis tensors on a device.
///
/// Built from a [`FrameSpec`] by uploading the host [`crate::window::hann`] window
/// and the host [`crate::dft`] bases; hold one per ladder rung and reuse it every
/// step. An autodiff device enables gradients through the input signal.
#[derive(Clone, Debug)]
pub struct DftBasis {
    spec: FrameSpec,
    /// `[1, window]`, broadcast over frames.
    hann: Tensor<2>,
    /// Real DFT basis `cos(2π k n / window)`, `[window, bins]`.
    cos: Tensor<2>,
    /// Imag DFT basis `sin(2π k n / window)`, `[window, bins]`.
    sin: Tensor<2>,
}

impl DftBasis {
    /// Build the analysis tensors for `spec` on `device`.
    ///
    /// Uploads the periodic Hann window and the cosine/sine bases (the same host
    /// data [`crate::dft`] produces). Infallible given a validated [`FrameSpec`];
    /// the [`Result`] is kept for symmetry with the fallible constructors elsewhere
    /// and to leave room for future device-side validation. Returns
    /// [`DspError::Validation`] only if construction ever finds an impossible
    /// state.
    pub fn new(spec: FrameSpec, device: &Device) -> Result<Self> {
        let window = spec.window().get();
        let bins = dft_bins(window);
        if bins == 0 {
            // Unreachable for a valid FrameSpec (window >= 2 ⇒ bins >= 2), but keep
            // the constructor honestly fallible rather than asserting.
            return Err(DspError::validation(
                "frame specification produced zero frequency bins",
            ));
        }

        let hann = crate::window::hann(window);
        let (cos, _) = cos_basis(window);
        let (sin, _) = sin_basis(window);

        Ok(Self {
            spec,
            hann: Tensor::from_data(TensorData::new(hann, [1, window]), device),
            cos: Tensor::from_data(TensorData::new(cos, [window, bins]), device),
            sin: Tensor::from_data(TensorData::new(sin, [window, bins]), device),
        })
    }

    /// Device and autodiff mode shared by the window and both analysis bases.
    pub fn device(&self) -> Device {
        self.hann.device()
    }

    /// Floating-point storage shared by all analysis tensors.
    pub fn dtype(&self) -> DType {
        self.hann.dtype()
    }

    /// The frame specification this basis analyses.
    pub fn spec(&self) -> FrameSpec {
        self.spec
    }

    /// Per-frame real and imaginary DFT components `(re, im)` of `[batch, samples]`,
    /// each `[batch, frames, bins]`.
    ///
    /// Left-pads the signal by `window - 1` zeros so the periodic-Hann boundary
    /// frame and every interior frame index a non-negative position (the
    /// [`FramePolicy::PeriodicHannBoundary`] framing), multiplies each frame by the
    /// Hann window, then transforms by the `[batch·frames, window] @ [window, bins]`
    /// matmul. Differentiable w.r.t. the signal.
    ///
    /// Returns an error for a short signal or incompatible placement.
    pub fn spectrum(&self, signal: Tensor<2>) -> Result<(Tensor<3>, Tensor<3>)> {
        let [batch, samples] = signal.dims();
        let window = self.spec.window().get();
        let bins = self.spec.bins();
        if samples < window {
            return Err(DspError::WindowExceedsSignal {
                window,
                len: samples,
            });
        }
        if batch == 0 {
            return Err(DspError::validation("DFT signal batch must be non-empty"));
        }
        let device = signal.device();
        let basis = self.device();
        if device != basis
            || device.gradient_checkpointing_strategy() != basis.gradient_checkpointing_strategy()
            || signal.dtype() != self.dtype()
        {
            return Err(DspError::validation(format!(
                "DFT signal must match the basis device, autodiff context and {:?} dtype",
                self.dtype()
            )));
        }

        // Left-pad by `window - 1` so the boundary start `1 - window` (and all
        // interior/flush frames) index non-negative positions in the padded signal.
        let pad = Tensor::<2>::zeros([batch, window - 1], (&device, self.dtype()));
        let padded = Tensor::cat(vec![pad, signal], 1);

        let starts = self
            .spec
            .padded_frame_starts(samples, FramePolicy::PeriodicHannBoundary);
        let frames: Vec<Tensor<2>> = starts
            .into_iter()
            .map(|start| {
                let frame = padded.clone().slice([0..batch, start..start + window]);
                frame.mul(self.hann.clone())
            })
            .collect();
        let num_frames = frames.len();
        let frames: Tensor<3> = Tensor::stack(frames, 1);

        // DFT by matmul: [batch·frames, window] @ [window, bins].
        let flat = frames.reshape([batch * num_frames, window]);
        let re = flat.clone().matmul(self.cos.clone());
        let im = flat.matmul(self.sin.clone());
        Ok((
            re.reshape([batch, num_frames, bins]),
            im.reshape([batch, num_frames, bins]),
        ))
    }

    /// Per-frame unfloored power spectra `re² + im²` of `[batch, samples]` →
    /// `[batch, frames, bins]`.
    ///
    /// The unfloored power the loss's spectral-convergence normalizer reads (a
    /// silent signal gives exactly zero here).
    ///
    /// Returns the errors of [`Self::spectrum`].
    pub fn power(&self, signal: Tensor<2>) -> Result<Tensor<3>> {
        let (re, im) = self.spectrum(signal)?;
        Ok(re.clone().mul(re).add(im.clone().mul(im)))
    }

    /// Per-frame magnitude spectra `√(re² + im² + MAG_FLOOR)` of `[batch, samples]`
    /// → `[batch, frames, bins]`.
    ///
    /// The symmetric [`MAG_FLOOR`] keeps the magnitude
    /// gradient finite at an exact-zero bin and lets identical signals cancel; it
    /// is lost against any real spectrum. The floored magnitude the loss's terms
    /// build on.
    ///
    /// Returns the errors of [`Self::spectrum`] and rejects arithmetic that cannot
    /// represent the floor as a normal number, including F16 and Flex32.
    pub fn magnitude(&self, signal: Tensor<2>) -> Result<Tensor<3>> {
        validate_magnitude_dtype(self.dtype())?;
        Ok(self.power(signal)?.add_scalar(MAG_FLOOR).sqrt())
    }

    /// Per-frame log-magnitude spectra `log(√(re²+im²+MAG_FLOOR) + LOG_EPS)` →
    /// `[batch, frames, bins]`.
    ///
    /// The exact floored feature `helena-train`'s log-magnitude term compares and
    /// `helena-eval`'s metric reads, so reconstruction, the metric, and any
    /// interpolation-consistency objective all measure in one spectral space.
    ///
    /// Returns the errors of [`Self::magnitude`].
    pub fn log_magnitude(&self, signal: Tensor<2>) -> Result<Tensor<3>> {
        Ok(self.magnitude(signal)?.add_scalar(LOG_EPS).log())
    }

    /// The real and imaginary parts of the spectrum, as a pair of
    /// `[batch, frames, bins]` tensors.
    ///
    /// The full complex spectrum, for a phase-aware distance the magnitude feature
    /// is blind to. An alias for [`spectrum`](Self::spectrum) that names the
    /// intent; the loss's complex distance is `mean(|Δre| + |Δim|)` over these.
    ///
    /// Returns the errors of [`Self::spectrum`].
    pub fn complex_parts(&self, signal: Tensor<2>) -> Result<(Tensor<3>, Tensor<3>)> {
        self.spectrum(signal)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dft;

    #[allow(deprecated)]
    fn cpu() -> Device {
        Device::ndarray()
    }

    #[test]
    fn magnitude_rejects_precision_that_flushes_the_floor() {
        for dtype in [DType::F16, DType::Flex32] {
            assert!(matches!(
                validate_magnitude_dtype(dtype),
                Err(DspError::Validation(message)) if message.contains("floor")
            ));
        }
        for dtype in [DType::BF16, DType::F32, DType::F64] {
            validate_magnitude_dtype(dtype).unwrap();
        }
    }

    fn nz(n: usize) -> std::num::NonZeroUsize {
        std::num::NonZeroUsize::new(n).unwrap()
    }

    fn frame_signal(rows: &[Vec<f32>]) -> Tensor<2> {
        let batch = rows.len();
        let samples = rows[0].len();
        let flat: Vec<f32> = rows.iter().flatten().copied().collect();
        Tensor::from_data(TensorData::new(flat, [batch, samples]), &cpu())
    }

    #[test]
    fn basis_construction_carries_spec() {
        let spec = FrameSpec::new(nz(16), nz(4)).unwrap();
        let basis = DftBasis::new(spec, &cpu()).unwrap();
        assert_eq!(basis.spec(), spec);
        assert_eq!(basis.device(), cpu());
        assert!(!basis.device().is_autodiff());
        assert_eq!(basis.dtype(), DType::F32);
    }

    #[test]
    fn differentiable_spectrum_rejects_incompatible_placement() {
        let spec = FrameSpec::new(nz(16), nz(4)).unwrap();
        let training = cpu().autodiff();
        let basis = DftBasis::new(spec, &training).unwrap();
        for signal in [
            Tensor::<2>::zeros([1, 16], &cpu()),
            Tensor::<2>::zeros([1, 16], &training.clone().gradient_checkpointing()),
            Tensor::<2>::zeros([1, 16], &training).cast(DType::F64),
        ] {
            assert!(matches!(
                basis.spectrum(signal.clone()),
                Err(DspError::Validation(_))
            ));
            assert!(basis.complex_parts(signal.clone()).is_err());
            assert!(basis.power(signal.clone()).is_err());
            assert!(basis.magnitude(signal.clone()).is_err());
            assert!(basis.log_magnitude(signal).is_err());
        }
        assert!(matches!(
            basis.spectrum(Tensor::zeros([1, 15], &training)),
            Err(DspError::WindowExceedsSignal {
                window: 16,
                len: 15
            })
        ));
    }

    #[test]
    fn spectrum_dims_are_batch_frames_bins() {
        let spec = FrameSpec::new(nz(16), nz(4)).unwrap();
        let basis = DftBasis::new(spec, &cpu()).unwrap();
        let signal = frame_signal(&[vec![0.1f32; 64], vec![0.2f32; 64]]);
        let (re, im) = basis.spectrum(signal).unwrap();
        assert_eq!(re.dims(), [2, re.dims()[1], 9]);
        assert_eq!(im.dims()[2], 9);
    }

    #[test]
    fn magnitude_matches_host_dft_spectrum() {
        // The whole parity guarantee, in miniature: the device matmul-DFT magnitude
        // of each frame equals the host `dft::spectrum` magnitude of that same
        // Hann-windowed frame, within 1e-4.
        let window = 16;
        let hop = 4;
        let spec = FrameSpec::new(nz(window), nz(hop)).unwrap();
        let basis = DftBasis::new(spec, &cpu()).unwrap();

        let samples: Vec<f32> = (0..64)
            .map(|n| (0.7 * n as f32).sin() * 0.5 + 0.1 * (0.03 * n as f32).cos())
            .collect();
        let signal = frame_signal(std::slice::from_ref(&samples));

        // Device magnitude, frame by frame.
        let mag = basis.magnitude(signal).unwrap();
        let dims = mag.dims();
        let mag_data = mag.into_data();
        let mag_slice = mag_data.as_slice::<f32>().unwrap();
        let num_frames = dims[1];
        let bins = dims[2];

        // Host reference: rebuild each frame exactly as the device does (left pad by
        // window-1, window with Hann), then host-DFT it.
        let hann = crate::window::hann(window);
        let mut padded = vec![0f32; window - 1];
        padded.extend_from_slice(&samples);
        let starts = spec.padded_frame_starts(samples.len(), FramePolicy::PeriodicHannBoundary);
        assert_eq!(starts.len(), num_frames);

        for (f, &start) in starts.iter().enumerate() {
            let frame: Vec<f32> = (0..window).map(|i| padded[start + i] * hann[i]).collect();
            let (re, im) = dft::spectrum(&frame);
            for k in 0..bins {
                let host_mag = (re[k] * re[k] + im[k] * im[k]).sqrt();
                let device_mag = mag_slice[f * bins + k];
                assert!(
                    (host_mag - device_mag).abs() < 1e-4,
                    "frame {f} bin {k}: host {host_mag} vs device {device_mag}"
                );
            }
        }
    }

    #[test]
    fn power_of_silence_is_zero() {
        let spec = FrameSpec::new(nz(16), nz(4)).unwrap();
        let basis = DftBasis::new(spec, &cpu()).unwrap();
        let silence = frame_signal(&[vec![0.0f32; 64]]);
        let power = basis.power(silence).unwrap();
        assert!(
            power.max().into_scalar::<f32>() < 1e-30,
            "silent power must vanish"
        );
    }

    #[test]
    fn log_magnitude_grows_with_amplitude() {
        // log(√(4|X|²)) = log(2|X|) = log|X| + log 2 > log|X|.
        let spec = FrameSpec::new(nz(16), nz(4)).unwrap();
        let basis = DftBasis::new(spec, &cpu()).unwrap();
        let base_rows = [vec![0.3f32; 64]];
        let quiet = frame_signal(&base_rows);
        let loud = frame_signal(&base_rows).mul_scalar(2.0);
        let quiet_mean = basis
            .log_magnitude(quiet)
            .unwrap()
            .mean()
            .into_scalar::<f32>();
        let loud_mean = basis
            .log_magnitude(loud)
            .unwrap()
            .mean()
            .into_scalar::<f32>();
        assert!(loud_mean > quiet_mean);
    }

    #[test]
    fn spectrum_is_a_pure_function_of_the_signal() {
        let spec = FrameSpec::new(nz(16), nz(4)).unwrap();
        let basis = DftBasis::new(spec, &cpu()).unwrap();
        let signal = frame_signal(&[vec![0.42f32; 64]]);
        let a = basis.magnitude(signal.clone()).unwrap();
        let b = basis.magnitude(signal).unwrap();
        assert_eq!((a - b).abs().max().into_scalar::<f32>(), 0.0);
    }
}

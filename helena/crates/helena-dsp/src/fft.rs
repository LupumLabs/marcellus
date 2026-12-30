//! The fast spectral half — framed real-FFT magnitudes via `realfft`.
//!
//! Behind `feature = "fft"`. Where the differentiable half ([`crate::diff`])
//! trades speed for gradients, this half trades gradients for speed: it plans a
//! real-to-complex FFT once per window and runs it over the same frames. It mirrors
//! `helena-eval`'s `signal.rs` exactly — the same `fill_frame` windowing (Hann tap
//! times sample, zero outside `0..len`), the same
//! [`FramePolicy::PeriodicHannBoundary`] starts, the same `realfft` forward call —
//! so the magnitudes it produces match the metric's, and (through the shared host
//! [`crate::dft`] definitions) the differentiable half's.
//!
//! [`StftAnalyzer`] holds the plan and scratch buffers for one [`FrameSpec`];
//! [`StftAnalyzer::magnitudes`] returns per-frame magnitude spectra as a row-major
//! `[frames, bins]` buffer with its dimensions. Single-channel by construction: a
//! caller with interleaved channels analyses one channel at a time, exactly as the
//! metric loops channels.

use realfft::num_complex::Complex;
use realfft::{RealFftPlanner, RealToComplex};
use std::sync::Arc;

use crate::error::{DspError, Result};
use crate::frame::{FramePolicy, FrameSpec};
use crate::window::hann;

/// A planned real-FFT analyzer for one [`FrameSpec`].
///
/// Owns the `realfft` plan, the Hann window, and the input/output scratch buffers,
/// so repeated [`magnitudes`](Self::magnitudes) calls allocate nothing. Not
/// `Clone`: the plan and buffers are single-use scratch.
pub struct StftAnalyzer {
    spec: FrameSpec,
    hann: Vec<f32>,
    fft: Arc<dyn RealToComplex<f32>>,
    input: Vec<f32>,
    output: Vec<Complex<f32>>,
}

impl std::fmt::Debug for StftAnalyzer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // `RealToComplex` is not `Debug`; name the analyzer by its spec.
        f.debug_struct("StftAnalyzer")
            .field("window", &self.spec.window())
            .field("hop", &self.spec.hop())
            .finish_non_exhaustive()
    }
}

impl StftAnalyzer {
    /// Plan an analyzer for `spec`.
    ///
    /// Plans a forward real FFT of size `spec.window()` and sizes the scratch
    /// buffers. Infallible given a validated [`FrameSpec`]; the [`Result`] mirrors
    /// the fallible constructors elsewhere and reserves room for planner failures.
    /// Returns [`DspError::Validation`] only if the planner ever yields buffers of
    /// an unexpected size.
    pub fn new(spec: FrameSpec) -> Result<Self> {
        let window = spec.window().get();
        let mut planner = RealFftPlanner::<f32>::new();
        let fft = planner.plan_fft_forward(window);
        let input = fft.make_input_vec();
        let output = fft.make_output_vec();
        if input.len() != window || output.len() != spec.bins() {
            return Err(DspError::validation(format!(
                "real-FFT planner produced buffers of the wrong size for window {window}"
            )));
        }
        Ok(Self {
            spec,
            hann: hann(window),
            fft,
            input,
            output,
        })
    }

    /// The frame specification this analyzer transforms.
    pub fn spec(&self) -> FrameSpec {
        self.spec
    }

    /// Per-frame magnitude spectra of a single-channel `signal`, as a row-major
    /// `[frames, bins]` buffer with its `(frames, bins)` dimensions.
    ///
    /// Frames are the [`FramePolicy::PeriodicHannBoundary`] starts for `signal.len()`
    /// (a boundary frame, hop-aligned interior frames, a flush trailing frame). Each
    /// frame is Hann-windowed with samples outside `0..len` zeroed, forward-FFT'd,
    /// and reduced to per-bin magnitudes `|z|`. Element `(f, k)` sits at
    /// `f * bins + k`.
    ///
    /// # Errors
    /// Returns [`DspError::WindowExceedsSignal`] if `signal.len()` is smaller than
    /// the window, and [`DspError::Validation`] if the underlying `realfft` forward
    /// transform fails (an internal invariant, not a caller error).
    pub fn magnitudes(&mut self, signal: &[f32]) -> Result<(Vec<f32>, (usize, usize))> {
        let window = self.spec.window().get();
        let len = signal.len();
        if len < window {
            return Err(DspError::WindowExceedsSignal { window, len });
        }
        let bins = self.spec.bins();
        let starts = self
            .spec
            .frame_starts(len, FramePolicy::PeriodicHannBoundary);
        let mut out = vec![0f32; starts.len() * bins];

        for (f, &start) in starts.iter().enumerate() {
            fill_frame(&mut self.input, signal, start, len, &self.hann);
            self.fft
                .process(&mut self.input, &mut self.output)
                .map_err(|e| DspError::validation(format!("forward FFT failed: {e}")))?;
            for (k, z) in self.output.iter().enumerate() {
                out[f * bins + k] = z.norm();
            }
        }
        Ok((out, (starts.len(), bins)))
    }
}

/// Copy one Hann-windowed analysis frame into `buf`, zeroing taps outside the clip.
///
/// The exact `fill_frame` of `helena-eval`, specialized to single-channel input: a
/// tap at absolute position `start + i` reads `signal[pos] * hann[i]` when
/// `0 <= pos < len`, else `0`.
fn fill_frame(buf: &mut [f32], signal: &[f32], start: isize, len: usize, hann: &[f32]) {
    for (i, b) in buf.iter_mut().enumerate() {
        let pos = start + i as isize;
        *b = if pos >= 0 && (pos as usize) < len {
            signal[pos as usize] * hann[i]
        } else {
            0.0
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dft;
    use approx::assert_abs_diff_eq;

    fn nz(n: usize) -> std::num::NonZeroUsize {
        std::num::NonZeroUsize::new(n).unwrap()
    }

    #[test]
    fn analyzer_carries_spec() {
        let spec = FrameSpec::new(nz(16), nz(4)).unwrap();
        let analyzer = StftAnalyzer::new(spec).unwrap();
        assert_eq!(analyzer.spec(), spec);
    }

    #[test]
    fn magnitudes_dims_are_frames_by_bins() {
        let spec = FrameSpec::new(nz(16), nz(4)).unwrap();
        let mut analyzer = StftAnalyzer::new(spec).unwrap();
        let signal = vec![0.1f32; 64];
        let (buf, (frames, bins)) = analyzer.magnitudes(&signal).unwrap();
        assert_eq!(bins, 9);
        assert_eq!(buf.len(), frames * bins);
        // Frame count matches the shared framing arithmetic.
        assert_eq!(
            frames,
            spec.frame_count(64, FramePolicy::PeriodicHannBoundary)
        );
    }

    #[test]
    fn rejects_signal_shorter_than_window() {
        let spec = FrameSpec::new(nz(32), nz(8)).unwrap();
        let mut analyzer = StftAnalyzer::new(spec).unwrap();
        assert!(matches!(
            analyzer.magnitudes(&[0.0; 16]),
            Err(DspError::WindowExceedsSignal {
                window: 32,
                len: 16
            })
        ));
    }

    #[test]
    fn magnitudes_match_host_dft_within_tolerance() {
        // The `realfft` magnitudes equal the host `dft::spectrum` magnitudes of the
        // identically framed/windowed signal, within 1e-4 — the same parity the
        // integration test pins, checked here per frame.
        let window = 16;
        let hop = 4;
        let spec = FrameSpec::new(nz(window), nz(hop)).unwrap();
        let mut analyzer = StftAnalyzer::new(spec).unwrap();

        let signal: Vec<f32> = (0..48).map(|n| (0.9 * n as f32).sin() * 0.4).collect();
        let (buf, (frames, bins)) = analyzer.magnitudes(&signal).unwrap();

        let hann = hann(window);
        let starts = spec.frame_starts(signal.len(), FramePolicy::PeriodicHannBoundary);
        assert_eq!(starts.len(), frames);
        for (f, &start) in starts.iter().enumerate() {
            let frame: Vec<f32> = (0..window)
                .map(|i| {
                    let pos = start + i as isize;
                    if pos >= 0 && (pos as usize) < signal.len() {
                        signal[pos as usize] * hann[i]
                    } else {
                        0.0
                    }
                })
                .collect();
            let (re, im) = dft::spectrum(&frame);
            for k in 0..bins {
                let host = (re[k] * re[k] + im[k] * im[k]).sqrt();
                assert_abs_diff_eq!(buf[f * bins + k], host, epsilon = 1e-4);
            }
        }
    }
}

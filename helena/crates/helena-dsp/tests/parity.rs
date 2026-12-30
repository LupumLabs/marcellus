//! Cross-half parity: the host DFT, the `realfft` fast half, and the matmul-DFT
//! differentiable half agree on magnitude spectra.
//!
//! This is the guarantee the crate exists to make structural (refoundation A8):
//! the same framing, window, and transform, expressed three ways, produce the same
//! numbers. It requires both feature halves, so it runs under
//! `--all-features`; with neither, the file compiles to nothing.
#![cfg(all(feature = "burn", feature = "fft"))]

use std::num::NonZeroUsize;

use burn::tensor::{Device, Tensor, TensorData};
use helena_dsp::dft;
use helena_dsp::diff::DftBasis;
use helena_dsp::fft::StftAnalyzer;
use helena_dsp::frame::{FramePolicy, FrameSpec};
use helena_dsp::window::hann;

#[allow(deprecated)]
fn cpu() -> Device {
    Device::ndarray()
}

fn nz(n: usize) -> NonZeroUsize {
    NonZeroUsize::new(n).unwrap()
}

/// A deterministic pseudo-random signal (a small LCG, no dependency needed).
fn signal(seed: u64, len: usize) -> Vec<f32> {
    let mut state = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
    (0..len)
        .map(|_| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            // Top 24 bits → [-1, 1).
            let bits = (state >> 40) as u32;
            (bits as f32 / (1u32 << 24) as f32) * 2.0 - 1.0
        })
        .collect()
}

/// The magnitude spectra of `signal` under the host reference DFT, framed exactly
/// as both halves frame it.
fn host_magnitudes(spec: FrameSpec, signal: &[f32]) -> Vec<Vec<f32>> {
    let window = spec.window().get();
    let hann = hann(window);
    let starts = spec.frame_starts(signal.len(), FramePolicy::PeriodicHannBoundary);
    starts
        .iter()
        .map(|&start| {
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
            re.iter()
                .zip(&im)
                .map(|(r, i)| (r * r + i * i).sqrt())
                .collect()
        })
        .collect()
}

#[test]
fn realfft_matches_host_dft() {
    // The fast half against the host reference, over several resolutions and
    // signals. This is the host-only parity (no burn needed for the math, but the
    // file is gated on both for a single integration entry point).
    for &(w, h) in &[(16usize, 4usize), (32, 8), (64, 16), (128, 32)] {
        let spec = FrameSpec::new(nz(w), nz(h)).unwrap();
        let mut analyzer = StftAnalyzer::new(spec).unwrap();
        for seed in 0..4u64 {
            let sig = signal(seed, 256);
            let (fast, (frames, bins)) = analyzer.magnitudes(&sig).unwrap();
            let host = host_magnitudes(spec, &sig);
            assert_eq!(frames, host.len());
            for (f, host_frame) in host.iter().enumerate() {
                for (k, &host_mag) in host_frame.iter().enumerate() {
                    let fast_mag = fast[f * bins + k];
                    assert!(
                        (fast_mag - host_mag).abs() < 1e-4,
                        "w{w} seed{seed} frame{f} bin{k}: realfft {fast_mag} vs host {host_mag}"
                    );
                }
            }
        }
    }
}

#[test]
fn matmul_dft_matches_host_dft() {
    // The differentiable half against the host reference, same resolutions/signals.
    let device = cpu();
    for &(w, h) in &[(16usize, 4usize), (32, 8), (64, 16), (128, 32)] {
        let spec = FrameSpec::new(nz(w), nz(h)).unwrap();
        let basis = DftBasis::new(spec, &device).unwrap();
        for seed in 0..4u64 {
            let sig = signal(seed, 256);
            let tensor =
                Tensor::<2>::from_data(TensorData::new(sig.clone(), [1, sig.len()]), &device);
            let mag = basis.magnitude(tensor).unwrap();
            let data = mag.into_data();
            let slice = data.as_slice::<f32>().unwrap();
            let bins = spec.bins();
            let host = host_magnitudes(spec, &sig);
            for (f, host_frame) in host.iter().enumerate() {
                for (k, &host_mag) in host_frame.iter().enumerate() {
                    let device_mag = slice[f * bins + k];
                    assert!(
                        (device_mag - host_mag).abs() < 1e-4,
                        "w{w} seed{seed} frame{f} bin{k}: matmul {device_mag} vs host {host_mag}"
                    );
                }
            }
        }
    }
}

#[test]
fn all_three_halves_agree() {
    // Transitively: realfft ≡ matmul-DFT, the two production halves, directly. The
    // whole point — the trainer's loss and the evaluator's metric read the same
    // magnitudes.
    let device = cpu();
    let spec = FrameSpec::standard_rung();
    let basis = DftBasis::new(spec, &device).unwrap();
    let mut analyzer = StftAnalyzer::new(spec).unwrap();

    let sig = signal(99, 4096);
    let (fast, (frames, bins)) = analyzer.magnitudes(&sig).unwrap();

    let tensor = Tensor::<2>::from_data(TensorData::new(sig.clone(), [1, sig.len()]), &device);
    let data = basis.magnitude(tensor).unwrap().into_data();
    let matmul = data.as_slice::<f32>().unwrap();

    assert_eq!(frames * bins, matmul.len());
    let mut max_abs = 0f32;
    for (a, b) in fast.iter().zip(matmul) {
        max_abs = max_abs.max((a - b).abs());
    }
    assert!(
        max_abs < 1e-3,
        "realfft and matmul-DFT halves must agree; max abs diff {max_abs}"
    );
}

/// A convenience the integration test uses; the widest standard rung is a good
/// stress size.
trait StandardRung {
    fn standard_rung() -> Self;
}
impl StandardRung for FrameSpec {
    fn standard_rung() -> Self {
        FrameSpec::from_window(nz(1024)).unwrap()
    }
}

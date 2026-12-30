use super::super::NoiseBandSynthConfig;
use super::*;
use burn::tensor::TensorData;
use core::f64::consts::TAU;

/// A small, fast synth with bands wide enough (relative to the FIR resolution
/// `~sr/taps`) for the spectrum test to resolve them.
fn synth() -> NoiseBandSynth {
    NoiseBandSynthConfig::new(16_000)
        .with_bands(16)
        .with_filter_taps(129)
        .with_hop(64)
        .with_noise_len(8_192)
        .with_low_hz(40.0)
        .try_init(&crate::cpu_device().autodiff())
        .unwrap()
}

fn ones(batch: usize, bands: usize, frames: usize) -> Tensor<3> {
    Tensor::ones([batch, bands, frames], &crate::cpu_device().autodiff())
}

#[test]
fn synth_rejects_incompatible_raw_envelopes() {
    let s = synth();
    let plain = crate::cpu_device();
    let checkpointed = plain.clone().autodiff().gradient_checkpointing();
    let shape = [1, s.amplitude_channels(), 2];
    for incompatible in [
        Tensor::<3>::ones(shape, &plain),
        Tensor::<3>::ones(shape, &checkpointed),
        ones(1, shape[1], 2).cast(burn::tensor::DType::F64),
    ] {
        assert!(matches!(
            s.band_amplitudes(incompatible),
            Err(Error::Validation(_))
        ));
    }
    assert!(s.band_amplitudes(ones(1, shape[1] - 1, 2)).is_err());
    let foreign = Tensor::<3>::ones([1, s.channels(), 2], &plain);
    assert!(s.upsample_channel_envelope(foreign.clone()).is_err());
    assert!(s.harmonic_residual(foreign, 1, 220.0, 1.0, 0.2).is_err());
}

#[test]
fn synth_rechecks_foreign_banded_amplitudes_before_rendering() {
    let device = crate::cpu_device();
    let config = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(8)
        .with_noise_len(128);
    let source = config.try_init(&device.clone().autodiff()).unwrap();
    let amplitudes = source.band_amplitudes(ones(1, 4, 2)).unwrap();
    for different in [
        device.clone(),
        device.clone().autodiff().gradient_checkpointing(),
    ] {
        let receiving = config.try_init(&different).unwrap();
        assert!(matches!(
            receiving.forward(amplitudes.clone()),
            Err(Error::Validation(_))
        ));
        assert!(matches!(
            receiving.forward_from(amplitudes.clone(), 7),
            Err(Error::Validation(_))
        ));
    }
    let swapped = config
        .clone()
        .with_channels(2)
        .with_bands(2)
        .try_init(&source.device())
        .unwrap();
    assert!(swapped.forward(amplitudes.clone()).is_err());
    let peer = config.try_init(&source.device()).unwrap();
    let retry = peer.forward_from(amplitudes.clone(), 7).unwrap();
    let expected = source.forward_from(amplitudes, 7).unwrap();
    assert_eq!((retry - expected).abs().max().into_scalar::<f32>(), 0.0);
}

#[test]
fn deterministic_for_fixed_config_and_seed() {
    let amp = ones(2, 16, 10);
    let sa = synth();
    let sb = synth();
    let a = sa
        .forward(sa.band_amplitudes(amp.clone()).unwrap())
        .unwrap();
    let b = sb.forward(sb.band_amplitudes(amp).unwrap()).unwrap();
    assert_eq!(
        (a - b).abs().max().into_scalar::<f32>(),
        0.0,
        "same config+seed must synthesize bit-identically"
    );
}

#[test]
fn forward_from_phase_zero_is_forward() {
    let s = synth();
    let amp = ones(1, 16, 6);
    let a = s.forward(s.band_amplitudes(amp.clone()).unwrap()).unwrap();
    let b = s.forward_from(s.band_amplitudes(amp).unwrap(), 0).unwrap();
    assert_eq!((a - b).abs().max().into_scalar::<f32>(), 0.0);
}

#[test]
fn suffix_render_at_phase_matches_the_full_render_slice() {
    // The streaming identity: rendering amplitude frames [s, e+1) at
    // phase s·hop reproduces the full render's samples [s·hop, e·hop)
    // bit-for-bit - frames in [s, e) interpolate toward their true
    // successors and the rolled noise reads the same table positions.
    // (The slice's own final frame exists only as the interpolation
    // target; its held-last samples are discarded.) A block-wise decoder
    // pushes through this identity, so it is pinned exactly.
    let s = synth();
    let hop = s.hop();
    let (frames, start, end) = (9usize, 3usize, 7usize);
    // Deterministic non-constant amplitudes so interpolation matters.
    let values: Vec<f32> = (0..16 * frames)
        .map(|i| 0.25 + (i % 7) as f32 * 0.1)
        .collect();
    let amp = Tensor::<3>::from_data(
        TensorData::new(values, [1, 16, frames]),
        &crate::cpu_device().autodiff(),
    );

    let full = s.forward(s.band_amplitudes(amp.clone()).unwrap()).unwrap();
    let want = full.narrow(2, start * hop, (end - start) * hop);

    let slice = amp.narrow(2, start, end + 1 - start);
    let got = s
        .forward_from(s.band_amplitudes(slice).unwrap(), start * hop)
        .unwrap()
        .narrow(2, 0, (end - start) * hop);

    assert_eq!(
        (want - got).abs().max().into_scalar::<f32>(),
        0.0,
        "suffix render must be a bit-exact slice of the full render"
    );
}

#[test]
fn phase_wraps_around_the_noise_table() {
    let s = synth();
    let amp = ones(1, 16, 2);
    let noise_len = 8_192usize;
    // A phase one full table beyond another reads identical positions.
    let a = s
        .forward_from(s.band_amplitudes(amp.clone()).unwrap(), 64)
        .unwrap();
    let b = s
        .forward_from(s.band_amplitudes(amp).unwrap(), 64 + noise_len)
        .unwrap();
    assert_eq!((a - b).abs().max().into_scalar::<f32>(), 0.0);
}

#[test]
fn zero_amplitudes_yield_silence() {
    let s = synth();
    let silent = Tensor::<3>::zeros(
        [1, s.amplitude_channels(), 10],
        &crate::cpu_device().autodiff(),
    );
    assert_eq!(
        s.forward(s.band_amplitudes(silent).unwrap())
            .unwrap()
            .abs()
            .max()
            .into_scalar::<f32>(),
        0.0
    );
}

#[test]
fn output_length_is_frames_times_hop() {
    let s = synth();
    // 200 frames * 64 hop = 12800 > noise_len 8192, exercising the tiling path.
    for &frames in &[1usize, 10, 200] {
        let y = s
            .forward(
                s.band_amplitudes(ones(2, s.amplitude_channels(), frames))
                    .unwrap(),
            )
            .unwrap();
        assert_eq!(y.dims(), [2, 1, frames * s.hop()]);
        let data = y.into_data();
        assert!(
            data.as_slice::<f32>()
                .unwrap()
                .iter()
                .all(|v| v.is_finite())
        );
    }
}

#[test]
fn stereo_uses_channel_band_amplitudes() {
    let s = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(16)
        .with_noise_len(512)
        .with_low_hz(40.0)
        .try_init(&crate::cpu_device().autodiff())
        .unwrap();
    assert_eq!(s.channels(), 2);
    assert_eq!(s.bands(), 4);
    assert_eq!(s.amplitude_channels(), 8);

    let mut amps = vec![0.0_f32; s.amplitude_channels() * 8];
    // Left channel, band 0.
    for amp in amps.iter_mut().take(8) {
        *amp = 1.0;
    }
    // Right channel, band 0 is a different amplitude channel.
    let right_band0 = s.bands() * 8;
    for amp in amps[right_band0..right_band0 + 8].iter_mut() {
        *amp = 1.0;
    }
    let y = s
        .forward(
            s.band_amplitudes(Tensor::<3>::from_data(
                TensorData::new(amps, [1, s.amplitude_channels(), 8]),
                &crate::cpu_device().autodiff(),
            ))
            .unwrap(),
        )
        .unwrap();
    assert_eq!(y.dims(), [1, 2, 8 * s.hop()]);

    let data = y.into_data();
    let data = data.as_slice::<f32>().unwrap();
    let (left, right) = data.split_at(8 * s.hop());
    assert_ne!(
        left, right,
        "each channel should use its own seeded noise table, not duplicate mono"
    );
}

#[test]
fn gradients_flow_to_amplitudes() {
    let s = synth();
    let amp = ones(1, s.amplitude_channels(), 8).require_grad();
    let y = s.forward(s.band_amplitudes(amp.clone()).unwrap()).unwrap();
    let grads = y.clone().mul(y).mean().backward();
    let grad = amp
        .grad(&grads)
        .expect("amplitudes must receive a gradient");

    let data = grad.into_data();
    let values = data.as_slice::<f32>().unwrap();
    assert!(
        values.iter().all(|g| g.is_finite()),
        "gradients must be finite"
    );
    assert!(
        values.iter().any(|&g| g != 0.0),
        "gradient must be non-trivial"
    );
}

#[test]
fn upsample_linearly_interpolates_between_frames() {
    let s = synth();
    let (bands, hop, frames) = (s.bands(), s.hop(), 5);
    // Every band's amplitude is its frame index: a[f] = f.
    let data: Vec<f32> = (0..bands)
        .flat_map(|_| (0..frames).map(|f| f as f32))
        .collect();
    let amp = Tensor::<3>::from_data(
        TensorData::new(data, [1, bands, frames]),
        &crate::cpu_device().autodiff(),
    );

    let up = s.upsample_rows(amp, 1, bands, frames);
    assert_eq!(up.dims(), [1, bands, frames * hop]);
    let data = up.into_data();
    let up = data.as_slice::<f32>().unwrap();

    let at = |f: usize, j: usize| up[f * hop + j]; // band 0, row offset 0
    // Frame-aligned points equal the frame value exactly.
    assert!((at(0, 0) - 0.0).abs() < 1e-5);
    assert!((at(1, 0) - 1.0).abs() < 1e-5);
    // Interior interpolation: a[f] + j/hop between frames f and f+1.
    assert!((at(1, 32) - (1.0 + 32.0 / hop as f32)).abs() < 1e-5);
    assert!((at(2, 16) - (2.0 + 16.0 / hop as f32)).abs() < 1e-5);
    // The final frame is held, not extrapolated past the last value.
    assert!((at(frames - 1, 0) - (frames - 1) as f32).abs() < 1e-5);
    assert!((at(frames - 1, hop - 1) - (frames - 1) as f32).abs() < 1e-5);
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn harmonic_residual_f32_i8_preserves_all_256_sample_positions() {
    crate::testutil::with_f32_i8_device(|device| {
        let synth = NoiseBandSynthConfig::new(16_000)
            .with_channels(1)
            .with_bands(4)
            .with_filter_taps(65)
            .with_hop(64)
            .with_noise_len(512)
            .with_low_hz(40.0)
            .try_init(&device)
            .unwrap();
        let envelopes = Tensor::ones([1, 1, 4], &device);
        let rendered = synth
            .harmonic_residual(envelopes, 1, 220.0, 1.0, 0.2)
            .unwrap();
        let samples = rendered.into_data().try_into_vec::<f32>().unwrap();
        assert_eq!(samples.len(), 256);
        for (index, sample) in samples.into_iter().enumerate() {
            let phase = TAU * 220.0 * index as f64 / 16_000.0;
            let expected = 0.2 * 1.0_f64.tanh() * phase.sin();
            assert!(
                (f64::from(sample) - expected).abs() <= 1e-6,
                "sample {index}"
            );
        }
    });
}

#[test]
fn harmonic_oscillators_require_full_f32_precision() {
    for dtype in [FloatDType::F16, FloatDType::BF16, FloatDType::Flex32] {
        assert!(matches!(validate_harmonic_precision(dtype),
            Err(Error::Validation(e)) if e.contains("harmonic")));
    }
    for dtype in [FloatDType::F32, FloatDType::F64] {
        validate_harmonic_precision(dtype).unwrap();
    }
}

#[cfg(any(not(target_family = "wasm"), feature = "wgpu"))]
fn tiny_harmonic_synth(device: &Device) -> NoiseBandSynth {
    NoiseBandSynthConfig::new(48_000)
        .with_bands(1)
        .with_noise_len(64)
        .with_filter_taps(17)
        .with_hop(4)
        .try_init(device)
        .unwrap()
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn harmonic_residual_preserves_f64() {
    crate::testutil::with_fresh_device(|mut device| {
        device.configure(FloatDType::F64).unwrap();
        let synth = tiny_harmonic_synth(&device);
        let envelopes = Tensor::ones([1, 1, 1], &device);
        let output = synth
            .harmonic_residual(envelopes, 1, 220.0, 1.0, 0.2)
            .unwrap();
        assert_eq!(output.dtype(), burn::tensor::DType::F64);
        assert!(
            output
                .into_data()
                .as_slice::<f64>()
                .unwrap()
                .iter()
                .all(|x| x.is_finite())
        );
    });
}

#[cfg(feature = "wgpu")]
#[test]
#[ignore = "requires an F16-capable Metal GPU"]
fn metal_f16_harmonic_rejection_preserves_carrier() {
    let mut device = crate::metal_device().unwrap();
    device.configure(FloatDType::F16).unwrap();
    let synth = tiny_harmonic_synth(&device);
    let envelopes = Tensor::ones([1, 1, 1], &device);
    assert!(
        matches!(synth.harmonic_residual(envelopes.clone(), 1, 23_999.0, 1.0, 0.2),
        Err(Error::Validation(e)) if e.contains("harmonic") && e.contains("F16"))
    );
    let carrier = synth
        .forward(synth.band_amplitudes(envelopes).unwrap())
        .unwrap();
    assert_eq!(carrier.dtype(), burn::tensor::DType::F16);
    assert_eq!(carrier.dims(), [1, 1, 4]);
    let data = carrier.cast(burn::tensor::DType::F32).into_data();
    assert!(
        data.as_slice::<f32>()
            .unwrap()
            .iter()
            .all(|x| x.is_finite())
    );
}

#[test]
fn harmonic_residual_is_bounded_and_differentiable() {
    let s = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(16)
        .with_noise_len(512)
        .with_low_hz(40.0)
        .try_init(&crate::cpu_device().autodiff())
        .unwrap();
    let partials = 4;
    let frames = 5;
    let rows = s.channels() * partials;
    let data: Vec<f32> = (0..rows * frames)
        .map(|i| (i as f32 * 0.19).sin() * 6.0)
        .collect();
    let envelopes = Tensor::<3>::from_data(
        TensorData::new(data, [1, rows, frames]),
        &crate::cpu_device().autodiff(),
    )
    .require_grad();

    let residual = s
        .harmonic_residual(envelopes.clone(), partials, 220.0, 1.0, 0.2)
        .unwrap();
    assert_eq!(residual.dims(), [1, 2, frames * s.hop()]);
    let values = residual.clone().into_data();
    let values = values.as_slice::<f32>().unwrap();
    assert!(
        values.iter().all(|v| v.is_finite() && v.abs() <= 0.200_001),
        "summed harmonic residual must stay within max_abs"
    );

    let grads = residual.clone().mul(residual).mean().backward();
    let grad = envelopes
        .grad(&grads)
        .expect("harmonic envelopes must receive gradients");
    let data = grad.into_data();
    let values = data.as_slice::<f32>().unwrap();
    assert!(values.iter().all(|g| g.is_finite()));
    assert!(values.iter().any(|&g| g != 0.0));
}

/// Energy-weighted mean frequency of a real signal's one-sided power spectrum,
/// via a naive DFT (small `n`, test-only).
fn spectral_centroid(wave: &[f32], sample_rate: f64) -> f64 {
    let n = wave.len();
    let bins = n / 2 + 1;
    let (mut total, mut weighted) = (0.0f64, 0.0f64);
    for k in 0..bins {
        let (mut re, mut im) = (0.0f64, 0.0f64);
        for (t, &v) in wave.iter().enumerate() {
            let angle = -TAU * k as f64 * t as f64 / n as f64;
            re += v as f64 * angle.cos();
            im += v as f64 * angle.sin();
        }
        let power = re * re + im * im;
        let freq = k as f64 * sample_rate / n as f64;
        total += power;
        weighted += freq * power;
    }
    weighted / total
}

#[test]
fn single_band_energy_lands_in_its_passband() {
    let s = synth();
    let (bands, sr) = (s.bands(), s.sample_rate() as f64);
    let edges = s.band_edges().to_vec();
    let frames = 64; // 4096 samples < noise_len, so no tiling colors the spectrum

    // Drive one band at unit amplitude, everything else silent, and read back the
    // spectral centroid of the synthesized noise.
    let centroid = |band: usize| -> f64 {
        let mut data = vec![0f32; bands * frames];
        for f in 0..frames {
            data[band * frames + f] = 1.0;
        }
        let amp = Tensor::<3>::from_data(
            TensorData::new(data, [1, bands, frames]),
            &crate::cpu_device().autodiff(),
        );
        let y = s
            .forward(s.band_amplitudes(amp).unwrap())
            .unwrap()
            .into_data();
        spectral_centroid(y.as_slice::<f32>().unwrap(), sr)
    };

    // Two well-resolved mid bands (width exceeds the ~sr/taps FIR resolution).
    for band in [8usize, 11] {
        let (lo, hi) = (edges[band] as f64, edges[band + 1] as f64);
        let c = centroid(band);
        assert!(
            c > lo * 0.8 && c < hi * 1.25,
            "band {band} centroid {c} should sit in its pass-band [{lo}, {hi}]"
        );
    }
    // Isolation is monotone: a higher band synthesizes higher-frequency noise.
    assert!(
        centroid(11) > centroid(8),
        "a higher band must produce a higher centroid"
    );
}

#[test]
fn noise_from_matches_modular_table_across_slice_wrap_and_tile_boundaries() {
    let s = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(33)
        .with_hop(8)
        .with_noise_len(64)
        .with_low_hz(40.0)
        .try_init(&crate::cpu_device().autodiff())
        .unwrap();
    let rows = s.amplitude_channels();
    let noise_len = 64usize;
    let table_data = s.noise_bands.clone().into_data();
    let table = table_data.as_slice::<f32>().unwrap();
    assert_eq!(table.len(), rows * noise_len);

    // Covers: zero start, interior non-wrapping slice, exact end-of-table slice,
    // single wrap across table end, exact multi-tile (tail_len == 0), and
    // multi-tile with non-zero tail, plus phase >= noise_len.
    let phases = [0usize, 1, 17, 48, 63, 64, 129];
    let lengths = [1usize, 8, 16, 47, 64, 65, 128, 131, 192];

    for &phase in &phases {
        for &samples in &lengths {
            let got = s.noise_from(phase, samples);
            assert_eq!(got.dims(), [1, rows, samples]);
            let data = got.into_data();
            let got_slice = data.as_slice::<f32>().unwrap();
            for row in 0..rows {
                for j in 0..samples {
                    let expected = table[row * noise_len + (phase + j) % noise_len];
                    let actual = got_slice[row * samples + j];
                    assert_eq!(
                        actual.to_bits(),
                        expected.to_bits(),
                        "bit mismatch at phase={phase} samples={samples} row={row} j={j}"
                    );
                }
            }
        }
    }
}

#[test]
fn carrier_workspace_is_addressable_bounds_normal_and_overflowing_requests() {
    let s = synth();
    assert!(s.carrier_workspace_is_addressable(0));
    assert!(s.carrier_workspace_is_addressable(384));
    assert!(s.carrier_workspace_is_addressable(8_192 * 4 + 17));
    assert!(!s.carrier_workspace_is_addressable(usize::MAX));
}

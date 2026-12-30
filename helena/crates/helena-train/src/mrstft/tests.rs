use super::*;

use burn::tensor::TensorData;
use rand::{Rng, SeedableRng, rngs::StdRng};

fn noise(seed: u64, len: usize) -> Vec<f32> {
    let mut rng = StdRng::seed_from_u64(seed);
    (0..len).map(|_| rng.random_range(-1.0..1.0)).collect()
}

fn signal(samples: &[f32]) -> Tensor<2> {
    Tensor::from_data(
        TensorData::new(samples.to_vec(), [1, samples.len()]),
        &helena_model::cpu_device().autodiff(),
    )
}

fn pcm(samples: Vec<f32>) -> helena::signal::Pcm {
    use helena::signal::{ChannelLayout, Pcm};
    use helena::time::SampleRate;

    Pcm::new(
        SampleRate::try_from(16_000).unwrap(),
        ChannelLayout::Mono,
        samples,
    )
    .unwrap()
}

#[test]
fn mrstft_rejects_incompatible_waveforms_before_analysis() {
    let device = helena_model::cpu_device().autodiff();
    let loss = MultiResolutionStftLoss::new(&[(8, 4), (16, 4)], &device).unwrap();
    let x = Tensor::<2>::ones([1, 16], &device);
    for bad in [
        Tensor::<2>::ones([1, 16], &helena_model::cpu_device()),
        Tensor::<2>::ones([1, 16], &device.clone().gradient_checkpointing()),
        x.clone().cast(DType::F64),
    ] {
        assert!(matches!(
            loss.forward(x.clone(), bad.clone()),
            Err(Error::Validation(message)) if message.contains("MR-STFT target")
        ));
        assert!(loss.complex_distance(bad.clone(), x.clone()).is_err());
        assert!(loss.log_magnitudes(bad.clone()).is_err());
        let foreign = bad.reshape([1, 1, 16]);
        let local = x.clone().reshape([1, 1, 16]);
        assert!(
            loss.forward_channels(foreign.clone(), local.clone())
                .is_err()
        );
        assert!(
            loss.complex_distance_channels(local, foreign.clone())
                .is_err()
        );
        assert!(loss.log_magnitudes_channels(foreign).is_err());
    }
    let short = Tensor::<2>::ones([1, 8], &device);
    assert!(loss.forward(x, short.clone()).is_err());
    assert!(loss.log_magnitudes(short).is_err());
}

#[test]
fn identical_signals_have_near_zero_loss() {
    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let x = signal(&noise(1, 4096));
    let value = loss.forward(x.clone(), x).unwrap().into_scalar::<f32>();
    assert!(value < 1e-4, "identical loss should vanish, got {value}");
}

#[test]
fn log_magnitudes_are_per_resolution_features() {
    let device = helena_model::cpu_device().autodiff();
    let loss = MultiResolutionStftLoss::new(&[(16, 4), (32, 8)], &device).unwrap();
    let x = signal(&noise(7, 128));

    let mags = loss.log_magnitudes(x.clone()).unwrap();
    assert_eq!(mags.len(), 2, "one feature tensor per resolution");
    assert_eq!(mags[0].dims()[2], 16 / 2 + 1, "bins = window/2 + 1");
    assert_eq!(mags[1].dims()[2], 32 / 2 + 1);

    let again = loss.log_magnitudes(x.clone()).unwrap();
    assert_eq!(
        (mags[0].clone() - again[0].clone())
            .abs()
            .max()
            .into_scalar::<f32>(),
        0.0
    );

    let louder = loss.log_magnitudes(x.mul_scalar(2.0)).unwrap();
    assert!(
        louder[0].clone().mean().into_scalar::<f32>() > mags[0].clone().mean().into_scalar::<f32>()
    );
}

#[test]
fn loss_grows_with_divergence() {
    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let target = signal(&noise(2, 4096));
    let near: Vec<f32> = noise(2, 4096)
        .iter()
        .zip(noise(3, 4096))
        .map(|(t, n)| t + 0.05 * n)
        .collect();
    let near = loss
        .forward(signal(&near), target.clone())
        .unwrap()
        .into_scalar::<f32>();
    let far = loss
        .forward(signal(&noise(4, 4096)), target)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        near < far,
        "closer signal should score lower: {near} vs {far}"
    );
}

#[test]
fn gradients_flow_to_prediction() {
    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let predicted = signal(&noise(5, 4096)).require_grad();
    let target = signal(&noise(6, 4096));

    let scalar = loss.forward(predicted.clone(), target).unwrap();
    let grads = scalar.backward();
    let grad = predicted
        .grad(&grads)
        .expect("prediction must receive a gradient");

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
fn complex_distance_sees_phase_that_magnitude_misses() {
    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let x = signal(&noise(11, 4096));
    let flipped = x.clone().mul_scalar(-1.0);

    let magnitude = loss
        .forward(flipped.clone(), x.clone())
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        magnitude < 1e-4,
        "magnitude loss is phase-blind to a sign flip, got {magnitude}"
    );

    let complex = loss
        .complex_distance(flipped, x)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        complex > 1e-1,
        "complex distance must penalize the inverted phase, got {complex}"
    );
}

#[test]
fn complex_distance_is_zero_for_identical_signals() {
    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let x = signal(&noise(12, 4096));
    let value = loss
        .complex_distance(x.clone(), x)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        value.abs() < 1e-6,
        "identical complex distance must vanish, got {value}"
    );
}

#[test]
fn complex_distance_gradients_flow_to_prediction() {
    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let predicted = signal(&noise(13, 4096)).require_grad();
    let target = signal(&noise(14, 4096));

    let grads = loss
        .complex_distance(predicted.clone(), target)
        .unwrap()
        .backward();
    let grad = predicted
        .grad(&grads)
        .expect("prediction must receive a gradient");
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
fn complex_distance_channels_matches_flattened_batch() {
    let device = helena_model::cpu_device().autodiff();
    let loss = MultiResolutionStftLoss::new(&[(16, 4), (32, 8)], &device).unwrap();
    let pred_rows = [noise(15, 128), noise(16, 128)].concat();
    let targ_rows = [noise(17, 128), noise(18, 128)].concat();
    let pred2 = Tensor::<2>::from_data(TensorData::new(pred_rows.clone(), [2, 128]), &device);
    let targ2 = Tensor::<2>::from_data(TensorData::new(targ_rows.clone(), [2, 128]), &device);
    let pred3 = Tensor::<3>::from_data(TensorData::new(pred_rows, [1, 2, 128]), &device);
    let targ3 = Tensor::<3>::from_data(TensorData::new(targ_rows, [1, 2, 128]), &device);

    let flat = loss
        .complex_distance(pred2, targ2)
        .unwrap()
        .into_scalar::<f32>();
    let channels = loss
        .complex_distance_channels(pred3, targ3)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        (flat - channels).abs() < 1e-6,
        "flat {flat} vs channels {channels}"
    );
}

#[test]
fn matches_host_spectral_distance() {
    use helena_dsp::SpectralLadder;
    use helena_eval::SpectralDistance;

    let target = noise(7, 4096);
    let predicted = noise(8, 4096);

    let host = SpectralDistance::measure(
        &pcm(target.clone()),
        &pcm(predicted.clone()),
        &SpectralLadder::standard(),
    )
    .unwrap()
    .total();

    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let mine = loss
        .forward(signal(&predicted), signal(&target))
        .unwrap()
        .into_scalar::<f32>();

    assert!(
        (host - mine).abs() < 5e-4,
        "differentiable loss should track the host metric: host {host}, mine {mine}"
    );
}

#[test]
fn silent_identical_signals_score_zero() {
    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let silent = signal(&vec![0.0f32; 4096]);
    let value = loss
        .forward(silent.clone(), silent)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        value.abs() < 1e-6,
        "silent==silent must score ~0, got {value}"
    );
}

#[test]
fn silent_target_gives_finite_gradients_including_at_exact_silence() {
    let loss =
        MultiResolutionStftLoss::new(&[(8, 2), (16, 4)], &helena_model::cpu_device().autodiff())
            .unwrap();
    for level in [0.0, 0.25] {
        let prediction = signal(&[level; 32]).require_grad();
        let scalar = loss
            .forward(prediction.clone(), signal(&[0.0; 32]))
            .unwrap();
        assert_eq!(scalar.dtype(), DType::F32);
        let value = scalar.clone().into_scalar::<f32>();
        assert!(value.is_finite());
        assert_eq!(value == 0.0, level == 0.0);

        let data = prediction.grad(&scalar.backward()).unwrap().into_data();
        let grad = data.as_slice::<f32>().unwrap();
        assert!(grad.iter().all(|g| g.is_finite()));
        assert_eq!(grad.iter().all(|&g| g == 0.0), level == 0.0);
    }
}

#[test]
fn silent_target_scores_on_log_term_only() {
    use helena_dsp::SpectralLadder;
    use helena_eval::SpectralDistance;

    let silent = vec![0.0f32; 4096];
    let loud = noise(9, 4096);

    let host = SpectralDistance::measure(
        &pcm(silent.clone()),
        &pcm(loud.clone()),
        &SpectralLadder::standard(),
    )
    .unwrap();
    assert_eq!(
        host.spectral_convergence(),
        0.0,
        "host zeroes SC for silence"
    );

    let loss = MultiResolutionStftLoss::standard(&helena_model::cpu_device().autodiff());
    let mine = loss
        .forward(signal(&loud), signal(&silent))
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        mine.is_finite(),
        "silent-target loss must be finite, got {mine}"
    );
    assert!(
        (host.total() - mine).abs() < 3e-3,
        "silent target should match host (log term only): host {}, mine {mine}",
        host.total()
    );
}

#[test]
fn rejects_empty_resolution_set() {
    assert!(MultiResolutionStftLoss::new(&[], &helena_model::cpu_device().autodiff()).is_err());
}

#[test]
fn accepts_resolution_count_at_the_resource_boundary() {
    let resolutions = vec![(2, 1); MAX_MRSTFT_RESOLUTIONS];

    validate_mrstft_resolutions(&resolutions).unwrap();
}

#[test]
fn rejects_resolution_count_over_the_resource_boundary() {
    let resolutions = vec![(2, 1); MAX_MRSTFT_RESOLUTIONS + 1];

    let error = validate_mrstft_resolutions(&resolutions).unwrap_err();

    assert!(error.to_string().contains("at most"));
}

#[test]
fn rejects_aggregate_basis_payload_over_the_resource_boundary() {
    validate_mrstft_resolutions(&[(4096, 1024)]).unwrap();

    let error = validate_mrstft_resolutions(&[(8192, 2048)]).unwrap_err();

    assert!(error.to_string().contains("exceeding"));
}

#[test]
fn rejects_non_overlapping_hop() {
    let device = helena_model::cpu_device().autodiff();
    assert!(MultiResolutionStftLoss::new(&[(512, 512)], &device).is_err());
    assert!(MultiResolutionStftLoss::new(&[(512, 0)], &device).is_err());
    assert!(MultiResolutionStftLoss::new(&[(1, 0)], &device).is_err());
}

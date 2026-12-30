use super::*;
use crate::vae::reconstruction::frame_center;
use burn::tensor::{DType, Device};

fn constant_wave(value: f32, len: usize, device: &Device) -> Tensor<3> {
    Tensor::from_data(TensorData::new(vec![value; len], [1, 1, len]), device)
}

fn assert_placement_error<T>(result: helena::Result<T>, name: &str) {
    let Err(helena::Error::Validation(message)) = result else {
        panic!("expected placement rejection for {name}");
    };
    assert!(message.contains(name), "{message}");
}

#[test]
fn scoring_rejects_mixed_placement_before_spectral_reduction() {
    let device = helena_model::cpu_device();
    let prediction = constant_wave(0.25, 64, &device);
    let target = Tensor::zeros([1, 1, 64], (&device, DType::F64));
    let posterior = posterior(0.0, 0.0, [1, 8, 1]);
    let score = objective(1.0);
    assert_placement_error(
        score.forward(prediction.clone(), target, &posterior),
        "reconstruction target",
    );

    let ad = device.autodiff();
    let detail = constant_wave(0.125, 64, &ad);
    let detail = FineDetailReconstruction::new(detail.clone(), detail).unwrap();
    assert_placement_error(
        score.forward_with_fine_detail_target(
            prediction.clone(),
            detail,
            prediction.clone(),
            &posterior,
        ),
        "fine-detail prediction",
    );
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &ad).unwrap();
    let score =
        VaeObjective::new(VaeReconstructionObjective::spectral_only(spectral), 1.0).unwrap();
    assert_placement_error(
        score.forward(prediction.clone(), prediction, &posterior),
        "STFT bases",
    );
}

#[test]
fn scoring_rejects_mixed_posterior_placement_before_kl() {
    let device = helena_model::cpu_device();
    let wave = constant_wave(0.25, 64, &device);
    let score = objective(1.0);
    let mut latent = posterior(0.0, 0.0, [1, 8, 1]);
    latent.logvar = Tensor::zeros([1, 8, 1], (&device, DType::F64));
    assert_placement_error(
        score.forward(wave.clone(), wave.clone(), &latent),
        "posterior log variance",
    );
    std::mem::swap(&mut latent.mean, &mut latent.logvar);
    assert_placement_error(score.forward(wave.clone(), wave, &latent), "posterior mean");
}

#[test]
fn scoring_rejects_empty_posterior_axes() {
    let device = helena_model::cpu_device();
    let score = objective(1.0);
    let waveform = constant_wave(0.25, 64, &device);
    for dims in [[0, 2, 1], [1, 0, 1], [1, 2, 0]] {
        let latent = Posterior {
            mean: Tensor::zeros(dims, &device),
            logvar: Tensor::zeros(dims, &device),
        };
        let result = score.forward(waveform.clone(), waveform.clone(), &latent);
        assert!(matches!(result, Err(helena::Error::Validation(msg))
            if msg.contains("posterior") && msg.contains("nonempty")));
    }
}

#[test]
fn fine_detail_rejects_empty_waveform_axes() {
    let device = helena_model::cpu_device();
    for dims in [[0, 1, 64], [1, 0, 64], [1, 1, 0]] {
        let empty = Tensor::zeros(dims, &device);
        let result = FineDetailReconstruction::new(empty.clone(), empty);
        assert!(matches!(result, Err(helena::Error::Validation(msg))
            if msg.contains("fine-detail") && msg.contains("nonempty")));
    }
}

#[test]
fn scoring_requires_fine_detail_to_match_each_waveform_axis() {
    let device = helena_model::cpu_device();
    let waveform = Tensor::zeros([2, 2, 64], &device);
    let latent = posterior(0.0, 0.0, [2, 8, 1]);
    for policy in [
        FineDetailWaveformLoss::new(2.0).unwrap(),
        FineDetailWaveformLoss::DISABLED,
    ] {
        let reconstruction = VaeReconstructionObjective::new(
            MultiResolutionStftLoss::new(&[(64, 16)], &device).unwrap(),
            WaveformL1Loss::new(1.0).unwrap(),
            ComplexStftLoss::DISABLED,
            policy,
        );
        let score = VaeObjective::new(reconstruction, 1.0).unwrap();
        for dims in [[1, 2, 64], [2, 1, 64], [2, 2, 63]] {
            let detail = Tensor::zeros(dims, &device);
            let pair = FineDetailReconstruction::new(detail.clone(), detail).unwrap();
            let result = score.forward_with_fine_detail_target(
                waveform.clone(),
                pair,
                waveform.clone(),
                &latent,
            );
            assert!(
                matches!(result, Err(helena::Error::Shape { expected, actual })
                if expected == waveform.dims() && actual == dims)
            );
        }
    }
}

#[test]
fn fine_detail_rejects_misplaced_targets_and_skip_ablations() {
    let device = helena_model::cpu_device();
    let wave = constant_wave(0.25, 64, &device);
    let other = constant_wave(0.0, 64, &device.autodiff());
    assert_placement_error(
        FineDetailReconstruction::new(wave.clone(), other.clone()),
        "fine-detail target",
    );
    let detail = FineDetailReconstruction::new(wave.clone(), wave).unwrap();
    assert_placement_error(
        detail.with_latent_skip_ablation(other),
        "latent-skip ablation",
    );
}

#[test]
fn waveform_l1_adds_sample_domain_reconstruction_pressure() {
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &helena_model::cpu_device()).unwrap();
    let obj = VaeObjective::new(
        VaeReconstructionObjective::new(
            spectral,
            WaveformL1Loss::new(2.0).unwrap(),
            ComplexStftLoss::DISABLED,
            FineDetailWaveformLoss::DISABLED,
        ),
        0.0,
    )
    .unwrap();
    let device = helena_model::cpu_device();
    let loss = obj
        .forward(
            with_channel(wave(21, 256, &device)),
            with_channel(wave(22, 256, &device)),
            &posterior(0.0, 0.0, [1, 8, 1]),
        )
        .unwrap();
    let total = loss.reconstruction.clone().into_scalar::<f32>() as f64;
    let spectral = loss.spectral_reconstruction.into_scalar::<f32>() as f64;
    let waveform = loss.waveform_l1.into_scalar::<f32>() as f64;
    let complex = loss.complex_stft.into_scalar::<f32>() as f64;

    assert!(waveform > 0.0, "different waveforms should carry L1 loss");
    assert_eq!(
        complex, 0.0,
        "disabled complex-STFT term must not contribute"
    );
    assert!(
        (total - (spectral + waveform + complex)).abs() < 1e-5,
        "reconstruction total {total} != spectral {spectral} + waveform {waveform} + complex {complex}"
    );
}

#[test]
fn complex_stft_adds_phase_reconstruction_pressure() {
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &helena_model::cpu_device()).unwrap();
    let obj = VaeObjective::new(
        VaeReconstructionObjective::new(
            spectral,
            WaveformL1Loss::DISABLED,
            ComplexStftLoss::new(2.0).unwrap(),
            FineDetailWaveformLoss::DISABLED,
        ),
        0.0,
    )
    .unwrap();
    let device = helena_model::cpu_device();
    let loss = obj
        .forward(
            with_channel(wave(31, 256, &device)),
            with_channel(wave(32, 256, &device)),
            &posterior(0.0, 0.0, [1, 8, 1]),
        )
        .unwrap();
    let total = loss.reconstruction.clone().into_scalar::<f32>() as f64;
    let spectral = loss.spectral_reconstruction.into_scalar::<f32>() as f64;
    let complex = loss.complex_stft.into_scalar::<f32>() as f64;
    let waveform = loss.waveform_l1.into_scalar::<f32>() as f64;

    assert_eq!(
        waveform, 0.0,
        "disabled waveform-L1 term must not contribute"
    );
    assert!(
        complex > 0.0,
        "different waveforms should carry complex-STFT loss"
    );
    assert!(
        (total - (spectral + complex)).abs() < 1e-5,
        "reconstruction total {total} != spectral {spectral} + complex {complex}"
    );
}

#[test]
fn fine_detail_l1_adds_residual_reconstruction_pressure() {
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &helena_model::cpu_device()).unwrap();
    let obj = VaeObjective::new(
        VaeReconstructionObjective::new(
            spectral,
            WaveformL1Loss::DISABLED,
            ComplexStftLoss::DISABLED,
            FineDetailWaveformLoss::new(2.0).unwrap(),
        ),
        0.0,
    )
    .unwrap();
    let device = helena_model::cpu_device();
    let final_reconstruction = with_channel(wave(41, 256, &device));
    let fine_detail = with_channel(wave(42, 256, &device));
    let target = with_channel(wave(43, 256, &device));
    let fine_detail_target = with_channel(wave(44, 256, &device));
    let loss = obj
        .forward_with_fine_detail_target(
            final_reconstruction,
            FineDetailReconstruction::new(fine_detail, fine_detail_target).unwrap(),
            target,
            &posterior(0.0, 0.0, [1, 8, 1]),
        )
        .unwrap();
    let total = loss.reconstruction.clone().into_scalar::<f32>() as f64;
    let spectral = loss.spectral_reconstruction.into_scalar::<f32>() as f64;
    let waveform = loss.waveform_l1.into_scalar::<f32>() as f64;
    let complex = loss.complex_stft.into_scalar::<f32>() as f64;
    let fine_detail = loss.fine_detail_waveform_l1.into_scalar::<f32>() as f64;

    assert!(
        fine_detail > 0.0,
        "different fine-detail and target waveforms should carry L1 loss"
    );
    assert!(
        (total - (spectral + waveform + complex + fine_detail)).abs() < 1e-5,
        "reconstruction total {total} != spectral {spectral} + waveform {waveform} + complex {complex} + fine_detail {fine_detail}"
    );
}

#[test]
fn fine_detail_l1_scores_residual_target_not_full_waveform() {
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &helena_model::cpu_device()).unwrap();
    let obj = VaeObjective::new(
        VaeReconstructionObjective::new(
            spectral,
            WaveformL1Loss::DISABLED,
            ComplexStftLoss::DISABLED,
            FineDetailWaveformLoss::new(2.0).unwrap(),
        ),
        0.0,
    )
    .unwrap();
    let device = helena_model::cpu_device();
    let residual = constant_wave(0.25, 256, &device);
    let carrier = constant_wave(0.5, 256, &device);
    let full_target = residual.clone() + carrier;
    let loss = obj
        .forward_with_fine_detail_target(
            full_target.clone(),
            FineDetailReconstruction::new(residual.clone(), residual).unwrap(),
            full_target,
            &posterior(0.0, 0.0, [1, 8, 1]),
        )
        .unwrap();

    let fine_detail = loss.fine_detail_waveform_l1.into_scalar::<f32>();
    assert!(
        fine_detail.abs() < 1e-8,
        "fine-detail loss should target the residual left after a nonzero carrier, got {fine_detail}"
    );
}

#[test]
fn fine_detail_l1_requires_rendered_fine_detail() {
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &helena_model::cpu_device()).unwrap();
    let obj = VaeObjective::new(
        VaeReconstructionObjective::new(
            spectral,
            WaveformL1Loss::DISABLED,
            ComplexStftLoss::DISABLED,
            FineDetailWaveformLoss::new(1.0).unwrap(),
        ),
        0.0,
    )
    .unwrap();
    let device = helena_model::cpu_device();

    let err = match obj.forward(
        with_channel(wave(44, 256, &device)),
        with_channel(wave(45, 256, &device)),
        &posterior(0.0, 0.0, [1, 8, 1]),
    ) {
        Ok(_) => panic!("enabled fine-detail loss without fine-detail output should fail"),
        Err(err) => err,
    };

    assert!(
        err.to_string()
            .contains("fine_detail_loss.waveform_l1_weight"),
        "error should name the missing fine-detail loss boundary: {err}"
    );
}

#[test]
fn latent_skip_correction_cancels_the_ablated_shared_gradient() {
    let device = helena_model::cpu_device().autodiff();
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &device).unwrap();
    let fine_detail_loss = FineDetailWaveformLoss::new(0.0)
        .unwrap()
        .with_latent_skip_correction_l1(1.0)
        .unwrap();
    let objective = VaeObjective::new(
        VaeReconstructionObjective::new(
            spectral,
            WaveformL1Loss::DISABLED,
            ComplexStftLoss::DISABLED,
            fine_detail_loss,
        ),
        0.0,
    )
    .unwrap();
    let shared = constant_wave(0.25, 256, &device).require_grad();
    let effect = constant_wave(0.1, 256, &device).require_grad();
    let target = constant_wave(0.0, 256, &device);
    let fine_detail =
        FineDetailReconstruction::new(shared.clone() + effect.clone(), target.clone())
            .unwrap()
            .with_latent_skip_ablation(shared.clone())
            .unwrap();

    let loss = objective
        .forward_with_fine_detail_target(
            target.clone(),
            fine_detail,
            target,
            &Posterior {
                mean: Tensor::zeros([1, 8, 1], &device),
                logvar: Tensor::zeros([1, 8, 1], &device),
            },
        )
        .unwrap();
    let correction = loss
        .fine_detail_latent_skip_correction_l1
        .clone()
        .into_scalar::<f32>();
    let grads = loss.total.backward();
    let shared_grad = shared.grad(&grads).expect("shared gradient").abs().sum();
    let effect_grad = effect.grad(&grads).expect("effect gradient").abs().sum();

    assert!((correction - 0.35).abs() < 1e-6);
    assert_eq!(
        shared_grad.into_scalar::<f32>(),
        0.0,
        "the detached ablation target and effect difference must cancel shared-path gradients"
    );
    assert!(
        effect_grad.into_scalar::<f32>() > 0.0,
        "the correction objective must retain gradient through the post-bound effect"
    );
}

#[test]
fn latent_skip_correction_requires_an_ablation() {
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &helena_model::cpu_device()).unwrap();
    let fine_detail_loss = FineDetailWaveformLoss::new(0.0)
        .unwrap()
        .with_latent_skip_correction_l1(1.0)
        .unwrap();
    let objective = VaeObjective::new(
        VaeReconstructionObjective::new(
            spectral,
            WaveformL1Loss::DISABLED,
            ComplexStftLoss::DISABLED,
            fine_detail_loss,
        ),
        0.0,
    )
    .unwrap();
    let device = helena_model::cpu_device();
    let target = constant_wave(0.0, 256, &device);
    let fine_detail = FineDetailReconstruction::new(target.clone(), target.clone()).unwrap();

    let err = match objective.forward_with_fine_detail_target(
        target.clone(),
        fine_detail,
        target,
        &posterior(0.0, 0.0, [1, 8, 1]),
    ) {
        Ok(_) => panic!("enabled latent-skip correction without an ablation should fail"),
        Err(err) => err,
    };

    assert!(
        err.to_string()
            .contains("latent_skip_correction_l1_weight requires a latent-skip ablation")
    );
}

#[test]
fn frame_centering_removes_only_the_repeated_frame_template() {
    let device = helena_model::cpu_device();
    let waveform = Tensor::<3>::from_data(
        TensorData::new(vec![1.0f32, 2.0, 3.0, 6.0], [1, 1, 4]),
        &device,
    );
    let centered = frame_center(waveform, std::num::NonZeroUsize::new(2).unwrap()).unwrap();

    let values = centered.into_data();
    assert_eq!(values.as_slice::<f32>().unwrap(), &[-1.0, -2.0, 1.0, 2.0]);

    let repeated = Tensor::<3>::from_data(
        TensorData::new(vec![1.0f32, 2.0, 1.0, 2.0], [1, 1, 4]),
        &device,
    );
    let centered = frame_center(repeated, std::num::NonZeroUsize::new(2).unwrap()).unwrap();
    assert_eq!(centered.abs().sum().into_scalar::<f32>(), 0.0);
}

#[test]
fn latent_skip_correction_policies_are_mutually_exclusive() {
    let err = FineDetailWaveformLoss::new(0.0)
        .unwrap()
        .with_latent_skip_correction_l1(1.0)
        .unwrap()
        .with_frame_centered_latent_skip_correction_l1(1.0, 2)
        .unwrap_err();

    assert!(err.to_string().contains("mutually exclusive"));
}

#[test]
fn frame_centered_correction_ignores_repeated_templates_and_scores_variation() {
    let device = helena_model::cpu_device();
    let spectral = MultiResolutionStftLoss::new(&[(64, 16)], &device).unwrap();
    let fine_detail_loss = FineDetailWaveformLoss::new(0.0)
        .unwrap()
        .with_frame_centered_latent_skip_correction_l1(1.0, 2)
        .unwrap();
    let objective = VaeObjective::new(
        VaeReconstructionObjective::new(
            spectral,
            WaveformL1Loss::DISABLED,
            ComplexStftLoss::DISABLED,
            fine_detail_loss,
        ),
        0.0,
    )
    .unwrap();
    let target = constant_wave(0.0, 256, &device);
    let without = target.clone();
    let mut values = [0.1f32, 0.2].repeat(128);
    let repeated = Tensor::<3>::from_data(TensorData::new(values.clone(), [1, 1, 256]), &device);
    let repeated_detail = FineDetailReconstruction::new(repeated, target.clone())
        .unwrap()
        .with_latent_skip_ablation(without.clone())
        .unwrap();
    let repeated_loss = objective
        .forward_with_fine_detail_target(
            target.clone(),
            repeated_detail,
            target.clone(),
            &posterior(0.0, 0.0, [1, 8, 1]),
        )
        .unwrap();
    assert!(
        repeated_loss
            .fine_detail_frame_centered_latent_skip_correction_l1
            .into_scalar::<f32>()
            < 1e-6
    );

    values[0] = 0.3;
    let varying = Tensor::<3>::from_data(TensorData::new(values, [1, 1, 256]), &device);
    let varying_detail = FineDetailReconstruction::new(varying, target.clone())
        .unwrap()
        .with_latent_skip_ablation(without)
        .unwrap();
    let varying_loss = objective
        .forward_with_fine_detail_target(
            target.clone(),
            varying_detail,
            target,
            &posterior(0.0, 0.0, [1, 8, 1]),
        )
        .unwrap();
    assert_eq!(
        varying_loss
            .fine_detail_latent_skip_correction_l1
            .into_scalar::<f32>(),
        0.0
    );
    assert!(
        varying_loss
            .fine_detail_frame_centered_latent_skip_correction_l1
            .into_scalar::<f32>()
            > 0.0
    );
}

fn framed_amplitudes(
    batch: usize,
    channels: usize,
    frames: usize,
    width: usize,
    values: &[f32],
    device: &Device,
) -> Tensor<3> {
    assert_eq!(values.len(), batch * channels * frames);
    let samples = values
        .iter()
        .flat_map(|value| std::iter::repeat_n(*value, width))
        .collect::<Vec<_>>();
    Tensor::from_data(
        TensorData::new(samples, [batch, channels, frames * width]),
        device,
    )
}

#[test]
fn frame_energy_variation_rejects_constant_response_and_ignores_level() {
    let device = helena_model::cpu_device();
    let loss = FrameEnergyVariationLoss::new(1.0, 4, 1e-4).unwrap();
    let target = framed_amplitudes(1, 1, 4, 4, &[0.1, 0.2, 0.4, 0.2], &device);
    let constant = framed_amplitudes(1, 1, 4, 4, &[0.3; 4], &device);
    let level_shifted = framed_amplitudes(1, 1, 4, 4, &[0.4, 0.5, 0.7, 0.5], &device);

    let constant_loss = loss
        .forward_channels(constant, target.clone())
        .unwrap()
        .into_scalar::<f32>();
    let shifted_loss = loss
        .forward_channels(level_shifted, target)
        .unwrap()
        .into_scalar::<f32>();

    assert!(
        constant_loss > 0.1,
        "a constant response must not satisfy a varying target"
    );
    assert!(
        shifted_loss < 1e-5,
        "a constant frame-energy offset must be excluded, got {shifted_loss}"
    );
}

#[test]
fn frame_energy_variation_requires_two_complete_frames() {
    let device = helena_model::cpu_device();
    let loss = FrameEnergyVariationLoss::new(1.0, 4, 1e-4).unwrap();
    let waveform = constant_wave(0.1, 4, &device);

    let err = loss
        .forward_channels(waveform.clone(), waveform)
        .unwrap_err();
    assert!(err.to_string().contains("at least two frames"));
}

#[test]
fn frame_energy_variation_centers_each_channel_independently() {
    let device = helena_model::cpu_device();
    let loss = FrameEnergyVariationLoss::new(1.0, 2, 1e-4).unwrap();
    let target = framed_amplitudes(1, 2, 3, 2, &[0.1, 0.2, 0.4, 0.7, 0.7, 0.7], &device);
    let predicted = framed_amplitudes(1, 2, 3, 2, &[0.4, 0.5, 0.7, 0.2, 0.2, 0.2], &device);

    let value = loss
        .forward_channels(predicted, target)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        value < 1e-5,
        "channels must not share centering state, got {value}"
    );
}

#[test]
fn frame_energy_variation_does_not_share_centering_across_examples() {
    let device = helena_model::cpu_device();
    let loss = FrameEnergyVariationLoss::new(1.0, 2, 1e-4).unwrap();
    let target = framed_amplitudes(2, 1, 3, 2, &[0.1, 0.2, 0.4, 0.7, 0.7, 0.7], &device);
    let predicted = framed_amplitudes(2, 1, 3, 2, &[0.4, 0.5, 0.7, 0.2, 0.2, 0.2], &device);

    let value = loss
        .forward_channels(predicted, target)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        value < 1e-5,
        "examples must not share centering state, got {value}"
    );
}

#[test]
fn frame_energy_variation_is_finite_near_silence_and_retains_gradient() {
    let device = helena_model::cpu_device().autodiff();
    let loss = FrameEnergyVariationLoss::new(0.5, 2, 1e-4).unwrap();
    let predicted = framed_amplitudes(1, 1, 3, 2, &[0.01, 0.02, 0.04], &device).require_grad();
    let target = Tensor::<3>::zeros([1, 1, 6], &device);

    let value = loss.forward_channels(predicted.clone(), target).unwrap();
    let scalar = value.clone().into_scalar::<f32>();
    let grads = value.backward();
    let gradient = predicted
        .grad(&grads)
        .expect("predicted gradient")
        .abs()
        .sum()
        .into_scalar::<f32>();

    assert!(scalar.is_finite());
    assert!(gradient.is_finite());
    assert!(gradient > 0.0);
}

#[test]
fn beta_zero_is_reconstruction_only() {
    let obj = objective(0.0);
    let device = helena_model::cpu_device();
    let loss = obj
        .forward(
            with_channel(wave(1, 256, &device)),
            with_channel(wave(2, 256, &device)),
            &posterior(1.0, 0.5, [1, 8, 1]),
        )
        .unwrap();
    assert!(
        loss.kl.clone().into_scalar::<f32>() > 0.0,
        "test posterior must have non-trivial KL to be meaningful"
    );
    assert_eq!(
        loss.total.into_scalar::<f32>(),
        loss.reconstruction.into_scalar::<f32>(),
        "β = 0 leaves the total equal to the reconstruction term"
    );
}

#[test]
fn total_is_reconstruction_plus_beta_kl() {
    let obj = objective(2.0);
    let device = helena_model::cpu_device();
    let loss = obj
        .forward(
            with_channel(wave(3, 256, &device)),
            with_channel(wave(4, 256, &device)),
            &posterior(1.0, 0.5, [1, 8, 1]),
        )
        .unwrap();
    let total = loss.total.into_scalar::<f32>() as f64;
    let recon = loss.reconstruction.into_scalar::<f32>() as f64;
    let kl = loss.kl.into_scalar::<f32>() as f64;
    assert!(
        (total - (recon + 2.0 * kl)).abs() < 1e-5,
        "total {total} != recon {recon} + 2·kl {kl}"
    );
    assert!(
        total > recon,
        "a positive-KL posterior must raise the total"
    );
}

#[test]
fn perfect_reconstruction_and_prior_posterior_score_near_zero() {
    let obj = objective(1.0);
    let device = helena_model::cpu_device();
    let x = with_channel(wave(5, 256, &device));
    let loss = obj
        .forward(x.clone(), x, &posterior(0.0, 0.0, [1, 8, 1]))
        .unwrap();
    assert!(
        loss.kl.into_scalar::<f32>().abs() < 1e-6,
        "prior posterior KL ~ 0"
    );
    assert!(
        loss.total.into_scalar::<f32>().abs() < 1e-4,
        "the objective minimum is ~0"
    );
}

#[test]
fn gradients_reach_reconstruction_and_posterior() {
    let device = helena_model::cpu_device().autodiff();
    let recon_loss = MultiResolutionStftLoss::new(&[(64, 16)], &device).unwrap();
    let obj =
        VaeObjective::new(VaeReconstructionObjective::spectral_only(recon_loss), 1.0).unwrap();

    let reconstruction = with_channel(wave(6, 256, &device)).require_grad();
    let target = with_channel(wave(7, 256, &device));
    let mean = Tensor::<3>::from_data(
        TensorData::new(vec![0.4f32, -0.3, 0.9, 0.1, 1.2, -0.7], [1, 2, 3]),
        &device,
    )
    .require_grad();
    let logvar = Tensor::<3>::from_data(
        TensorData::new(vec![0.2f32, -0.1, 0.0, 0.3, -0.2, 0.1], [1, 2, 3]),
        &device,
    )
    .require_grad();
    let post = Posterior {
        mean: mean.clone(),
        logvar: logvar.clone(),
    };

    let grads = obj
        .forward(reconstruction.clone(), target, &post)
        .unwrap()
        .total
        .backward();
    let nontrivial = |g: Tensor<1>| {
        g.into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .any(|v| *v != 0.0)
    };
    assert!(
        nontrivial(
            reconstruction
                .grad(&grads)
                .expect("reconstruction gradient")
                .flatten(0, 2)
        ),
        "gradient must reach the reconstruction (decoder path)"
    );
    assert!(
        nontrivial(mean.grad(&grads).expect("mean gradient").flatten(0, 2)),
        "gradient must reach the posterior mean (encoder path)"
    );
    assert!(
        nontrivial(logvar.grad(&grads).expect("logvar gradient").flatten(0, 2)),
        "gradient must reach the posterior log-variance (encoder path)"
    );
}

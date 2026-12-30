use super::*;

#[test]
fn rejects_invalid_beta() {
    let recon = || MultiResolutionStftLoss::new(&[(64, 16)], &helena_model::cpu_device()).unwrap();
    let objective = |loss| VaeReconstructionObjective::spectral_only(loss);
    assert!(VaeObjective::new(objective(recon()), -0.1).is_err());
    assert!(VaeObjective::new(objective(recon()), f64::NAN).is_err());
    assert!(VaeObjective::new(objective(recon()), f64::INFINITY).is_err());
    assert!(VaeObjective::new(objective(recon()), 0.0).is_ok());
}

#[test]
fn rejects_invalid_waveform_l1_weight() {
    assert!(WaveformL1Loss::new(-0.1).is_err());
    assert!(WaveformL1Loss::new(f64::NAN).is_err());
    assert!(WaveformL1Loss::new(f64::INFINITY).is_err());
    assert!(WaveformL1Loss::new(0.0).is_ok());
}

#[test]
fn rejects_invalid_frame_energy_variation_policy() {
    assert!(FrameEnergyVariationLoss::new(-0.1, 4, 1e-4).is_err());
    assert!(FrameEnergyVariationLoss::new(f64::NAN, 4, 1e-4).is_err());
    assert!(FrameEnergyVariationLoss::new(1.0, 0, 1e-4).is_err());
    assert!(FrameEnergyVariationLoss::new(1.0, usize::MAX, 1e-4).is_err());
    assert!(FrameEnergyVariationLoss::new(1.0, 4, 0.0).is_err());
    assert!(FrameEnergyVariationLoss::new(1.0, 4, f64::INFINITY).is_err());
    assert!(FrameEnergyVariationLoss::new(0.0, 4, 1e-4).is_ok());
}

#[test]
fn rejects_invalid_complex_stft_weight() {
    assert!(ComplexStftLoss::new(-0.1).is_err());
    assert!(ComplexStftLoss::new(f64::NAN).is_err());
    assert!(ComplexStftLoss::new(f64::INFINITY).is_err());
    assert!(ComplexStftLoss::new(0.0).is_ok());
}

#[test]
fn rejects_invalid_fine_detail_waveform_l1_weight() {
    assert!(FineDetailWaveformLoss::new(-0.1).is_err());
    assert!(FineDetailWaveformLoss::new(f64::NAN).is_err());
    assert!(FineDetailWaveformLoss::new(f64::INFINITY).is_err());
    assert!(FineDetailWaveformLoss::new(0.0).is_ok());
}

#[test]
fn interpolation_consistency_rejects_invalid_params() {
    let feats = || MultiResolutionStftLoss::new(&[(16, 4)], &helena_model::cpu_device()).unwrap();
    assert!(InterpolationConsistency::new(feats(), -0.1, 0.5).is_err());
    assert!(InterpolationConsistency::new(feats(), f64::NAN, 0.5).is_err());
    assert!(InterpolationConsistency::new(feats(), 0.0, 0.5).is_ok());

    assert!(InterpolationConsistency::new(feats(), 1.0, 0.0).is_err());
    assert!(InterpolationConsistency::new(feats(), 1.0, -0.5).is_err());
    assert!(InterpolationConsistency::new(feats(), 1.0, f64::INFINITY).is_err());
}

//! Each case needs Burn's process-wide device settings in their initial state.
#![cfg(not(target_family = "wasm"))]

use burn::tensor::{DType, Device, DeviceError, FloatDType};
use helena::LatentNorm;
use helena_train::{
    DiffusionTrainerConfig, HaarDetailProbeTrainerConfig, MlpTrainerConfig,
    WaveformAutoDecoderTrainerConfig, WaveformMlpTrainerConfig, WaveformMlpTrainingPolicy,
};

fn fresh_device(check: impl FnOnce(Device)) {
    const CHILD: &str = "HELENA_LAZY_TRAINER_TEST";
    let thread = std::thread::current();
    let name = thread.name().unwrap();
    if std::env::var(CHILD).as_deref() == Ok(name) {
        check(helena_model::cpu_device().autodiff());
        return;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", name])
        .env(CHILD, name)
        .output()
        .unwrap();
    assert!(
        output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
        "{output:?}"
    );
}

fn assert_locked() {
    assert!(matches!(
        helena_model::cpu_device().configure(FloatDType::F64),
        Err(DeviceError::AlreadyInitialized { .. })
    ));
}

#[test]
fn rejected_lazy_trainers_leave_defaults_configurable() {
    fresh_device(|mut device| {
        assert!(MlpTrainerConfig::new(1, 1 << 30, 1).init(&device).is_err());
        assert!(
            WaveformMlpTrainerConfig::new(1, 1 << 30, 1, 1)
                .init(&device)
                .is_err()
        );
        assert!(
            WaveformAutoDecoderTrainerConfig::new(1, 1 << 30, 1, 1, 1, 1)
                .init_with_policy(&device, WaveformMlpTrainingPolicy::full(0))
                .is_err()
        );
        device.configure(FloatDType::F64).unwrap();
        assert!(MlpTrainerConfig::new(1, 2, 1).init(&device).is_err());
    });
}

#[test]
fn mlp_pins_f32_before_materializing_weights() {
    fresh_device(|device| {
        let trainer = MlpTrainerConfig::new(1, 2, 1).init(&device).unwrap();
        assert_locked();
        helena_model::validate_module_placement(trainer.model(), &device, DType::F32).unwrap();
    });
}

#[test]
fn diffusion_mlp_pins_f32_before_first_step() {
    fresh_device(|device| {
        let norm = LatentNorm::new(vec![0.0], vec![1.0], LatentNorm::DEFAULT_EPS).unwrap();
        let _trainer = DiffusionTrainerConfig::new(1, 1, 2, 4)
            .init(norm, Default::default(), &device)
            .unwrap();
        assert_locked();
    });
}

#[test]
fn waveform_mlp_pins_f32_before_first_step() {
    fresh_device(|device| {
        let _trainer = WaveformMlpTrainerConfig::new(1, 4, 1, 1)
            .init(&device)
            .unwrap();
        assert_locked();
    });
}

#[test]
fn haar_l1_probe_pins_f32_before_first_step() {
    fresh_device(|device| {
        let mut fitter = helena_dsp::HaarNormalizationFitter::new(2).unwrap();
        let bands = helena_dsp::HaarBands::new(8, std::array::from_fn(|_| vec![0.0, 1.0])).unwrap();
        fitter.push(&bands).unwrap();
        let _trainer = HaarDetailProbeTrainerConfig::new(1e-3, Default::default())
            .init(fitter.finish().unwrap(), &device)
            .unwrap();
        assert_locked();
    });
}

#[test]
fn rejected_zero_width_trainers_leave_defaults_configurable() {
    fresh_device(|mut device| {
        assert!(MlpTrainerConfig::new(1, 0, 1).init(&device).is_err());
        let norm = LatentNorm::new(vec![0.0], vec![1.0], LatentNorm::DEFAULT_EPS).unwrap();
        let denoiser = helena_model::MlpDenoiserConfig::new(1, 1, 2, 0).init(&device);
        assert!(
            DiffusionTrainerConfig::new(1, 1, 2, 4)
                .from_denoiser(denoiser, norm, Default::default())
                .is_err()
        );
        device.configure(FloatDType::F64).unwrap();
    });
}

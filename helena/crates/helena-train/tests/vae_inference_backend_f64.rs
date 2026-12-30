//! Burn device defaults can be configured only once per process.

use burn::tensor::FloatDType;
use helena::Error;
use helena_train::{VaeInferenceBackend, validate_vae_inference_backend};

#[test]
fn cpu_inference_preflight_rejects_f64_defaults() {
    let backend = VaeInferenceBackend::Cpu;
    validate_vae_inference_backend(backend).unwrap();
    helena_model::cpu_device()
        .configure(FloatDType::F64)
        .unwrap();
    assert!(matches!(
        validate_vae_inference_backend(backend),
        Err(Error::Validation(message)) if message.contains("plain f32")
    ));
}

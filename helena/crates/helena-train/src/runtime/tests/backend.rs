use super::super::{require_inference_device, validate_vae_inference_backend};
use super::*;

#[test]
fn cpu_vae_backend_preflight_is_available() {
    validate_vae_training_backend(VaeTrainingBackend::Cpu).unwrap();
    validate_vae_inference_backend(VaeInferenceBackend::Cpu).unwrap();
}

#[test]
fn inference_rejects_an_autodiff_device() {
    let device = helena_model::cpu_device().autodiff();
    assert!(matches!(
        require_inference_device(&device),
        Err(Error::Validation(_))
    ));
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn cubecl_wgpu_default_device_override_parser_matches_cubecl_spelling() {
    use burn::tensor::Device;
    use burn::tensor::wgpu::{WgpuBackend, WgpuInitError};
    use std::process::Command;

    const SELECTOR: &str = "CUBECL_WGPU_DEFAULT_DEVICE";
    const CHILD: &str = "HELENA_TEST_WGPU_SELECTOR";
    if let Ok(expected) = std::env::var(CHILD) {
        // A browser-only API lets CubeCL parse selectors without acquiring hardware.
        let result = Device::wgpu_options()
            .graphics_api(WgpuBackend::WebGpu)
            .init();
        if expected == "valid" {
            assert!(
                matches!(result, Err(WgpuInitError::UnsupportedGraphicsApi { .. })),
                "{result:?}"
            );
        } else {
            assert!(matches!(
                result,
                Err(WgpuInitError::InvalidConfiguration { .. })
            ));
            for err in [
                validate_vae_training_backend(VaeTrainingBackend::Wgpu).unwrap_err(),
                validate_vae_inference_backend(VaeInferenceBackend::Wgpu).unwrap_err(),
            ] {
                assert!(matches!(&err, Error::Unsupported(message) if message.contains(SELECTOR)));
                assert!(!err.to_string().contains(&std::env::var(SELECTOR).unwrap()));
            }
        }
        return;
    }

    for (value, expected) in [
        (None, "valid"),
        (Some("DiscreteGpu(2)"), "valid"),
        (Some("IntegratedGpu(1)"), "valid"),
        (Some("VirtualGpu(0)"), "valid"),
        (Some("Cpu"), "valid"),
        (Some("Other(0)"), "valid"),
        (Some("DiscreteGpu(foo)"), "invalid"),
        (Some("BestAvailable"), "invalid"),
    ] {
        // Keep process-global selectors isolated from parallel tests.
        let mut child = Command::new(std::env::current_exe().unwrap());
        child
            .args(["--exact", std::thread::current().name().unwrap()])
            .env(CHILD, expected)
            .env_remove(SELECTOR)
            .env_remove("CUBECL_WGPU_MAX_TASKS");
        if let Some(value) = value {
            child.env(SELECTOR, value);
        }
        let output = child.output().unwrap();
        assert!(
            output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
            "{value:?}: {output:?}"
        );
    }
}

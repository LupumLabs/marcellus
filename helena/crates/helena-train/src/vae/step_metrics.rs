use burn::module::{Module, ModuleVisitor, Param};
use burn::tensor::Tensor;

use helena::{Error, Result};

use crate::objective::TermName;
use crate::trainer::TrainStepMetrics;

use super::metrics::{INPUT_MAX, INPUT_MIN, INPUT_RMS};

#[derive(Clone, Copy, Debug)]
pub(super) struct WaveformSampleStats {
    min: f64,
    max: f64,
    rms: f64,
}

impl WaveformSampleStats {
    pub(super) fn from_samples(samples: &[f32]) -> Self {
        let mut min = f32::INFINITY;
        let mut max = f32::NEG_INFINITY;
        let mut sum_sq = 0.0f64;
        for &sample in samples {
            min = min.min(sample);
            max = max.max(sample);
            sum_sq += f64::from(sample) * f64::from(sample);
        }
        Self {
            min: f64::from(min),
            max: f64::from(max),
            rms: (sum_sq / samples.len().max(1) as f64).sqrt(),
        }
    }

    pub(super) fn record(self, metrics: &mut TrainStepMetrics) -> Result<()> {
        metrics.insert_scalar(INPUT_MIN, self.min)?;
        metrics.insert_scalar(INPUT_MAX, self.max)?;
        metrics.insert_scalar(INPUT_RMS, self.rms)?;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct TensorSummary {
    min: f64,
    max: f64,
    mean: f64,
}

impl TensorSummary {
    pub(super) fn from_tensor<const D: usize>(tensor: &Tensor<D>) -> Self {
        // Diagnostic extrema need no saved argmin or argmax indices.
        let tensor = tensor.clone().without_autodiff();
        Self {
            min: f64::from(tensor.clone().min().into_scalar::<f32>()),
            max: f64::from(tensor.clone().max().into_scalar::<f32>()),
            mean: f64::from(tensor.mean().into_scalar::<f32>()),
        }
    }

    pub(super) fn record(
        self,
        metrics: &mut TrainStepMetrics,
        min: TermName,
        max: TermName,
        mean: TermName,
    ) -> Result<()> {
        metrics.insert_scalar(min, self.min)?;
        metrics.insert_scalar(max, self.max)?;
        metrics.insert_scalar(mean, self.mean)?;
        Ok(())
    }
}

struct GradientNormVisitor<'a> {
    grads: &'a burn::tensor::Gradients,
    sum_sq: f64,
    error: Option<Error>,
}

impl<'a> GradientNormVisitor<'a> {
    fn new(grads: &'a burn::tensor::Gradients) -> Self {
        Self {
            grads,
            sum_sq: 0.0,
            error: None,
        }
    }

    fn finish(self) -> Result<f64> {
        if let Some(error) = self.error {
            Err(error)
        } else {
            Ok(self.sum_sq.sqrt())
        }
    }
}

impl ModuleVisitor for GradientNormVisitor<'_> {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        if self.error.is_some() {
            return;
        }
        let Some(grad) = param.val().grad(self.grads) else {
            return;
        };
        let sum_sq = f64::from(grad.clone().mul(grad).sum().into_scalar::<f32>());
        if sum_sq.is_finite() {
            self.sum_sq += sum_sq;
        } else {
            self.error = Some(Error::validation(
                "VAE parameter gradient norm is non-finite; optimizer step skipped",
            ));
        }
    }
}

pub(super) fn gradient_l2_norm<M>(grads: &burn::tensor::Gradients, module: &M) -> Result<f64>
where
    M: Module,
{
    let mut visitor = GradientNormVisitor::new(grads);
    module.visit(&mut visitor);
    visitor.finish()
}

#[cfg(all(test, not(target_family = "wasm")))]
#[test]
fn narrow_index_reductions_vae_posterior_summary_preserves_late_extrema() {
    use burn::tensor::{FloatDType, IntDType};

    // Device defaults are process-global once any tensor is created.
    const CHILD: &str = "HELENA_POSTERIOR_I8_TEST";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", std::thread::current().name().unwrap()])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(
            output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
            "{output:?}"
        );
        return;
    }
    let mut device = helena_model::cpu_device();
    device.configure((FloatDType::F32, IntDType::I8)).unwrap();
    #[allow(deprecated)] // Exercise the same NdArray runtime as cpu_device().
    burn::backend::set_default_dtypes::<burn::backend::NdArray>(
        &burn::backend::NdArrayDevice::Cpu,
        FloatDType::F32,
        IntDType::I8,
        device.settings().bool_dtype,
    )
    .unwrap();
    let mut values = [0.0f32; 256];
    values[254] = -3.0;
    values[255] = 2.0;
    let posterior = Tensor::<1>::from_floats(values.as_slice(), &device.autodiff())
        .reshape([1, 16, 16])
        .require_grad();
    let stats = TensorSummary::from_tensor(&posterior);
    assert_eq!((stats.min, stats.max), (-3.0, 2.0));
}

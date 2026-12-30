use burn::module::{Module, ModuleVisitor, Param};
use burn::tensor::{Bool, Gradients, Tensor};
use helena::{Error, Result};

struct GradientFiniteVisitor<'a> {
    grads: &'a Gradients,
    any_non_finite_sq: Option<Tensor<1, Bool>>,
}

impl ModuleVisitor for GradientFiniteVisitor<'_> {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        // Match the trainable leaves Burn extracts into GradientsParams.
        if !param.is_require_grad() {
            return;
        }
        let Some(grad) = param.val().grad(self.grads) else {
            return;
        };
        // Checking `grad^2` catches both non-finite gradients and finite gradients whose
        // square overflows Adam's f32 second-moment accumulator.
        // Sum violations as floats so a narrow integer reduction cannot wrap.
        let has_non_finite_sq = grad
            .clone()
            .mul(grad)
            .is_finite()
            .bool_not()
            .float()
            .sum()
            .greater_elem(0.0);
        self.any_non_finite_sq = Some(match self.any_non_finite_sq.take() {
            Some(acc) => acc.bool_or(has_non_finite_sq),
            None => has_non_finite_sq,
        });
    }
}

pub(crate) fn ensure_gradients_finite(
    grads: &Gradients,
    module: &impl Module,
    objective: &str,
) -> Result<()> {
    let mut visitor = GradientFiniteVisitor {
        grads,
        any_non_finite_sq: None,
    };
    module.visit(&mut visitor);
    if let Some(flag) = visitor.any_non_finite_sq {
        let non_finite = flag.float().try_into_scalar::<f32>().map_err(|err| {
            Error::validation(format!(
                "failed to read {objective} parameter gradient finiteness flag: {err}"
            ))
        })?;
        if !non_finite.is_finite() || non_finite >= 0.5 {
            return Err(Error::validation(format!(
                "{objective} parameter gradient or squared gradient is non-finite; optimizer step skipped"
            )));
        }
    }
    Ok(())
}

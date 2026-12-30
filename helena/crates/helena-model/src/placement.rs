use burn::module::{Module, ModuleVisitor, Param};
use burn::tensor::{DType, Device, Tensor};
use helena::{Error, Result};

/// Compare hardware, autodiff mode and gradient checkpointing strategy.
pub fn same_execution_device(a: &Device, b: &Device) -> bool {
    a == b && a.gradient_checkpointing_strategy() == b.gradient_checkpointing_strategy()
}

/// Check an input or result before combining it with tensors on the receiving device.
pub fn validate_tensor_placement<const D: usize>(
    tensor: &Tensor<D>,
    device: &Device,
    dtype: DType,
    name: impl std::fmt::Display,
) -> Result<()> {
    if !same_execution_device(&tensor.device(), device) {
        return Err(Error::validation(format!(
            "{name} has a different device or autodiff mode"
        )));
    }
    if tensor.dtype() != dtype {
        return Err(Error::validation(format!(
            "{name} has dtype {:?}, expected {dtype:?}",
            tensor.dtype()
        )));
    }
    Ok(())
}

/// Require every float parameter to use the specified device, autodiff mode
/// and dtype. Materializes lazy parameters without a host readback.
pub fn validate_module_placement(
    module: &impl Module,
    device: &Device,
    dtype: DType,
) -> Result<()> {
    let mut check = Placement {
        device,
        dtype,
        index: 0,
        result: Ok(()),
    };
    module.visit(&mut check);
    check.result
}

struct Placement<'a> {
    device: &'a Device,
    dtype: DType,
    index: usize,
    result: Result<()>,
}

impl ModuleVisitor for Placement<'_> {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        if self.result.is_err() {
            return;
        }
        self.result = validate_tensor_placement(
            param,
            self.device,
            self.dtype,
            format_args!("parameter {}", self.index),
        );
        self.index += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn placement_distinguishes_gradient_checkpointing_on_the_same_device() {
        let plain = crate::cpu_device();
        let training = plain.clone().autodiff();
        let checkpointed = training.clone().gradient_checkpointing();
        let tensor = Tensor::<1>::ones([1], &checkpointed);
        for incompatible in [plain, training] {
            assert!(
                validate_tensor_placement(&tensor, &incompatible, DType::F32, "input").is_err()
            );
        }
        validate_tensor_placement(&tensor, &checkpointed, DType::F32, "input").unwrap();
    }
}

use std::path::Path;

use burn::module::Param;
use burn::nn::{LayerNorm, LayerNormConfig, Linear, LinearConfig};
use burn::prelude::*;
use burn::tensor::TensorData;

use helena::{Error, Result};

use crate::mlp::MlpConfig;

use super::format::WEIGHTS_MAGIC;
use super::*;

#[derive(Module, Debug)]
struct Composite {
    norm: LayerNorm,
    linear: Linear,
}

#[derive(Module, Debug)]
struct FrozenMarker {
    value: Param<Tensor<1>>,
}

impl FrozenMarker {
    fn new(value: [f32; 2], device: &Device) -> Self {
        Self {
            value: Param::from_data(value, device).set_require_grad(false),
        }
    }
}

impl Composite {
    fn new(width: usize, out: usize, device: &Device) -> Self {
        Self {
            norm: LayerNormConfig::new(width).init(device),
            linear: LinearConfig::new(width, out).init(device),
        }
    }

    fn forward(&self, x: Tensor<2>) -> Tensor<2> {
        self.linear.forward(self.norm.forward(x))
    }
}

fn skeleton(input: usize, hidden: usize, output: usize) -> crate::mlp::Mlp {
    let device = crate::cpu_device();
    device.seed(0);
    MlpConfig::new(input, hidden, output).init(&device)
}

fn input(rows: usize, cols: usize) -> Tensor<2> {
    let data: Vec<f32> = (0..rows * cols).map(|i| i as f32 * 0.01 - 0.1).collect();
    Tensor::<2>::from_data(TensorData::new(data, [rows, cols]), &crate::cpu_device())
}

fn saved(path: &Path) {
    save_weights(&skeleton(2, 4, 2), path).unwrap();
}

mod filesystem;
mod roundtrip;
mod validation;

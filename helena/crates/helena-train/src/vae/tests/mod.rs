use super::*;
use burn::tensor::{Device, Tensor, TensorData};
use helena_model::Posterior;
use rand::{Rng, SeedableRng, rngs::StdRng};

use crate::mrstft::MultiResolutionStftLoss;

/// A cheap reconstruction loss so objective tests exercise composition, not STFT internals.
fn objective(beta: f64) -> VaeObjective {
    let recon = MultiResolutionStftLoss::new(&[(64, 16)], &helena_model::cpu_device()).unwrap();
    VaeObjective::new(VaeReconstructionObjective::spectral_only(recon), beta).unwrap()
}

fn wave(seed: u64, len: usize, device: &Device) -> Tensor<2> {
    let mut rng = StdRng::seed_from_u64(seed);
    let data: Vec<f32> = (0..len).map(|_| rng.random_range(-1.0..1.0)).collect();
    Tensor::from_data(TensorData::new(data, [1, len]), device)
}

fn with_channel(wave: Tensor<2>) -> Tensor<3> {
    let [batch, samples] = wave.dims();
    wave.reshape([batch, 1, samples])
}

fn posterior(mean: f32, logvar: f32, dims: [usize; 3]) -> Posterior {
    let device = helena_model::cpu_device();
    let n = dims.iter().product();
    Posterior {
        mean: Tensor::from_data(TensorData::new(vec![mean; n], dims), &device),
        logvar: Tensor::from_data(TensorData::new(vec![logvar; n], dims), &device),
    }
}

fn posterior_from_mean(mean: Vec<f32>, dims: [usize; 3]) -> Posterior {
    let device = helena_model::cpu_device();
    let n: usize = dims.iter().product();
    assert_eq!(mean.len(), n);
    Posterior {
        mean: Tensor::from_data(TensorData::new(mean, dims), &device),
        logvar: Tensor::zeros(dims, &device),
    }
}

mod reconstruction;
mod regularization;
mod smoothness;
mod validation;

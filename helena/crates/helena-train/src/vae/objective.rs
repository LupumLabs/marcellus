use burn::tensor::{DType, Device, Tensor, TensorData};

use helena::{Error, Result};
use helena_model::{Posterior, VaeFreeBits, VaeLatentSpread};

use crate::mrstft::MultiResolutionStftLoss;
use crate::objective::LossTerms;

use super::metrics::{
    COMPLEX_STFT_LOSS, FINE_DETAIL_FRAME_CENTERED_LATENT_SKIP_CORRECTION_L1_LOSS,
    FINE_DETAIL_LATENT_SKIP_CORRECTION_L1_LOSS, FINE_DETAIL_WAVEFORM_L1_LOSS,
    FRAME_ENERGY_VARIATION_LOSS, KL_LOSS, LATENT_SPREAD_LOSS, RECONSTRUCTION_LOSS,
    SPECTRAL_RECONSTRUCTION_LOSS, WAVEFORM_L1_LOSS,
};
use super::{FineDetailReconstruction, VaeReconstructionObjective};

const LATENT_SPREAD_EPS: f64 = 1e-12;

/// The beta-VAE objective: reconstruction plus beta-weighted KL.
///
/// Construct once, then call [`Self::forward`] each step.
pub struct VaeObjective {
    reconstruction: VaeReconstructionObjective,
    beta: f64,
    latent_spread: Option<VaeLatentSpread>,
    free_bits: Option<VaeFreeBits>,
}

/// Decomposed objective value.
pub struct VaeLoss {
    /// The named, weighted objective terms: the single source of total loss and scalar
    /// component logging.
    pub terms: LossTerms,
    /// The weighted sum (`terms.total()?`); call `backward` on this to train.
    pub total: Tensor<1>,
    /// The weighted reconstruction distance.
    pub reconstruction: Tensor<1>,
    /// The MR-STFT magnitude reconstruction distance.
    pub spectral_reconstruction: Tensor<1>,
    /// The weighted time-domain L1 reconstruction distance.
    pub waveform_l1: Tensor<1>,
    /// The weighted phase-aware complex-STFT reconstruction distance.
    pub complex_stft: Tensor<1>,
    /// The weighted fine-detail sample-domain reconstruction distance.
    pub fine_detail_waveform_l1: Tensor<1>,
    /// The weighted fine-detail latent-skip correction distance.
    pub fine_detail_latent_skip_correction_l1: Tensor<1>,
    /// The weighted frame-centered fine-detail latent-skip correction distance.
    pub fine_detail_frame_centered_latent_skip_correction_l1: Tensor<1>,
    /// The weighted normalized frame-energy variation distance.
    pub frame_energy_variation: Tensor<1>,
    /// KL to the prior, summed over latent dimensions and optionally floored per dimension.
    pub kl: Tensor<1>,
    /// Optional posterior-mean spread penalty, or zero when disabled.
    pub latent_spread: Tensor<1>,
}

impl VaeObjective {
    /// Build the objective from reconstruction terms and KL weight.
    pub fn new(reconstruction: VaeReconstructionObjective, beta: f64) -> Result<Self> {
        if !beta.is_finite() || beta < 0.0 {
            return Err(Error::validation(format!(
                "VAE KL weight beta must be finite and non-negative, got {beta}"
            )));
        }
        Ok(Self {
            reconstruction,
            beta,
            latent_spread: None,
            free_bits: None,
        })
    }

    /// Build the objective over the standard 512/1024/2048 MR-STFT resolution set.
    pub fn standard(beta: f64, device: &Device) -> Result<Self> {
        Self::new(
            VaeReconstructionObjective::spectral_only(MultiResolutionStftLoss::standard(device)),
            beta,
        )
    }

    /// The KL weight.
    pub fn beta(&self) -> f64 {
        self.beta
    }

    /// Attach an active-subspace spread policy. When off-diagonal covariance regularization
    /// is enabled, scoring requires `f32` posterior precision so all intermediate products
    /// remain exact and overflow-free in `f64` expansions.
    pub fn with_latent_spread(mut self, latent_spread: VaeLatentSpread) -> Self {
        self.latent_spread = Some(latent_spread);
        self
    }

    /// The active-subspace spread policy, if enabled.
    pub fn latent_spread(&self) -> Option<VaeLatentSpread> {
        self.latent_spread
    }

    /// Attach a free-bits KL floor to combat posterior collapse.
    pub fn with_free_bits(mut self, free_bits: VaeFreeBits) -> Self {
        self.free_bits = Some(free_bits);
        self
    }

    /// The free-bits KL floor, if enabled.
    pub fn free_bits(&self) -> Option<VaeFreeBits> {
        self.free_bits
    }

    pub(super) fn validate_training_device(&self, device: &Device) -> Result<()> {
        self.reconstruction.validate_training_device(device)
    }

    /// The minimum clip length this objective can score.
    pub fn min_signal_len(&self) -> usize {
        self.reconstruction.min_signal_len()
    }

    /// Score a reconstruction against its target waveform and latent posterior.
    pub fn forward(
        &self,
        reconstruction: Tensor<3>,
        target: Tensor<3>,
        posterior: &Posterior,
    ) -> Result<VaeLoss> {
        self.forward_with_beta(reconstruction, None, target, posterior, self.beta)
    }

    /// Score a reconstruction plus its deterministic fine-detail stratum.
    pub fn forward_with_fine_detail_target(
        &self,
        reconstruction: Tensor<3>,
        fine_detail: FineDetailReconstruction,
        target: Tensor<3>,
        posterior: &Posterior,
    ) -> Result<VaeLoss> {
        self.forward_with_beta(
            reconstruction,
            Some(fine_detail),
            target,
            posterior,
            self.beta,
        )
    }

    /// Whether scoring needs the decoder's deterministic fine-detail stratum.
    pub fn requires_fine_detail(&self) -> bool {
        self.reconstruction.fine_detail_waveform_l1().is_enabled()
    }

    /// Whether scoring needs the decoder's skip-ablated fine-detail stratum.
    pub fn requires_latent_skip_ablation(&self) -> bool {
        self.reconstruction
            .fine_detail_waveform_l1()
            .requires_latent_skip_ablation()
    }

    pub(super) fn forward_with_beta(
        &self,
        reconstruction: Tensor<3>,
        fine_detail: Option<FineDetailReconstruction>,
        target: Tensor<3>,
        posterior: &Posterior,
        beta: f64,
    ) -> Result<VaeLoss> {
        let device = reconstruction.device();
        for (tensor, name) in [
            (&posterior.mean, "posterior mean"),
            (&posterior.logvar, "posterior log variance"),
        ] {
            helena_model::validate_tensor_placement(tensor, &device, reconstruction.dtype(), name)?;
        }
        let reconstruction_loss =
            self.reconstruction
                .forward_channels(reconstruction, fine_detail, target)?;
        let kl_per_dim = posterior.kl_divergence()?;
        let kl = match self.free_bits {
            Some(free_bits) => kl_per_dim.clamp_min(free_bits.nats_per_dim()).sum(),
            None => kl_per_dim.sum(),
        };
        let latent_spread = match self.latent_spread {
            Some(policy) => latent_spread_penalty(&posterior.mean, policy)?,
            None => Tensor::<1>::zeros([1], &device),
        };
        let reconstruction_total = reconstruction_loss.total.clone();

        let terms = LossTerms::new(&device)
            .with(
                SPECTRAL_RECONSTRUCTION_LOSS,
                1.0,
                reconstruction_loss.spectral.clone(),
            )
            .with(
                WAVEFORM_L1_LOSS,
                1.0,
                reconstruction_loss.waveform_l1.clone(),
            )
            .with(
                COMPLEX_STFT_LOSS,
                1.0,
                reconstruction_loss.complex_stft.clone(),
            )
            .with(
                FINE_DETAIL_WAVEFORM_L1_LOSS,
                1.0,
                reconstruction_loss.fine_detail_waveform_l1.clone(),
            )
            .with(
                FINE_DETAIL_LATENT_SKIP_CORRECTION_L1_LOSS,
                1.0,
                reconstruction_loss
                    .fine_detail_latent_skip_correction_l1
                    .clone(),
            )
            .with(
                FINE_DETAIL_FRAME_CENTERED_LATENT_SKIP_CORRECTION_L1_LOSS,
                1.0,
                reconstruction_loss
                    .fine_detail_frame_centered_latent_skip_correction_l1
                    .clone(),
            )
            .with(
                FRAME_ENERGY_VARIATION_LOSS,
                1.0,
                reconstruction_loss.frame_energy_variation.clone(),
            )
            .with(KL_LOSS, beta, kl.clone())
            .with(LATENT_SPREAD_LOSS, 1.0, latent_spread.clone())
            .with(RECONSTRUCTION_LOSS, 0.0, reconstruction_total.clone());
        let total = terms.total()?;

        Ok(VaeLoss {
            terms,
            total,
            reconstruction: reconstruction_total,
            spectral_reconstruction: reconstruction_loss.spectral,
            waveform_l1: reconstruction_loss.waveform_l1,
            complex_stft: reconstruction_loss.complex_stft,
            fine_detail_waveform_l1: reconstruction_loss.fine_detail_waveform_l1,
            fine_detail_latent_skip_correction_l1: reconstruction_loss
                .fine_detail_latent_skip_correction_l1,
            fine_detail_frame_centered_latent_skip_correction_l1: reconstruction_loss
                .fine_detail_frame_centered_latent_skip_correction_l1,
            frame_energy_variation: reconstruction_loss.frame_energy_variation,
            kl,
            latent_spread,
        })
    }
}

fn two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    let bb = s - a;
    (s, (a - (s - bb)) + (b - bb))
}

fn two_prod(a: f64, b: f64) -> (f64, f64) {
    let p = a * b;
    if !p.is_finite() {
        (p, 0.0)
    } else {
        (p, a.mul_add(b, -p))
    }
}

/// Non-overlapping IEEE-754 `f64` expansion (Shewchuk 1997) for cancellation-free
/// accumulation of exact row sums, centered cross-products, and multi-axis gradients.
#[derive(Clone, Default)]
struct Expansion(Vec<f64>);

impl Expansion {
    fn grow_with(&mut self, mut b: f64, scratch: &mut Vec<f64>) {
        if b == 0.0 {
            return;
        }
        if !b.is_finite() {
            let combined = self
                .0
                .iter()
                .copied()
                .find(|v| !v.is_finite())
                .map_or(b, |prev| prev + b);
            self.0.clear();
            self.0.push(combined);
            return;
        }
        scratch.clear();
        for &e in &self.0 {
            if !e.is_finite() {
                self.0.clear();
                self.0.push(e + b);
                return;
            }
            let (q, h) = two_sum(b, e);
            if h != 0.0 {
                scratch.push(h);
            }
            b = q;
        }
        if b != 0.0 {
            scratch.push(b);
        }
        std::mem::swap(&mut self.0, scratch);
        if self.0.len() >= 48 {
            self.compress_with(scratch);
        }
    }

    fn sub_expansion_with(&mut self, other: &Self, scratch: &mut Vec<f64>) {
        for &e in &other.0 {
            self.grow_with(-e, scratch);
        }
    }

    fn add_scaled_with(&mut self, other: &Self, factor: f64, scratch: &mut Vec<f64>) {
        if factor == 0.0 {
            return;
        }
        for &e in &other.0 {
            let (p, err) = two_prod(e, factor);
            self.grow_with(err, scratch);
            self.grow_with(p, scratch);
        }
    }

    fn add_mul_with(&mut self, lhs: &Self, rhs: &Self, scratch: &mut Vec<f64>) {
        for &a in &lhs.0 {
            for &b in &rhs.0 {
                let (p, err) = two_prod(a, b);
                self.grow_with(err, scratch);
                self.grow_with(p, scratch);
            }
        }
    }

    fn sub_mul_with(&mut self, lhs: &Self, rhs: &Self, scratch: &mut Vec<f64>) {
        for &a in &lhs.0 {
            for &b in &rhs.0 {
                let (p, err) = two_prod(a, b);
                self.grow_with(-err, scratch);
                self.grow_with(-p, scratch);
            }
        }
    }

    fn compress_with(&mut self, work: &mut Vec<f64>) {
        if self.0.len() <= 1 || self.0.iter().any(|v| !v.is_finite()) {
            return;
        }
        let Some(&last) = self.0.last() else {
            return;
        };
        let mut q = last;
        let len = self.0.len();
        let mut bottom = len - 1;
        work.clear();
        work.resize(len, 0.0);
        for i in (0..len - 1).rev() {
            let (q_new, h) = two_sum(q, self.0[i]);
            if h != 0.0 {
                work[bottom] = q_new;
                bottom -= 1;
                q = h;
            } else {
                q = q_new;
            }
        }
        work[bottom] = q;
        let mut top = 0;
        for i in (bottom + 1)..len {
            let (q_new, h) = two_sum(work[i], q);
            if h != 0.0 {
                work[top] = h;
                top += 1;
            }
            q = q_new;
        }
        work[top] = q;
        work.truncate(top + 1);
        work.retain(|&v| v != 0.0);
        std::mem::swap(&mut self.0, work);
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn sum_f64(&self) -> f64 {
        self.0.iter().copied().sum()
    }
}

pub(super) fn latent_spread_penalty(
    mean: &Tensor<3>,
    policy: VaeLatentSpread,
) -> Result<Tensor<1>> {
    let [batch, latent_dim, frames] = mean.dims();
    let observations = batch.saturating_mul(frames);
    policy.validate_covariance_workload(latent_dim, observations)?;
    let dtype = mean.dtype();
    if policy.covariance_weight().is_some() && !matches!(dtype, DType::F32 | DType::Flex32) {
        return Err(Error::validation(format!(
            "latent_spread covariance regularization requires f32 posterior precision, got {dtype:?}"
        )));
    }
    let center = mean
        .clone()
        .mean_dim(0)
        .mean_dim(2)
        .reshape([1, latent_dim, 1]);
    let centered = mean.clone().sub(center);
    let std = centered
        .clone()
        .mul(centered)
        .mean_dim(0)
        .mean_dim(2)
        .reshape([latent_dim])
        .add_scalar(LATENT_SPREAD_EPS)
        .sqrt();
    let deficit = std
        .mul_scalar(-1.0)
        .add_scalar(policy.min_std())
        .clamp_min(0.0);
    let variance = deficit
        .clone()
        .mul(deficit)
        .mean()
        .mul_scalar(policy.weight());
    let Some(covariance_weight) = policy.covariance_weight() else {
        return Ok(variance);
    };
    let covariance_weight = f64::from(covariance_weight);
    if latent_dim < 2 {
        return Ok(variance);
    }
    let device = mean.device();
    // For f32 inputs, every product `x_i * x_j` and triple product `num_ij * x_k` stays
    // strictly inside f64 normal range `[2^-1022, 2^1024)`. Compute unrounded covariance
    // numerators `num_ij = N * sum(x_i * x_j) - S_i * S_j` and cross-axis gradient
    // numerators `N * sum_{j!=i} num_ij * x_j - sum_{j!=i} num_ij * S_j` in compressed
    // Shewchuk expansions one axis at a time (O(D) expansion storage, zero D*N Vecs).
    let raw = mean
        .clone()
        .detach()
        .try_into_data()
        .map_err(|err| Error::validation(format!("failed to read posterior mean: {err}")))?
        .convert::<f32>()
        .try_to_vec::<f32>()
        .map_err(|err| Error::validation(format!("failed to decode posterior mean: {err:?}")))?;
    let n_f64 = observations as f64;
    let mut scratch = Vec::with_capacity(64);
    let mut rows = vec![0.0_f64; latent_dim * observations];
    let mut sums = vec![Expansion::default(); latent_dim];
    for b in 0..batch {
        for (d, sum) in sums.iter_mut().enumerate() {
            let src = (b * latent_dim + d) * frames;
            let dst = d * observations + b * frames;
            for t in 0..frames {
                let v = f64::from(raw[src + t]);
                rows[dst + t] = v;
                sum.grow_with(v, &mut scratch);
            }
        }
    }
    drop(raw);
    for s in &mut sums {
        s.compress_with(&mut scratch);
    }
    let ad_enabled = device.is_autodiff();
    let denom = (observations - 1) as f64;
    let cov_divisor = n_f64 * denom;
    let cov_loss_scale = (2.0 * covariance_weight / latent_dim as f64).sqrt();
    let grad_scale = 4.0 * covariance_weight / (latent_dim as f64 * cov_divisor * cov_divisor);
    let grad_shift = (1u64 << 32) as f64;
    let max_scaled = f32::MAX as f64 * 0.5;
    let total_elems = batch * latent_dim * frames;
    let mut loss_scale = 0.0_f64;
    let mut loss_ssq = 0.0_f64;
    let mut finite_grad = if ad_enabled {
        vec![0.0_f32; total_elems]
    } else {
        Vec::new()
    };
    let mut overflow_grad: Option<Vec<f32>> = None;
    let mut row_nums = if ad_enabled {
        vec![Expansion::default(); latent_dim]
    } else {
        Vec::new()
    };
    let mut axis_bias = Expansion::default();
    let mut dot = Expansion::default();
    let mut num_fwd = Expansion::default();
    let mut acc = Expansion::default();
    let mut exact_g = Expansion::default();
    for i in 0..latent_dim {
        let i_off = i * observations;
        axis_bias.clear();
        let j_start = if ad_enabled { 0 } else { i + 1 };
        for j in j_start..latent_dim {
            if j == i {
                continue;
            }
            let j_off = j * observations;
            dot.clear();
            for t in 0..observations {
                let (p, err) = two_prod(rows[i_off + t], rows[j_off + t]);
                dot.grow_with(err, &mut scratch);
                dot.grow_with(p, &mut scratch);
            }
            let num = if ad_enabled {
                &mut row_nums[j]
            } else {
                &mut num_fwd
            };
            num.clear();
            num.add_scaled_with(&dot, n_f64, &mut scratch);
            num.sub_mul_with(&sums[i], &sums[j], &mut scratch);
            num.compress_with(&mut scratch);
            if j > i {
                let cov = num.sum_f64() / cov_divisor;
                let s = (cov * cov_loss_scale).abs();
                if s.is_nan() {
                    loss_scale = f64::NAN;
                } else if s > 0.0 && !loss_scale.is_nan() {
                    if !s.is_finite() {
                        loss_scale = f64::INFINITY;
                        loss_ssq = 1.0;
                    } else if s > loss_scale {
                        let r = loss_scale / s;
                        loss_ssq = 1.0 + loss_ssq * (r * r);
                        loss_scale = s;
                    } else {
                        let r = s / loss_scale;
                        loss_ssq += r * r;
                    }
                }
            }
            if ad_enabled {
                axis_bias.add_mul_with(num, &sums[j], &mut scratch);
            }
        }
        if ad_enabled {
            axis_bias.compress_with(&mut scratch);
            for b in 0..batch {
                let dst_base = (b * latent_dim + i) * frames;
                let obs_base = b * frames;
                for t in 0..frames {
                    let obs_idx = obs_base + t;
                    acc.clear();
                    for (j, num_ij) in row_nums.iter().enumerate() {
                        if j == i {
                            continue;
                        }
                        let x_jt = rows[j * observations + obs_idx];
                        acc.add_scaled_with(num_ij, x_jt, &mut scratch);
                    }
                    exact_g.clear();
                    exact_g.add_scaled_with(&acc, n_f64, &mut scratch);
                    exact_g.sub_expansion_with(&axis_bias, &mut scratch);
                    exact_g.compress_with(&mut scratch);
                    let g = exact_g.sum_f64() * grad_scale;
                    if g.is_nan() {
                        finite_grad[dst_base + t] = f32::NAN;
                    } else if g.abs() <= f32::MAX as f64 {
                        finite_grad[dst_base + t] = g as f32;
                    } else {
                        let ovf = overflow_grad.get_or_insert_with(|| vec![0.0_f32; total_elems]);
                        ovf[dst_base + t] = (g / grad_shift).clamp(-max_scaled, max_scaled) as f32;
                    }
                }
            }
        }
    }
    drop(rows);
    drop(sums);
    drop(row_nums);
    let forward_loss = if loss_scale == 0.0 {
        0.0
    } else {
        (loss_scale * loss_ssq) * loss_scale
    };
    if !ad_enabled {
        return Ok(variance.add_scalar(forward_loss));
    }
    let delta = mean.clone().sub(mean.clone().detach());
    let finite_tensor = Tensor::<3>::from_data(
        TensorData::new(finite_grad, [batch, latent_dim, frames]),
        (&device, dtype),
    );
    let mut surrogate = finite_tensor.mul(delta.clone()).sum();
    if let Some(ovf) = overflow_grad {
        let ovf_tensor = Tensor::<3>::from_data(
            TensorData::new(ovf, [batch, latent_dim, frames]),
            (&device, dtype),
        );
        surrogate = surrogate.add(ovf_tensor.mul(delta).sum().mul_scalar(grad_shift));
    }
    Ok(variance.add(surrogate.add_scalar(forward_loss)))
}

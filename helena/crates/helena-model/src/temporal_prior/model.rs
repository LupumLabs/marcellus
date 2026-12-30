use std::collections::VecDeque;

use burn::module::{ModuleVisitor, Param};
use burn::nn::{LayerNorm, LayerNormConfig, Linear, LinearConfig};
use burn::prelude::*;
use burn::tensor::TensorData;
use burn::tensor::activation::gelu;
use helena::{Error, Result, TimeBase};

use crate::causal::{CausalConv1d, CausalConv1dConfig};
use crate::reduction::device_max_int_index;
use crate::same_execution_device;

use super::config::{MAX_PRIOR_LOG_STD, MIN_PRIOR_LOG_STD, TemporalPriorConfig, TemporalPriorHead};
use super::state::{
    AcceptedBlock, KvRecord, PriorProposal, PriorRngState, ProposedBlock, TemporalPriorSession,
    ensure_finite_cache_state,
};

/// Smoothing constant for the multiquadric negative-type kernel `sqrt(r^2 + eps^2)`.
pub const ENERGY_DISTANCE_EPS: f32 = 1e-5;

/// Ceiling on any expanded activation or pairwise workspace tensor (`256 MiB` in f32).
pub const MAX_PRIOR_WORKLOAD_ELEMENTS: usize = 64 << 20;

/// Ceiling on parallel Monte Carlo samples `M` per energy-distance call.
pub const MAX_PRIOR_ENERGY_SAMPLES: usize = 64;

/// Maximum supported element magnitude (`1e6`) for temporal-prior loss inputs.
///
/// Continuous VAE latents live near `O(1)`. Enforcing `|x| <= 1e6` (and
/// `log_std in [MIN_PRIOR_LOG_STD, MAX_PRIOR_LOG_STD]`) at the loss trust
/// boundary keeps every direct residual, squared distance, exponential scale,
/// and batch reduction strictly within normal `f32` range without pre-scaling
/// that can erase small residuals or overflow intermediate reductions.
pub const MAX_PRIOR_LOSS_INPUT_ABS: f32 = 1e6;

/// Diagonal Gaussian head outputs (`mean` and clamped `log_std`), each of shape
/// `[batch, blocks, block_frames, latent_dim]`.
#[derive(Debug, Clone)]
pub struct DiagonalGaussianPrediction {
    pub mean: Tensor<4>,
    pub log_std: Tensor<4>,
}

/// Strictly causal fixed-size block autoregressive prior over continuous VAE latents.
///
/// Full-sequence block-causal training and streaming block-by-block inference
/// share the exact same within-block causal convolution, 1-block shift via a
/// learned `start_embed`, fixed-capacity `K` multi-head attention with positive
/// relative-age decay, and conditional output head.
#[derive(Module, Debug)]
pub struct TemporalPrior {
    local_conv: CausalConv1d,
    block_in: Linear,
    start_embed: Param<Tensor<3>>,
    raw_age_slope: Param<Tensor<1>>,
    query_norm: LayerNorm,
    kv_norm: LayerNorm,
    to_q: Linear,
    to_k: Linear,
    to_v: Linear,
    to_out: Linear,
    mlp_norm: LayerNorm,
    mlp_in: Linear,
    mlp_out: Linear,
    head_norm: LayerNorm,
    head_in: Linear,
    head_out: Linear,
    #[module(skip)]
    config: TemporalPriorConfig,
}

impl TemporalPrior {
    /// Validate `config` and initialize a [`TemporalPrior`] on `device`.
    pub fn try_init(config: TemporalPriorConfig, device: &Device) -> Result<Self> {
        config.validate()?;
        let block_elems = config.block_elements()?;
        let local_flat = config.block_frames * config.local_channels;
        let head_in_width = match config.head {
            TemporalPriorHead::EnergyDistance { noise_dim } => config.model_channels + noise_dim,
            TemporalPriorHead::DeterministicHuber | TemporalPriorHead::DiagonalGaussian => {
                config.model_channels
            }
        };
        let head_out_width = match config.head {
            TemporalPriorHead::DiagonalGaussian => block_elems * 2,
            TemporalPriorHead::DeterministicHuber | TemporalPriorHead::EnergyDistance { .. } => {
                block_elems
            }
        };
        let lin = |i, o| LinearConfig::new(i, o).init(device);
        let ln = |c| LayerNormConfig::new(c).init(device);
        let local_conv = CausalConv1dConfig::new(config.latent_dim, config.local_channels, 3)
            .with_bias(true)
            .try_init(device)?;
        let slopes: Vec<f32> = (0..config.heads).map(|h| -1.5 + 0.5 * (h as f32)).collect();
        let raw_age_slope = Param::from_tensor(Tensor::from_data(
            TensorData::new(slopes, [config.heads]),
            device,
        ));
        let start_embed = Param::from_tensor(Tensor::zeros([1, 1, config.model_channels], device));
        let prior = Self {
            local_conv,
            block_in: lin(local_flat, config.model_channels),
            start_embed,
            raw_age_slope,
            query_norm: ln(config.model_channels),
            kv_norm: ln(config.model_channels),
            to_q: lin(config.model_channels, config.model_channels),
            // Key projection omits bias because any constant offset in K cancels under softmax.
            to_k: LinearConfig::new(config.model_channels, config.model_channels)
                .with_bias(false)
                .init(device),
            to_v: lin(config.model_channels, config.model_channels),
            to_out: lin(config.model_channels, config.model_channels),
            mlp_norm: ln(config.model_channels),
            mlp_in: lin(config.model_channels, config.mlp_channels),
            mlp_out: lin(config.mlp_channels, config.model_channels),
            head_norm: ln(config.model_channels),
            head_in: lin(head_in_width, config.mlp_channels),
            head_out: lin(config.mlp_channels, head_out_width),
            config,
        };
        // Materialize all lazily-initialized Burn parameters in a fixed order
        // before exposing the prior so discarding an initial proposal cannot
        // perturb weight initialization order.
        prior.visit(&mut MaterializeParams);
        Ok(prior)
    }

    pub const fn config(&self) -> &TemporalPriorConfig {
        &self.config
    }

    fn device(&self) -> Device {
        self.start_embed.val().device()
    }

    fn dtype(&self) -> burn::tensor::DType {
        self.start_embed.val().dtype()
    }

    fn ensure_supported_model_dtype(&self) -> Result<()> {
        let device = self.device();
        let default_dt = device.settings().float_dtype.into();
        require_full_precision_float("temporal prior model", default_dt)?;
        crate::validate_module_placement(self, &device, default_dt)
    }

    pub(super) fn ensure_streaming_f32_dtype(&self) -> Result<()> {
        self.ensure_supported_model_dtype()?;
        let dt = self.dtype();
        if dt != burn::tensor::DType::F32 {
            return Err(Error::validation(format!(
                "temporal prior streaming sessions require F32 runtime dtype, got {dt:?}"
            )));
        }
        Ok(())
    }

    /// Verify every float parameter tensor matches the exact ordered shapes
    /// required by `self.config` after materializing any lazy initializers,
    /// without triggering a device-to-host readback.
    pub fn validate_parameter_shapes(&self) -> Result<()> {
        self.ensure_param_shapes_match_config()
    }

    pub(super) fn ensure_param_shapes_match_config(&self) -> Result<()> {
        let expected = expected_param_shapes(&self.config)?;
        let mut checker = CheckParamShapes {
            expected,
            index: 0,
            error: None,
        };
        self.visit(&mut checker);
        if let Some(err) = checker.error {
            return Err(err);
        }
        if checker.index != checker.expected.len() {
            return Err(Error::Checkpoint(format!(
                "temporal prior visited {} float parameters, expected {}",
                checker.index,
                checker.expected.len()
            )));
        }
        Ok(())
    }
}

/// Exact ordered float parameter shapes of a [`TemporalPrior`] for a validated config.
pub(super) fn expected_param_shapes(config: &TemporalPriorConfig) -> Result<Vec<Vec<usize>>> {
    let block_elems = config.block_elements()?;
    let local_flat = config
        .block_frames
        .checked_mul(config.local_channels)
        .ok_or_else(|| Error::validation("temporal prior local feature width overflow"))?;
    let mc = config.model_channels;
    let mlp = config.mlp_channels;
    let head_in_w = match config.head {
        TemporalPriorHead::EnergyDistance { noise_dim } => mc
            .checked_add(noise_dim)
            .ok_or_else(|| Error::validation("temporal prior head input width overflow"))?,
        TemporalPriorHead::DeterministicHuber | TemporalPriorHead::DiagonalGaussian => mc,
    };
    let head_out_w = match config.head {
        TemporalPriorHead::DiagonalGaussian => block_elems
            .checked_mul(2)
            .ok_or_else(|| Error::validation("temporal prior gaussian head width overflow"))?,
        TemporalPriorHead::DeterministicHuber | TemporalPriorHead::EnergyDistance { .. } => {
            block_elems
        }
    };
    Ok(vec![
        vec![config.local_channels, config.latent_dim, 3], // local_conv.weight
        vec![config.local_channels],                       // local_conv.bias
        vec![local_flat, mc],                              // block_in.weight
        vec![mc],                                          // block_in.bias
        vec![1, 1, mc],                                    // start_embed
        vec![config.heads],                                // raw_age_slope
        vec![mc],                                          // query_norm.gamma
        vec![mc],                                          // query_norm.beta
        vec![mc],                                          // kv_norm.gamma
        vec![mc],                                          // kv_norm.beta
        vec![mc, mc],                                      // to_q.weight
        vec![mc],                                          // to_q.bias
        vec![mc, mc],                                      // to_k.weight
        vec![mc, mc],                                      // to_v.weight
        vec![mc],                                          // to_v.bias
        vec![mc, mc],                                      // to_out.weight
        vec![mc],                                          // to_out.bias
        vec![mc],                                          // mlp_norm.gamma
        vec![mc],                                          // mlp_norm.beta
        vec![mc, mlp],                                     // mlp_in.weight
        vec![mlp],                                         // mlp_in.bias
        vec![mlp, mc],                                     // mlp_out.weight
        vec![mc],                                          // mlp_out.bias
        vec![mc],                                          // head_norm.gamma
        vec![mc],                                          // head_norm.beta
        vec![head_in_w, mlp],                              // head_in.weight
        vec![mlp],                                         // head_in.bias
        vec![mlp, head_out_w],                             // head_out.weight
        vec![head_out_w],                                  // head_out.bias
    ])
}

impl TemporalPrior {
    /// Mint a bounded streaming session borrowing this immutable prior snapshot.
    pub fn open_session(&self, time_base: TimeBase, seed: u64) -> Result<TemporalPriorSession<'_>> {
        self.ensure_streaming_f32_dtype()?;
        let start = self.start_embed.val().detach();
        let start_kv = self.project_kv(start.clone());
        ensure_finite_cache_state(&start, &start_kv)?;
        let mut memory = VecDeque::with_capacity(self.config.history_blocks);
        memory.push_back(KvRecord {
            key: start_kv.key.detach(),
            value: start_kv.value.detach(),
        });
        Ok(TemporalPriorSession {
            prior: self,
            time_base,
            committed_blocks: 0,
            current_embed: start,
            memory,
            rng: PriorRngState::from_seed(seed),
        })
    }

    fn encode_blocks(&self, blocks: Tensor<4>) -> Result<Tensor<3>> {
        let [batch, num_blocks, frames, dim] = blocks.dims();
        if frames != self.config.block_frames || dim != self.config.latent_dim {
            return Err(Error::shape(
                vec![
                    batch,
                    num_blocks,
                    self.config.block_frames,
                    self.config.latent_dim,
                ],
                vec![batch, num_blocks, frames, dim],
            ));
        }
        if batch == 0 || num_blocks == 0 {
            return Err(Error::validation(
                "temporal prior requires positive batch and block counts",
            ));
        }
        let flat = blocks
            .reshape([batch * num_blocks, frames, dim])
            .swap_dims(1, 2);
        let conv = gelu(self.local_conv.forward_prevalidated(flat))
            .swap_dims(1, 2)
            .reshape([batch, num_blocks, frames * self.config.local_channels]);
        Ok(linear_3d(&self.block_in, conv))
    }

    fn split_heads(&self, x: Tensor<3>) -> Tensor<4> {
        let [batch, seq, ch] = x.dims();
        let head_dim = ch / self.config.heads;
        x.reshape([batch, seq, self.config.heads, head_dim])
            .swap_dims(1, 2)
    }

    fn merge_heads(&self, x: Tensor<4>) -> Tensor<3> {
        let [batch, heads, seq, head_dim] = x.dims();
        x.swap_dims(1, 2).reshape([batch, seq, heads * head_dim])
    }

    fn positive_age_slopes(&self) -> Tensor<4> {
        stable_softplus(self.raw_age_slope.val()).reshape([1, self.config.heads, 1, 1])
    }

    fn project_kv(&self, embed: Tensor<3>) -> KvRecord {
        let normed = self.kv_norm.forward(embed);
        KvRecord {
            key: self.split_heads(linear_3d(&self.to_k, normed.clone())),
            value: self.split_heads(linear_3d(&self.to_v, normed)),
        }
    }

    fn finish_block(&self, residual: Tensor<3>, attn_merged: Tensor<3>) -> Tensor<3> {
        let x = residual + linear_3d(&self.to_out, attn_merged);
        let ffn = linear_3d(
            &self.mlp_out,
            gelu(linear_3d(&self.mlp_in, self.mlp_norm.forward(x.clone()))),
        );
        x + ffn
    }

    pub(super) fn check_sequence_workload(
        &self,
        batch: usize,
        num_blocks: usize,
        samples: usize,
    ) -> Result<()> {
        self.config
            .validate_sequence_workload(batch, num_blocks, samples)
    }

    /// Parallel strictly-causal block context for training / evaluation.
    ///
    /// Position `n` observes ONLY committed blocks `max(0, n - K) .. n` (never
    /// block `n` itself). Output shape: `[batch, blocks, model_channels]`.
    pub fn forward_context(&self, blocks: Tensor<4>) -> Result<Tensor<3>> {
        let [batch, num_blocks, frames, dim] = blocks.dims();
        if batch == 0 || num_blocks == 0 {
            return Err(Error::validation(
                "temporal prior requires positive batch and block counts",
            ));
        }
        if frames != self.config.block_frames || dim != self.config.latent_dim {
            return Err(Error::shape(
                vec![
                    batch,
                    num_blocks,
                    self.config.block_frames,
                    self.config.latent_dim,
                ],
                vec![batch, num_blocks, frames, dim],
            ));
        }
        let device = self.device();
        if !same_execution_device(&blocks.device(), &device) {
            return Err(Error::validation(
                "temporal prior input blocks are on a different device than the model",
            ));
        }
        self.ensure_supported_model_dtype()?;
        if blocks.dtype() != self.dtype() {
            return Err(Error::validation(format!(
                "temporal prior input dtype {:?} does not match model dtype {:?}",
                blocks.dtype(),
                self.dtype()
            )));
        }
        require_full_precision_float("temporal prior input", blocks.dtype())?;
        let max_idx = device_max_int_index(&device);
        if num_blocks - 1 > max_idx {
            return Err(Error::validation(format!(
                "temporal prior sequence length ({num_blocks}) exceeds device integer index limit ({})",
                max_idx.saturating_add(1)
            )));
        }
        self.check_sequence_workload(batch, num_blocks, 1)?;
        let start = self.start_embed.val().repeat_dim(0, batch);
        let shifted = if num_blocks == 1 {
            start
        } else {
            let prefix = blocks.narrow(1, 0, num_blocks - 1);
            let encoded = self.encode_blocks(prefix)?;
            Tensor::cat(vec![start, encoded], 1)
        };
        let head_dim = self.config.model_channels / self.config.heads;
        let q = self.split_heads(linear_3d(
            &self.to_q,
            self.query_norm.forward(shifted.clone()),
        ));
        let kv_in = self.kv_norm.forward(shifted.clone());
        let k = self.split_heads(linear_3d(&self.to_k, kv_in.clone()));
        let v = self.split_heads(linear_3d(&self.to_v, kv_in));
        ensure_finite_cache_state(
            &shifted,
            &KvRecord {
                key: k.clone(),
                value: v.clone(),
            },
        )?;
        let scale = 1.0 / (head_dim as f32).sqrt();
        let raw_scores = q.matmul(k.swap_dims(2, 3)).mul_scalar(scale);
        let (age_data, excluded_data) =
            build_causal_window_bias(num_blocks, self.config.history_blocks);
        let age = Tensor::<4>::from_data(
            TensorData::new(age_data, [1, 1, num_blocks, num_blocks]),
            &device,
        );
        let excluded = Tensor::<4, Bool>::from_data(
            TensorData::new(excluded_data, [1, 1, num_blocks, num_blocks]),
            &device,
        );
        let scores =
            (raw_scores - self.positive_age_slopes() * age).mask_fill(excluded, f32::NEG_INFINITY);
        let attended = self.merge_heads(crate::index_safe_softmax(scores, 3).matmul(v));
        Ok(self.finish_block(shifted, attended))
    }

    /// Predict deterministic conditional block locations (`DeterministicHuber` head).
    pub fn forward_deterministic(&self, blocks: Tensor<4>) -> Result<Tensor<4>> {
        if !matches!(self.config.head, TemporalPriorHead::DeterministicHuber) {
            return Err(Error::validation(
                "forward_deterministic requires DeterministicHuber head",
            ));
        }
        let ctx = self.forward_context(blocks)?;
        Ok(self.decode_deterministic_from_context(ctx))
    }

    /// Predict diagonal Gaussian block parameters (`DiagonalGaussian` head).
    pub fn forward_gaussian(&self, blocks: Tensor<4>) -> Result<DiagonalGaussianPrediction> {
        if !matches!(self.config.head, TemporalPriorHead::DiagonalGaussian) {
            return Err(Error::validation(
                "forward_gaussian requires DiagonalGaussian head",
            ));
        }
        let ctx = self.forward_context(blocks)?;
        self.decode_gaussian_from_context(ctx)
    }

    /// Generate `M` independent stochastic block samples (`EnergyDistance` head).
    ///
    /// `noise` must have shape `[batch, samples, blocks, noise_dim]` on the same
    /// device as the model, with `1 <= samples <= MAX_PRIOR_ENERGY_SAMPLES`.
    pub fn forward_energy_samples(&self, blocks: Tensor<4>, noise: Tensor<4>) -> Result<Tensor<5>> {
        let TemporalPriorHead::EnergyDistance { noise_dim } = self.config.head else {
            return Err(Error::validation(
                "forward_energy_samples requires EnergyDistance head",
            ));
        };
        let [batch, num_blocks, _, _] = blocks.dims();
        let [n_batch, samples, n_blocks, n_dim] = noise.dims();
        if n_batch != batch || n_blocks != num_blocks || n_dim != noise_dim || samples == 0 {
            return Err(Error::shape(
                vec![batch, samples.max(1), num_blocks, noise_dim],
                vec![n_batch, samples, n_blocks, n_dim],
            ));
        }
        if samples > MAX_PRIOR_ENERGY_SAMPLES {
            return Err(Error::validation(format!(
                "energy sample count ({samples}) exceeds ceiling {MAX_PRIOR_ENERGY_SAMPLES}"
            )));
        }
        if !same_execution_device(&noise.device(), &self.device()) {
            return Err(Error::validation(
                "temporal prior energy noise is on a different device than the model",
            ));
        }
        if noise.dtype() != self.dtype() {
            return Err(Error::validation(format!(
                "temporal prior energy noise dtype {:?} does not match model dtype {:?}",
                noise.dtype(),
                self.dtype()
            )));
        }
        self.check_sequence_workload(batch, num_blocks, samples)?;
        let ctx = self.forward_context(blocks)?;
        Ok(self.decode_energy_from_context(ctx, noise))
    }

    fn decode_deterministic_from_context(&self, ctx: Tensor<3>) -> Tensor<4> {
        let [batch, seq, _] = ctx.dims();
        let h = self.head_norm.forward(ctx);
        let out = linear_3d(&self.head_out, gelu(linear_3d(&self.head_in, h)));
        out.reshape([batch, seq, self.config.block_frames, self.config.latent_dim])
    }

    fn decode_gaussian_from_context(&self, ctx: Tensor<3>) -> Result<DiagonalGaussianPrediction> {
        let [batch, seq, _] = ctx.dims();
        let block_elems = self.config.block_frames * self.config.latent_dim;
        let h = self.head_norm.forward(ctx);
        let raw = linear_3d(&self.head_out, gelu(linear_3d(&self.head_in, h)));
        ensure_finite_tensor("temporal prior gaussian head projection", &raw)?;
        let mean = raw.clone().narrow(2, 0, block_elems).reshape([
            batch,
            seq,
            self.config.block_frames,
            self.config.latent_dim,
        ]);
        let log_std = raw
            .narrow(2, block_elems, block_elems)
            .clamp(MIN_PRIOR_LOG_STD, MAX_PRIOR_LOG_STD)
            .reshape([batch, seq, self.config.block_frames, self.config.latent_dim]);
        Ok(DiagonalGaussianPrediction { mean, log_std })
    }

    fn decode_energy_from_context(&self, ctx: Tensor<3>, noise: Tensor<4>) -> Tensor<5> {
        let [batch, samples, seq, noise_dim] = noise.dims();
        let h = self
            .head_norm
            .forward(ctx)
            .unsqueeze_dim::<4>(1)
            .repeat_dim(1, samples);
        let joined = Tensor::cat(vec![h, noise], 3).reshape([
            batch * samples,
            seq,
            self.config.model_channels + noise_dim,
        ]);
        let out = linear_3d(&self.head_out, gelu(linear_3d(&self.head_in, joined)));
        out.reshape([
            batch,
            samples,
            seq,
            self.config.block_frames,
            self.config.latent_dim,
        ])
    }

    fn streaming_context(&self, session: &TemporalPriorSession<'_>) -> Tensor<3> {
        let device = self.device();
        let head_dim = self.config.model_channels / self.config.heads;
        let current = session.current_embed.clone().detach();
        let q = self.split_heads(linear_3d(
            &self.to_q,
            self.query_norm.forward(current.clone()),
        ));
        let keys: Vec<Tensor<4>> = session
            .memory
            .iter()
            .map(|r| r.key.clone().detach())
            .collect();
        let values: Vec<Tensor<4>> = session
            .memory
            .iter()
            .map(|r| r.value.clone().detach())
            .collect();
        let len = keys.len();
        let k = Tensor::cat(keys, 2);
        let v = Tensor::cat(values, 2);
        let scale = 1.0 / (head_dim as f32).sqrt();
        let ages: Vec<f32> = (0..len).map(|idx| (len - 1 - idx) as f32).collect();
        let age = Tensor::<4>::from_data(TensorData::new(ages, [1, 1, 1, len]), &device);
        let scores =
            q.matmul(k.swap_dims(2, 3)).mul_scalar(scale) - self.positive_age_slopes() * age;
        let attended = self.merge_heads(crate::index_safe_softmax(scores, 3).matmul(v));
        self.finish_block(current, attended).detach()
    }

    pub(super) fn ingest_committed_block_inner(
        &self,
        session: &mut TemporalPriorSession<'_>,
        block: &AcceptedBlock,
    ) -> Result<()> {
        helena::time::require_same_clock(session.time_base, block.time_base())?;
        if block.block_index() != session.committed_blocks {
            return Err(Error::validation(format!(
                "prefix block index {} does not match expected {}",
                block.block_index(),
                session.committed_blocks
            )));
        }
        if block.frames() != self.config.block_frames
            || block.latent_dim() != self.config.latent_dim
        {
            return Err(Error::shape(
                vec![self.config.block_frames, self.config.latent_dim],
                vec![block.frames(), block.latent_dim()],
            ));
        }
        if let Some(bound) = self.config.max_abs_latent
            && block.values().iter().any(|v| v.abs() > bound)
        {
            return Err(Error::validation(format!(
                "prefix block {} exceeds session max_abs_latent bound {bound}",
                block.block_index()
            )));
        }
        self.ensure_streaming_f32_dtype()?;
        let device = self.device();
        let tensor = Tensor::<4>::from_data(
            TensorData::new(
                block.values().to_vec(),
                [1, 1, self.config.block_frames, self.config.latent_dim],
            ),
            &device,
        );
        let embed = self.encode_blocks(tensor)?.detach();
        let record = self.project_kv(embed.clone());
        session.push_committed_embed(embed, record)
    }

    pub(super) fn propose_next_block_inner<'s, 'p>(
        &'p self,
        session: &'s mut TemporalPriorSession<'p>,
    ) -> Result<PriorProposal<'s, 'p>> {
        self.ensure_streaming_f32_dtype()?;
        let device = self.device();
        let ctx = self.streaming_context(session);
        let mut staged_rng = session.rng.clone();
        let block_elems = self.config.block_frames * self.config.latent_dim;
        let pred_tensor: Tensor<4> = match self.config.head {
            TemporalPriorHead::DeterministicHuber => {
                self.decode_deterministic_from_context(ctx).detach()
            }
            TemporalPriorHead::DiagonalGaussian => {
                let pred = self.decode_gaussian_from_context(ctx)?;
                let eps_vals = staged_rng.draw_standard_normal(block_elems)?;
                let eps = Tensor::<4>::from_data(
                    TensorData::new(
                        eps_vals,
                        [1, 1, self.config.block_frames, self.config.latent_dim],
                    ),
                    &device,
                );
                (pred.mean + pred.log_std.exp() * eps).detach()
            }
            TemporalPriorHead::EnergyDistance { noise_dim } => {
                let z_vals = staged_rng.draw_standard_normal(noise_dim)?;
                let z =
                    Tensor::<4>::from_data(TensorData::new(z_vals, [1, 1, 1, noise_dim]), &device);
                self.decode_energy_from_context(ctx, z)
                    .reshape([1, 1, self.config.block_frames, self.config.latent_dim])
                    .detach()
            }
        };
        let values = pred_tensor
            .clone()
            .try_into_data()
            .map_err(|e| Error::validation(format!("prior proposal readback failed: {e}")))?
            .try_to_vec::<f32>()
            .map_err(|e| Error::validation(format!("prior proposal conversion failed: {e}")))?;
        let staged_embed = self.encode_blocks(pred_tensor)?.detach();
        let staged_record = self.project_kv(staged_embed.clone());
        let proposed = ProposedBlock::new(
            session.time_base,
            session.committed_blocks,
            self.config.block_frames,
            self.config.latent_dim,
            values,
            self.config.max_abs_latent,
        );
        Ok(PriorProposal::new(
            session,
            proposed,
            staged_embed,
            KvRecord {
                key: staged_record.key.detach(),
                value: staged_record.value.detach(),
            },
            staged_rng,
        ))
    }
}

struct CheckParamShapes {
    expected: Vec<Vec<usize>>,
    index: usize,
    error: Option<Error>,
}

impl ModuleVisitor for CheckParamShapes {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        if self.error.is_some() {
            return;
        }
        let actual: Vec<usize> = param.val().dims().to_vec();
        match self.expected.get(self.index) {
            Some(exp) if exp == &actual => self.index += 1,
            Some(exp) => {
                self.error = Some(Error::shape(exp.clone(), actual));
            }
            None => {
                self.error = Some(Error::Checkpoint(format!(
                    "temporal prior has unexpected extra parameter at index {}",
                    self.index
                )));
            }
        }
    }
}

struct MaterializeParams;

impl ModuleVisitor for MaterializeParams {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        let _ = param.val();
    }
}

/// Flatten `[batch, seq, in]` to 2D `[batch * seq, in]` before `Linear::forward`
/// so Burn's matmul backward computes `[in, out]` weight gradients directly
/// instead of materializing a `[batch, in, out]` temporary.
fn linear_3d(linear: &Linear, x: Tensor<3>) -> Tensor<3> {
    let [batch, seq, in_w] = x.dims();
    let out = linear.forward(x.reshape([batch * seq, in_w]));
    let [_, out_w] = out.dims();
    out.reshape([batch, seq, out_w])
}

/// Overflow-safe `softplus(x) = ln(1 + exp(x))` with exact interior derivative
/// `sigmoid(x)` at `x = 0` (`0.5`), strictly positive values down to small
/// negative inputs (`x = -20` in F32), and finite values/gradients for extreme `|x|`.
pub(super) fn stable_softplus<const D: usize>(x: Tensor<D>) -> Tensor<D> {
    let non_neg = x.clone().greater_equal_elem(0.0);
    let very_neg = x.clone().lower_elem(-8.0);
    // Clamping outside the branch thresholds keeps boundary points strictly
    // inside each clamp so autodiff gradients remain exact with zero exp overflow.
    let pos_x = x.clone().clamp_min(-1.0);
    let mid_x = x.clone().clamp(-9.0, 1.0);
    let small_x = x.clamp_max(-7.0);
    let pos_branch = pos_x.clone() + (pos_x.neg().exp() + 1.0).log();
    let mid_branch = (mid_x.exp() + 1.0).log();
    let u = small_x.exp();
    let small_branch = u.clone() - u.clone() * u * 0.5;
    let neg_branch = mid_branch.mask_where(very_neg, small_branch);
    neg_branch.mask_where(non_neg, pos_branch)
}

/// Construct a 1-element scalar tensor holding `c` exact to full `f64` precision
/// even when the backend's default float element is `f32` and the tensor dtype is `F64`.
fn scalar_f64(c: f64, dev: &Device, dt: burn::tensor::DType) -> Tensor<1> {
    let hi = c as f32;
    let r1 = c - f64::from(hi);
    let mid = r1 as f32;
    let lo = (r1 - f64::from(mid)) as f32;
    Tensor::<1>::zeros([1], dev)
        .cast(dt)
        .add_scalar(hi)
        .add_scalar(mid)
        .add_scalar(lo)
}

pub(super) fn check_loss_workload(label: &str, dims: &[usize]) -> Result<usize> {
    let elems = checked_prod(dims)?;
    if elems > MAX_PRIOR_WORKLOAD_ELEMENTS {
        return Err(Error::validation(format!(
            "{label} workspace ({elems} elements) exceeds ceiling {MAX_PRIOR_WORKLOAD_ELEMENTS}"
        )));
    }
    Ok(elems)
}

fn ensure_finite_tensor<const D: usize>(context: &'static str, tensor: &Tensor<D>) -> Result<()> {
    // Float counts avoid overflowing the device's narrow integer dtype in `bool_all`.
    let bad = tensor
        .clone()
        .detach()
        .is_finite()
        .bool_not()
        .float()
        .sum()
        .try_into_scalar::<f64>()
        .map_err(|e| Error::validation(format!("{context} finiteness check failed: {e}")))?;
    if bad != 0.0 {
        return Err(Error::NonFinite { context });
    }
    Ok(())
}

fn ensure_bounded_loss_tensor<const D: usize>(
    context: &'static str,
    tensor: &Tensor<D>,
    max_abs: f32,
) -> Result<()> {
    let detached = tensor.clone().detach();
    let non_finite = detached.clone().is_finite().bool_not().float().sum();
    let out_of_bound = detached
        .abs()
        .lower_equal_elem(max_abs)
        .bool_not()
        .float()
        .sum();
    let counts = Tensor::cat(vec![non_finite, out_of_bound], 0)
        .try_into_vec_as::<f64>()
        .map_err(|e| Error::validation(format!("{context} bound check readback failed: {e}")))?;
    if counts.first().copied().unwrap_or(1.0) != 0.0 {
        return Err(Error::NonFinite { context });
    }
    if counts.get(1).copied().unwrap_or(1.0) != 0.0 {
        return Err(Error::validation(format!(
            "{context} contains magnitude exceeding {max_abs}"
        )));
    }
    Ok(())
}

fn ensure_bounded_loss_range<const D: usize>(
    context: &'static str,
    tensor: &Tensor<D>,
    min_val: f32,
    max_val: f32,
) -> Result<()> {
    let detached = tensor.clone().detach();
    let non_finite = detached.clone().is_finite().bool_not().float().sum();
    let below = detached
        .clone()
        .greater_equal_elem(min_val)
        .bool_not()
        .float()
        .sum();
    let above = detached.lower_equal_elem(max_val).bool_not().float().sum();
    let counts = Tensor::cat(vec![non_finite, below, above], 0)
        .try_into_vec_as::<f64>()
        .map_err(|e| Error::validation(format!("{context} range check readback failed: {e}")))?;
    if counts.first().copied().unwrap_or(1.0) != 0.0 {
        return Err(Error::NonFinite { context });
    }
    if counts.get(1).copied().unwrap_or(1.0) != 0.0 || counts.get(2).copied().unwrap_or(1.0) != 0.0
    {
        return Err(Error::validation(format!(
            "{context} contains scalar outside [{min_val}, {max_val}]"
        )));
    }
    Ok(())
}

fn checked_prod(dims: &[usize]) -> Result<usize> {
    dims.iter().try_fold(1usize, |acc, &d| {
        acc.checked_mul(d)
            .ok_or_else(|| Error::validation("temporal prior workload element count overflow"))
    })
}

pub(super) fn require_full_precision_float(label: &str, dtype: burn::tensor::DType) -> Result<()> {
    match dtype {
        burn::tensor::DType::F32 | burn::tensor::DType::F64 => Ok(()),
        other => Err(Error::validation(format!(
            "{label} requires at least F32 precision, got {other:?}"
        ))),
    }
}

fn build_causal_window_bias(seq_len: usize, history_blocks: usize) -> (Vec<f32>, Vec<bool>) {
    let mut ages = vec![0.0f32; seq_len * seq_len];
    let mut excluded = vec![true; seq_len * seq_len];
    for i in 0..seq_len {
        let start = i.saturating_sub(history_blocks.saturating_sub(1));
        for j in start..=i {
            let idx = i * seq_len + j;
            ages[idx] = (i - j) as f32;
            excluded[idx] = false;
        }
    }
    (ages, excluded)
}

/// Smooth Huber loss for the deterministic conditional-location diagnostic head.
pub fn temporal_prior_huber_loss(
    prediction: Tensor<4>,
    target: Tensor<4>,
    delta: f32,
) -> Result<Tensor<1>> {
    if !delta.is_finite() || delta <= 0.0 {
        return Err(Error::validation(format!(
            "Huber delta ({delta}) must be finite and positive"
        )));
    }
    if prediction.dims() != target.dims() {
        return Err(Error::shape(
            target.dims().to_vec(),
            prediction.dims().to_vec(),
        ));
    }
    if prediction.dims().contains(&0) {
        return Err(Error::validation(
            "temporal prior Huber loss requires non-empty tensors",
        ));
    }
    if !same_execution_device(&prediction.device(), &target.device()) {
        return Err(Error::validation(
            "temporal prior Huber loss prediction and target are on different devices",
        ));
    }
    if prediction.dtype() != target.dtype() {
        return Err(Error::validation(format!(
            "temporal prior Huber loss dtype mismatch: prediction {:?} vs target {:?}",
            prediction.dtype(),
            target.dtype()
        )));
    }
    require_full_precision_float("temporal prior Huber loss", target.dtype())?;
    check_loss_workload("temporal prior Huber loss", &target.dims())?;
    ensure_bounded_loss_tensor(
        "temporal prior Huber prediction",
        &prediction,
        MAX_PRIOR_LOSS_INPUT_ABS,
    )?;
    ensure_bounded_loss_tensor(
        "temporal prior Huber target",
        &target,
        MAX_PRIOR_LOSS_INPUT_ABS,
    )?;
    let abs_err = (prediction - target).abs();
    // Detaching `q = min(|r|, delta)` makes `q * (|r| - 0.5 * q)` exact in both
    // regions with analytical derivative `q` (no `q - delta` gradient cancellation
    // when `delta >> |r|`); reducing after multiplying preserves tiny subnormal `delta`.
    let q = abs_err.clone().clamp_max(delta).detach();
    Ok((q.clone() * (abs_err - q.mul_scalar(0.5))).mean())
}

/// Exact diagonal Gaussian negative log-likelihood (nats per scalar).
pub fn temporal_prior_gaussian_nll(
    prediction: &DiagonalGaussianPrediction,
    target: Tensor<4>,
) -> Result<Tensor<1>> {
    if prediction.mean.dims() != target.dims() {
        return Err(Error::shape(
            target.dims().to_vec(),
            prediction.mean.dims().to_vec(),
        ));
    }
    if prediction.log_std.dims() != target.dims() {
        return Err(Error::shape(
            target.dims().to_vec(),
            prediction.log_std.dims().to_vec(),
        ));
    }
    if target.dims().contains(&0) {
        return Err(Error::validation(
            "temporal prior Gaussian NLL requires non-empty tensors",
        ));
    }
    let dev = target.device();
    if !same_execution_device(&prediction.mean.device(), &dev)
        || !same_execution_device(&prediction.log_std.device(), &dev)
    {
        return Err(Error::validation(
            "temporal prior Gaussian NLL inputs are on different devices",
        ));
    }
    let dt = target.dtype();
    if prediction.mean.dtype() != dt || prediction.log_std.dtype() != dt {
        return Err(Error::validation(format!(
            "temporal prior Gaussian NLL dtype mismatch: mean {:?}, log_std {:?}, target {:?}",
            prediction.mean.dtype(),
            prediction.log_std.dtype(),
            dt
        )));
    }
    require_full_precision_float("temporal prior Gaussian NLL", dt)?;
    check_loss_workload("temporal prior Gaussian NLL", &target.dims())?;
    ensure_bounded_loss_tensor(
        "temporal prior Gaussian NLL mean",
        &prediction.mean,
        MAX_PRIOR_LOSS_INPUT_ABS,
    )?;
    ensure_bounded_loss_range(
        "temporal prior Gaussian NLL log_std",
        &prediction.log_std,
        MIN_PRIOR_LOG_STD,
        MAX_PRIOR_LOG_STD,
    )?;
    ensure_bounded_loss_tensor(
        "temporal prior Gaussian NLL target",
        &target,
        MAX_PRIOR_LOSS_INPUT_ABS,
    )?;
    let diff = target - prediction.mean.clone();
    // Pre-scale `diff` by detached `exp(-log_std)` and carry the `log_std` gradient
    // through `exp(-(log_std - detach(log_std)))` so backward computes `z * z` instead
    // of the unscaled `z * diff` intermediate. Reduce with `.mean()` and add the
    // Gaussian constant in the input tensor's native precision (`F32` or `F64`).
    let inv_std_det = prediction.log_std.clone().neg().exp().detach();
    let delta_log_std = prediction.log_std.clone() - prediction.log_std.clone().detach();
    let z = (diff * inv_std_det) * delta_log_std.neg().exp();
    let quad = z.clone().mul_scalar(0.5) * z;
    let half_ln_2pi = 0.5 * (2.0 * std::f64::consts::PI).ln();
    Ok((quad + prediction.log_std.clone()).mean() + scalar_f64(half_ln_2pi, &dev, dt))
}

/// Strictly proper multi-sample Energy Distance using the Micchelli multiquadric
/// strictly conditionally negative definite kernel `d_eps(u, v) = sqrt(||u - v||^2 + eps^2)`.
///
/// For `2 <= M <= MAX_PRIOR_ENERGY_SAMPLES` independent generated samples `x_1..x_M`
/// and target `y`, `S_eps = (1/M) sum_i d_eps(x_i, y) - (1/(2 M (M - 1))) sum_{i!=j}
/// d_eps(x_i, x_j) - eps/2`. Smooth everywhere with finite gradients at `x_i = x_j`
/// and exact zero at `x_i = y`.
pub fn temporal_prior_energy_distance(samples: Tensor<5>, target: Tensor<4>) -> Result<Tensor<1>> {
    let [batch, m, blocks, frames, dim] = samples.dims();
    if !(2..=MAX_PRIOR_ENERGY_SAMPLES).contains(&m) {
        return Err(Error::validation(format!(
            "energy distance sample count ({m}) must be in 2..={MAX_PRIOR_ENERGY_SAMPLES}"
        )));
    }
    if target.dims() != [batch, blocks, frames, dim] {
        return Err(Error::shape(
            vec![batch, blocks, frames, dim],
            target.dims().to_vec(),
        ));
    }
    if batch == 0 || blocks == 0 || frames == 0 || dim == 0 {
        return Err(Error::validation(
            "temporal prior energy distance requires non-empty tensors",
        ));
    }
    if !same_execution_device(&samples.device(), &target.device()) {
        return Err(Error::validation(
            "temporal prior energy distance samples and target are on different devices",
        ));
    }
    if samples.dtype() != target.dtype() {
        return Err(Error::validation(format!(
            "temporal prior energy distance dtype mismatch: samples {:?} vs target {:?}",
            samples.dtype(),
            target.dtype()
        )));
    }
    require_full_precision_float("temporal prior energy distance", target.dtype())?;
    check_loss_workload(
        "energy distance pairwise",
        &[batch, blocks, m, m, frames, dim],
    )?;
    ensure_bounded_loss_tensor(
        "temporal prior energy distance samples",
        &samples,
        MAX_PRIOR_LOSS_INPUT_ABS,
    )?;
    ensure_bounded_loss_tensor(
        "temporal prior energy distance target",
        &target,
        MAX_PRIOR_LOSS_INPUT_ABS,
    )?;
    let bn = batch * blocks;
    let d = frames * dim;
    let eps = ENERGY_DISTANCE_EPS;
    let eps64 = f64::from(eps);
    let dt = target.dtype();
    let dev = target.device();
    let eps_sq_t = scalar_f64(eps64 * eps64, &dev, dt);
    let s = samples.swap_dims(1, 2).reshape([bn, m, d]);
    let y = target.reshape([bn, 1, d]);
    let diff_y = s.clone() - y;
    let sq_y = diff_y.clone().powf_scalar(2.0).sum_dim(2);
    let d_y = (sq_y.clone() + eps_sq_t.clone().reshape([1, 1, 1])).sqrt();

    let s_i = s.clone().unsqueeze_dim::<4>(2);
    let s_j = s.unsqueeze_dim::<4>(1);
    let sq_ij = (s_j - s_i).powf_scalar(2.0).sum_dim(3);
    let d_ij = (sq_ij.clone() + eps_sq_t.clone().reshape([1, 1, 1, 1])).sqrt();

    // Exact centered triangle slack `d(x_i, y) + d(x_j, y) - d(x_i, x_j) - eps`:
    // factoring `d_k - eps = ||v_k||^2 / (d_k + eps)` into the numerator keeps
    // mixed-magnitude and nearly-opposite pairs cancellation-free while making
    // coincident inputs (`x_i = x_j = y`) evaluate to bit-exact `0.0` in F32 & F64.
    let ex_y = sq_y / (d_y.clone() + eps);
    let ex_ij = sq_ij / (d_ij.clone() + eps);
    let hat = diff_y / d_y.clone();
    let hat_sum_sq = (hat.clone().unsqueeze_dim::<4>(2) + hat.unsqueeze_dim::<4>(1))
        .powf_scalar(2.0)
        .sum_dim(3);
    let d_yi = d_y.clone().unsqueeze_dim::<4>(2);
    let d_yj = d_y.unsqueeze_dim::<4>(1);
    let ex_i = ex_y.clone().unsqueeze_dim::<4>(2);
    let ex_j = ex_y.unsqueeze_dim::<4>(1);
    let diff_d = d_yi.clone() - d_yj.clone();
    let num = (d_yi.clone() * d_yj.clone()) * hat_sum_sq
        + eps_sq_t.reshape([1, 1, 1, 1])
            * (diff_d.powf_scalar(2.0) / (d_yi.clone() * d_yj.clone()))
        - (ex_i + ex_j + ex_ij).mul_scalar(eps);
    let slack = num / (d_yi + d_yj + d_ij);
    let diag_data: Vec<bool> = (0..(m * m)).map(|idx| idx / m == idx % m).collect();
    let diag = Tensor::<4, Bool>::from_data(TensorData::new(diag_data, [1, m, m, 1]), &dev);
    let denom = (2 * m * (m - 1)) as f32;
    Ok(slack
        .mask_fill(diag, 0.0)
        .sum_dim(2)
        .sum_dim(1)
        .div_scalar(denom)
        .mean())
}

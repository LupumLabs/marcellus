use burn::optim::GradientsParams;
use burn::tensor::{Tensor, TensorData};

use helena::{Error, Result};
use helena_model::VaeLatentSpread;

use crate::trainer::{SynchronizedTrainStep, TrainStep, TrainStepMetrics, synchronize_backend};

use super::super::batch::WaveformBatch;
use super::super::metrics::*;
use super::super::objective::VaeLoss;
use super::super::reconstruction::FineDetailReconstruction;
use super::super::smoothness::{DecodedInterpolation, InterpolationConsistency};
use super::super::step_metrics::{TensorSummary, WaveformSampleStats, gradient_l2_norm};
use super::VaeTrainer;

impl TrainStep for VaeTrainer {
    type Batch = WaveformBatch;

    fn train_step(&mut self, batch: &WaveformBatch) -> Result<TrainStepMetrics> {
        let channels = batch.channels() as usize;
        if channels != self.input_channels {
            return Err(Error::validation(format!(
                "VAE training clip has {channels} channel(s), but the encoder expects {}",
                self.input_channels
            )));
        }
        let len = batch.frames();
        // Reject before encoder execution when any objective cannot frame this clip.
        if len < self.min_signal_len {
            return Err(Error::validation(format!(
                "VAE training clip length {len} is shorter than the active objectives' \
                 minimum signal length {}; it cannot be framed",
                self.min_signal_len
            )));
        }
        // A reconstruction regains the input length only for a stride-aligned clip; an
        // off-grid length would leave the reconstruction and target shapes disagreeing.
        if !len.is_multiple_of(self.total_stride) {
            return Err(Error::validation(format!(
                "VAE training clip length {len} must be a multiple of the encoder total \
                 stride {} so the reconstruction regains the input length",
                self.total_stride
            )));
        }
        if let Some(spread) = self.objective.latent_spread() {
            let observations = len / self.total_stride;
            if observations < 2 {
                return Err(Error::validation(format!(
                    "latent_spread needs at least two latent observations per training clip; \
                     clip length {len} with encoder stride {} yields one",
                    self.total_stride
                )));
            }
            spread.validate_covariance_workload(self.config.encoder.latent_dim, observations)?;
        }
        // Finiteness is a `WaveformBatch` gate at construction, but the samples are `f32`
        // the caller assembled, so a re-scan here keeps the fail-closed guarantee explicit.
        if let Some(pos) = batch.samples().iter().position(|x| !x.is_finite()) {
            return Err(Error::validation(format!(
                "VAE training clip contains a non-finite sample at index {pos}"
            )));
        }
        let input_stats = WaveformSampleStats::from_samples(batch.samples());

        let channel_major = batch.channel_major_samples();
        let input = Tensor::<3>::from_data(
            TensorData::new(channel_major.clone(), [1, channels, len]),
            &self.device,
        );
        let target = Tensor::<3>::from_data(
            TensorData::new(channel_major, [1, channels, len]),
            &self.device,
        );

        // Forward the encoder, then draw the reparameterization epsilon from the owned
        // host RNG (A9): `z = mu + exp(0.5 * logvar) * epsilon`, with epsilon uploaded via
        // TensorData. Fixed draw order: reparam epsilon first, then the smoothness probe
        // direction when enabled, so a seeded run replays exactly.
        let mut posterior = self.params.get().encoder().forward(input)?;
        if let Some(clamp) = self.logvar_clamp {
            posterior.logvar = posterior.logvar.clamp(clamp.min(), clamp.max());
        }
        let z = {
            let eps = self.host_normal_like(&posterior.mean);
            let std = posterior.logvar.clone().mul_scalar(0.5).exp();
            posterior.mean.clone() + std.mul(eps)
        };
        let decoder_conditioning = self.decoder_conditioning(batch, z.dims()[2])?;
        let decoder_input = self
            .config
            .decoder_input(z.clone(), decoder_conditioning.clone())?;
        let (decoder_output, fine_detail_without_latent_skip) = if self
            .objective
            .requires_latent_skip_ablation()
        {
            let output = self
                .params
                .get()
                .decoder()
                .forward_with_latent_skip_ablation_input(decoder_input)?;
            let without_skip = output
                    .render_fine_detail_without_latent_skip(&self.synth)?
                    .ok_or_else(|| {
                        Error::validation(
                            "enabled fine_detail_loss latent-skip correction requires a decoder latent-skip fine_detail head",
                        )
                    })?;
            (output.into_output(), Some(without_skip))
        } else {
            (
                self.params.get().decoder().forward_input(decoder_input)?,
                None,
            )
        };
        let fine_detail = self
            .objective
            .requires_fine_detail()
            .then(|| {
                let predicted =
                    decoder_output
                        .render_fine_detail(&self.synth)?
                        .ok_or_else(|| {
                            Error::validation(
                                "enabled fine_detail_loss requires a decoder fine_detail output",
                            )
                        })?;
                let carrier = decoder_output.render_carrier(&self.synth)?.detach();
                let reconstruction =
                    FineDetailReconstruction::new(predicted, target.clone() - carrier)?;
                match fine_detail_without_latent_skip {
                    Some(without_skip) => reconstruction.with_latent_skip_ablation(without_skip),
                    None => Ok(reconstruction),
                }
            })
            .transpose()?;
        let reconstruction = decoder_output.into_waveform(&self.synth)?;
        let beta = self.beta_for_next_step();
        let mut loss = self.objective.forward_with_beta(
            reconstruction,
            fine_detail,
            target,
            &posterior,
            beta,
        )?;

        // Interpolation-consistency (SYNTH-6): probe a short latent step and pull the
        // decoder toward a smooth traversal. The anchor is detached, so the penalty's
        // gradient reaches only the decoder, never the encoder. Draw order stays fixed:
        // reparam epsilon first, smoothness direction second.
        if let Some(scale) = self
            .smoothness
            .as_ref()
            .map(InterpolationConsistency::perturbation)
        {
            let z0 = z.detach();
            let delta = self.host_normal_like(&z0);
            let smoothness = self
                .smoothness
                .as_ref()
                .expect("smoothness present in this arm");
            let decoder = self.params.get().decoder();
            let point_batch = z0.dims()[0];
            let latents = Tensor::cat(
                vec![
                    z0.clone(),
                    z0.clone() + delta.clone().mul_scalar(scale * 0.5),
                    z0 + delta.mul_scalar(scale),
                ],
                0,
            );
            let conditioning = decoder_conditioning
                .map(|features| Tensor::cat(vec![features.clone(), features.clone(), features], 0));
            let waveforms = decoder
                .forward_input(self.config.decoder_input(latents, conditioning)?)?
                .into_waveform(&self.synth)?;
            let penalty =
                smoothness.forward_decoded(DecodedInterpolation::new(waveforms, point_batch)?)?;
            loss.terms.push(crate::objective::LossTerm::new(
                SMOOTHNESS_LOSS,
                1.0,
                penalty,
            ));
            loss.total = loss.terms.total()?;
        }

        let VaeLoss { terms, total, .. } = loss;
        let loss_value = total
            .clone()
            .try_into_scalar::<f32>()
            .map_err(|e| Error::validation(format!("VAE loss readback failed: {e}")))?;
        let completed_steps = self.steps_completed.saturating_add(1);
        let (next_loss_ema, loss_spike) = Self::next_loss_ema(self.loss_ema, loss_value);
        let diagnostic_decision = self.diagnostics.decide(completed_steps, loss_spike);
        // Objective-component scalars flow through the term algebra's `scalars()` map:
        // one place, every registered term, instead of hand-written inserts.
        let component_scalars = diagnostic_decision
            .objective_components
            .then(|| terms.scalars())
            .transpose()?;
        let posterior_mean = diagnostic_decision
            .posterior_stats
            .then(|| TensorSummary::from_tensor(&posterior.mean));
        let posterior_logvar = diagnostic_decision
            .posterior_stats
            .then(|| TensorSummary::from_tensor(&posterior.logvar));
        let mut metrics = TrainStepMetrics::new(loss_value)?;
        if diagnostic_decision.any() {
            metrics.force_record_sample();
        }
        let learning_rate = self.learning_rate_for_next_step();
        if let Some(scalars) = component_scalars {
            for (name, value) in scalars {
                metrics.insert_scalar(name, value)?;
            }
            // Effective beta and learning rate ride with objective components as exact f64,
            // not through an f32 term value that would round them.
            metrics.insert_scalar(BETA, beta)?;
            metrics.insert_scalar(LEARNING_RATE, learning_rate)?;
        }
        input_stats.record(&mut metrics)?;
        if let Some(summary) = posterior_mean {
            summary.record(&mut metrics, MU_MIN, MU_MAX, MU_MEAN)?;
        }
        if let Some(summary) = posterior_logvar {
            summary.record(&mut metrics, LOGVAR_MIN, LOGVAR_MAX, LOGVAR_MEAN)?;
        }
        let mut raw_grads = total.backward();
        if diagnostic_decision.gradient_l2_norm {
            let norm = gradient_l2_norm(&raw_grads, self.params.get())?;
            metrics.insert_scalar(GRADIENT_L2_NORM, norm)?;
        } else if self.logvar_clamp.is_some()
            || !self.lr_schedule.is_constant()
            || self
                .objective
                .latent_spread()
                .and_then(VaeLatentSpread::covariance_weight)
                .is_some()
        {
            crate::trainer::ensure_gradients_finite(&raw_grads, self.params.get(), "VAE")?;
        }
        if learning_rate > 0.0 {
            let grads = GradientsParams::from_module(&mut raw_grads, self.params.get());
            let optimizer = &mut self.optimizer;
            self.params
                .step(|params| optimizer.step(learning_rate, params, grads));
        }
        self.steps_completed = self.steps_completed.saturating_add(1);
        self.loss_ema = next_loss_ema;
        Ok(metrics)
    }
}

impl SynchronizedTrainStep for VaeTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

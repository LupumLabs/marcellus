use burn::module::{Initializer, Param};
use burn::nn::{Linear, LinearConfig};
use burn::prelude::*;
use burn::tensor::activation::{gelu, tanh};
use helena::{Error, Result};
use helena_dsp::{HAAR_BANDS, HaarNormalization};

use super::{
    CODE_FRAMES_PER_TOKEN, CodeIdentity, HaarMacroFactorizedPhysicalPrediction,
    HaarMacroInnovation, HaarMacroPredictedStochasticPhysicalToken, HaarMacroPriorConfig,
    HaarMacroPriorPrediction, HaarMacroPriorSourceIdentity, HaarMacroPriorState,
    HaarMacroPriorTopology, HaarMacroStochasticPhysicalSupport, LOCAL_INNOVATION_CHANNELS,
    LOCAL_INNOVATION_KERNEL, LOCATION_MLP_CHANNELS, MAX_LOG_SCALE, MIN_LOG_SCALE, MODEL_CHANNELS,
    STOCHASTIC_INNOVATION_VALUES, joint_code_channels, repack_physical,
};
use crate::causal::{CausalConv1d, CausalConv1dConfig};
use crate::detail::probe::unpack_band_blocks;
use crate::detail::{
    HaarMacroPhysicalPrediction, HaarPhysicalGainBounds, HaarPhysicalGainSet,
    HaarPhysicalShapeLogits,
};

impl HaarMacroPriorConfig {
    pub(super) fn init(
        self,
        source_identity: HaarMacroPriorSourceIdentity,
        normalization: &HaarNormalization,
        device: &Device,
    ) -> Result<HaarMacroPrior> {
        let token_values = joint_code_channels() * CODE_FRAMES_PER_TOKEN;
        if let Some(support) = self.stochastic_physical_support() {
            validate_stochastic_physical_normalization(normalization, support)?;
        }
        let physical_gain_bounds = (self.topology
            == HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1)
            .then(|| HaarPhysicalGainBounds::from_normalization(normalization))
            .transpose()?;
        // Gaussian v1 assigns the first seeded initialization to location.
        let location = LinearConfig::new(MODEL_CHANNELS, token_values).init(device);
        let raw_log_scale = LinearConfig::new(MODEL_CHANNELS, token_values).init(device);
        // `None` contributes no keyed weights, preserving legacy checkpoint coverage.
        let (location, location_mlp) = match self.topology {
            HaarMacroPriorTopology::Gaussian64V1
            | HaarMacroPriorTopology::DeterministicLocation64V1 => (location, None),
            HaarMacroPriorTopology::DeterministicLocationMlp256V1
            | HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1 => (
                location.no_grad(),
                Some(HaarMacroLocationMlp {
                    hidden: LinearConfig::new(MODEL_CHANNELS, LOCATION_MLP_CHANNELS).init(device),
                    output: LinearConfig::new(LOCATION_MLP_CHANNELS, token_values).init(device),
                    gain_output: None,
                    innovation_input: None,
                    local_innovation: None,
                }),
            ),
            HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                let bounds = physical_gain_bounds
                    .as_ref()
                    .ok_or_else(|| Error::validation("factorized prior has no gain bounds"))?;
                let mut gain_output = LinearConfig::new(LOCATION_MLP_CHANNELS, HAAR_BANDS)
                    .with_initializer(Initializer::Zeros)
                    .init(device);
                gain_output.bias = Some(Param::from_data(bounds.initial_logits(), device));
                (
                    location.no_grad(),
                    Some(HaarMacroLocationMlp {
                        hidden: LinearConfig::new(MODEL_CHANNELS, LOCATION_MLP_CHANNELS)
                            .init(device),
                        output: LinearConfig::new(LOCATION_MLP_CHANNELS, token_values).init(device),
                        gain_output: Some(gain_output),
                        innovation_input: None,
                        local_innovation: None,
                    }),
                )
            }
            HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1 => (
                location.no_grad(),
                Some(HaarMacroLocationMlp {
                    hidden: LinearConfig::new(MODEL_CHANNELS, LOCATION_MLP_CHANNELS).init(device),
                    output: LinearConfig::new(LOCATION_MLP_CHANNELS, token_values).init(device),
                    gain_output: None,
                    innovation_input: Some(
                        LinearConfig::new(STOCHASTIC_INNOVATION_VALUES, LOCATION_MLP_CHANNELS)
                            .with_bias(false)
                            .init(device),
                    ),
                    local_innovation: None,
                }),
            ),
            HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1 => (
                location.no_grad(),
                Some(HaarMacroLocationMlp {
                    hidden: LinearConfig::new(MODEL_CHANNELS, LOCATION_MLP_CHANNELS).init(device),
                    output: LinearConfig::new(LOCATION_MLP_CHANNELS, token_values).init(device),
                    gain_output: None,
                    innovation_input: None,
                    local_innovation: Some(HaarMacroLocalInnovation::try_init(device)?),
                }),
            ),
        };
        let raw_log_scale = match self.topology {
            HaarMacroPriorTopology::Gaussian64V1 => raw_log_scale,
            HaarMacroPriorTopology::DeterministicLocation64V1
            | HaarMacroPriorTopology::DeterministicLocationMlp256V1
            | HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1
            | HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1 => {
                raw_log_scale.no_grad()
            }
        };
        Ok(HaarMacroPrior {
            location,
            location_mlp,
            // Retain the v1 record layout so authenticated Gaussian checkpoints remain loadable.
            raw_log_scale,
            source_marker: Param::from_data(source_identity.marker(), device)
                .set_require_grad(false),
            config: self,
            source_identity,
            physical_gain_bounds,
        })
    }
}

/// Nonlinear deterministic projection from frozen causal context to one token.
#[derive(Module, Debug)]
pub(in crate::detail::macro_context::prior) struct HaarMacroLocationMlp {
    pub(in crate::detail::macro_context::prior) hidden: Linear,
    pub(in crate::detail::macro_context::prior) output: Linear,
    pub(in crate::detail::macro_context::prior) gain_output: Option<Linear>,
    pub(in crate::detail::macro_context::prior) innovation_input: Option<Linear>,
    pub(in crate::detail::macro_context::prior) local_innovation: Option<HaarMacroLocalInnovation>,
}

/// Bias-free causal excitation over the packed physical-token frame axis.
#[derive(Module, Debug)]
pub(in crate::detail::macro_context::prior) struct HaarMacroLocalInnovation {
    pub(in crate::detail::macro_context::prior) input: CausalConv1d,
    pub(in crate::detail::macro_context::prior) hidden: CausalConv1d,
    pub(in crate::detail::macro_context::prior) output: CausalConv1d,
}

impl HaarMacroLocalInnovation {
    fn try_init(device: &Device) -> Result<Self> {
        let conv = |channels_in, channels_out, dilation| {
            CausalConv1dConfig::new(channels_in, channels_out, LOCAL_INNOVATION_KERNEL)
                .with_dilation(dilation)
                .with_bias(false)
                .try_init(device)
        };
        Ok(Self {
            input: conv(1, LOCAL_INNOVATION_CHANNELS, 1)?,
            hidden: conv(LOCAL_INNOVATION_CHANNELS, LOCAL_INNOVATION_CHANNELS, 4)?,
            output: conv(LOCAL_INNOVATION_CHANNELS, joint_code_channels(), 16)?,
        })
    }

    pub(in crate::detail::macro_context::prior) fn forward(
        &self,
        innovation: Tensor<2>,
    ) -> Tensor<2> {
        let [batch, frames] = innovation.dims();
        debug_assert_eq!(frames, CODE_FRAMES_PER_TOKEN);
        self.output
            .forward_prevalidated(gelu(
                self.hidden.forward_prevalidated(gelu(
                    self.input
                        .forward_prevalidated(innovation.reshape([batch, 1, frames])),
                )),
            ))
            .reshape([batch, joint_code_channels() * frames])
    }
}

impl HaarMacroLocationMlp {
    pub(in crate::detail::macro_context::prior) fn forward(&self, context: Tensor<2>) -> Tensor<2> {
        self.output.forward(gelu(self.hidden.forward(context)))
    }

    fn forward_factorized(&self, context: Tensor<2>) -> Result<(Tensor<2>, Tensor<2>)> {
        let hidden = gelu(self.hidden.forward(context));
        let gain_output = self
            .gain_output
            .as_ref()
            .ok_or_else(|| Error::validation("factorized prior has no gain projection"))?;
        Ok((
            self.output.forward(hidden.clone()),
            gain_output.forward(hidden),
        ))
    }

    fn forward_stochastic(&self, context: Tensor<2>, innovation: Tensor<2>) -> Result<Tensor<2>> {
        let innovation_input = self
            .innovation_input
            .as_ref()
            .ok_or_else(|| Error::validation("stochastic prior has no innovation projection"))?;
        Ok(self.output.forward(gelu(
            self.hidden.forward(context) + innovation_input.forward(innovation),
        )))
    }

    pub(in crate::detail::macro_context::prior) fn forward_local_stochastic(
        &self,
        context: Tensor<2>,
        innovation: Tensor<2>,
    ) -> Result<Tensor<2>> {
        let local = self
            .local_innovation
            .as_ref()
            .ok_or_else(|| Error::validation("stochastic prior has no local innovation filter"))?;
        Ok(self.forward(context) + local.forward(innovation))
    }
}

/// Trainable one-token prediction head with no access to current or future codes.
#[derive(Module, Debug)]
pub struct HaarMacroPrior {
    location: Linear,
    pub(in crate::detail::macro_context::prior) location_mlp: Option<HaarMacroLocationMlp>,
    raw_log_scale: Linear,
    source_marker: Param<Tensor<1>>,
    #[module(skip)]
    config: HaarMacroPriorConfig,
    #[module(skip)]
    source_identity: HaarMacroPriorSourceIdentity,
    #[module(skip)]
    physical_gain_bounds: Option<HaarPhysicalGainBounds>,
}

impl HaarMacroPrior {
    /// Immutable topology identity for this prior.
    pub const fn config(&self) -> HaarMacroPriorConfig {
        self.config
    }

    /// Exact teacher source carried through its frozen attention context.
    pub const fn source_identity(&self) -> HaarMacroPriorSourceIdentity {
        self.source_identity
    }

    /// Source marker device. Each prediction checks all parameters against its context.
    pub fn device(&self) -> Device {
        self.source_marker.device()
    }

    /// Form a one-token prediction from a source-matched causal state.
    pub fn prediction(&self, state: HaarMacroPriorState) -> Result<HaarMacroPriorPrediction> {
        match self.config.topology {
            HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1 => {
                return Err(Error::validation(
                    "direct physical macro prior requires physical_prediction",
                ));
            }
            HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                return Err(Error::validation(
                    "factorized physical macro prior requires factorized_physical_prediction",
                ));
            }
            HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1 => {
                return Err(Error::validation(
                    "stochastic physical macro prior requires stochastic_physical_sample",
                ));
            }
            _ => {}
        }
        let (location, output, context) = self.location_from_state(state)?;
        let shape = location.dims();
        let diagonal_scale = match self.config.topology {
            HaarMacroPriorTopology::Gaussian64V1 => {
                let midpoint = (MIN_LOG_SCALE + MAX_LOG_SCALE) * 0.5;
                let radius = (MAX_LOG_SCALE - MIN_LOG_SCALE) * 0.5;
                Some(
                    tanh(self.raw_log_scale.forward(context))
                        .mul_scalar(radius)
                        .add_scalar(midpoint)
                        .exp()
                        .reshape(shape),
                )
            }
            HaarMacroPriorTopology::DeterministicLocation64V1
            | HaarMacroPriorTopology::DeterministicLocationMlp256V1 => None,
            HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1 => {
                unreachable!("physical topology was rejected before code prediction")
            }
            HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                unreachable!("factorized physical topology was rejected before code prediction")
            }
            HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1 => {
                unreachable!("stochastic physical topology was rejected before code prediction")
            }
        };
        Ok(HaarMacroPriorPrediction {
            location,
            diagonal_scale,
            output,
            source_identity: self.source_identity,
        })
    }

    /// Form one typed direct-physical prediction from a source-matched causal state.
    pub fn physical_prediction(
        &self,
        state: HaarMacroPriorState,
    ) -> Result<HaarMacroPhysicalPrediction> {
        if self.config.topology != HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1 {
            return Err(Error::validation(
                "code-output macro prior cannot form a physical prediction",
            ));
        }
        let (location, output, _) = self.location_from_state(state)?;
        Ok(HaarMacroPhysicalPrediction {
            location,
            output,
            source_identity: self.source_identity,
        })
    }

    /// Form one bounded gain-times-unit-RMS physical prediction.
    pub fn factorized_physical_prediction(
        &self,
        state: HaarMacroPriorState,
    ) -> Result<HaarMacroFactorizedPhysicalPrediction> {
        if self.config.topology
            != HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1
        {
            return Err(Error::validation(
                "non-factorized macro prior cannot form a factorized physical prediction",
            ));
        }
        self.validate_state(&state)?;
        let [batch, _] = state.context.dims();
        let head = self
            .location_mlp
            .as_ref()
            .ok_or_else(|| Error::validation("factorized prior has no nonlinear head"))?;
        let bounds = self
            .physical_gain_bounds
            .as_ref()
            .ok_or_else(|| Error::validation("factorized prior has no physical gain bounds"))?;
        let (raw_shape, gain_logits) = head.forward_factorized(state.context)?;
        let raw_shape = raw_shape.reshape([batch, joint_code_channels(), CODE_FRAMES_PER_TOKEN]);
        let channels = state.output.config.code_channels();
        let shape = HaarPhysicalShapeLogits::from_model_outputs(
            unpack_band_blocks(raw_shape.clone().narrow(1, 0, channels)),
            unpack_band_blocks(raw_shape.clone().narrow(1, channels, channels)),
            unpack_band_blocks(raw_shape.clone().narrow(1, 2 * channels, channels)),
            unpack_band_blocks(raw_shape.narrow(1, 3 * channels, channels)),
        )
        .unit_rms();
        let token =
            HaarPhysicalGainSet::from_model_lane_logits(bounds, gain_logits).compose(shape)?;
        Ok(HaarMacroFactorizedPhysicalPrediction {
            token,
            source_identity: self.source_identity,
        })
    }

    /// Generate one bounded physical token from explicit caller-owned innovation.
    pub fn stochastic_physical_sample(
        &self,
        state: HaarMacroPriorState,
        innovation: HaarMacroInnovation,
    ) -> Result<HaarMacroPredictedStochasticPhysicalToken> {
        let support = self.config.stochastic_physical_support().ok_or_else(|| {
            Error::validation(
                "non-stochastic macro prior cannot generate a stochastic physical sample",
            )
        })?;
        self.validate_state(&state)?;
        let [batch, _] = state.context.dims();
        let innovation = innovation.into_tensor(batch, &self.device())?;
        let head = self
            .location_mlp
            .as_ref()
            .ok_or_else(|| Error::validation("stochastic prior has no nonlinear head"))?;
        let raw = match self.config.topology {
            HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1 => {
                head.forward_stochastic(state.context, innovation)?
            }
            HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1 => {
                head.forward_local_stochastic(state.context, innovation)?
            }
            _ => unreachable!("stochastic support is fixed by topology identity"),
        };
        validate_finite_macro_tensor(&raw, "stochastic physical macro prior head output")?;
        let bounded = bound_stochastic_physical(raw, support);
        validate_finite_macro_tensor(&bounded, "stochastic physical macro prior sample")?;
        let bounded = bounded.reshape([batch, joint_code_channels(), CODE_FRAMES_PER_TOKEN]);
        Ok(HaarMacroPredictedStochasticPhysicalToken {
            bands: repack_physical(state.output, bounded)?,
            source_identity: self.source_identity,
        })
    }

    fn location_from_state(
        &self,
        state: HaarMacroPriorState,
    ) -> Result<(Tensor<3>, CodeIdentity, Tensor<2>)> {
        self.validate_state(&state)?;
        let [batch, _] = state.context.dims();
        let shape = [batch, joint_code_channels(), CODE_FRAMES_PER_TOKEN];
        let location = match (self.config.topology, &self.location_mlp) {
            (
                HaarMacroPriorTopology::Gaussian64V1
                | HaarMacroPriorTopology::DeterministicLocation64V1,
                None,
            ) => self.location.forward(state.context.clone()),
            (
                HaarMacroPriorTopology::DeterministicLocationMlp256V1
                | HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
                Some(head),
            ) => head.forward(state.context.clone()),
            (
                HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
                | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
                | HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1,
                _,
            ) => {
                unreachable!("stochastic topology consumes innovation through its sample path")
            }
            _ => unreachable!("prior location head is fixed by its private initializer"),
        }
        .reshape(shape);
        Ok((location, state.output, state.context))
    }

    fn validate_state(&self, state: &HaarMacroPriorState) -> Result<()> {
        if state.source_identity != self.source_identity {
            return Err(Error::validation(
                "macro prior state belongs to a different attention source",
            ));
        }
        crate::validate_module_placement(self, &state.context.device(), state.context.dtype())?;
        self.validate_source_marker()
    }

    pub(in crate::detail::macro_context::prior) fn validate_source_marker(&self) -> Result<()> {
        let actual = self
            .source_marker
            .val()
            .try_into_data()
            .map_err(|error| {
                Error::validation(format!("cannot read prior source marker: {error}"))
            })?
            .try_to_vec::<f32>()
            .map_err(|error| Error::validation(format!("invalid prior source marker: {error}")))?;
        if actual.as_slice() != self.source_identity.marker() {
            return Err(Error::Checkpoint(
                "macro prior weights carry a different attention source".to_owned(),
            ));
        }
        Ok(())
    }
}

fn validate_finite_macro_tensor<const D: usize>(
    tensor: &Tensor<D>,
    context: &'static str,
) -> Result<()> {
    // A float violation count avoids relying on the backend's integer reduction width.
    let violations = tensor
        .clone()
        .detach()
        .is_finite()
        .bool_not()
        .float()
        .sum()
        .try_into_scalar::<f64>()
        .map_err(|error| {
            Error::validation(format!("cannot read {context} finiteness check: {error}"))
        })?;
    if violations != 0.0 {
        return Err(Error::NonFinite { context });
    }
    Ok(())
}

pub(super) fn bound_stochastic_physical(
    raw: Tensor<2>,
    support: HaarMacroStochasticPhysicalSupport,
) -> Tensor<2> {
    let limit = f64::from(support.limit());
    let interior = f64::from(support.interior_maximum());
    tanh(raw.div_scalar(limit))
        .mul_scalar(limit)
        .clamp(-interior, interior)
}

fn validate_stochastic_physical_normalization(
    normalization: &HaarNormalization,
    support: HaarMacroStochasticPhysicalSupport,
) -> Result<()> {
    for band in [
        helena_dsp::HaarBand::Low,
        helena_dsp::HaarBand::LowMid,
        helena_dsp::HaarBand::HighMid,
        helena_dsp::HaarBand::High,
    ] {
        let stats = normalization.band(band);
        let limit = f64::from(support.limit());
        let maximum = stats.mean().abs() + limit * stats.scale();
        let span = 2.0 * limit * stats.scale();
        if !maximum.is_finite()
            || maximum > f64::from(f32::MAX)
            || !span.is_finite()
            || span * span > f64::from(f32::MAX)
        {
            return Err(Error::validation(format!(
                "stochastic physical {band:?} normalization exceeds finite f32 output or distance bounds"
            )));
        }
    }
    Ok(())
}

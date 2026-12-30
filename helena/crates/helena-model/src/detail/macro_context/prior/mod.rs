#[cfg(test)]
use burn::prelude::*;
#[cfg(test)]
use helena::Error;
use helena::Fingerprint;
#[cfg(test)]
use helena_dsp::HaarNormalization;

use super::{
    CODE_FRAMES_PER_TOKEN, CodeIdentity, HaarMacroAttention, HaarMacroAttentionCheckpointMeta,
    HaarMacroAttentionSource, HaarMacroAttentionSourceIdentity, HaarMacroAttentionTeacher,
    MODEL_CHANNELS, joint_code_channels, load_haar_macro_attention_with_weights_fingerprint,
    repack_codes, unpack_codes,
};
use crate::detail::MAX_HAAR_MACRO_PRIOR_LANES;
#[cfg(test)]
use crate::detail::{BandCodeSet, BandSignalSet};

mod checkpoint;
mod context;
mod contract;
mod feedback;
mod model;
mod physical;
mod prediction;
mod stochastic;

pub use checkpoint::{
    HAAR_MACRO_PRIOR_META_FILE, HAAR_MACRO_PRIOR_SIDECAR_SCHEMA, HaarMacroPriorCheckpointMeta,
    HaarMacroPriorSource, load_haar_macro_prior,
};
pub use context::{
    HaarMacroCorrectedStep, HaarMacroPhysicalFeedbackTokens, HaarMacroPriorContext,
    load_haar_macro_prior_context,
};
use context::{
    MAX_PRIOR_PHYSICAL_FEEDBACK_VALUES, MAX_PRIOR_ROLLOUT_ATTENTION_SCORES,
    rollout_prefix_attention_scores, validate_prior_prefix_extent,
};
#[cfg(test)]
use context::{
    full_attention_scores, validate_one_step_correction_extent, validate_prior_attention_extent,
};
pub use contract::{HaarMacroPriorConfig, HaarMacroPriorObjectiveProfile, HaarMacroPriorTopology};
#[cfg(test)]
use feedback::validate_feedback_advance;
pub use feedback::{HaarMacroPhysicalFeedbackStart, HaarMacroPhysicalFeedbackState};
use feedback::{validate_feedback_teacher, validate_physical_feedback_extent};
pub use model::HaarMacroPrior;
#[cfg(test)]
use model::bound_stochastic_physical;
#[cfg(test)]
use physical::pack_physical;
pub use physical::{
    HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED, HaarMacroFactorizedPhysicalPrediction,
    HaarMacroPhysicalPrediction, HaarMacroPredictedFactorizedPhysicalToken,
    HaarMacroPredictedPhysicalToken, HaarMacroPredictedStochasticPhysicalToken,
    physical_haar_energy_distance,
};
use physical::{repack_physical, slice_physical_tokens};
pub use prediction::{
    HaarMacroPredictedToken, HaarMacroPriorCalibrationDiagnostics, HaarMacroPriorPrediction,
    HaarMacroPriorState, HaarMacroPriorTokenDiagnostics,
};
use stochastic::STOCHASTIC_INNOVATION_VALUES;
pub use stochastic::{
    HAAR_MACRO_INNOVATION_DRAW_POLICY, HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA,
    HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA, HaarMacroInnovation,
    HaarMacroInnovationDrawPolicy, HaarMacroInnovationSeed, HaarMacroInnovationStream,
    HaarMacroNoise, HaarMacroStochasticPhysicalSupport,
};

const MIN_LOG_SCALE: f64 = -7.0;
const MAX_LOG_SCALE: f64 = 2.0;
const LOCATION_MLP_CHANNELS: usize = 256;
const LOCAL_INNOVATION_CHANNELS: usize = 32;
const LOCAL_INNOVATION_KERNEL: usize = 5;
/// Opaque identity of the complete trained attention checkpoint used as context.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HaarMacroPriorSourceIdentity(Fingerprint);

impl HaarMacroPriorSourceIdentity {
    fn marker(self) -> [f32; 32] {
        self.0.bytes().map(f32::from)
    }
}

#[cfg(test)]
mod tests;

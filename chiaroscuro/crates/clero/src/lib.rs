//! Causal encoder core for long-horizon firm fundamentals.
//!
//! The encoder consumes cutoff-selected `scuro` normalized panels and produces
//! a shared latent state. Feature extraction is deterministic; sampling
//! belongs to the decoder.

#![warn(clippy::pedantic)]

mod corporate_v2;
mod evaluation;
mod feature_panel;
mod gannon_audit;
mod heads;
mod latent;
mod neural;
mod numeric_audit;
mod numeric_kernel;
mod preprocessing;

pub use corporate_v2::{
    CorporateV2HeadExtensions, LatentIntrinsicStateV2, LatentStateDigestV2, SixHeadEncoderV2,
    SixHeadFirmSnapshotV2, SixHeadPanelEncodingV2, V2_CROSS_SECTION_SLOT_COUNT,
    V2_CYCLE_SLOT_COUNT, V2_FEATURE_SCHEMA_VERSION, V2_FLOW_SLOT_COUNT, V2_FUSED_LATENT_DIM,
    V2_LATENT_SIGNAL_SLOTS, V2_NEAR_HORIZON_SLOT_COUNT, V2_REGIME_SLOT_COUNT,
    V2_STRUCTURE_SLOT_COUNT,
};
pub use evaluation::{
    InvalidWalkForwardFold, InvalidWalkForwardSchedule, MAX_WALK_FORWARD_FOLDS, WalkForwardFold,
    WalkForwardPanelError, WalkForwardPanels, WalkForwardSchedule,
};
pub use feature_panel::{
    EconomicTimeAxisIndex, FeatureAxisIndex, FeatureCell, FeatureCellCoordinate, FeaturePanel,
    FirmAxisIndex, PanelFeature,
};
pub use gannon_audit::{FirmGannonQualityProfile, GannonQualityAudit};
pub use heads::{
    CrossSectionHeadFeatures, CrossSectionMetadata, CrossSectionMetadataError, CycleHeadFeatures,
    FlowHeadFeatures, MAX_PEER_EVIDENCE_BYTES, MAX_PEER_GROUP_ID_BYTES, NearHorizonHeadFeatures,
    PeerGroupId, PeerHomogeneity, PeerHomogeneityRevision, RegimeHeadFeatures, SixHeadEncoder,
    SixHeadFirmSnapshot, SixHeadPanelEncoding, StructureHeadFeatures,
};
pub use latent::{
    FUSED_LATENT_DIM, LATENT_SIGNAL_SLOTS, LatentFeatureSlot, LatentIntrinsicState,
    LatentStateDigest,
};
pub use neural::{
    ActivationKind, CROSS_SECTION_SLOT_COUNT, CYCLE_SLOT_COUNT, ENCODER_HEAD_COUNT,
    EncodedLatentBatch, EncoderHead, FLOW_SLOT_COUNT, HeadMask, InvalidNeuralEncoderConfig,
    MAX_FUSION_DEPTH, MAX_HEAD_DIM, MAX_LATENT_DIM, MAX_NEURAL_BATCH_FIRMS,
    MAX_PEER_ATTENTION_HEADS, MAX_PEER_ATTENTION_SCORE_ELEMENTS, MIN_FUSION_DEPTH, MIN_HEAD_DIM,
    MIN_LATENT_DIM, MIN_PEER_ATTENTION_HEADS, NEAR_HORIZON_SLOT_COUNT, NeuralEncodeError,
    PeerAttentionConfig, REGIME_SLOT_COUNT, STRUCTURE_SLOT_COUNT, SixHeadNeuralEncoder,
    SixHeadNeuralEncoderConfig, SixHeadNeuralEncoderSpec,
};
pub use numeric_audit::{NumericAudit, NumericAuditEntry, NumericAuditError};
pub use numeric_kernel::{
    Binary32Scalar, Binary64Scalar, BinaryRoundingError, NumericFailure, PreparedCell,
    PreparedChannels, PreparedFeaturePanel, PreparedFeaturePanelError, PreparedScalar,
    TransformChannel,
};
pub use preprocessing::{
    DecimalScaleExponent, ExactScaleFailure, InvalidDecimalScaleExponent,
    InvalidPreprocessingProfile, InvalidPreprocessingProfileVersion, PreparedScalarFormat,
    PreprocessingCell, PreprocessingFeature, PreprocessingPlan, PreprocessingPlanError,
    PreprocessingProfile, PreprocessingProfileId, PreprocessingProfileVersion, PreprocessingRule,
    ScalarPolicy, SubnormalPolicy, TransformChannels,
};

use std::num::NonZeroUsize;
use std::path::Path;

use helena_model::VaeCheckpointMeta;

use crate::commands::shared::path_string;
use crate::reports::{
    AudioInputDigestReport, ReconstructionResponsivenessReport,
    VaeCarrierProjectionResponsivenessReport, VaeFilmCounterfactualResponsivenessReport,
    VaeReconstructCliReport, VaeReconstructPairReport,
};

pub(super) struct VaeReconstructReportSpec<'a> {
    pub(super) checkpoint: &'a Path,
    pub(super) recipe_hash: String,
    pub(super) checkpoint_meta: &'a VaeCheckpointMeta,
    pub(super) config: &'a Path,
    pub(super) config_hash: String,
    pub(super) channels: usize,
    pub(super) backend: &'a str,
    pub(super) batch_size: usize,
    pub(super) audio_files: usize,
    pub(super) windows: usize,
    pub(super) max_windows: Option<NonZeroUsize>,
    pub(super) responsiveness: Option<ReconstructionResponsivenessReport>,
    pub(super) film_counterfactual_responsiveness:
        Option<VaeFilmCounterfactualResponsivenessReport>,
    pub(super) carrier_projection_responsiveness: Option<VaeCarrierProjectionResponsivenessReport>,
    pub(super) input_audio: Vec<AudioInputDigestReport>,
    pub(super) pairs: Vec<VaeReconstructPairReport>,
}

pub(super) fn vae_reconstruct_report(
    spec: VaeReconstructReportSpec<'_>,
) -> VaeReconstructCliReport {
    let exported_pairs = spec.pairs.len();

    VaeReconstructCliReport {
        checkpoint: path_string(spec.checkpoint),
        recipe_hash: spec.recipe_hash,
        checkpoint_run_id: spec.checkpoint_meta.provenance.run_id.clone(),
        checkpoint_step: spec.checkpoint_meta.provenance.step,
        config: path_string(spec.config),
        config_hash: spec.config_hash,
        sample_rate: spec.checkpoint_meta.config.synth.sample_rate,
        channels: spec.channels,
        backend: spec.backend.to_owned(),
        batch_size: spec.batch_size,
        audio_files: spec.audio_files,
        windows: spec.windows,
        max_windows: spec.max_windows.map(NonZeroUsize::get),
        exported_pairs,
        responsiveness: spec.responsiveness,
        film_counterfactual_responsiveness: spec.film_counterfactual_responsiveness,
        carrier_projection_responsiveness: spec.carrier_projection_responsiveness,
        input_audio: spec.input_audio,
        pairs: spec.pairs,
    }
}

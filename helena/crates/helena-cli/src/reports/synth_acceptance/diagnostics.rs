use helena_eval::{
    ActiveLatentDiagnostic, LocalSensitivity, OodKlProbe, RuntimePerformance, SweepContinuity,
};
use helena_infer::ControlSweepDiagnostic;
use serde::Serialize;

#[derive(Debug, Serialize)]
pub(crate) struct ActiveLatentReport {
    pub observation_count: usize,
    pub latent_dim: usize,
    pub active_rank: usize,
    pub active_rank_fraction: f64,
    pub mean_kl: Vec<f64>,
    pub total_mean_kl: f64,
    pub kl_rank_order: Vec<usize>,
    pub top_active_kl_fraction: Option<f64>,
}

impl From<&ActiveLatentDiagnostic> for ActiveLatentReport {
    fn from(report: &ActiveLatentDiagnostic) -> Self {
        Self {
            observation_count: report.observation_count(),
            latent_dim: report.latent_dim(),
            active_rank: report.active_rank(),
            active_rank_fraction: report.active_rank_fraction(),
            mean_kl: report.mean_kl().to_vec(),
            total_mean_kl: report.total_mean_kl(),
            kl_rank_order: report.kl_rank_order().to_vec(),
            top_active_kl_fraction: report.top_active_kl_fraction(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct ControlSweepDiagnosticReport {
    pub axis: usize,
    pub low: f32,
    pub high: f32,
    pub continuity: SweepContinuityReport,
}

impl From<&ControlSweepDiagnostic> for ControlSweepDiagnosticReport {
    fn from(report: &ControlSweepDiagnostic) -> Self {
        Self {
            axis: report.axis(),
            low: report.low(),
            high: report.high(),
            continuity: SweepContinuityReport::from(report.continuity()),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct SweepContinuityReport {
    pub frames: usize,
    pub descriptor_dim: usize,
    pub mean_step_distance: f64,
    pub step_distance_stddev: f64,
    pub step_distance_cv: f64,
    pub max_step_distance: f64,
}

impl From<SweepContinuity> for SweepContinuityReport {
    fn from(report: SweepContinuity) -> Self {
        Self {
            frames: report.frames(),
            descriptor_dim: report.descriptor_dim(),
            mean_step_distance: report.mean_step_distance(),
            step_distance_stddev: report.step_distance_stddev(),
            step_distance_cv: report.step_distance_cv(),
            max_step_distance: report.max_step_distance(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct OodKlReport {
    pub in_domain_count: usize,
    pub probe_count: usize,
    pub in_domain_mean_kl: f64,
    pub probe_mean_kl: f64,
    pub mean_delta_kl: f64,
    pub mean_ratio_to_in_domain: Option<f64>,
}

impl From<OodKlProbe> for OodKlReport {
    fn from(report: OodKlProbe) -> Self {
        Self {
            in_domain_count: report.in_domain_count(),
            probe_count: report.probe_count(),
            in_domain_mean_kl: report.in_domain_mean_kl(),
            probe_mean_kl: report.probe_mean_kl(),
            mean_delta_kl: report.mean_delta_kl(),
            mean_ratio_to_in_domain: report.mean_ratio_to_in_domain(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct LocalSensitivityReport {
    pub point_count: usize,
    pub control_dim: usize,
    pub descriptor_dim: usize,
    pub epsilon: f64,
    pub mean_direction_norm: f64,
    pub mean_direction_norm_by_axis: Vec<f64>,
    pub min_direction_norm: f64,
    pub max_direction_norm: f64,
    pub direction_norm_cv: f64,
    pub mean_point_frobenius_norm: f64,
    pub max_point_frobenius_norm: f64,
    pub mean_axis_dominance: f64,
}

impl From<&LocalSensitivity> for LocalSensitivityReport {
    fn from(report: &LocalSensitivity) -> Self {
        Self {
            point_count: report.point_count(),
            control_dim: report.control_dim(),
            descriptor_dim: report.descriptor_dim(),
            epsilon: report.epsilon(),
            mean_direction_norm: report.mean_direction_norm(),
            mean_direction_norm_by_axis: report.mean_direction_norm_by_axis().to_vec(),
            min_direction_norm: report.min_direction_norm(),
            max_direction_norm: report.max_direction_norm(),
            direction_norm_cv: report.direction_norm_cv(),
            mean_point_frobenius_norm: report.mean_point_frobenius_norm(),
            max_point_frobenius_norm: report.max_point_frobenius_norm(),
            mean_axis_dominance: report.mean_axis_dominance(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct RuntimePerformanceReport {
    pub observation_count: usize,
    pub total_audio_seconds: f64,
    pub total_elapsed_seconds: f64,
    pub aggregate_real_time_factor: f64,
    pub mean_chunk_real_time_factor: f64,
    pub max_chunk_real_time_factor: f64,
    pub mean_elapsed_seconds: f64,
    pub max_elapsed_seconds: f64,
    pub elapsed_jitter_seconds: f64,
    pub chunk_rtf_jitter: f64,
}

impl From<RuntimePerformance> for RuntimePerformanceReport {
    fn from(report: RuntimePerformance) -> Self {
        Self {
            observation_count: report.observation_count(),
            total_audio_seconds: report.total_audio_seconds(),
            total_elapsed_seconds: report.total_elapsed_seconds(),
            aggregate_real_time_factor: report.aggregate_real_time_factor(),
            mean_chunk_real_time_factor: report.mean_chunk_real_time_factor(),
            max_chunk_real_time_factor: report.max_chunk_real_time_factor(),
            mean_elapsed_seconds: report.mean_elapsed_seconds(),
            max_elapsed_seconds: report.max_elapsed_seconds(),
            elapsed_jitter_seconds: report.elapsed_jitter_seconds(),
            chunk_rtf_jitter: report.chunk_rtf_jitter(),
        }
    }
}

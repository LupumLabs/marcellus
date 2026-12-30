use std::io::Write;

use helena::{Error, Result};
use helena_infer::{
    SynthAcceptanceRuntime, SynthAcceptanceSpec, WaveformSummaryDescriptor,
    load_trained_vae_codec_with_runtime, measure_synth_acceptance_with_runtime,
};

use crate::commands::SynthAcceptanceArgs;
use crate::commands::shared::write_json;
use crate::reports::SynthAcceptancePolicyReport;

mod audio;
mod config;
mod inputs;
mod preview;
mod progress;
mod report;

use config::DescriptorChoice;
use inputs::load_synth_acceptance_inputs;
use preview::export_runtime_previews;
use progress::{ProgressCodec, StderrSynthAcceptanceProgress};
use report::{
    SynthAcceptanceCliInputSpec, SynthAcceptanceCliReportSpec, synth_acceptance_cli_report,
};

/// Run the trained-VAE synth acceptance harness and write its JSON report.
///
/// OOD-KL windowing and threshold-policy validation live in `helena-infer`;
/// this command loads config, runs probes, and emits the CLI report.
pub(super) fn synth_acceptance(args: SynthAcceptanceArgs, stdout: &mut impl Write) -> Result<()> {
    let inputs = load_synth_acceptance_inputs(&args)?;
    let descriptor = match inputs.descriptor {
        DescriptorChoice::WaveformSummary => WaveformSummaryDescriptor,
    };
    let diagnostics = SynthAcceptanceSpec {
        active: inputs.active,
        generated_conditioning: inputs.generated_conditioning,
        sweeps: &inputs.sweeps,
        sensitivity: &inputs.sensitivity,
        runtime: inputs.runtime_plan.probe(),
        in_domain_pcm: &inputs.in_domain.pcm,
        probe_pcm: &inputs.probe.pcm,
    };
    let progress = StderrSynthAcceptanceProgress::new(
        inputs
            .in_domain
            .pcm
            .len()
            .checked_add(inputs.probe.pcm.len())
            .ok_or_else(|| Error::validation("OOD-KL sample count overflows usize"))?,
        inputs.inference_runtime.backend().as_str(),
    );
    progress.started(
        inputs.sweeps.len(),
        inputs.sensitivity.control_points().frames().get(),
        inputs.runtime_plan.probe().paths().len(),
        inputs.runtime_plan.total_latent_frames(),
        inputs.in_domain.pcm.len(),
        inputs.probe.pcm.len(),
    );
    let (meta, codec) = load_trained_vae_codec_with_runtime(
        &args.checkpoint,
        &inputs.recipe,
        inputs.inference_runtime,
    )?;
    let codec = ProgressCodec::new(codec, &progress);
    let report = measure_synth_acceptance_with_runtime(
        &codec,
        &inputs.surface,
        &descriptor,
        diagnostics,
        SynthAcceptanceRuntime::new(inputs.inference_runtime.batch_size()),
    )?;
    progress.finished();
    let preview_wavs = export_runtime_previews(
        args.preview_out.as_deref(),
        &codec,
        &inputs.surface,
        inputs.runtime_plan.probe(),
        inputs.generated_conditioning,
        inputs.inference_runtime.batch_size(),
    )?;
    // Map the infer policy verdict into the CLI report shape.
    let policy_report = inputs
        .policy
        .map(|policy| SynthAcceptancePolicyReport::from_policy(&policy.evaluate(&report)));

    let cli_report = synth_acceptance_cli_report(SynthAcceptanceCliReportSpec {
        args,
        acceptance_config_hash: inputs.config_hash,
        active_rank_path: &inputs.active_rank_path,
        descriptor: inputs.descriptor,
        backend: inputs.inference_runtime.backend().as_str(),
        batch_size: inputs.inference_runtime.batch_size(),
        meta: &meta,
        surface: &inputs.surface,
        inputs: SynthAcceptanceCliInputSpec {
            encoder_stride: inputs.audio_spec.encoder_stride,
            ood_kl_policy: inputs.ood_kl_policy,
            generated_conditioning: inputs.generated_conditioning,
            sweep_count: inputs.sweeps.len(),
            sensitivity_points: inputs.sensitivity.control_points().frames(),
            runtime_plan: &inputs.runtime_plan,
            in_domain_audio: inputs.in_domain.reports,
            probe_audio: inputs.probe.reports,
        },
        report: &report,
        preview_wavs,
        policy: policy_report,
    });
    write_json(stdout, &cli_report)
}

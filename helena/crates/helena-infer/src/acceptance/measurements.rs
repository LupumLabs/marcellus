use std::num::{NonZeroU32, NonZeroUsize};
use std::time::Instant;

use helena::{Clocked, Continuous, Error, FrameSeq, Latent, Pcm, Result};
use helena_eval::{
    LocalSensitivity, OodKlProbe, RuntimeObservation, RuntimePerformance, SweepContinuity,
};

use super::{
    BatchedAudioCodec, ControlPath, ControlSweep, ControlSweepDiagnostic, DescriptorFrame,
    EncoderKlSampler, GeneratedDecodeConditioning, RuntimeProbe, SensitivityProbe,
    WaveformDescriptor, f64_to_f32, finite_f64,
};
use crate::control::LatentControlSurface;

/// Decode configured sweeps and reduce their descriptor trajectories.
pub fn measure_control_sweeps<C, D>(
    codec: &C,
    surface: &LatentControlSurface,
    descriptor: &D,
    generated_conditioning: GeneratedDecodeConditioning,
    sweeps: &[ControlSweep],
) -> Result<Vec<ControlSweepDiagnostic>>
where
    C: BatchedAudioCodec,
    D: WaveformDescriptor,
{
    measure_control_sweeps_with_batch_size(
        codec,
        surface,
        descriptor,
        generated_conditioning,
        sweeps,
        NonZeroUsize::new(1).expect("1 is non-zero"),
    )
}

/// Decode configured sweeps in bounded same-shape batches.
pub fn measure_control_sweeps_with_batch_size<C, D>(
    codec: &C,
    surface: &LatentControlSurface,
    descriptor: &D,
    generated_conditioning: GeneratedDecodeConditioning,
    sweeps: &[ControlSweep],
    batch_size: NonZeroUsize,
) -> Result<Vec<ControlSweepDiagnostic>>
where
    C: BatchedAudioCodec,
    D: WaveformDescriptor,
{
    if sweeps.is_empty() {
        return Err(Error::validation(
            "sweep-continuity harness needs at least one control sweep",
        ));
    }

    let mut reports = Vec::with_capacity(sweeps.len());
    for sweep in sweeps {
        let mut descriptors = Vec::new();
        let mut descriptor_dim = None;
        let mut latents = Vec::with_capacity(batch_size.get().min(sweep.steps().get()));
        for step in 0..sweep.steps().get() {
            let control_frame = sweep.control_frame(surface.control_dim(), step)?;
            latents.push(project_control_frame(
                codec,
                surface,
                &control_frame,
                sweep.chunk_latent_frames(),
            )?);
            if latents.len() == batch_size.get() {
                decode_descriptor_batch(
                    codec,
                    descriptor,
                    generated_conditioning,
                    &latents,
                    &mut descriptor_dim,
                    &mut descriptors,
                )?;
                latents.clear();
            }
        }
        decode_descriptor_batch(
            codec,
            descriptor,
            generated_conditioning,
            &latents,
            &mut descriptor_dim,
            &mut descriptors,
        )?;
        let descriptor_dim = descriptor_dim.expect("a valid sweep has at least two frames");
        let continuity =
            SweepContinuity::measure(&descriptors, sweep.steps().get(), descriptor_dim)?;
        reports.push(ControlSweepDiagnostic {
            axis: sweep.axis(),
            low: sweep.low(),
            high: sweep.high(),
            continuity,
        });
    }
    Ok(reports)
}

/// Compare encoder-KL samples from in-domain and probe waveforms.
pub fn measure_ood_kl<C>(codec: &C, in_domain_pcm: &[Pcm], probe_pcm: &[Pcm]) -> Result<OodKlProbe>
where
    C: EncoderKlSampler,
{
    let in_domain = total_kl_samples(codec, in_domain_pcm, "in-domain")?;
    let probe = total_kl_samples(codec, probe_pcm, "probe")?;
    OodKlProbe::compare(&in_domain, &probe)
}

/// Decode finite-difference descriptor probes around exposed-control points.
pub fn measure_local_sensitivity<C, D>(
    codec: &C,
    surface: &LatentControlSurface,
    descriptor: &D,
    generated_conditioning: GeneratedDecodeConditioning,
    probe: &SensitivityProbe,
) -> Result<LocalSensitivity>
where
    C: BatchedAudioCodec,
    D: WaveformDescriptor,
{
    measure_local_sensitivity_with_batch_size(
        codec,
        surface,
        descriptor,
        generated_conditioning,
        probe,
        NonZeroUsize::new(1).expect("1 is non-zero"),
    )
}

/// Decode local finite-difference probes in bounded same-shape batches.
pub fn measure_local_sensitivity_with_batch_size<C, D>(
    codec: &C,
    surface: &LatentControlSurface,
    descriptor: &D,
    generated_conditioning: GeneratedDecodeConditioning,
    probe: &SensitivityProbe,
    batch_size: NonZeroUsize,
) -> Result<LocalSensitivity>
where
    C: BatchedAudioCodec,
    D: WaveformDescriptor,
{
    let points = probe.control_points();
    ensure_control_dim(
        "local-sensitivity control points",
        points.control_dim(),
        surface.control_dim(),
    )?;

    let point_count = points.frames().get();
    let control_dim = points.control_dim();
    let mut base_descriptors = Vec::new();
    let mut perturbed_descriptors = Vec::new();
    let mut descriptor_dim = None;
    let mut targets = Vec::with_capacity(batch_size.get());
    let mut latents = Vec::with_capacity(batch_size.get());

    for point in points.tensor().data().chunks_exact(control_dim) {
        targets.push(SensitivityDecodeTarget::Base);
        latents.push(project_control_frame(
            codec,
            surface,
            point,
            probe.chunk_latent_frames(),
        )?);
        if latents.len() == batch_size.get() {
            flush_sensitivity_decode_batch(
                codec,
                descriptor,
                generated_conditioning,
                &mut targets,
                &mut latents,
                &mut descriptor_dim,
                &mut base_descriptors,
                &mut perturbed_descriptors,
            )?;
        }

        for axis in 0..control_dim {
            let mut perturbed = point.to_vec();
            perturbed[axis] = f64_to_f32(
                perturbed[axis] as f64 + probe.epsilon() as f64,
                "local-sensitivity perturbed control coordinate",
            )?;
            targets.push(SensitivityDecodeTarget::Perturbed);
            latents.push(project_control_frame(
                codec,
                surface,
                &perturbed,
                probe.chunk_latent_frames(),
            )?);
            if latents.len() == batch_size.get() {
                flush_sensitivity_decode_batch(
                    codec,
                    descriptor,
                    generated_conditioning,
                    &mut targets,
                    &mut latents,
                    &mut descriptor_dim,
                    &mut base_descriptors,
                    &mut perturbed_descriptors,
                )?;
            }
        }
    }
    flush_sensitivity_decode_batch(
        codec,
        descriptor,
        generated_conditioning,
        &mut targets,
        &mut latents,
        &mut descriptor_dim,
        &mut base_descriptors,
        &mut perturbed_descriptors,
    )?;

    let descriptor_dim = descriptor_dim.expect("validated probe points are non-empty");
    LocalSensitivity::measure_forward_differences(
        &base_descriptors,
        &perturbed_descriptors,
        point_count,
        control_dim,
        descriptor_dim,
        probe.epsilon() as f64,
    )
}

/// Time decode chunks in the target inference runtime.
pub fn measure_runtime<C>(
    codec: &C,
    surface: &LatentControlSurface,
    generated_conditioning: GeneratedDecodeConditioning,
    probe: &RuntimeProbe,
) -> Result<RuntimePerformance>
where
    C: BatchedAudioCodec,
{
    ensure_control_dim(
        "runtime control paths",
        probe.control_dim(),
        surface.control_dim(),
    )?;
    let rate = codec.time_base().sample_rate();
    let sample_rate = NonZeroU32::new(rate.get())
        .ok_or_else(|| Error::validation("runtime diagnostic needs a non-zero sample rate"))?;

    let mut observations = Vec::with_capacity(probe.paths().len());
    for path in probe.paths() {
        let latent = bind_latent(codec, surface.project_path(path.tensor())?);
        let started = Instant::now();
        let pcm = codec.decode_generated(&latent, generated_conditioning)?;
        let elapsed = started.elapsed().as_secs_f64();
        let frames = NonZeroUsize::new(pcm.frames()).ok_or_else(|| {
            Error::validation("runtime diagnostic decoded an empty waveform chunk")
        })?;
        observations.push(RuntimeObservation::new(frames, elapsed)?);
    }
    RuntimePerformance::measure(sample_rate, &observations)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SensitivityDecodeTarget {
    Base,
    Perturbed,
}

/// Project one repeated control frame into a latent on the codec's clock.
fn project_control_frame<C>(
    codec: &C,
    surface: &LatentControlSurface,
    control_frame: &[f32],
    latent_frames: NonZeroUsize,
) -> Result<Latent<Continuous>>
where
    C: Clocked,
{
    let path = ControlPath::repeat_frame(control_frame, latent_frames)?;
    let seq = surface.project_path(path.tensor())?;
    Ok(bind_latent(codec, seq))
}

/// Bind a projected [`FrameSeq`] to the codec's clock.
fn bind_latent<C: Clocked>(codec: &C, seq: FrameSeq) -> Latent<Continuous> {
    Latent::new(seq, codec.time_base())
}

fn decode_descriptor_batch<C, D>(
    codec: &C,
    descriptor: &D,
    generated_conditioning: GeneratedDecodeConditioning,
    latents: &[Latent<Continuous>],
    descriptor_dim: &mut Option<usize>,
    out: &mut Vec<f64>,
) -> Result<()>
where
    C: BatchedAudioCodec,
    D: WaveformDescriptor,
{
    if latents.is_empty() {
        return Ok(());
    }
    let waveforms = codec.decode_generated_batch(latents, generated_conditioning)?;
    if waveforms.len() != latents.len() {
        return Err(Error::validation(format!(
            "batched VAE decode returned {} waveform(s), expected {}",
            waveforms.len(),
            latents.len()
        )));
    }
    for pcm in waveforms {
        let frame = descriptor.describe(&pcm)?;
        push_descriptor(frame, descriptor_dim, out)?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn flush_sensitivity_decode_batch<C, D>(
    codec: &C,
    descriptor: &D,
    generated_conditioning: GeneratedDecodeConditioning,
    targets: &mut Vec<SensitivityDecodeTarget>,
    latents: &mut Vec<Latent<Continuous>>,
    descriptor_dim: &mut Option<usize>,
    base_descriptors: &mut Vec<f64>,
    perturbed_descriptors: &mut Vec<f64>,
) -> Result<()>
where
    C: BatchedAudioCodec,
    D: WaveformDescriptor,
{
    if latents.is_empty() {
        return Ok(());
    }
    if targets.len() != latents.len() {
        return Err(Error::validation(format!(
            "sensitivity decode target count {} does not match latent count {}",
            targets.len(),
            latents.len()
        )));
    }
    let waveforms = codec.decode_generated_batch(latents, generated_conditioning)?;
    if waveforms.len() != targets.len() {
        return Err(Error::validation(format!(
            "batched VAE decode returned {} waveform(s), expected {}",
            waveforms.len(),
            targets.len()
        )));
    }
    for (target, pcm) in targets.iter().zip(waveforms) {
        let frame = descriptor.describe(&pcm)?;
        match target {
            SensitivityDecodeTarget::Base => {
                push_descriptor(frame, descriptor_dim, base_descriptors)?;
            }
            SensitivityDecodeTarget::Perturbed => {
                push_descriptor(frame, descriptor_dim, perturbed_descriptors)?;
            }
        }
    }
    targets.clear();
    latents.clear();
    Ok(())
}

fn total_kl_samples<C>(codec: &C, waveforms: &[Pcm], label: &str) -> Result<Vec<f64>>
where
    C: EncoderKlSampler,
{
    let mut samples = Vec::with_capacity(waveforms.len());
    for (index, pcm) in waveforms.iter().enumerate() {
        let mean_kl = codec.mean_kl_by_latent_dim(pcm)?;
        if mean_kl.is_empty() {
            return Err(Error::validation(format!(
                "{label} KL sample {index} has no latent dimensions"
            )));
        }
        let mut total = 0.0f64;
        for (dim, value) in mean_kl.iter().enumerate() {
            if !value.is_finite() || *value < 0.0 {
                return Err(Error::validation(format!(
                    "{label} KL sample {index} dimension {dim} must be finite and non-negative"
                )));
            }
            total += *value;
        }
        samples.push(finite_f64(total, "encoder KL total")?);
    }
    Ok(samples)
}

fn push_descriptor(
    frame: DescriptorFrame,
    descriptor_dim: &mut Option<usize>,
    out: &mut Vec<f64>,
) -> Result<()> {
    match *descriptor_dim {
        Some(expected) if frame.len() != expected => Err(Error::validation(format!(
            "waveform descriptor width changed from {expected} to {}",
            frame.len()
        ))),
        Some(_) => {
            out.extend(frame.into_values());
            Ok(())
        }
        None => {
            *descriptor_dim = Some(frame.len());
            out.extend(frame.into_values());
            Ok(())
        }
    }
}

fn ensure_control_dim(label: &str, actual: usize, expected: usize) -> Result<()> {
    if actual != expected {
        return Err(Error::validation(format!(
            "{label} have control_dim {actual}, expected {expected}"
        )));
    }
    Ok(())
}

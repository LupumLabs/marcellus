use std::fs;
use std::path::Path;

use helena::{Error, Pcm, Result};
use helena_infer::write_wav;

use crate::commands::evaluate_residual_probe::metrics::reconstructions;
use crate::commands::shared::path_string;
use crate::reports::{HaarDetailPreviewFileReport, HaarMacroPriorPreviewReport};

use super::HaarDetailEvaluationCoordinate;
use super::stochastic::SeededResiduals;

#[allow(clippy::too_many_arguments)]
pub(super) fn export_physical_previews(
    out: Option<&Path>,
    coordinates: &[HaarDetailEvaluationCoordinate],
    originals: &[Pcm],
    carriers: &[Pcm],
    identities: &[Pcm],
    contextual: &[Pcm],
    baseline_teacher: &[Pcm],
    baseline_rollout: &[Pcm],
    teacher_samples: &SeededResiduals,
    rollout_samples: &SeededResiduals,
) -> Result<Vec<HaarMacroPriorPreviewReport>> {
    let Some(out) = out else {
        return Ok(Vec::new());
    };
    let count = coordinates.len();
    if [
        originals.len(),
        carriers.len(),
        identities.len(),
        contextual.len(),
        baseline_teacher.len(),
        baseline_rollout.len(),
    ]
    .into_iter()
    .chain(
        teacher_samples
            .iter()
            .chain(rollout_samples)
            .map(|(_, residuals)| residuals.len()),
    )
    .any(|len| len != count)
    {
        return Err(Error::validation(
            "physical preview inputs do not share one excerpt count",
        ));
    }
    claim_output(out)?;
    let mut outputs = vec![
        (
            "four-channel-identity".to_owned(),
            reconstructions(carriers, identities)?,
        ),
        (
            "macro-context".to_owned(),
            reconstructions(carriers, contextual)?,
        ),
        (
            "direct-baseline-teacher-forced".to_owned(),
            reconstructions(carriers, baseline_teacher)?,
        ),
        (
            "direct-baseline-autoregressive".to_owned(),
            reconstructions(carriers, baseline_rollout)?,
        ),
    ];
    for ((seed, teacher), (_, rollout)) in teacher_samples.iter().zip(rollout_samples) {
        outputs.push((
            format!("teacher-forced-seed-{seed}"),
            reconstructions(carriers, teacher)?,
        ));
        outputs.push((
            format!("prior-seed-{seed}"),
            reconstructions(carriers, rollout)?,
        ));
    }
    coordinates
        .iter()
        .enumerate()
        .map(|(index, coordinate)| {
            let mut files = Vec::with_capacity(1 + outputs.len());
            let mut write = |control: String, pcm: &Pcm| -> Result<()> {
                files.push(write_preview(out, index, coordinate, control, pcm)?);
                Ok(())
            };
            write("original".to_owned(), &originals[index])?;
            for (control, residuals) in &outputs {
                write(control.clone(), &residuals[index])?;
            }
            Ok(preview_report(index, coordinate, files))
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
pub(super) fn export_previews(
    out: Option<&Path>,
    coordinates: &[HaarDetailEvaluationCoordinate],
    originals: &[Pcm],
    carriers: &[Pcm],
    identities: &[Pcm],
    contextual: &[Pcm],
    means: &[Pcm],
    samples: &[(u64, Vec<Pcm>)],
) -> Result<Vec<HaarMacroPriorPreviewReport>> {
    let Some(out) = out else {
        return Ok(Vec::new());
    };
    let count = coordinates.len();
    if [
        originals.len(),
        carriers.len(),
        identities.len(),
        contextual.len(),
        means.len(),
    ]
    .into_iter()
    .chain(samples.iter().map(|(_, residuals)| residuals.len()))
    .any(|len| len != count)
    {
        return Err(Error::validation(
            "macro prior preview inputs do not share one excerpt count",
        ));
    }
    claim_output(out)?;
    let identity_reconstructions = reconstructions(carriers, identities)?;
    let contextual_reconstructions = reconstructions(carriers, contextual)?;
    let mean_reconstructions = reconstructions(carriers, means)?;
    let sample_reconstructions = samples
        .iter()
        .map(|(seed, residuals)| Ok((*seed, reconstructions(carriers, residuals)?)))
        .collect::<Result<Vec<_>>>()?;
    coordinates
        .iter()
        .enumerate()
        .map(|(index, coordinate)| {
            let mut files = Vec::with_capacity(4 + samples.len());
            let mut outputs = vec![
                ("original".to_owned(), &originals[index]),
                (
                    "four-channel-identity".to_owned(),
                    &identity_reconstructions[index],
                ),
                (
                    "macro-context".to_owned(),
                    &contextual_reconstructions[index],
                ),
                ("prior-mean".to_owned(), &mean_reconstructions[index]),
            ];
            outputs.extend(
                sample_reconstructions
                    .iter()
                    .map(|(seed, residuals)| (format!("prior-seed-{seed}"), &residuals[index])),
            );
            for (control, pcm) in outputs {
                files.push(write_preview(out, index, coordinate, control, pcm)?);
            }
            Ok(preview_report(index, coordinate, files))
        })
        .collect()
}

fn claim_output(out: &Path) -> Result<()> {
    fs::create_dir(out).map_err(|error| {
        if error.kind() == std::io::ErrorKind::AlreadyExists {
            Error::validation(format!(
                "macro prior preview output already exists: {}",
                out.display()
            ))
        } else {
            Error::Io(error)
        }
    })
}

fn write_preview(
    out: &Path,
    index: usize,
    coordinate: &HaarDetailEvaluationCoordinate,
    control: String,
    pcm: &Pcm,
) -> Result<HaarDetailPreviewFileReport> {
    let path = out.join(format!(
        "excerpt-{index:02}-source-{:02}-block-{:02}-{control}.wav",
        coordinate.source_index, coordinate.block_index
    ));
    write_wav(pcm, &path)?;
    let bytes = fs::read(&path)?;
    Ok(HaarDetailPreviewFileReport {
        control,
        path: path_string(&path),
        sha256: helena::provenance::sha256_hex(&bytes),
    })
}

fn preview_report(
    index: usize,
    coordinate: &HaarDetailEvaluationCoordinate,
    files: Vec<HaarDetailPreviewFileReport>,
) -> HaarMacroPriorPreviewReport {
    HaarMacroPriorPreviewReport {
        index,
        source_index: coordinate.source_index,
        block_index: coordinate.block_index,
        start_frame: coordinate.start_frame,
        end_frame: coordinate.end_frame,
        files,
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use helena::{ChannelLayout, SampleRate};

    use super::*;

    #[test]
    fn preview_export_claims_output_and_preserves_coordinate_names() {
        let temporary = tempfile::tempdir().unwrap();
        let out = temporary.path().join("previews");
        let coordinate = HaarDetailEvaluationCoordinate {
            source_index: 2,
            block_index: 3,
            start_frame: 11,
            end_frame: 15,
        };
        let pcm = Pcm::new(
            SampleRate::new(NonZeroU32::new(48_000).unwrap()),
            ChannelLayout::Mono,
            vec![0.0; 4],
        )
        .unwrap();
        let waveforms = vec![pcm];

        let reports = export_previews(
            Some(&out),
            std::slice::from_ref(&coordinate),
            &waveforms,
            &waveforms,
            &waveforms,
            &waveforms,
            &waveforms,
            &[],
        )
        .unwrap();

        assert_eq!(reports.len(), 1);
        assert_eq!(reports[0].files.len(), 4);
        assert!(reports[0].files.iter().all(|file| {
            file.path.contains("excerpt-00-source-02-block-03-")
                && std::fs::metadata(&file.path).unwrap().is_file()
        }));
        let error = export_previews(
            Some(&out),
            &[coordinate],
            &waveforms,
            &waveforms,
            &waveforms,
            &waveforms,
            &waveforms,
            &[],
        )
        .unwrap_err();
        assert!(error.to_string().contains("already exists"));
    }
}

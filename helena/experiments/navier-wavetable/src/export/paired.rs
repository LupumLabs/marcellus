use std::fmt;
use std::path::Path;

use helena_io::StagedDir;
use navier_wavetable::{PAIRED_STROKE_WINDOW, Render, RenderError, Stroke, render_paired_stroke};

use super::{ExportError, MAX_FRAMES, invalid, publish, stage_triplet};

const MIN_REFERENCE_RMS: f64 = 0.01;
const MAX_PROJECTION_ERROR: f64 = 1e-6;

#[derive(Clone, Copy)]
struct History {
    prior: Stroke,
    label: &'static str,
    slugs: [&'static str; 3],
}

const HISTORIES: [History; 3] = [
    History {
        prior: Stroke::Neutral,
        label: "rest",
        slugs: [
            "paired-rest-release",
            "paired-rest-stroke-positive",
            "paired-rest-stroke-negative",
        ],
    },
    History {
        prior: Stroke::Positive,
        label: "prior-positive",
        slugs: [
            "paired-prior-positive-release",
            "paired-prior-positive-stroke-positive",
            "paired-prior-positive-stroke-negative",
        ],
    },
    History {
        prior: Stroke::Negative,
        label: "prior-negative",
        slugs: [
            "paired-prior-negative-release",
            "paired-prior-negative-stroke-positive",
            "paired-prior-negative-stroke-negative",
        ],
    },
];

#[derive(Debug)]
struct Response {
    projection: f64,
    onset: usize,
}

#[derive(Debug)]
pub(crate) struct PairedReport {
    reference_rms: f64,
    responses: [[Response; 2]; HISTORIES.len()],
}

impl fmt::Display for PairedReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let window = PAIRED_STROKE_WINDOW;
        writeln!(
            f,
            "Paired strokes at sample {}. Signed pre-quantization velocity projection over [{}, {}) against the rest positive contrast (RMS {:.9} of full scale)",
            window.start, window.start, window.end, self.reference_rms
        )?;
        for (history, [positive, negative]) in HISTORIES.iter().zip(&self.responses) {
            writeln!(
                f,
                "{} positive {:+.9} (onset sample {}), negative {:+.9} (onset sample {})",
                history.label,
                positive.projection,
                positive.onset,
                negative.projection,
                negative.onset
            )?;
        }
        write!(
            f,
            "Bitwise PCM prefix match over [0, {}) in every pair. Height is exactly zero in all nine renders. Rest release velocity is exactly zero.",
            window.start
        )
    }
}

pub(crate) fn export_paired(output: &Path) -> Result<PairedReport, ExportError> {
    export_paired_with(output, render_paired_stroke)
}

fn export_paired_with(
    output: &Path,
    mut render: impl FnMut(Stroke, Stroke) -> Result<Render, RenderError>,
) -> Result<PairedReport, ExportError> {
    publish(output, |staged| {
        let [rest, prior_positive, prior_negative] = HISTORIES;
        let (reference, rest_response) = {
            let audio = render_history(staged, rest, &mut render)?;
            let reference = Reference::from_rest(rest.slugs[1], &audio[0], &audio[1])?;
            let response = measure_history(rest, &audio, &reference)?;
            (reference, response)
        };
        let positive_response = measure_history(
            prior_positive,
            &render_history(staged, prior_positive, &mut render)?,
            &reference,
        )?;
        let negative_response = measure_history(
            prior_negative,
            &render_history(staged, prior_negative, &mut render)?,
            &reference,
        )?;
        Ok(PairedReport {
            reference_rms: reference.rms,
            responses: [rest_response, positive_response, negative_response],
        })
    })
}

fn render_history(
    staged: &mut StagedDir,
    history: History,
    render: &mut impl FnMut(Stroke, Stroke) -> Result<Render, RenderError>,
) -> Result<[Render; 3], ExportError> {
    let [release_slug, positive_slug, negative_slug] = history.slugs;
    let release = render_arm(staged, history.prior, Stroke::Neutral, release_slug, render)?;
    let positive = render_arm(
        staged,
        history.prior,
        Stroke::Positive,
        positive_slug,
        render,
    )?;
    check_prefix(positive_slug, &release, &positive)?;
    let negative = render_arm(
        staged,
        history.prior,
        Stroke::Negative,
        negative_slug,
        render,
    )?;
    check_prefix(negative_slug, &release, &negative)?;
    Ok([release, positive, negative])
}

fn render_arm(
    staged: &mut StagedDir,
    prior: Stroke,
    edit: Stroke,
    slug: &'static str,
    render: &mut impl FnMut(Stroke, Stroke) -> Result<Render, RenderError>,
) -> Result<Render, ExportError> {
    let audio = render(prior, edit).map_err(|source| ExportError::Render {
        gesture: slug,
        source,
    })?;
    if audio.height.len() != MAX_FRAMES || audio.velocity.len() != MAX_FRAMES {
        return Err(invalid(
            slug,
            format!(
                "expected exactly {MAX_FRAMES} aligned frames, got height={} and velocity={}",
                audio.height.len(),
                audio.velocity.len()
            ),
        ));
    }
    // Either sign of zero is exact silence and encodes to integer zero.
    if let Some(sample) = audio.height.iter().position(|&sample| sample != 0.0) {
        return Err(invalid(
            slug,
            format!("expected zero height at frame {sample}"),
        ));
    }
    if prior == Stroke::Neutral
        && edit == Stroke::Neutral
        && let Some(sample) = audio.velocity.iter().position(|&sample| sample != 0.0)
    {
        return Err(invalid(
            slug,
            format!("expected zero velocity in rest release at frame {sample}"),
        ));
    }
    stage_triplet(staged, slug, &audio)?;
    Ok(audio)
}

fn check_prefix(slug: &'static str, release: &Render, edited: &Render) -> Result<(), ExportError> {
    let cut = PAIRED_STROKE_WINDOW.start;
    for (pickup, reference, edited) in [
        ("height", &release.height, &edited.height),
        ("velocity", &release.velocity, &edited.velocity),
    ] {
        // The accepted f32 prefix must reproduce even the sign bit of zero.
        if let Some(sample) = reference[..cut]
            .iter()
            .zip(&edited[..cut])
            .position(|(&reference, &edited)| reference.to_bits() != edited.to_bits())
        {
            return Err(invalid(
                slug,
                format!("{pickup} PCM prefix differs at frame {sample}"),
            ));
        }
    }
    Ok(())
}

fn contrast<'a>(release: &'a Render, edited: &'a Render) -> impl Iterator<Item = f64> + 'a {
    release.velocity[PAIRED_STROKE_WINDOW]
        .iter()
        .zip(&edited.velocity[PAIRED_STROKE_WINDOW])
        .map(|(&release, &edited)| f64::from(edited) - f64::from(release))
}

struct Reference {
    contrast: Vec<f64>,
    squared_norm: f64,
    rms: f64,
}

impl Reference {
    fn from_rest(
        slug: &'static str,
        release: &Render,
        positive: &Render,
    ) -> Result<Self, ExportError> {
        let contrast: Vec<_> = contrast(release, positive).collect();
        let squared_norm = contrast.iter().map(|sample| sample * sample).sum::<f64>();
        let rms = (squared_norm / contrast.len() as f64).sqrt();
        if !rms.is_finite() || rms < MIN_REFERENCE_RMS {
            return Err(invalid(
                slug,
                format!("rest positive velocity contrast RMS {rms} is below {MIN_REFERENCE_RMS}"),
            ));
        }
        Ok(Self {
            contrast,
            squared_norm,
            rms,
        })
    }

    fn measure(
        &self,
        slug: &'static str,
        release: &Render,
        edited: &Render,
        expected: f64,
    ) -> Result<Response, ExportError> {
        let cut = PAIRED_STROKE_WINDOW.start;
        let mut onset = None;
        let mut dot = 0.0;
        for (offset, (delta, reference)) in
            contrast(release, edited).zip(&self.contrast).enumerate()
        {
            if delta != 0.0 && onset.is_none() {
                onset = Some(cut + offset);
            }
            dot += delta * reference;
        }
        let onset =
            onset.ok_or_else(|| invalid(slug, "missing velocity onset in the stroke window"))?;
        if onset == cut {
            return Err(invalid(
                slug,
                format!("velocity differs from release at the cut frame {cut}"),
            ));
        }
        let projection = dot / self.squared_norm;
        if !projection.is_finite() || (projection - expected).abs() > MAX_PROJECTION_ERROR {
            return Err(invalid(
                slug,
                format!(
                    "signed velocity projection {projection:+.9} differs from {expected:+} by more than {MAX_PROJECTION_ERROR}"
                ),
            ));
        }
        Ok(Response { projection, onset })
    }
}

fn measure_history(
    history: History,
    [release, positive, negative]: &[Render; 3],
    reference: &Reference,
) -> Result<[Response; 2], ExportError> {
    let [_, positive_slug, negative_slug] = history.slugs;
    Ok([
        reference.measure(positive_slug, release, positive, 1.0)?,
        reference.measure(negative_slug, release, negative, -1.0)?,
    ])
}

#[cfg(all(
    test,
    any(target_os = "macos", target_os = "android", target_os = "linux")
))]
mod tests {
    use super::*;
    use std::fs;

    fn fixture(prior: Stroke, edit: Stroke) -> Render {
        let signed = |stroke, value: f32| match stroke {
            Stroke::Neutral => 0.0,
            Stroke::Positive => value,
            Stroke::Negative => -value,
        };
        let mut velocity = vec![0.0; MAX_FRAMES];
        velocity[1..MAX_FRAMES - 1].fill(signed(prior, 0.125));
        let window = PAIRED_STROKE_WINDOW;
        for sample in &mut velocity[window.start + 1..window.end] {
            *sample += signed(edit, 0.25);
        }
        Render {
            height: vec![0.0; MAX_FRAMES],
            velocity,
        }
    }

    #[test]
    fn a_late_change_to_a_zero_sign_refuses_the_whole_set() {
        let root = tempfile::tempdir().unwrap();
        let output = root.path().join("paired");
        let error = export_paired_with(&output, |prior, edit| {
            let mut audio = fixture(prior, edit);
            if prior == Stroke::Negative && edit == Stroke::Negative {
                audio.velocity[0] = -0.0;
            }
            Ok(audio)
        })
        .unwrap_err();
        assert!(
            matches!(error, ExportError::InvalidRender { gesture: "paired-prior-negative-stroke-negative", message }
            if message == "velocity PCM prefix differs at frame 0")
        );
        assert!(fs::read_dir(root.path()).unwrap().next().is_none());
    }

    #[test]
    fn an_incomplete_render_height_leak_or_unqualified_contrast_refuses_publication() {
        for (fault, edit_to_change, detail) in [
            ("truncated", Stroke::Neutral, "expected exactly"),
            ("height leak", Stroke::Neutral, "expected zero height"),
            ("clip", Stroke::Positive, "would clip 24-bit PCM"),
            ("silent", Stroke::Positive, "below 0.01"),
            ("wrong sign", Stroke::Negative, "signed velocity projection"),
        ] {
            let root = tempfile::tempdir().unwrap();
            let output = root.path().join("paired");
            let error = export_paired_with(&output, |prior, edit| {
                let mut audio = fixture(prior, edit);
                if edit == edit_to_change {
                    match fault {
                        "truncated" => {
                            audio.height.pop();
                        }
                        "height leak" => audio.height[0] = f32::MIN_POSITIVE,
                        "clip" => audio.velocity[PAIRED_STROKE_WINDOW.end] = 1.0,
                        "silent" => audio.velocity.fill(0.0),
                        "wrong sign" => audio = fixture(prior, Stroke::Positive),
                        _ => unreachable!(),
                    }
                }
                Ok(audio)
            })
            .unwrap_err();
            assert!(
                matches!(error, ExportError::InvalidRender { ref message, .. }
                if message.contains(detail)),
                "{fault}: {error}"
            );
            assert!(fs::read_dir(root.path()).unwrap().next().is_none());
        }
    }
}

use std::fs;
use std::io::{self, Cursor, Write};
use std::path::{Path, PathBuf};

use helena_io::{AtomicWriteError, IoError, NamespaceMutationError, OwnerExclusiveDir, StagedDir};
use navier_wavetable::{CueOutcome, Gesture, Render, RenderError, SAMPLE_RATE};

mod paired;

pub(crate) use paired::export_paired;

const PCM_MIN: i32 = -(1 << 23);
const PCM_MAX: i32 = (1 << 23) - 1;
const PCM_SCALE: f64 = (1 << 23) as f64;
const MAX_FRAMES: usize = SAMPLE_RATE as usize * 4;

#[derive(Debug, thiserror::Error)]
pub(crate) enum ExportError {
    #[error("output must name a new directory inside an existing parent: {}", .0.display())]
    InvalidDestination(PathBuf),
    #[error("output already exists, leaving it untouched: {}", .0.display())]
    OutputExists(PathBuf),
    #[error("cannot inspect output {}: {source}", path.display())]
    InspectOutput {
        path: PathBuf,
        #[source]
        source: io::Error,
    },
    #[error("cannot open output parent {} as an owner-exclusive directory: {source}", path.display())]
    OpenParent {
        path: PathBuf,
        #[source]
        source: IoError,
    },
    #[error("cannot create private staging directory: {0}")]
    Stage(#[source] IoError),
    #[error("cannot render {gesture}: {source}")]
    Render {
        gesture: &'static str,
        #[source]
        source: RenderError,
    },
    #[error("invalid {gesture} render: {message}")]
    InvalidRender {
        gesture: &'static str,
        message: String,
    },
    #[error("cannot encode {file}: {source}")]
    Encode {
        file: String,
        #[source]
        source: hound::Error,
    },
    #[error("cannot stage {file}: {source}")]
    Write {
        file: String,
        #[source]
        source: AtomicWriteError<io::Error>,
    },
    #[error("cannot publish output {}: {source}", path.display())]
    Publish {
        path: PathBuf,
        #[source]
        source: NamespaceMutationError,
    },
    #[error("complete WAV set is already visible at {}, but parent synchronization failed: {source}; do not retry this destination", path.display())]
    PublishedButUnsynced {
        path: PathBuf,
        #[source]
        source: IoError,
    },
    #[error("{original}; private staging cleanup also failed: {source}")]
    Cleanup {
        original: Box<Self>,
        #[source]
        source: NamespaceMutationError,
    },
}

#[derive(Debug)]
struct PcmTriplet {
    height: Vec<i32>,
    velocity: Vec<i32>,
    mix: Vec<i32>,
}

pub(crate) fn export(output: &Path) -> Result<(), ExportError> {
    export_with(output, navier_wavetable::render)
}

fn export_with(
    output: &Path,
    mut render: impl FnMut(Gesture) -> Result<Render, RenderError>,
) -> Result<(), ExportError> {
    publish(output, |staged| {
        for gesture in Gesture::ALL {
            let slug = gesture.slug();
            let rendered = render(gesture).map_err(|source| ExportError::Render {
                gesture: slug,
                source,
            })?;
            stage_triplet(staged, slug, &rendered)?;
        }
        Ok(())
    })
}

pub(crate) fn export_guarded(output: &Path) -> Result<CueOutcome, ExportError> {
    export_guarded_with(output, || {
        let guarded = navier_wavetable::render_guarded_restrike()?;
        Ok((guarded.audio, guarded.cue))
    })
}

fn export_guarded_with<T>(
    output: &Path,
    render: impl FnOnce() -> Result<(Render, T), RenderError>,
) -> Result<T, ExportError> {
    publish(output, |staged| {
        let slug = "guarded-restrike";
        let (audio, cue) = render().map_err(|source| ExportError::Render {
            gesture: slug,
            source,
        })?;
        stage_triplet(staged, slug, &audio)?;
        Ok(cue)
    })
}

fn publish<T>(
    output: &Path,
    stage_set: impl FnOnce(&mut StagedDir) -> Result<T, ExportError>,
) -> Result<T, ExportError> {
    let name = output
        .file_name()
        .ok_or_else(|| ExportError::InvalidDestination(output.to_owned()))?;
    let parent_path = output
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    match fs::symlink_metadata(output) {
        Ok(_) => return Err(ExportError::OutputExists(output.to_owned())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(source) => {
            return Err(ExportError::InspectOutput {
                path: output.to_owned(),
                source,
            });
        }
    }
    let parent =
        OwnerExclusiveDir::open(parent_path).map_err(|source| ExportError::OpenParent {
            path: parent_path.to_owned(),
            source,
        })?;
    let mut staged = parent
        .create_staging_dir("navier-wavetable")
        .map_err(ExportError::Stage)?;
    let report = match stage_set(&mut staged) {
        Ok(report) => report,
        Err(original) => {
            return Err(match staged.discard() {
                Ok(()) => original,
                Err(source) => ExportError::Cleanup {
                    original: Box::new(original),
                    source,
                },
            });
        }
    };
    match staged.publish_new(name) {
        Ok(()) => Ok(report),
        Err(NamespaceMutationError::DurabilityUncertain(source)) => {
            Err(ExportError::PublishedButUnsynced {
                path: output.to_owned(),
                source,
            })
        }
        Err(source) => Err(ExportError::Publish {
            path: output.to_owned(),
            source,
        }),
    }
}

fn stage_triplet(
    staged: &mut StagedDir,
    slug: &'static str,
    audio: &Render,
) -> Result<(), ExportError> {
    let pcm = quantize(slug, audio)?;
    for (role, samples) in [
        ("mix", &pcm.mix),
        ("height", &pcm.height),
        ("velocity", &pcm.velocity),
    ] {
        write_wav(staged, &format!("{slug}-{role}.wav"), samples)?;
    }
    Ok(())
}

fn invalid(gesture: &'static str, message: impl Into<String>) -> ExportError {
    ExportError::InvalidRender {
        gesture,
        message: message.into(),
    }
}

fn quantize(gesture: &'static str, rendered: &Render) -> Result<PcmTriplet, ExportError> {
    let frames = rendered.height.len();
    if frames == 0 || frames != rendered.velocity.len() || frames > MAX_FRAMES {
        return Err(invalid(
            gesture,
            format!(
                "expected aligned nonempty tracks of at most {MAX_FRAMES} frames, got height={} and velocity={}",
                frames,
                rendered.velocity.len()
            ),
        ));
    }
    let mut pcm = PcmTriplet {
        height: Vec::with_capacity(frames),
        velocity: Vec::with_capacity(frames),
        mix: Vec::with_capacity(frames),
    };
    for (index, (&height, &velocity)) in rendered.height.iter().zip(&rendered.velocity).enumerate()
    {
        let height = quantize_sample(gesture, "height", index, height)?;
        let velocity = quantize_sample(gesture, "velocity", index, velocity)?;
        // Sum the quantized solos, rather than independently rounding a float mix.
        let mix = height
            .checked_add(velocity)
            .filter(|sample| (PCM_MIN..=PCM_MAX).contains(sample))
            .ok_or_else(|| {
                invalid(
                    gesture,
                    format!("mix would clip 24-bit PCM at frame {index}"),
                )
            })?;
        pcm.height.push(height);
        pcm.velocity.push(velocity);
        pcm.mix.push(mix);
    }
    Ok(pcm)
}

fn quantize_sample(
    gesture: &'static str,
    role: &str,
    index: usize,
    value: f32,
) -> Result<i32, ExportError> {
    let scaled = (f64::from(value) * PCM_SCALE).round();
    if !scaled.is_finite() || scaled < f64::from(PCM_MIN) || scaled > f64::from(PCM_MAX) {
        return Err(invalid(
            gesture,
            format!("{role} is nonfinite or would clip 24-bit PCM at frame {index}: {value}"),
        ));
    }
    Ok(scaled as i32)
}

fn write_wav(stage: &mut StagedDir, file: &str, samples: &[i32]) -> Result<(), ExportError> {
    // AtomicFileWriter deliberately exposes no Seek. Encode one bounded clip in
    // memory so the finalized RIFF header and payload enter the stage together.
    let mut buffer = Cursor::new(Vec::with_capacity(samples.len() * 3 + 128));
    let encode = (|| -> Result<(), hound::Error> {
        let mut wav = hound::WavWriter::new(
            &mut buffer,
            hound::WavSpec {
                channels: 1,
                sample_rate: SAMPLE_RATE,
                bits_per_sample: 24,
                sample_format: hound::SampleFormat::Int,
            },
        )?;
        for &sample in samples {
            wav.write_sample(sample)?;
        }
        wav.finalize()
    })();
    encode.map_err(|source| ExportError::Encode {
        file: file.to_owned(),
        source,
    })?;
    stage
        .write_new_atomic(file, |writer| writer.write_all(buffer.get_ref()))
        .map_err(|source| ExportError::Write {
            file: file.to_owned(),
            source,
        })
}

#[cfg(all(
    test,
    any(target_os = "macos", target_os = "android", target_os = "linux")
))]
mod tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};

    fn tiny_render() -> Render {
        Render {
            height: vec![0.0, 0.1, -0.25, 0.375, -0.4],
            velocity: vec![0.0, -0.2, 0.125, 0.125, -0.4],
        }
    }

    fn entries(path: &Path) -> Vec<std::ffi::OsString> {
        let mut entries = fs::read_dir(path)
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect::<Vec<_>>();
        entries.sort();
        entries
    }

    fn read_wav(path: &Path) -> (hound::WavSpec, Vec<i32>) {
        let mut wav = hound::WavReader::open(path).unwrap();
        (
            wav.spec(),
            wav.samples::<i32>().collect::<Result<_, _>>().unwrap(),
        )
    }

    fn assert_fixture_triplet(output: &Path, slug: &str) {
        let expected = quantize("fixture", &tiny_render()).unwrap();
        let mut decoded = Vec::new();
        for (role, expected_samples) in [
            ("height", &expected.height),
            ("velocity", &expected.velocity),
            ("mix", &expected.mix),
        ] {
            let (spec, samples) = read_wav(&output.join(format!("{slug}-{role}.wav")));
            assert_eq!(
                spec,
                hound::WavSpec {
                    channels: 1,
                    sample_rate: SAMPLE_RATE,
                    bits_per_sample: 24,
                    sample_format: hound::SampleFormat::Int
                }
            );
            assert_eq!(&samples, expected_samples);
            decoded.push(samples);
        }
        for ((&height, &velocity), &mix) in decoded[0].iter().zip(&decoded[1]).zip(&decoded[2]) {
            assert_eq!(mix - height - velocity, 0);
        }
    }

    #[test]
    fn published_wavs_are_lossless_aligned_and_sum_to_zero_residual() {
        let root = tempfile::tempdir().unwrap();
        let output = root.path().join("new");
        export_with(&output, |_| Ok(tiny_render())).unwrap();
        assert_eq!(entries(root.path()), [std::ffi::OsString::from("new")]);
        assert_eq!(entries(&output).len(), 9);
        for gesture in Gesture::ALL {
            assert_fixture_triplet(&output, gesture.slug());
        }
    }

    #[test]
    fn existing_directory_file_and_dangling_symlink_are_untouched() {
        for kind in ["directory", "file", "symlink"] {
            let root = tempfile::tempdir().unwrap();
            let output = root.path().join("existing");
            match kind {
                "directory" => {
                    fs::create_dir(&output).unwrap();
                    fs::write(output.join("sentinel"), b"keep").unwrap();
                }
                "file" => fs::write(&output, b"keep").unwrap(),
                "symlink" => symlink("missing-target", &output).unwrap(),
                _ => unreachable!(),
            }
            assert!(matches!(
                export_with(&output, |_| panic!("must reject before rendering")),
                Err(ExportError::OutputExists(_))
            ));
            assert!(matches!(
                export_guarded(&output),
                Err(ExportError::OutputExists(_))
            ));
            match kind {
                "directory" => assert_eq!(fs::read(output.join("sentinel")).unwrap(), b"keep"),
                "file" => assert_eq!(fs::read(&output).unwrap(), b"keep"),
                "symlink" => {
                    assert_eq!(fs::read_link(&output).unwrap(), Path::new("missing-target"))
                }
                _ => unreachable!(),
            }
            assert_eq!(entries(root.path()), [std::ffi::OsString::from("existing")]);
        }
    }

    #[test]
    fn concurrent_destination_creation_cannot_be_replaced() {
        let root = tempfile::tempdir().unwrap();
        let output = root.path().join("raced");
        let mut first = true;
        let error = export_with(&output, |_| {
            if first {
                fs::create_dir(&output).unwrap();
                first = false;
            }
            Ok(tiny_render())
        })
        .unwrap_err();
        assert!(matches!(error, ExportError::Publish { .. }));
        assert!(output.is_dir());
        assert!(entries(&output).is_empty());
        assert_eq!(entries(root.path()), [std::ffi::OsString::from("raced")]);
    }

    #[test]
    fn late_render_failure_discards_the_whole_staged_set() {
        let root = tempfile::tempdir().unwrap();
        let output = root.path().join("new");
        let mut calls = 0;
        let error = export_with(&output, |_| {
            calls += 1;
            if calls == 2 {
                Err(RenderError::Ceiling {
                    quantity: "injected render failure",
                    value: 2.0,
                    limit: 1.0,
                })
            } else {
                Ok(tiny_render())
            }
        })
        .unwrap_err();
        assert!(matches!(error, ExportError::Render { .. }));
        assert!(entries(root.path()).is_empty());
    }

    #[test]
    fn clipping_and_nonfinite_samples_fail_without_publishing() {
        for (height, velocity) in [
            (f32::NAN, 0.0),
            (0.0, f32::INFINITY),
            (1.0, 0.0),
            (-1.01, 0.0),
            (0.75, 0.75),
            (-0.75, -0.75),
        ] {
            let root = tempfile::tempdir().unwrap();
            let output = root.path().join("new");
            let invalid_audio = || Render {
                height: vec![height],
                velocity: vec![velocity],
            };
            let error = export_with(&output, |_| Ok(invalid_audio())).unwrap_err();
            assert!(matches!(error, ExportError::InvalidRender { .. }));
            let error = export_guarded_with(&output, || Ok((invalid_audio(), ()))).unwrap_err();
            assert!(matches!(
                error,
                ExportError::InvalidRender {
                    gesture: "guarded-restrike",
                    ..
                }
            ));
            assert!(entries(root.path()).is_empty());
        }
    }

    #[test]
    fn empty_misaligned_and_overlong_tracks_are_rejected() {
        for (height, velocity) in [
            (Vec::new(), Vec::new()),
            (vec![0.0], vec![0.0, 0.0]),
            (vec![0.0; MAX_FRAMES + 1], vec![0.0; MAX_FRAMES + 1]),
        ] {
            assert!(quantize("fixture", &Render { height, velocity }).is_err());
        }
    }

    #[test]
    fn pcm_extremes_round_trip_without_saturation() {
        let rendered = Render {
            height: vec![-1.0, (PCM_MAX as f64 / PCM_SCALE) as f32],
            velocity: vec![0.0, 0.0],
        };
        let pcm = quantize("fixture", &rendered).unwrap();
        assert_eq!(pcm.height, [PCM_MIN, PCM_MAX]);
        assert_eq!(pcm.mix, pcm.height);
    }

    #[test]
    fn unsuitable_or_missing_parents_fail_before_rendering() {
        let root = tempfile::tempdir().unwrap();
        let shared = root.path().join("shared");
        fs::create_dir(&shared).unwrap();
        fs::set_permissions(&shared, fs::Permissions::from_mode(0o777)).unwrap();
        assert!(matches!(
            export_with(&shared.join("new"), |_| panic!("must reject parent")),
            Err(ExportError::OpenParent { .. })
        ));
        fs::set_permissions(&shared, fs::Permissions::from_mode(0o700)).unwrap();
        assert!(matches!(
            export_with(&root.path().join("missing/new"), |_| panic!(
                "must reject parent"
            )),
            Err(ExportError::OpenParent { .. })
        ));
        assert!(entries(&shared).is_empty());
    }
}

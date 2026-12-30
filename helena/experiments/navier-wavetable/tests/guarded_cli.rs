#![cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]

use navier_wavetable::{Gesture, render};
use std::ffi::OsString;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

const WINDOW_START: usize = 19_776;
const CUE_SAMPLE: usize = 19_968;
const PCM_SCALE: f64 = (1 << 23) as f64;
const DESTINATION: &str = "guarded\nCue false report";

fn file_names(path: &Path) -> Vec<OsString> {
    let mut names: Vec<_> = fs::read_dir(path)
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    names.sort();
    names
}

fn read_pcm(path: &Path) -> Vec<i32> {
    let mut reader = hound::WavReader::open(path).unwrap();
    assert_eq!(
        reader.spec(),
        hound::WavSpec {
            channels: 1,
            sample_rate: 48_000,
            bits_per_sample: 24,
            sample_format: hound::SampleFormat::Int,
        }
    );
    let samples = reader
        .samples::<i32>()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(samples.len(), 192_000, "{}", path.display());
    samples
}

#[test]
fn guarded_restrike_reports_the_window_heard_in_its_published_wavs() {
    let parent = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_navier-wavetable"));
    command
        .current_dir(parent.path())
        .args(["--guarded-restrike", "--", DESTINATION]);
    let run = command.output().unwrap();
    assert!(run.status.success(), "{run:?}");
    let report = std::str::from_utf8(&run.stdout).unwrap();
    let mut lines = report.lines();
    assert_eq!(
        lines.next().unwrap(),
        format!("Exported 3 mono 24-bit PCM WAVs to {DESTINATION:?}")
    );
    let cue = lines
        .next()
        .unwrap_or_else(|| panic!("missing cue in {report:?}"));
    assert!(lines.next().is_none(), "{report}");
    assert!(
        cue.starts_with(&format!("Cue restrike at sample {CUE_SAMPLE} ")),
        "{cue}"
    );
    assert!(
        cue.contains(&format!("velocity samples [{WINDOW_START}, {CUE_SAMPLE})")),
        "{cue}"
    );
    let reported_mean: f64 = cue
        .split_once("signed mean ")
        .and_then(|(_, mean)| mean.strip_suffix(" of full scale"))
        .unwrap_or_else(|| panic!("missing signed mean in {cue:?}"))
        .parse()
        .unwrap();
    assert!(reported_mean.is_finite() && reported_mean > 0.017, "{cue}");

    let refused = command.output().unwrap();
    assert_eq!(refused.status.code(), Some(1));
    assert!(refused.stdout.is_empty());
    let diagnostic = std::str::from_utf8(&refused.stderr).unwrap();
    assert_eq!(diagnostic.lines().count(), 1, "{diagnostic}");
    assert!(diagnostic.contains("output already exists"), "{diagnostic}");
    assert!(diagnostic.contains(r"\nCue false report"), "{diagnostic}");

    let directory = parent.path().join(DESTINATION);
    assert_eq!(file_names(parent.path()), [OsString::from(DESTINATION)]);
    let names = [
        "guarded-restrike-height.wav",
        "guarded-restrike-mix.wav",
        "guarded-restrike-velocity.wav",
    ];
    assert_eq!(file_names(&directory), names.map(OsString::from));
    let [height, mix, velocity] = names.map(|name| read_pcm(&directory.join(name)));
    for frame in 0..mix.len() {
        assert_eq!(height[frame], 0, "height at frame {frame}");
        assert_eq!(
            mix[frame],
            height[frame] + velocity[frame],
            "mix at frame {frame}"
        );
    }

    let window = &velocity[WINDOW_START..CUE_SAMPLE];
    let sum: i64 = window.iter().copied().map(i64::from).sum();
    let pcm_mean = sum as f64 / window.len() as f64 / PCM_SCALE;
    assert!(
        (pcm_mean - reported_mean).abs() <= 0.5 / PCM_SCALE,
        "decoded mean {pcm_mean} and reported mean {reported_mean}"
    );

    let stroke = render(Gesture::StrokeRelease).unwrap();
    for (index, (&published, &reference)) in velocity[..CUE_SAMPLE]
        .iter()
        .zip(&stroke.velocity[..CUE_SAMPLE])
        .enumerate()
    {
        assert_eq!(
            published,
            (f64::from(reference) * PCM_SCALE).round() as i32,
            "release prefix sample {index}"
        );
    }
    let following = CUE_SAMPLE..CUE_SAMPLE + window.len();
    assert!(
        velocity[following.clone()]
            .iter()
            .zip(&stroke.velocity[following])
            .any(|(&published, &reference)| {
                (f64::from(published) - f64::from(reference) * PCM_SCALE).abs() > 0.5
            }),
        "restrike must affect the first cell after cue sample {CUE_SAMPLE}"
    );
}

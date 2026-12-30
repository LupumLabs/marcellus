#![cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

const CUT: usize = 38_400;
const END: usize = 42_240;
const FRAMES: usize = 192_000;
const PCM_SCALE: f64 = (1 << 23) as f64;
const HISTORIES: [&str; 3] = ["rest", "prior-positive", "prior-negative"];
const DESTINATION: &str = "-paired\nrest positive -1";

fn read_pcm(dir: &Path, file: &str) -> Vec<i32> {
    let mut reader = hound::WavReader::open(dir.join(file)).unwrap();
    assert_eq!(
        reader.spec(),
        hound::WavSpec {
            channels: 1,
            sample_rate: 48_000,
            bits_per_sample: 24,
            sample_format: hound::SampleFormat::Int,
        },
        "{file}"
    );
    let pcm = reader.samples().collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(pcm.len(), FRAMES, "{file}");
    pcm
}

fn read_history(dir: &Path, history: &str) -> [Vec<i32>; 3] {
    ["release", "stroke-positive", "stroke-negative"].map(|arm| {
        let [height, velocity, mix] = ["height", "velocity", "mix"]
            .map(|pickup| read_pcm(dir, &format!("paired-{history}-{arm}-{pickup}.wav")));
        assert!(height.iter().all(|&sample| sample == 0), "{history} {arm}");
        assert_eq!(mix, velocity, "{history} {arm}");
        velocity
    })
}

fn response(report: &str) -> (f64, usize) {
    let (projection, onset) = report.split_once(" (onset sample ").unwrap();
    (
        projection.parse().unwrap(),
        onset.strip_suffix(')').unwrap().parse().unwrap(),
    )
}

#[test]
fn paired_strokes_reports_signed_contrasts_in_aligned_published_wavs() {
    let parent = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_navier-wavetable"));
    command
        .current_dir(parent.path())
        .args(["--paired-strokes", "--", DESTINATION]);
    let run = command.output().unwrap();
    assert!(run.status.success(), "{run:?}");
    let report = std::str::from_utf8(&run.stdout).unwrap();
    let mut lines = report.lines();
    assert_eq!(
        lines.next().unwrap(),
        format!("Exported 27 mono 24-bit PCM WAVs to {DESTINATION:?}")
    );
    let rms: f64 = lines
        .next()
        .unwrap()
        .strip_prefix(&format!(
            "Paired strokes at sample {CUT}. Signed pre-quantization velocity projection over [{CUT}, {END}) against the rest positive contrast (RMS "
        ))
        .unwrap()
        .strip_suffix(" of full scale)")
        .unwrap()
        .parse()
        .unwrap();
    let dir = parent.path().join(DESTINATION);
    assert_eq!(fs::read_dir(parent.path()).unwrap().count(), 1);
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 27);
    let [rest, prior_positive, prior_negative] =
        HISTORIES.map(|history| read_history(&dir, history));
    let [rest_release, rest_positive, rest_negative] = &rest;
    assert!(rest_release.iter().all(|&sample| sample == 0));
    let reference_power: f64 = rest_positive[CUT..END]
        .iter()
        .map(|&sample| f64::from(sample).powi(2))
        .sum();
    let decoded_rms = (reference_power / (END - CUT) as f64).sqrt() / PCM_SCALE;
    assert!(rms > 0.01 && (rms - decoded_rms).abs() <= 1.0 / PCM_SCALE);

    for (history, [release, positive, negative]) in
        HISTORIES
            .into_iter()
            .zip([&rest, &prior_positive, &prior_negative])
    {
        let (reported_positive, reported_negative) = lines
            .next()
            .unwrap()
            .strip_prefix(&format!("{history} positive "))
            .unwrap()
            .split_once(", negative ")
            .unwrap();
        for (edit, sign, reading) in [
            (positive, 1, reported_positive),
            (negative, -1, reported_negative),
        ] {
            let (projection, onset) = response(reading);
            assert_eq!(&edit[..=CUT], &release[..=CUT], "{history} {sign}");
            assert_eq!(onset, CUT + 1, "{history} {sign}");
            assert_ne!(edit[onset], release[onset], "{history} {sign}");
            let mut dot = 0.0;
            for sample in CUT..FRAMES {
                let contrast = edit[sample] - release[sample];
                let reference = rest_positive[sample];
                let residual = (contrast - sign * reference).abs();
                assert!(
                    residual <= 2,
                    "{history} {sign} frame {sample} residual {residual}"
                );
                if sample < END {
                    dot += f64::from(contrast) * f64::from(reference);
                }
            }
            assert!((projection - f64::from(sign)).abs() <= 1e-6);
            assert!((projection - dot / reference_power).abs() <= 1e-6);
        }
    }
    assert_eq!(
        lines.next().unwrap(),
        format!(
            "Bitwise PCM prefix match over [0, {CUT}) in every pair. Height is exactly zero in all nine renders. Rest release velocity is exactly zero."
        )
    );
    assert!(lines.next().is_none(), "{report}");

    let [positive_release, positive_positive, positive_negative] = &prior_positive;
    let [negative_release, negative_positive, negative_negative] = &prior_negative;
    for (positive, negative) in [
        (rest_positive, rest_negative),
        (positive_release, negative_release),
        (positive_positive, negative_negative),
        (positive_negative, negative_positive),
    ] {
        assert!(
            positive
                .iter()
                .zip(negative)
                .all(|(&pos, &neg)| pos == -neg)
        );
    }
    assert!(
        positive_release[CUT..END]
            .iter()
            .any(|&sample| f64::from(sample.abs()) > 0.001 * PCM_SCALE)
    );

    let refused = command.output().unwrap();
    assert_eq!(refused.status.code(), Some(1));
    assert!(refused.stdout.is_empty());
    let diagnostic = std::str::from_utf8(&refused.stderr).unwrap();
    assert_eq!(diagnostic.lines().count(), 1, "{diagnostic}");
    assert!(diagnostic.contains("output already exists"), "{diagnostic}");
    assert!(diagnostic.contains(r"\nrest positive -1"), "{diagnostic}");

    let default_dir = parent.path().join("gestures");
    let default = Command::new(env!("CARGO_BIN_EXE_navier-wavetable"))
        .current_dir(parent.path())
        .arg("gestures")
        .output()
        .unwrap();
    assert!(default.status.success(), "{default:?}");
    assert_eq!(
        default.stdout,
        b"Exported 9 mono 24-bit PCM WAVs to gestures\n"
    );
    assert_eq!(fs::read_dir(&default_dir).unwrap().count(), 9);
    assert_eq!(
        positive_release,
        &read_pcm(&default_dir, "stroke-release-velocity.wav")
    );
    assert_eq!(
        positive_positive,
        &read_pcm(&default_dir, "restrike-velocity.wav")
    );
}

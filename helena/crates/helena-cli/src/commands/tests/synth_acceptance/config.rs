use super::*;

pub(super) fn write_acceptance_config(dir: &Path, active_rank: &Path, audio: &str) -> PathBuf {
    write_acceptance_config_with_options(dir, active_rank, audio, "", "", "", "")
}

pub(super) fn write_acceptance_config_with_thresholds(
    dir: &Path,
    active_rank: &Path,
    audio: &str,
    thresholds: &str,
) -> PathBuf {
    write_acceptance_config_with_options(dir, active_rank, audio, "", thresholds, "", "")
}

pub(super) fn write_acceptance_config_with_ood_settings(
    dir: &Path,
    active_rank: &Path,
    audio: &str,
    ood_kl_settings: &str,
) -> PathBuf {
    write_acceptance_config_with_options(dir, active_rank, audio, "", "", "", ood_kl_settings)
}

pub(super) fn write_acceptance_config_with_runtime_settings(
    dir: &Path,
    active_rank: &Path,
    audio: &str,
    runtime_settings: &str,
) -> PathBuf {
    write_acceptance_config_with_options(dir, active_rank, audio, "", "", runtime_settings, "")
}

pub(super) fn write_acceptance_config_with_generated_conditioning(
    dir: &Path,
    active_rank: &Path,
    audio: &str,
    generated_conditioning: &str,
) -> PathBuf {
    write_acceptance_config_with_options(
        dir,
        active_rank,
        audio,
        generated_conditioning,
        "",
        "",
        "",
    )
}

fn write_acceptance_config_with_options(
    dir: &Path,
    active_rank: &Path,
    audio: &str,
    generated_conditioning: &str,
    thresholds: &str,
    runtime_settings: &str,
    ood_kl_settings: &str,
) -> PathBuf {
    let path = dir.join("acceptance.toml");
    fs::write(
        &path,
        format!(
            r#"active_rank = "{}"
descriptor = "waveform-summary"
{generated_conditioning}
{thresholds}

[[sweeps]]
axis = 0
low = -0.25
high = 0.25
steps = 3
chunk_latent_frames = 1

[sensitivity]
control_points = [[0.0], [0.1]]
epsilon = 0.05
chunk_latent_frames = 1

[runtime]
{runtime_settings}
paths = [
  [[0.0]],
  [[0.0], [0.1]],
]

[ood_kl]
in_domain_audio = ["{audio}"]
probe_audio = ["{audio}"]
{ood_kl_settings}
"#,
            active_rank.display()
        ),
    )
    .unwrap();
    path
}

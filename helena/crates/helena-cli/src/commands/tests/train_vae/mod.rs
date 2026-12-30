use super::*;

pub(super) fn write_vae_config(dir: &Path, sample_rate: u32) -> PathBuf {
    let path = dir.join("vae.toml");
    fs::write(
        &path,
        format!(
            r#"beta = 0.0

[[reconstruction_resolutions]]
window = 2
hop = 1

[vae.encoder]
latent_dim = 2
in_channels = 1
base_channels = 4
dilations = [1]
kernel_size = 3
bias = true

[[vae.encoder.stages]]
out_channels = 4
ratio = 2

[vae.decoder]
latent_dim = 2
bands = 4
base_channels = 4
dilations = [1]
kernel_size = 3
bias = true

[[vae.decoder.stages]]
out_channels = 4
ratio = 1

[vae.synth]
sample_rate = {sample_rate}
channels = 1
bands = 4
filter_taps = 3
hop = 2
noise_len = 16
low_hz = 0.5
seed = 1
"#
        ),
    )
    .unwrap();
    path
}

mod architecture;
mod manifest;
mod run_report;
mod validation;

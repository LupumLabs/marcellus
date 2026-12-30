use std::num::NonZeroU32;

use helena::{AnyLatent, Continuous, FrameSeq, Latent, SampleRate, TimeBase};
use helena_infer::write_latent;

use super::*;

mod artifact;
mod validation;

/// A latent clock for test sidecars: 8 Hz over a stride of 1 (the fixture rate).
fn clock() -> TimeBase {
    TimeBase::new(
        SampleRate::new(NonZeroU32::new(8).unwrap()),
        NonZeroU32::new(1).unwrap(),
    )
}

fn write_continuous_sidecar(dir: &Path, name: &str, shape: [usize; 2], values: Vec<f32>) {
    let seq = FrameSeq::new(shape[0], shape[1], values).unwrap();
    let latent = AnyLatent::from(Latent::<Continuous>::new(seq, clock()));
    write_latent(&latent, dir.join(name)).unwrap();
}

fn run_fit_stats(latents: PathBuf, out: PathBuf) -> helena::Result<serde_json::Value> {
    let mut buf = Vec::new();
    run(
        Cli {
            command: Command::FitStats(FitStatsArgs {
                latents,
                out,
                eps: None,
            }),
        },
        &mut buf,
    )?;
    Ok(serde_json::from_slice(&buf).unwrap())
}

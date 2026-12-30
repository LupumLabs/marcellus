use std::num::NonZeroUsize;

use helena::{Error, Result};
use helena_infer::{ControlPath, RuntimeProbe};
use serde::Deserialize;

use super::nonzero;
use path::{MAX_RUNTIME_LATENT_FRAMES, held_control_matrix};

mod path;

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct RuntimeConfig {
    #[serde(default = "default_runtime_hold_latent_frames")]
    hold_latent_frames: usize,
    paths: Vec<Vec<Vec<f32>>>,
}

impl RuntimeConfig {
    pub(super) fn build(&self) -> Result<RuntimePlan> {
        if self.paths.is_empty() {
            return Err(Error::validation(
                "runtime probe needs at least one control path",
            ));
        }
        let hold_latent_frames = nonzero(self.hold_latent_frames, "runtime hold_latent_frames")?;
        let mut paths = Vec::with_capacity(self.paths.len());
        let mut path_latent_frames = Vec::with_capacity(self.paths.len());
        let mut total_latent_frames = 0usize;
        for (index, path) in self.paths.iter().enumerate() {
            let label = format!("runtime path {index}");
            let path = ControlPath::new(held_control_matrix(path, hold_latent_frames, &label)?)?;
            let path_frames = path.frames().get();
            total_latent_frames = total_latent_frames
                .checked_add(path_frames)
                .ok_or_else(|| Error::validation("runtime latent frame count overflows usize"))?;
            if total_latent_frames > MAX_RUNTIME_LATENT_FRAMES {
                return Err(Error::validation(format!(
                    "runtime paths expand to {total_latent_frames} latent frame(s), limit is \
                     {MAX_RUNTIME_LATENT_FRAMES}"
                )));
            }
            path_latent_frames.push(path_frames);
            paths.push(path);
        }
        Ok(RuntimePlan {
            probe: RuntimeProbe::new(paths)?,
            hold_latent_frames,
            path_latent_frames,
            total_latent_frames,
        })
    }
}

pub(in crate::commands::synth_acceptance) struct RuntimePlan {
    probe: RuntimeProbe,
    hold_latent_frames: NonZeroUsize,
    path_latent_frames: Vec<usize>,
    total_latent_frames: usize,
}

impl RuntimePlan {
    pub(in crate::commands::synth_acceptance) fn probe(&self) -> &RuntimeProbe {
        &self.probe
    }

    pub(in crate::commands::synth_acceptance) fn hold_latent_frames(&self) -> NonZeroUsize {
        self.hold_latent_frames
    }

    pub(in crate::commands::synth_acceptance) fn path_latent_frames(&self) -> &[usize] {
        &self.path_latent_frames
    }

    pub(in crate::commands::synth_acceptance) fn total_latent_frames(&self) -> usize {
        self.total_latent_frames
    }
}

fn default_runtime_hold_latent_frames() -> usize {
    1
}

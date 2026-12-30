use std::io::Write;

use helena::Result;

use crate::commands::InitArgs;
use crate::commands::shared::write_json;

mod project;
mod report;

use project::{InitPlan, InitTemplates};
use report::init_report;

pub(super) fn init(args: InitArgs, stdout: &mut impl Write) -> Result<()> {
    let plan = InitPlan::new(args.path);
    plan.create(InitTemplates {
        config: STARTER_CONFIG,
        manifest: STARTER_MANIFEST,
    })?;

    let report = init_report(&plan);
    write_json(stdout, &report)
}

const STARTER_CONFIG: &str = r#"project = "helena"
experiment_name = "demo"
sample_rate = 16000
clip_duration_seconds = 1.0

[source_data]
type = "tabular"
path = "data/manifest.json"
alignment = "paired"

[target_audio]
path = "data/audio"

[target_audio.segmentation]
window_seconds = 1.0
overlap_seconds = 0.0

[data_encoder]
type = "vector"
latent_dim = 2

[audio_codec]
type = "pcm"
latent_type = "continuous"
freeze = true
frame_size = 1
channels = 1

[conditional_generator]
type = "mlp"

[training]
batch_size = 1
learning_rate = 0.001
max_steps = 1
seed = 0

[generation]
temperature = 1.0
guidance_scale = 1.0
num_candidates = 1
"#;
// The starter config is parsed by `RawExperimentConfig` in tests. The string
// tags are part of the wire format; `frame_size` and `channels` land in codec
// extra fields.

const STARTER_MANIFEST: &str = r#"{
  "dataset_id": "demo",
  "version": "0.1.0",
  "source_type": "tabular",
  "paired_audio": true,
  "sample_rate": 16000,
  "items": []
}
"#;

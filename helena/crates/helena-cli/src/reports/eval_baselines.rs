use helena::Pcm;
use serde::Serialize;

use super::{CodecReport, ManifestReport};

#[derive(Debug, Serialize)]
pub(crate) struct EvalBaselinesReport {
    pub project: String,
    pub experiment_name: String,
    pub manifest: ManifestReport,
    pub codec: CodecReport,
    pub systems: Vec<String>,
    pub random_seed: u64,
    pub output_dir: String,
    pub config_hash: String,
    pub outputs: Vec<EvalBaselineOutputReport>,
}

#[derive(Debug, Serialize)]
pub(crate) struct EvalBaselineOutputReport {
    pub item_id: String,
    pub item_index: usize,
    pub system: String,
    pub target_item_id: String,
    pub target_item_index: usize,
    pub wav: String,
    pub waveform: WaveformFileReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct WaveformFileReport {
    /// Frames per channel.
    pub frames: usize,
    pub channels: u16,
    pub sample_rate: u32,
}

impl From<&Pcm> for WaveformFileReport {
    fn from(pcm: &Pcm) -> Self {
        Self {
            frames: pcm.frames(),
            channels: pcm.channels() as u16,
            sample_rate: pcm.rate().get(),
        }
    }
}

use std::fs;
use std::path::{Path, PathBuf};

use super::*;

mod checkpoints;
mod fixtures;

use checkpoints::*;
use fixtures::*;

mod active_rank;
mod bakeoff;
mod diversity;
mod encode_audio;
mod eval_baselines;
mod evaluate;
mod evaluate_vae_residual_split;
mod fit_stats;
mod generate;
mod ingest;
mod init;
#[cfg(feature = "meta-eval")]
mod judge;
#[cfg(feature = "meta-eval")]
mod meta_eval;
mod preserve;
mod sweep;
mod synth_acceptance;
mod train;
mod train_residual_probe;
mod train_vae;
mod vae_export_latents;
mod vae_preview;
mod vae_reconstruct;
mod waveform_overfit;

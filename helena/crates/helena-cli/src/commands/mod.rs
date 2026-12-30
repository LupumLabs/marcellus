use std::io::Write;

use helena::Result;

#[cfg(test)]
use clap::Parser;
#[cfg(test)]
use std::num::NonZeroUsize;

mod active_rank;
mod active_rank_artifact;
mod args;
mod bakeoff;
mod diversity;
mod encode_audio;
mod eval_baselines;
mod evaluate;
mod evaluate_haar_detail_adapter;
mod evaluate_haar_detail_adapter_training_codes;
mod evaluate_haar_detail_probe;
mod evaluate_haar_macro_attention;
mod evaluate_haar_macro_prior;
mod evaluate_residual_probe;
mod evaluate_vae_residual_split;
mod fit_stats;
mod generate;
mod haar_detail_preview;
mod haar_detail_split;
mod ingest;
mod init;
#[cfg(feature = "meta-eval")]
mod judge;
#[cfg(feature = "meta-eval")]
mod judgment_input;
#[cfg(feature = "meta-eval")]
mod meta_eval;
mod multisect;
mod preserve;
mod shared;
mod sweep;
mod synth_acceptance;
mod train;
mod train_haar_detail_adapter;
mod train_haar_detail_probe;
mod train_haar_macro_attention;
mod train_haar_macro_prior;
mod train_residual_probe;
mod train_vae;
mod vae_audio_inputs;
mod vae_export_latents;
mod vae_preview;
pub use args::HaarMacroPriorEvaluationPopulation;
mod vae_reconstruct;
mod waveform_overfit;

#[cfg(test)]
use args::parse_guidance_schedule;
pub use args::*;

pub fn run(cli: Cli, stdout: &mut impl Write) -> Result<()> {
    match cli.command {
        Command::Init(args) => init::init(args, stdout),
        Command::Ingest(args) => ingest::ingest(args, stdout),
        Command::EncodeAudio(args) => encode_audio::encode_audio(args, stdout),
        Command::FitStats(args) => fit_stats::fit_stats(args, stdout),
        Command::Train(args) => train::train(args, stdout),
        Command::TrainResidualProbe(args) => {
            train_residual_probe::train_residual_probe(args, stdout)
        }
        Command::TrainHaarDetailProbe(args) => {
            train_haar_detail_probe::train_haar_detail_probe(args, stdout)
        }
        Command::TrainHaarMacroAttention(args) => {
            train_haar_macro_attention::train_haar_macro_attention(args, stdout)
        }
        Command::TrainHaarMacroPrior(args) => {
            train_haar_macro_prior::train_haar_macro_prior(args, stdout)
        }
        Command::TrainHaarDetailAdapter(args) => {
            train_haar_detail_adapter::train_haar_detail_adapter(args, stdout)
        }
        Command::EvaluateResidualProbe(args) => {
            evaluate_residual_probe::evaluate_residual_probe(args, stdout)
        }
        Command::EvaluateHaarDetailProbe(args) => {
            evaluate_haar_detail_probe::evaluate_haar_detail_probe(args, stdout)
        }
        Command::EvaluateHaarMacroAttention(args) => {
            evaluate_haar_macro_attention::evaluate_haar_macro_attention(args, stdout)
        }
        Command::EvaluateHaarMacroPrior(args) => {
            evaluate_haar_macro_prior::evaluate_haar_macro_prior(args, stdout)
        }
        Command::EvaluateHaarDetailAdapter(args) => {
            evaluate_haar_detail_adapter::evaluate_haar_detail_adapter(args, stdout)
        }
        Command::EvaluateHaarDetailAdapterTrainingCodes(args) => {
            evaluate_haar_detail_adapter_training_codes::evaluate_haar_detail_adapter_training_codes(
                args, stdout,
            )
        }
        Command::EvaluateVaeResidualSplit(args) => {
            evaluate_vae_residual_split::evaluate_vae_residual_split(args, stdout)
        }
        Command::TrainVae(args) => train_vae::train_vae(args, stdout),
        Command::Multisect(args) => multisect::multisect(args, stdout),
        Command::WaveformOverfit(args) => waveform_overfit::waveform_overfit(args, stdout),
        Command::ActiveRank(args) => active_rank::active_rank(args, stdout),
        Command::VaePreview(args) => vae_preview::vae_preview(args, stdout),
        Command::VaeReconstruct(args) => vae_reconstruct::vae_reconstruct(args, stdout),
        Command::VaeExportLatents(args) => vae_export_latents::vae_export_latents(args, stdout),
        Command::SynthAcceptance(args) => synth_acceptance::synth_acceptance(args, stdout),
        Command::Generate(args) => generate::generate(args, stdout),
        Command::EvalBaselines(args) => eval_baselines::eval_baselines(args, stdout),
        Command::Evaluate(args) => evaluate::evaluate(args, stdout),
        Command::Diversity(args) => diversity::diversity(args, stdout),
        Command::Bakeoff(args) => bakeoff::bakeoff(args, stdout),
        #[cfg(feature = "meta-eval")]
        Command::Judge(args) => judge::judge(args, stdout),
        #[cfg(feature = "meta-eval")]
        Command::MetaEval(args) => meta_eval::meta_eval(args, stdout),
        Command::Sweep(args) => sweep::sweep(args, stdout),
        Command::Preserve(args) => preserve::preserve(args, stdout),
    }
}

#[cfg(test)]
mod tests;

use std::fs;
use std::path::Path;

use helena::{Error, Result};
use helena_infer::{EvalBaselinePlan, EvalBaselineSystem, RuleBasedSonificationSpec, write_wav};

use crate::commands::shared::{ResolvedContext, path_string};
use crate::reports::{EvalBaselineOutputReport, WaveformFileReport};

use super::inputs::BaselineInputs;

pub(super) fn write_baseline_outputs(
    out_dir: &Path,
    ctx: &ResolvedContext,
    plan: &EvalBaselinePlan,
    inputs: &BaselineInputs,
) -> Result<Vec<EvalBaselineOutputReport>> {
    fs::create_dir_all(out_dir)?;
    for &system in plan.systems() {
        fs::create_dir_all(out_dir.join(system.as_str()))?;
    }

    let mut outputs = Vec::with_capacity(ctx.manifest.items().len() * plan.systems().len());
    for (source_index, source_item) in ctx.manifest.items().iter().enumerate() {
        for &system in plan.systems() {
            let target_index = plan.target_index(system, source_index)?;
            let target_item = &ctx.manifest.items()[target_index];
            let wav = out_dir
                .join(system.as_str())
                .join(format!("{source_index:06}.wav"));
            match system {
                EvalBaselineSystem::RuleBasedSonification => {
                    let frames = inputs.rule_based_frames(
                        source_index,
                        ctx.spec.sample_rate(),
                        ctx.spec.clip_duration_seconds(),
                        source_item.duration_seconds(),
                    )?;
                    let spec =
                        RuleBasedSonificationSpec::new(ctx.spec.sample_rate().get(), frames)?;
                    let source = &inputs
                        .sources()
                        .expect("rule-based system loads source tensors")
                        .items()[source_index];
                    let pcm = spec.sonify(source)?;
                    write_wav(&pcm, &wav)?;
                    outputs.push(EvalBaselineOutputReport {
                        item_id: source_item.id().to_owned(),
                        item_index: source_index,
                        system: system.as_str().to_owned(),
                        target_item_id: target_item.id().to_owned(),
                        target_item_index: target_index,
                        wav: path_string(&wav),
                        waveform: WaveformFileReport::from(&pcm),
                    });
                }
                _ if system.uses_target_audio() => {
                    let pcm = inputs
                        .target(target_index)
                        .expect("target-audio systems load codec-round-tripped targets");
                    write_wav(pcm, &wav)?;
                    outputs.push(EvalBaselineOutputReport {
                        item_id: source_item.id().to_owned(),
                        item_index: source_index,
                        system: system.as_str().to_owned(),
                        target_item_id: target_item.id().to_owned(),
                        target_item_index: target_index,
                        wav: path_string(&wav),
                        waveform: WaveformFileReport::from(pcm),
                    });
                }
                _ => {
                    return Err(Error::Unsupported(format!(
                        "eval-baselines system {} is not wired in the CLI",
                        system.as_str()
                    )));
                }
            }
        }
    }
    Ok(outputs)
}

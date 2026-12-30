use std::fs;
use std::io::Write;

use helena::{AnyLatent, AudioEncoder, Error, Result};
use helena_data::cache::SidecarKey;
use helena_infer::write_latent;

use crate::audio::read_audio;
use crate::commands::EncodeAudioArgs;
use crate::commands::shared::{ResolvedContext, sidecar_filename, write_json};
use crate::reports::LatentFileReport;

mod report;

use report::{EncodeAudioReportSpec, encode_audio_report};

pub(super) fn encode_audio(args: EncodeAudioArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;
    let segmentation = ctx.spec.target_audio().segmentation();

    fs::create_dir_all(&args.out)?;
    let mut files = Vec::new();
    for (item_index, item) in ctx.manifest.items().iter().enumerate() {
        let audio_path = item
            .audio_path()
            .map(|p| p.join(&ctx.root))
            .ok_or_else(|| {
                Error::validation(format!(
                    "item {} has no audio_path; encode-audio requires paired target audio",
                    item.id()
                ))
            })?;
        let pcm = read_audio(&audio_path)?;
        let pcm = helena_data::audio::resample(&pcm, ctx.spec.sample_rate())?;
        let windows = helena_data::audio::segment(
            &pcm,
            segmentation.window_seconds(),
            segmentation.overlap_seconds(),
        )?;
        if windows.is_empty() {
            return Err(Error::validation(format!(
                "item {} produced no full audio windows",
                item.id()
            )));
        }
        for (window_index, window) in windows.iter().enumerate() {
            let latent = AnyLatent::from(ctx.codec.encode(window)?);
            let key = SidecarKey::new(item_index, window_index);
            let file = args.out.join(sidecar_filename(key));
            write_latent(&latent, &file)?;
            files.push(LatentFileReport::new(
                item.id(),
                item_index,
                window_index,
                &file,
                &latent,
            ));
        }
    }

    let report = encode_audio_report(EncodeAudioReportSpec {
        ctx: &ctx,
        output_dir: &args.out,
        files,
    });
    write_json(stdout, &report)
}

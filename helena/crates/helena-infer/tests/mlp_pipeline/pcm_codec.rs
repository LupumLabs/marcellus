use std::num::NonZeroU32;

use helena::AudioEncoder;
use helena_data::PcmCodec;

use super::*;

#[test]
fn baseline_generator_runs_through_pcm_codec() {
    let device = seeded_device();
    let codec = PcmCodec::new(
        SampleRate::try_from(16_000).unwrap(),
        ChannelLayout::Mono,
        NonZeroU32::new(4).unwrap(),
    );
    // The generator emits `row_width` per frame on the codec's clock, so the
    // codec decodes each latent row to `frame_size` PCM samples.
    let generator = MlpGeneratorConfig::new(2, 8, codec.row_width(), codec.time_base())
        .init(&device)
        .unwrap();
    let pipeline = GenerationPipeline::new(VectorEncoder, generator, codec);

    let source = source();
    let params = deterministic(0.1);
    let context = context("pcm", "pcm");
    let run = pipeline.generate_run(&source, &params, context).unwrap();

    assert_eq!(run.pcm.rate().get(), 16_000);
    assert_eq!(run.pcm.channels(), 1);
    // 0.1 s at 4000 latent frames/second (16 kHz / stride 4), 4 samples/frame.
    assert_eq!(run.pcm.frames(), 1_600);
    assert!((run.pcm.duration_seconds() - 0.1).abs() < 1e-6);

    // The codec round-trips the decoded waveform back to the generated latent.
    let latent = run.latent.downcast::<Continuous>().unwrap();
    let reencoded = pipeline
        .decoder
        .encode(&pipeline.decoder.decode(&latent).unwrap())
        .unwrap();
    assert_eq!(reencoded, latent);
}

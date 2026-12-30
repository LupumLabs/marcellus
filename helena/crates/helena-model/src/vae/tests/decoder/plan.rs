use super::*;

#[test]
fn noiseband_lookahead_is_one_amplitude_frame() {
    let config = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 4);
    assert_eq!(config.noiseband_lookahead_frames(), helena::Frames(1));
    let plan = config.plan().unwrap();
    assert_eq!(plan.lookahead(), helena::Frames(0));
}

#[test]
fn plan_total_stride_is_one_for_the_upsampling_decoder() {
    let config = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(4, 2), DecoderStageConfig::new(8, 3)],
        4,
    );
    let plan = config.plan().unwrap();
    assert_eq!(plan.total_stride().unwrap(), 1);
    assert_eq!(plan.total_upsample().unwrap(), 6);
}

#[test]
fn total_upsample_and_frames_out() {
    let config = DecoderConfig::new(
        2,
        vec![
            DecoderStageConfig::new(4, 4),
            DecoderStageConfig::new(8, 2),
            DecoderStageConfig::new(16, 3),
        ],
        6,
    );
    assert_eq!(config.total_upsample(), 24);
    assert_eq!(config.frames_out(5), 120);

    let pathological = DecoderConfig::new(
        2,
        vec![
            DecoderStageConfig::new(4, usize::MAX),
            DecoderStageConfig::new(4, usize::MAX),
        ],
        4,
    );
    assert_eq!(pathological.total_upsample(), usize::MAX);
    assert_eq!(pathological.frames_out(2), usize::MAX);
}

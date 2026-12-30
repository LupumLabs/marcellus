use super::*;

#[test]
fn built_encoder_total_stride_matches_its_plan() {
    let config = EncoderConfig::new(
        3,
        vec![
            EncoderStageConfig::new(8, 4),
            EncoderStageConfig::new(16, 2),
        ],
    )
    .with_base_channels(4)
    .with_dilations(vec![1, 3])
    .with_kernel_size(3);

    let plan = config.plan().unwrap();
    let encoder = config.try_init(&crate::cpu_device()).unwrap();
    assert_eq!(
        plan.total_stride().unwrap() as usize,
        encoder.total_stride()
    );
    assert_eq!(encoder.total_stride(), 8);
    assert_eq!(plan.lookahead(), helena::Frames(0));
}

#[test]
fn total_stride_and_frames_out() {
    let config = EncoderConfig::new(
        2,
        vec![
            EncoderStageConfig::new(4, 4),
            EncoderStageConfig::new(8, 2),
            EncoderStageConfig::new(16, 3),
        ],
    );
    assert_eq!(config.total_stride(), 24);
    assert_eq!(config.frames_out(48), 2);
    assert_eq!(config.frames_out(49), 3);
}

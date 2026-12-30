use super::*;

fn assert_invalid(config: EncoderConfig) {
    assert!(config.validate().is_err());
}

#[test]
fn validation_rejects_invalid_stage_downsample_kernel() {
    let config = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(4, 2).with_downsample_kernel_size(0)],
    )
    .with_base_channels(3)
    .with_dilations(vec![1])
    .with_kernel_size(3);

    let err = config.validate().unwrap_err();
    assert!(
        err.to_string().contains("kernel_size"),
        "stage downsample kernel should be validated by the causal conv boundary, got {err}"
    );
}

#[test]
fn validation_rejects_degenerate_configs() {
    let stage = || vec![EncoderStageConfig::new(4, 2)];

    let zero_latent = EncoderConfig::new(0, stage());
    let empty_stages = EncoderConfig::new(2, vec![]);
    let empty_dilations = EncoderConfig::new(2, stage()).with_dilations(vec![]);
    let zero_input_channels = EncoderConfig::new(2, stage()).with_in_channels(0);
    let zero_stage_channels = EncoderConfig::new(2, vec![EncoderStageConfig::new(0, 2)]);
    let zero_stage_ratio = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 0)]);

    assert_invalid(zero_latent);
    assert_invalid(empty_stages);
    assert_invalid(empty_dilations);
    assert_invalid(zero_input_channels);
    assert_invalid(zero_stage_channels);
    assert_invalid(zero_stage_ratio);
    assert!(EncoderConfig::new(2, stage()).validate().is_ok());
}

#[test]
fn validation_bounds_total_stride() {
    let over = EncoderConfig::new(
        2,
        vec![
            EncoderStageConfig::new(4, 256),
            EncoderStageConfig::new(4, 256),
            EncoderStageConfig::new(4, 256),
        ],
    );
    assert_invalid(over);
}

#[test]
fn validation_bounds_residual_depth_and_parameter_payload() {
    let stage = || vec![EncoderStageConfig::new(4, 2)];
    let too_deep = EncoderConfig::new(2, stage()).with_dilations(vec![1; 17]);
    assert_invalid(too_deep);

    let too_wide = EncoderConfig::new(2, vec![EncoderStageConfig::new(4_096, 2)])
        .with_base_channels(4_096)
        .with_dilations(vec![1])
        .with_kernel_size(3);
    let error = too_wide.validate().unwrap_err();
    assert!(error.to_string().contains("learned f32 parameters"));
}

#[test]
fn validation_guards_residual_partition() {
    let stage = || vec![EncoderStageConfig::new(4, 2)];

    for residual_dim in [0, 4, 5] {
        assert_invalid(
            EncoderConfig::new(4, stage())
                .with_latent_layout(EncoderLatentLayout::ResidualSplit { residual_dim }),
        );
    }
    assert!(
        EncoderConfig::new(4, stage())
            .with_latent_layout(EncoderLatentLayout::ResidualSplit { residual_dim: 1 })
            .validate()
            .is_ok()
    );
}

#[test]
fn activation_accounting_tracks_temporal_rate_and_causal_padding() {
    let config = EncoderConfig::new(
        3,
        vec![
            EncoderStageConfig::new(8, 2).with_downsample_kernel_size(5),
            EncoderStageConfig::new(16, 4),
        ],
    )
    .with_in_channels(2)
    .with_base_channels(4)
    .with_dilations(vec![1, 3])
    .with_kernel_size(3);

    // At 64 input frames the second residual stack runs at 32 frames. Its
    // dilation-3 causal pad is 6 frames, so 38 * 8 is the largest extent.
    assert_eq!(config.maximum_activation_elements(64).unwrap(), 38 * 8);
    assert_eq!(config.multiply_accumulates(64).unwrap(), 35_072);
}

#[test]
fn activation_accounting_rejects_overflow_before_backend_allocation() {
    let config = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 2)])
        .with_base_channels(4)
        .with_dilations(vec![1]);

    assert!(config.maximum_activation_elements(usize::MAX).is_err());
    assert!(config.multiply_accumulates(usize::MAX).is_err());
}

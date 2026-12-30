use super::*;

#[test]
#[should_panic(expected = "norm_groups")]
fn init_rejects_channels_indivisible_by_norm_groups() {
    let device = crate::cpu_device();
    UNetDenoiserConfig::new(2, 1, 4)
        .with_base_channels(8)
        .with_norm_groups(3)
        .init(&device);
}

#[test]
#[should_panic(expected = "channel_mults")]
fn init_rejects_empty_channel_mults() {
    let device = crate::cpu_device();
    UNetDenoiserConfig::new(2, 1, 4)
        .with_channel_mults(vec![])
        .init(&device);
}

#[test]
#[should_panic(expected = "must each be positive")]
fn init_rejects_zero_latent_dim() {
    let device = crate::cpu_device();
    config(0, 1, 4).init(&device);
}

#[test]
#[should_panic(expected = "must be <=")]
fn init_rejects_width_beyond_the_cap() {
    let device = crate::cpu_device();
    UNetDenoiserConfig::new(2, 1, 4)
        .with_base_channels(MAX_WIDTH + 8)
        .with_norm_groups(2)
        .init(&device);
}

#[test]
fn validate_accepts_a_valid_config() {
    assert!(config(2, 1, 4).validate().is_ok());
}

#[test]
fn validate_rejects_attn_heads_not_dividing_bottleneck() {
    // base_channels 8 * last mult 2 = 16 bottleneck channels; 5 does not divide.
    let err = config(2, 1, 4)
        .with_temporal_dim(3)
        .with_attn_heads(5)
        .validate()
        .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "{err:?}");
    assert!(err.to_string().contains("attn_heads"), "{err}");
}

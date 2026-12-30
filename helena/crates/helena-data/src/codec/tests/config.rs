use super::*;

#[test]
fn from_config_resolves_pcm() {
    let spec = codec_spec(
        serde_json::json!({
            "type": "pcm",
            "latent_type": "continuous",
            "channels": 2,
            "frame_size": 4,
        }),
        16_000,
    );
    let BuiltinCodec::Pcm(c) = BuiltinCodec::from_config(&spec, rate(16_000)).unwrap();
    assert_eq!(c.time_base().sample_rate().get(), 16_000);
    assert_eq!(c.layout(), ChannelLayout::Stereo);
    assert_eq!(c.frame_size().get(), 4);
    assert_eq!(c.row_width(), 8);
}

#[test]
fn exposes_codec_contract_for_generation() {
    // The `train`/`generate` boundary reads these to size the latent canvas
    // without a codec downcast: rows/sec = sample_rate / frame_size, and the
    // per-row width is frame_size × channels.
    let spec = codec_spec(
        serde_json::json!({
            "type": "pcm",
            "latent_type": "continuous",
            "channels": 2,
            "frame_size": 4,
        }),
        16_000,
    );
    let codec = BuiltinCodec::from_config(&spec, rate(16_000)).unwrap();
    assert_eq!(codec.latent_frame_rate(), 4_000.0);
    assert_eq!(codec.latent_dim(), 8);
}

#[test]
fn from_config_dispatches_round_trip() {
    let spec = codec_spec(
        serde_json::json!({
            "type": "pcm",
            "latent_type": "continuous",
            "frame_size": 1,
        }),
        16_000,
    );
    let codec = BuiltinCodec::from_config(&spec, rate(16_000)).unwrap();
    assert_eq!(codec.kind(), "pcm");
    let wave = pcm(1, vec![0.0, 0.5, -0.5, 1.0]);
    let latent = codec.encode(&wave).unwrap();
    assert_eq!(codec.decode(&latent).unwrap(), wave);
}

#[test]
fn from_config_defaults_channels_to_mono() {
    let spec = codec_spec(
        serde_json::json!({
            "type": "pcm",
            "latent_type": "continuous",
            "frame_size": 3,
        }),
        8_000,
    );
    let BuiltinCodec::Pcm(c) = BuiltinCodec::from_config(&spec, rate(8_000)).unwrap();
    assert_eq!(c.layout(), ChannelLayout::Mono);
    assert_eq!(c.row_width(), 3);
}

#[test]
fn from_config_rejects_unknown_kind() {
    let spec = codec_spec(
        serde_json::json!({
            "type": "neural_codec",
            "latent_type": "continuous",
        }),
        16_000,
    );
    assert!(matches!(
        BuiltinCodec::from_config(&spec, rate(16_000)),
        Err(Error::Unsupported(_))
    ));
}

#[test]
fn from_config_requires_frame_size() {
    let spec = codec_spec(
        serde_json::json!({
            "type": "pcm",
            "latent_type": "continuous",
        }),
        16_000,
    );
    assert!(matches!(
        BuiltinCodec::from_config(&spec, rate(16_000)),
        Err(Error::Validation(_))
    ));
}

#[test]
fn from_config_rejects_degenerate_dimensions() {
    let base = |extra: serde_json::Value| {
        let mut map = serde_json::Map::new();
        map.insert("type".into(), "pcm".into());
        map.insert("latent_type".into(), "continuous".into());
        if let serde_json::Value::Object(o) = extra {
            map.extend(o);
        }
        codec_spec(serde_json::Value::Object(map), 16_000)
    };
    for extra in [
        serde_json::json!({ "frame_size": 0 }),
        serde_json::json!({ "frame_size": 4, "channels": 0 }),
        serde_json::json!({ "frame_size": 1.5 }),
        serde_json::json!({ "frame_size": 4, "channels": 70_000 }),
    ] {
        assert!(matches!(
            BuiltinCodec::from_config(&base(extra), rate(16_000)),
            Err(Error::Validation(_))
        ));
    }
}

#[test]
fn from_config_rejects_unknown_extra_key() {
    // `frame_sze` is a typo for `frame_size`; without strict rejection the codec
    // would build from the *required* key's absence instead of flagging the typo.
    let spec = codec_spec(
        serde_json::json!({
            "type": "pcm",
            "latent_type": "continuous",
            "frame_size": 4,
            "frame_sze": 8,
        }),
        16_000,
    );
    let err = BuiltinCodec::from_config(&spec, rate(16_000)).unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "{err:?}");
    assert!(err.to_string().contains("frame_sze"), "{err}");
}

#[test]
fn from_config_rejects_mismatched_latent_kind() {
    // A `pcm` codec emits continuous latents; declaring `tokens` is a config
    // error the resolver surfaces. (The old `"rvq_tokens"` string no longer
    // parses at all — `latent_type` is a `KindTag` now.)
    let spec = codec_spec(
        serde_json::json!({
            "type": "pcm",
            "latent_type": "tokens",
            "frame_size": 4,
        }),
        16_000,
    );
    assert!(matches!(
        BuiltinCodec::from_config(&spec, rate(16_000)),
        Err(Error::Validation(_))
    ));
}

// The old `from_config_rejects_zero_sample_rate` test is deleted: the sample
// rate reaching `from_config` is a `SampleRate`, nonzero by construction (and
// the config resolver rejects a zero `sample_rate` before this point). A
// zero-rate codec is unrepresentable, so there is nothing left to reject here.

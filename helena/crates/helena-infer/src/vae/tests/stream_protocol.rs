use super::super::streaming::StreamFault;
use super::*;
use helena::PcmBlock;
use proptest::prelude::*;

fn protocol_codec(incremental: bool, unit_upsample: bool, block: usize) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(71);
    let mut config = tiny_config();
    if unit_upsample {
        config.encoder.stages = vec![EncoderStageConfig::new(4, 2)];
        config.decoder.stages = vec![DecoderStageConfig::new(4, 1)];
    }
    if !incremental {
        config.decoder.noise_band_gain = 0.5;
    }
    VaeCodec::with_block(
        config.try_init(&device).unwrap(),
        device,
        Frames(block as u64),
    )
    .unwrap()
}

fn block(frames: usize, dim: usize, value: f32) -> LatentBlock<Continuous> {
    LatentBlock::new(FrameSeq::new(frames, dim, vec![value; frames * dim]).unwrap())
}

fn assert_pcm_eq(actual: &Pcm, expected: &Pcm) {
    assert_eq!(actual.rate(), expected.rate());
    assert_eq!(actual.layout(), expected.layout());
    assert_eq!(actual.frames(), expected.frames());
    for (actual, expected) in actual.samples().iter().zip(expected.samples()) {
        assert_eq!(actual.to_bits(), expected.to_bits());
    }
}

fn refused(
    outcome: PushOutcome<VaeStreamSession, VaePushRefusal>,
    expected: VaePushRefusal,
) -> VaeStreamSession {
    match outcome {
        PushOutcome::Refused { session, reason } => {
            assert_eq!(reason, expected);
            session
        }
        PushOutcome::Emitted { .. } => panic!("invalid request was accepted"),
        PushOutcome::Failed { cause } => panic!("preflight executed: {cause}"),
    }
}

#[derive(Clone, Debug)]
enum Request {
    Push(i8),
    WrongLength,
    WrongWidth,
}

fn request() -> impl Strategy<Value = Request> {
    prop_oneof![
        (-8i8..=8).prop_map(Request::Push),
        Just(Request::WrongLength),
        Just(Request::WrongWidth),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn streaming_refusal_traces_preserve_the_accepted_prefix(
        requests in prop::collection::vec(request(), 0..12),
        incremental in any::<bool>(),
        unit_upsample in any::<bool>(),
        block_frames in 1usize..=2,
    ) {
        let codec = protocol_codec(incremental, unit_upsample, block_frames);
        let mut session = codec.open();
        let mut reference = codec.open();
        assert_eq!(session.is_incremental(), incremental);
        let hop = codec.vae().synth().hop();
        let pcm_per_block = block_frames * codec.vae().encoder().total_stride();
        let mut accepted = Vec::new();
        let mut outputs = Vec::new();
        let mut pushed = false;
        for request in requests {
            match request {
                Request::Push(value) => {
                    let block = block(block_frames, codec.latent_dim(), f32::from(value) / 16.0);
                    let (next, output) = session.push(&block).into_result().unwrap();
                    session = next;
                    let (next, expected) = reference.push(&block).into_result().unwrap();
                    reference = next;
                    assert_pcm_eq(output.pcm(), expected.pcm());
                    assert_eq!(output.pcm().frames(), pcm_per_block - if pushed { 0 } else { hop });
                    accepted.extend_from_slice(block.repr().values());
                    outputs.push(output);
                    pushed = true;
                }
                Request::WrongLength => {
                    // Both dimensions are wrong: frame count has precedence.
                    for frames in [0, block_frames + 1] {
                        let block = block(frames, codec.latent_dim() + 1, 0.0);
                        session = refused(session.push(&block), VaePushRefusal::BlockFrames {
                            expected: Frames(block_frames as u64), actual: Frames(frames as u64),
                        });
                    }
                }
                Request::WrongWidth => {
                    let block = block(block_frames, codec.latent_dim() + 1, 0.0);
                    session = refused(session.push(&block), VaePushRefusal::LatentWidth {
                        frames: block_frames, expected: codec.latent_dim(), actual: codec.latent_dim() + 1,
                    });
                }
            }
        }
        let tail = session.finish().unwrap();
        assert_eq!(tail.pcm().frames(), if pushed { hop } else { 0 });
        assert_pcm_eq(tail.pcm(), reference.finish().unwrap().pcm());
        outputs.push(tail);
        let joined = PcmBlock::concat(outputs).unwrap();
        if pushed {
            let offline = codec.decode(&latent(&codec, accepted.len() / codec.latent_dim(), accepted)).unwrap();
            assert_pcm_eq(&joined, &offline);
        } else {
            assert_eq!(joined.frames(), 0);
            assert_eq!(joined.rate(), codec.vae().synth().sample_rate().try_into().unwrap());
            assert_eq!(joined.layout(), ChannelLayout::Mono);
        }
    }
}

#[test]
fn streaming_single_amplitude_frame_defers_all_pcm_until_finish() {
    for incremental in [true, false] {
        let codec = protocol_codec(incremental, true, 1);
        let session = codec.open();
        let input = block(1, codec.latent_dim(), 0.25);
        let (session, pcm) = session.push(&input).into_result().unwrap();
        assert_eq!(pcm.pcm().frames(), 0);
        let tail = session.finish().unwrap();
        let offline = codec
            .decode(&latent(&codec, 1, input.repr().values().to_vec()))
            .unwrap();
        assert_pcm_eq(tail.pcm(), &offline);
    }
}

#[test]
fn streaming_conditioning_refusal_leaves_an_empty_session() {
    for codec in [
        frame_conditioned_codec(73),
        frame_film_codec(79),
        frame_body_film_codec(83),
    ] {
        let mut session = codec.open();
        for _ in 0..2 {
            session = refused(
                session.push(&block(2, codec.latent_dim() + 1, 0.0)),
                VaePushRefusal::BlockFrames {
                    expected: Frames(1),
                    actual: Frames(2),
                },
            );
            session = refused(
                session.push(&block(1, codec.latent_dim() + 1, 0.0)),
                VaePushRefusal::LatentWidth {
                    frames: 1,
                    expected: codec.latent_dim(),
                    actual: codec.latent_dim() + 1,
                },
            );
            session = refused(
                session.push(&block(1, codec.latent_dim(), 0.0)),
                VaePushRefusal::FrameConditioning,
            );
        }
        assert_eq!(session.finish().unwrap().pcm().frames(), 0);
    }
}

#[test]
fn streaming_abandonment_keeps_other_sessions_independent() {
    for incremental in [true, false] {
        let codec = protocol_codec(incremental, false, 1);
        let abandoned = codec.open();
        let survivor = codec.open();
        let input = block(1, codec.latent_dim(), 0.25);
        let expected = codec
            .decode(&latent(&codec, 1, input.repr().values().to_vec()))
            .unwrap();
        let (abandoned, _) = abandoned
            .push(&block(1, codec.latent_dim(), -0.5))
            .into_result()
            .unwrap();
        let (survivor, first) = survivor.push(&input).into_result().unwrap();
        drop(abandoned);
        drop(codec);
        let actual = PcmBlock::concat([first, survivor.finish().unwrap()]).unwrap();
        assert_pcm_eq(&actual, &expected);
    }
}

#[test]
fn streaming_execution_failure_retires_the_owner_after_mutation() {
    for incremental in [true, false] {
        for accepted in 0..=3 {
            let codec = protocol_codec(incremental, false, 1);
            let owner = Arc::downgrade(&codec.vae);
            let input = block(1, codec.latent_dim(), 0.25);
            let mut session = codec.open();
            for _ in 0..accepted {
                (session, _) = session.push(&input).into_result().unwrap();
            }
            let site = if incremental {
                StreamFault::PcmCollection
            } else {
                StreamFault::PrefixDecode
            };
            session.inject_failure(site);
            drop(codec);
            let outcome = session.push(&input);
            assert!(matches!(
                outcome,
                PushOutcome::Failed {
                    cause: Error::Validation(message)
                } if message == format!("injected stream failure at {site:?}")
            ));
            assert!(
                owner.upgrade().is_none(),
                "failed outcome retained model ownership"
            );
        }
    }
}

#[test]
fn streaming_preflight_refusal_does_not_enter_failing_execution() {
    for incremental in [true, false] {
        let codec = protocol_codec(incremental, false, 1);
        let mut session = codec.open();
        let site = if incremental {
            StreamFault::PcmCollection
        } else {
            StreamFault::PrefixDecode
        };
        session.inject_failure(site);
        let session = refused(
            session.push(&block(2, codec.latent_dim(), 0.25)),
            VaePushRefusal::BlockFrames {
                expected: Frames(1),
                actual: Frames(2),
            },
        );
        assert!(matches!(
            session.push(&block(1, codec.latent_dim(), 0.25)),
            PushOutcome::Failed {
                cause: Error::Validation(message)
            } if message == format!("injected stream failure at {site:?}")
        ));
    }
}

#[test]
fn streaming_finish_failure_retires_the_owner_without_a_tail() {
    for incremental in [true, false] {
        let codec = protocol_codec(incremental, false, 1);
        let owner = Arc::downgrade(&codec.vae);
        let (mut session, _) = codec
            .open()
            .push(&block(1, codec.latent_dim(), 0.25))
            .into_result()
            .unwrap();
        let site = if incremental {
            StreamFault::PcmCollection
        } else {
            StreamFault::PrefixDecode
        };
        session.inject_failure(site);
        drop(codec);
        assert!(matches!(session.finish(), Err(Error::Validation(message))
            if message == format!("injected stream failure at {site:?}")));
        assert!(
            owner.upgrade().is_none(),
            "failed finish retained model ownership"
        );
    }
}

#[test]
fn streaming_abort_maps_refusal_and_releases_the_session() {
    let codec = protocol_codec(true, false, 1);
    let owner = Arc::downgrade(&codec.vae);
    let input = block(2, codec.latent_dim(), 0.25);
    let session = codec.open();
    drop(codec);
    assert!(
        matches!(session.push(&input).into_result(), Err(Error::Validation(message))
        if message == "VAE stream push carried 2 latent frame(s), expected 1")
    );
    assert!(owner.upgrade().is_none());

    let codec = protocol_codec(true, false, 1);
    assert!(matches!(
        codec.open().push(&block(1, codec.latent_dim() + 1, 0.25)).into_result(),
        Err(Error::Shape { expected, actual })
            if expected == [1, codec.latent_dim()] && actual == [1, codec.latent_dim() + 1]
    ));
    let codec = frame_conditioned_codec(89);
    assert!(matches!(
        codec.open().push(&block(1, codec.latent_dim(), 0.25)).into_result(),
        Err(Error::Unsupported(message))
            if message == "streaming decode for frame-conditioned VAE checkpoints is not implemented"
    ));
}

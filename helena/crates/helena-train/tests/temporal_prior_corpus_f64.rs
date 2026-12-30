//! Isolated-process regression verifying that rejected batching requests never
//! initialize Burn's one-time device defaults and that genuine `F64` batching
//! emits `DType::F64` tensors with exact decoded values.

use std::num::NonZeroU32;

use burn::tensor::DType;
use helena::{
    Continuous, Fingerprint, FrameSeq, Latent, SampleRate, TimeBase, provenance::sha256_hex,
};
use helena_train::{TemporalPriorCorpus, TemporalPriorSequence, TemporalPriorSplit};
use rand::SeedableRng;
use rand::rngs::StdRng;

#[test]
fn rejected_batches_do_not_lock_device_defaults_and_f64_batching_succeeds() {
    let tb = TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(32).unwrap(),
    );
    let codec_fp: Fingerprint = sha256_hex(b"f64-isolated-codec").parse().unwrap();
    let vals_f32: Vec<f32> = (0..12).map(|i| (i as f32) * 0.25 - 1.5).collect();
    let expected_f64: Vec<f64> = vals_f32.iter().map(|&v| f64::from(v)).collect();
    let lat = Latent::<Continuous>::new(FrameSeq::new(6, 2, vals_f32).unwrap(), tb);
    let corpus = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            TemporalPriorSequence::new("tr", "sess-a", TemporalPriorSplit::Train, lat.clone())
                .unwrap(),
            TemporalPriorSequence::new("ev", "sess-b", TemporalPriorSplit::Eval, lat).unwrap(),
        ],
        Some(10.0),
    )
    .unwrap();

    let mut dev = helena_model::cpu_device();
    let mut rng = StdRng::seed_from_u64(17);

    // Rejection must precede tensor creation, which fixes the default dtype.
    assert!(
        corpus
            .sample_batch(TemporalPriorSplit::Train, 0, 2, 1, &mut rng, &dev)
            .is_err()
    );
    assert!(
        corpus
            .sample_batch(TemporalPriorSplit::Train, 3, 2, 10_000_000, &mut rng, &dev)
            .is_err()
    );
    assert!(
        corpus
            .sample_batch(TemporalPriorSplit::Train, 4, 2, 1, &mut rng, &dev)
            .is_err()
    );
    assert!(
        corpus
            .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 0, 2, 1, 1, &dev, |_| Ok(()),)
            .is_err()
    );
    assert!(
        corpus
            .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 4, 2, 1, 1, &dev, |_| Ok(()),)
            .is_err()
    );

    // Rejected requests leave the one-time default dtype configurable.
    dev.configure(burn::tensor::FloatDType::F64).unwrap();
    // The corpus preserves F64, but training remains F32-only.
    assert!(matches!(
        helena_train::MlpTrainerConfig::new(2, 4, 2).init(&dev.clone().autodiff()),
        Err(helena::Error::Validation(message)) if message.contains("requires F32")
    ));
    let sampled = corpus
        .sample_batch(TemporalPriorSplit::Train, 3, 2, 1, &mut rng, &dev)
        .unwrap();
    assert_eq!(sampled.dtype(), DType::F64);
    assert_eq!(sampled.dims(), [1, 2, 3, 2]);
    assert_eq!(
        sampled.into_data().try_into_vec::<f64>().unwrap(),
        expected_f64
    );

    let mut streamed_dtype = None;
    let mut streamed_vals = None;
    let count = corpus
        .for_each_non_overlapping_batch(TemporalPriorSplit::Eval, 3, 2, 1, 4, &dev, |batch| {
            streamed_dtype = Some(batch.dtype());
            streamed_vals = Some(batch.into_data().try_into_vec::<f64>().unwrap());
            Ok(())
        })
        .unwrap();
    assert_eq!(count, 1);
    assert_eq!(streamed_dtype, Some(DType::F64));
    assert_eq!(streamed_vals.as_deref(), Some(expected_f64.as_slice()));
}

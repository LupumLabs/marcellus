use std::num::NonZeroUsize;

use helena::{Error, SampleRate};
use helena_train::WaveformBatch;

use super::VaeWaveformData;

fn nonzero(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

#[test]
fn reconstruct_data_rejects_empty_batches() {
    let error = VaeWaveformData::new(Vec::new(), Vec::new(), "vae-reconstruct").unwrap_err();

    assert!(matches!(error, Error::Validation(_)));
    assert!(error.to_string().contains("assembled no waveform windows"));
}

#[test]
fn originals_are_capped_by_export_limit() {
    let data = VaeWaveformData::new(
        vec![
            WaveformBatch::mono(vec![0.0, 0.1]).unwrap(),
            WaveformBatch::mono(vec![0.2, 0.3]).unwrap(),
        ],
        Vec::new(),
        "vae-reconstruct",
    )
    .unwrap();

    let originals = data
        .originals(SampleRate::try_from(8_000).unwrap(), nonzero(1))
        .unwrap();

    assert_eq!(originals.len(), 1);
    assert_eq!(data.windows(), 2);
    assert_eq!(data.audio_files(), 0);
}

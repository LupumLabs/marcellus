use helena::Error;
use helena_train::WaveformBatch;

use super::ActiveRankData;

#[test]
fn active_rank_data_rejects_empty_batches() {
    let error = ActiveRankData::new(Vec::new(), Vec::new()).unwrap_err();

    assert!(matches!(error, Error::Validation(_)));
    assert!(error.to_string().contains("assembled no waveform windows"));
}

#[test]
fn active_rank_data_reports_window_count() {
    let data = ActiveRankData::new(
        vec![WaveformBatch::mono(vec![0.0, 0.1]).unwrap()],
        Vec::new(),
    )
    .unwrap();

    assert_eq!(data.windows(), 1);
    assert!(data.digests().is_empty());
}

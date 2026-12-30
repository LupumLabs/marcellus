use super::StitchedItem;

#[test]
fn stitched_item_averages_overlapping_multichannel_frames() {
    let mut item = StitchedItem::default();

    item.add_window(0, 2, 2, &[1.0, 10.0, 3.0, 30.0]).unwrap();
    item.add_window(1, 2, 2, &[5.0, 50.0, 7.0, 70.0]).unwrap();

    let mut samples = Vec::new();
    item.append_averaged(2, &mut samples).unwrap();

    assert_eq!(item.frames(), 3);
    assert_eq!(samples, vec![1.0, 10.0, 4.0, 40.0, 7.0, 70.0]);
}

#[test]
fn stitched_item_fills_uncovered_frames_with_silence() {
    let mut item = StitchedItem::default();

    item.add_window(2, 1, 2, &[0.25, 0.5]).unwrap();

    let mut samples = Vec::new();
    item.append_averaged(2, &mut samples).unwrap();

    assert_eq!(item.frames(), 3);
    assert_eq!(samples, vec![0.0, 0.0, 0.0, 0.0, 0.25, 0.5]);
}

#[test]
fn stitched_item_rejects_misaligned_sample_counts() {
    let mut item = StitchedItem::default();

    let error = item.add_window(0, 2, 2, &[1.0, 2.0, 3.0]).unwrap_err();

    assert!(error.to_string().contains("expected 4"));
}

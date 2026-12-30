use super::*;

/// A `[2, 2]` temporal slot with all-zero features.
fn temporal_zeros() -> TemporalLatent {
    TemporalLatent::new(Tensor::zeros([2, 2]).unwrap()).unwrap()
}

#[test]
fn conditioning_stats_mirror_populated_slots() {
    let c = Conditioning::new()
        .with_global(global([1.0, -1.0]))
        .with_temporal(temporal_zeros());
    let s = ConditioningStats::from(&c);
    assert!(s.z_global.is_some());
    assert!(s.z_temporal.is_some());
    assert!(s.z_acoustic.is_none());
    assert!(s.z_event.is_none());
    assert!(s.z_noise.is_none());
    // No mask attached, so the mask summary is absent.
    assert!(s.mask.is_none());
    assert_eq!(s.z_global.unwrap().count, 2);
    assert_eq!(s.z_temporal.unwrap().count, 4);
}

#[test]
fn conditioning_stats_skip_absent_slots_in_json() {
    let c = Conditioning::new().with_global(global([0.5]));
    let json = serde_json::to_string(&ConditioningStats::from(&c)).unwrap();
    assert!(json.contains("z_global"));
    assert!(!json.contains("z_temporal"), "absent slots omitted: {json}");
}

#[test]
fn conditioning_stats_summarize_the_temporal_mask() {
    // The mask lives inside `TemporalLatent` now (length tied to steps); its per-step
    // bools are summarized as a 1.0/0.0 validity indicator.
    let temporal = TemporalLatent::new(Tensor::zeros([2, 2]).unwrap())
        .unwrap()
        .with_mask(vec![true, false])
        .unwrap();
    let c = Conditioning::new()
        .with_global(global([0.5]))
        .with_temporal(temporal);
    let s = ConditioningStats::from(&c);
    let mask = s.mask.expect("mask summarized when present");
    assert_eq!(mask.count, 2);
}

#[test]
fn pooled_conditioning_unions_present_slots_across_sets() {
    let a = Conditioning::new().with_global(global([1.0, 3.0]));
    let b = Conditioning::new().with_temporal(temporal_zeros());
    let pooled = ConditioningStats::pooled([&a, &b]);
    assert_eq!(pooled.z_global.as_ref().unwrap().count, 2);
    assert_eq!(pooled.z_temporal.as_ref().unwrap().count, 4);
    assert!(pooled.z_acoustic.is_none());
    assert!(pooled.mask.is_none());
}

#[test]
fn pooled_conditioning_aggregates_one_slot_across_sets() {
    let a = Conditioning::new().with_global(global([1.0, 3.0]));
    let b = Conditioning::new().with_global(global([-1.0, 5.0]));
    let stats = ConditioningStats::pooled([&a, &b]).z_global.unwrap();
    assert_eq!(stats.count, 4);
    let m = stats.moments.unwrap();
    assert_eq!(m.min, -1.0);
    assert_eq!(m.max, 5.0);
    assert!((m.mean - 2.0).abs() < 1e-12);
}

#[test]
fn pooled_conditioning_singleton_matches_from() {
    let c = Conditioning::new()
        .with_global(global([1.0, -2.0, 3.0]))
        .with_event(Tensor::vector([0.0]));
    assert_eq!(ConditioningStats::pooled([&c]), ConditioningStats::from(&c));
}

#[test]
fn guidance_schedule_mini_language_round_trips() {
    use helena::diffusion::{GuidanceSchedule, NoiseLevel};

    assert_eq!(
        super::parse_guidance_schedule("constant").unwrap(),
        GuidanceSchedule::Constant
    );
    assert_eq!(
        super::parse_guidance_schedule("monotone").unwrap(),
        GuidanceSchedule::Monotone
    );

    let interval = super::parse_guidance_schedule("interval:0.25,0.75").unwrap();
    let inside = NoiseLevel::from_signal_variance(0.5).unwrap();
    let outside = NoiseLevel::from_signal_variance(0.1).unwrap();
    assert_eq!(interval.guidance_at(inside, 3.0), 3.0);
    assert_eq!(interval.guidance_at(outside, 3.0), 1.0);
}

#[test]
fn guidance_schedule_mini_language_rejects_bad_specs() {
    for spec in [
        "bogus",
        "interval",
        "interval:0.5",
        "interval:0.7,0.3",
        "interval:2,3",
        "interval:a,b",
        "monotone:0.5",
    ] {
        assert!(
            super::parse_guidance_schedule(spec).is_err(),
            "expected {spec:?} to be rejected"
        );
    }
}

use crate::testutil::seeded_guided;

use super::*;

/// Builds generators differing only in their [`GuidanceSchedule`], over one shared
/// denoiser so a schedule is the single variable. Burn materializes weights lazily
/// and draws fresh randomness when a clone first materializes, so the denoiser is
/// warmed up once (a throwaway forward) before cloning; only then are clones
/// bit-identical and a comparison isolates the schedule.
fn builder() -> impl Fn(GuidanceSchedule) -> DiffusionGenerator {
    let device = crate::cpu_device();
    device.seed(0);
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16).init(&device);
    let _ = denoiser
        .forward(
            Tensor::<2>::zeros([1, 2], &device),
            NoiseLevel::pure_noise(),
            DeviceConditioning::clip(Tensor::<2>::zeros([1, 2], &device)),
        )
        .unwrap();
    let model = denoiser.into_model();
    move |schedule| {
        DiffusionGenerator::new(
            MlpDenoiser::from_model(model.clone(), 2, 8).unwrap(),
            identity_norm(2),
            CosineSchedule::default(),
            time_base_hz(8),
            steps(),
        )
        .unwrap()
        .with_guidance(schedule)
    }
}

#[test]
fn interval_covering_every_level_matches_constant() {
    let make = builder();
    let c = conditioning([0.5, -0.5]);
    // A band spanning the whole signal-variance range is in-band at every visited
    // level, so it keeps the base scale throughout: identical to constant guidance.
    let full = make(GuidanceSchedule::Interval(
        GuidanceInterval::new(0.0, 1.0).unwrap(),
    ));
    assert_eq!(
        make(GuidanceSchedule::Constant)
            .generate(&c, &seeded_guided(1.0, 11, 1.0, 2.0))
            .unwrap(),
        full.generate(&c, &seeded_guided(1.0, 11, 1.0, 2.0))
            .unwrap()
    );
}

#[test]
fn interval_and_monotone_schedules_change_the_output() {
    let make = builder();
    let c = conditioning([0.5, -0.5]);
    let reference = make(GuidanceSchedule::Constant)
        .generate(&c, &seeded_guided(1.0, 11, 1.0, 2.0))
        .unwrap();

    let interval = make(GuidanceSchedule::Interval(
        GuidanceInterval::new(0.3, 0.7).unwrap(),
    ));
    let monotone = make(GuidanceSchedule::Monotone);

    // Both attenuate guidance away from constant at some visited levels.
    assert_ne!(
        reference,
        interval
            .generate(&c, &seeded_guided(1.0, 11, 1.0, 2.0))
            .unwrap()
    );
    assert_ne!(
        reference,
        monotone
            .generate(&c, &seeded_guided(1.0, 11, 1.0, 2.0))
            .unwrap()
    );
}

#[test]
fn schedules_are_inert_at_neutral_guidance() {
    let make = builder();
    let c = conditioning([0.5, -0.5]);
    let reference = make(GuidanceSchedule::Constant)
        .generate(&c, &seeded_guided(1.0, 11, 1.0, 1.0))
        .unwrap();

    // At guidance 1.0 there is no unconditional pass to mix, so no schedule can
    // alter the result.
    let interval = make(GuidanceSchedule::Interval(
        GuidanceInterval::new(0.3, 0.7).unwrap(),
    ));
    let monotone = make(GuidanceSchedule::Monotone);
    assert_eq!(
        reference,
        interval
            .generate(&c, &seeded_guided(1.0, 11, 1.0, 1.0))
            .unwrap()
    );
    assert_eq!(
        reference,
        monotone
            .generate(&c, &seeded_guided(1.0, 11, 1.0, 1.0))
            .unwrap()
    );
}

#[test]
fn scheduled_generation_stays_finite_and_reproducible() {
    let make = builder();
    let c = conditioning([0.5, -0.5]);
    let g = make(GuidanceSchedule::Monotone);
    let first = g.generate(&c, &seeded_guided(1.0, 11, 1.0, 2.0)).unwrap();
    assert!(first.repr().values().iter().all(|v| v.is_finite()));
    assert_eq!(
        first,
        g.generate(&c, &seeded_guided(1.0, 11, 1.0, 2.0)).unwrap()
    );
}

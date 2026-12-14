use super::*;
use crate::cartesian::stokes3::stress::{SampleBoundError, within_sample_limit};

const SAMPLE_BITS: u64 = 0x3c60_0000_0000_0000;
const PRESSURE_BITS: u64 = 0x40a0_0000_0000_0000;
const SAMPLE_CREDITS: u64 = 2 * CELLS as u64 + 1;
const MARGIN_CREDITS: u64 = CREDITS + 1;

fn moving_state(op: &PeriodicStokes3) -> StokesState3<'_> {
    // Backward differences of the same periodic stream function commute.
    let psi = |x, y| if x == 3 && y == 4 { 1.0 / 1024.0 } else { 0.0 };
    let mut velocity = vec![0.0; 3 * CELLS];
    for cell in 0..CELLS {
        let [x, y, _] = coordinates(cell);
        let back_x = (x + SHAPE[0] - 1) % SHAPE[0];
        let back_y = (y + SHAPE[1] - 1) % SHAPE[1];
        velocity[cell] = op.inverse_spacing[1] * (psi(x, y) - psi(x, back_y));
        velocity[CELLS + cell] = -op.inverse_spacing[0] * (psi(x, y) - psi(back_x, y));
    }
    op.state(velocity, vec![0.0; CELLS], 0.0).unwrap()
}

fn publish<'f, 'a>(
    frame: &'f StokesFrame3<'a>,
    axis: Axis3,
    budget: &mut Stokes3Budget,
) -> PatchTraction3<'f, 'a> {
    let patch = PeriodicPatch3::new(
        axis,
        PatchOrientation3::Negative,
        RationalTurn3::new(1, 8).unwrap(),
        [RationalTurn3::new(0, 1).unwrap(); 2],
        [TurnSpan3::full(); 2],
    );
    frame
        .stress_flux()
        .patch_traction(
            patch,
            PatchTraction3Limits {
                workspace_bytes: 1_000_000,
                mode_terms: 10_000,
                phase_evaluations: 10_000,
            },
            budget,
        )
        .unwrap()
}

fn frame_words(frame: &StokesFrame3<'_>) -> (u64, u64, Vec<u64>, Vec<u64>) {
    let bits = |slice: &[f64]| slice.iter().map(|v| v.to_bits()).collect();
    (
        frame.step(),
        frame.time().to_bits(),
        bits(frame.velocity().as_slice()),
        bits(frame.pressure().as_slice()),
    )
}

fn dot(a: &[BigRational; CELLS], b: &[BigRational; CELLS]) -> BigRational {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

struct Oracle {
    sample_defect: BigRational,
    pressure_threshold_squared: BigRational,
    published_fold: BigRational,
    corrected_reference: BigRational,
}

fn exact_oracle(
    observation: &PatchTraction3<'_, '_>,
    reference: &[u64; CELLS],
    dual: &[u64; CELLS],
) -> Oracle {
    let endpoint = observation.frame();
    let op = endpoint.velocity().operator();
    let inverse = op.inverse_spacing.map(q);
    assert_ne!(inverse[2], ratio(6, 7));
    let velocity = endpoint.velocity().as_slice();
    let pressure: [_; CELLS] = std::array::from_fn(|cell| q(endpoint.pressure().as_slice()[cell]));
    let reference = reference.map(|bits| q(f64::from_bits(bits)));
    let dual = dual.map(|bits| q(f64::from_bits(bits)));
    let pressure_error: [_; CELLS] = std::array::from_fn(|cell| &pressure[cell] - &reference[cell]);
    let l_pressure = std::array::from_fn(|cell| exact_laplacian(&pressure_error, &inverse, cell));
    let l_dual: [_; CELLS] = std::array::from_fn(|cell| exact_laplacian(&dual, &inverse, cell));
    let area = q(LENGTHS[1]) * q(LENGTHS[2]);
    let x_weights = [ratio(3, 4), ratio(1, 4), ratio(-1, 4), ratio(1, 4)];
    let weights =
        std::array::from_fn(|cell| &area * &x_weights[coordinates(cell)[0]] * ratio(1, 30));
    // The negative orientation makes the centered pressure row positive.
    let row = std::array::from_fn(|cell| &weights[cell] - &area * ratio(1, CELLS as i64));
    let e: BigRational = (0..CELLS)
        .map(|cell| (&row[cell] - &l_dual[cell]).pow(2))
        .sum();
    let p: BigRational = l_pressure.iter().map(|l| l.pow(2)).sum();
    let gap = (0..3)
        .map(|axis| {
            let count = SHAPE[axis] as i64;
            ratio(16, count * count) * inverse[axis].pow(2)
        })
        .min()
        .unwrap();
    assert!(e > ratio(0, 1) && p > ratio(0, 1) && gap > ratio(0, 1));

    let viscosity = q(op.viscosity());
    let exact_viscous = std::array::from_fn(|cell| {
        let [x, y, z] = coordinates(cell);
        let back = flatten([(x + SHAPE[0] - 1) % SHAPE[0], y, z]);
        q(2.0) * &viscosity * &inverse[0] * (q(velocity[cell]) - q(velocity[back]))
    });
    assert!(exact_viscous.iter().any(|word| *word != ratio(0, 1)));
    let samples =
        std::array::from_fn(|cell| q(f64::from_bits(observation.stress_column_words()[cell][0])));
    let delta = std::array::from_fn(|cell| &samples[cell] + &pressure[cell] - &exact_viscous[cell]);
    let signed_sample = -dot(&weights, &delta);
    let sample_defect = if signed_sample < ratio(0, 1) {
        -signed_sample
    } else {
        signed_sample
    };
    let pressure_mean = pressure.into_iter().sum::<BigRational>() * ratio(1, CELLS as i64);
    Oracle {
        sample_defect,
        pressure_threshold_squared: e * p / gap.pow(2),
        published_fold: -(dot(&weights, &samples) + &area * pressure_mean),
        corrected_reference: -dot(&weights, &exact_viscous)
            + dot(&row, &reference)
            + dot(&dual, &l_pressure),
    }
}

fn within(word: BigRational, radius: &BigRational) -> bool {
    -radius <= word && word <= *radius
}

fn first_exact_limit(upper: u64, contains: impl Fn(u64) -> bool) -> u64 {
    assert!(!contains(0) && contains(upper));
    let (mut below, mut above) = (0, upper);
    // Positive finite binary64 bit patterns have their exact numeric order.
    while above - below > 1 {
        let mid = below + (above - below) / 2;
        if contains(mid) {
            above = mid;
        } else {
            below = mid;
        }
    }
    above
}

#[test]
fn prepared_x_publication_threads_the_two_checked_bounds() {
    let op = operator();
    let mut source = moving_state(&op);
    let original = frame_words(source.current());
    let prepared = prepare(&op, &mut source, 0.125);
    let candidate = frame_words(prepared.candidate());
    assert_ne!(candidate, original);
    let reference = std::array::from_fn(|cell| {
        let [x, y, z] = coordinates(cell).map(|v| v as f64);
        ((x - 2.0 * y + 3.0 * z) / 64.0).to_bits()
    });
    let dual = std::array::from_fn(|cell| {
        let [x, y, z] = coordinates(cell).map(|v| v as f64);
        ((2.0 * x - 3.0 * y + z + x * z) / 32.0).to_bits()
    });
    assert!(reference.iter().any(|bits| *bits != 0) && dual.iter().any(|bits| *bits != 0));

    let mut budget = Stokes3Budget::new(1_000_000);
    let start = budget.remaining();
    let observation = publish(prepared.candidate(), Axis3::X, &mut budget);
    let publication_credits = start - budget.remaining();
    assert_eq!(publication_credits, observation.cost().operations);
    assert!(std::ptr::eq(observation.frame(), prepared.candidate()));
    let oracle = exact_oracle(&observation, &reference, &dual);
    let sample_limit = f64::from_bits(SAMPLE_BITS);
    let pressure_limit = q(f64::from_bits(PRESSURE_BITS));
    assert!(oracle.sample_defect > ratio(0, 1));
    assert!(oracle.sample_defect <= q(sample_limit));
    assert!(oracle.pressure_threshold_squared <= pressure_limit.pow(2));

    let before_sample = budget.remaining();
    assert_eq!(
        within_sample_limit(&observation, sample_limit, &mut budget),
        Ok(true)
    );
    let before_pressure = budget.remaining();
    assert_eq!(before_sample - before_pressure, SAMPLE_CREDITS);
    assert_eq!(
        within_margin(
            &prepared,
            &observation,
            &reference,
            &dual,
            PRESSURE_BITS,
            &mut budget
        ),
        Ok(true)
    );
    assert_eq!(before_pressure - budget.remaining(), MARGIN_CREDITS);
    let component = &observation.components()[0];
    let center = q(f64::from_bits(component.center_word()));
    let radius = q(f64::from_bits(component.radius_word()));
    assert!(within(&center - &oracle.published_fold, &radius));
    assert!(within(
        center - oracle.corrected_reference,
        &(radius + pressure_limit + q(sample_limit))
    ));
    // Each exact inclusive cap is valid for the underlying rational value.
    // The directed enclosures still exceed those caps on this fixture.
    let sample_edge = first_exact_limit(SAMPLE_BITS, |bits| {
        oracle.sample_defect <= q(f64::from_bits(bits))
    });
    let pressure_edge = first_exact_limit(PRESSURE_BITS, |bits| {
        oracle.pressure_threshold_squared <= q(f64::from_bits(bits)).pow(2)
    });
    let mut sample_wide = Stokes3Budget::new(SAMPLE_CREDITS);
    assert_eq!(
        within_sample_limit(&observation, f64::from_bits(sample_edge), &mut sample_wide),
        Ok(false)
    );
    assert_eq!(sample_wide.remaining(), 0);
    let mut pressure_wide = Stokes3Budget::new(MARGIN_CREDITS);
    assert_eq!(
        within_margin(
            &prepared,
            &observation,
            &reference,
            &dual,
            pressure_edge,
            &mut pressure_wide
        ),
        Ok(false)
    );
    assert_eq!(pressure_wide.remaining(), 0);

    // This exact budget completes both scans but runs out at the final comparison.
    let mut short = Stokes3Budget::new(publication_credits + SAMPLE_CREDITS + MARGIN_CREDITS - 1);
    let retry = publish(prepared.candidate(), Axis3::X, &mut short);
    assert_eq!(
        within_sample_limit(&retry, sample_limit, &mut short),
        Ok(true)
    );
    assert_eq!(short.remaining(), MARGIN_CREDITS - 1);
    assert_eq!(
        within_margin(
            &prepared,
            &retry,
            &reference,
            &dual,
            PRESSURE_BITS,
            &mut short
        ),
        Err(MarginError::Pressure(Error::Work(Stokes3Error::Work)))
    );
    assert_eq!(short.remaining(), 0);

    let wrong_axis = publish(prepared.candidate(), Axis3::Y, &mut budget);
    let mut refused = Stokes3Budget::new(MARGIN_CREDITS);
    assert_eq!(
        within_sample_limit(&wrong_axis, sample_limit, &mut refused),
        Err(SampleBoundError::Axis)
    );
    assert_eq!(
        within_margin(
            &prepared,
            &wrong_axis,
            &reference,
            &dual,
            PRESSURE_BITS,
            &mut refused
        ),
        Err(MarginError::Pressure(Error::Axis))
    );
    let mut other_source = moving_state(&op);
    let other = prepare(&op, &mut other_source, 0.125);
    assert_eq!(frame_words(other.candidate()), candidate);
    let stale = publish(other.candidate(), Axis3::X, &mut budget);
    assert!(!std::ptr::eq(stale.frame(), prepared.candidate()));
    assert_eq!(
        within_margin(
            &prepared,
            &stale,
            &reference,
            &dual,
            PRESSURE_BITS,
            &mut refused
        ),
        Err(MarginError::Pressure(Error::Frame))
    );
    assert_eq!(refused.remaining(), MARGIN_CREDITS);

    assert_eq!(frame_words(prepared.candidate()), candidate);
    assert_eq!(frame_words(prepared.source()), original);
    drop(prepared);
    assert_eq!(frame_words(source.current()), original);
    assert!(source.previous().is_none());
}

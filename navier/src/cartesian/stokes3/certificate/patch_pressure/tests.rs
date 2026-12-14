use super::*;
use crate::cartesian::{
    GridLimits, PatchTraction3Limits, PeriodicPatch3, PeriodicStokes3, RadauTransport3Forcing,
    RadauTransport3Limits, RationalTurn3, Stokes3Cancellation, Stokes3Limits, StokesFrame3,
    StokesState3, TurnSpan3,
};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;

const SHAPE: [usize; 3] = [4, 5, 6];
const LENGTHS: [f64; 3] = [2.0, 20.0, 7.0];
const CELLS: usize = 120;
const CREDITS: u64 = 2 * CELLS as u64 + 1;

fn operator() -> PeriodicStokes3 {
    PeriodicStokes3::new(
        Grid3::new(
            SHAPE,
            LENGTHS,
            GridLimits {
                cells: CELLS,
                faces: 3 * CELLS,
            },
        )
        .unwrap(),
        0.125,
    )
    .unwrap()
}

fn state(operator: &PeriodicStokes3) -> StokesState3<'_> {
    operator
        .state(vec![0.0; 3 * CELLS], vec![0.0; CELLS], 0.0)
        .unwrap()
}

fn flatten([x, y, z]: [usize; 3]) -> usize {
    x + SHAPE[0] * (y + SHAPE[1] * z)
}

fn coordinates(cell: usize) -> [usize; 3] {
    [
        cell % SHAPE[0],
        (cell / SHAPE[0]) % SHAPE[1],
        cell / (SHAPE[0] * SHAPE[1]),
    ]
}

fn prepare<'s, 'a>(
    operator: &'a PeriodicStokes3,
    source: &'s mut StokesState3<'a>,
    amplitude: f64,
) -> PreparedRadauTransport3<'s, 'a> {
    let potential = |cell| if cell == CELLS - 1 { amplitude } else { 0.0 };
    let mut force = vec![0.0; 3 * CELLS];
    for (axis, inverse) in operator.inverse_spacing.into_iter().enumerate() {
        for cell in 0..CELLS {
            let mut next = coordinates(cell);
            next[axis] = (next[axis] + 1) % SHAPE[axis];
            force[axis * CELLS + cell] = inverse * (potential(flatten(next)) - potential(cell));
        }
    }
    let forcing = RadauTransport3Forcing::new(
        operator.force(force.clone()).unwrap(),
        operator.force(force).unwrap(),
    );
    source
        .prepare_radau_transport(
            forcing,
            0.125,
            RadauTransport3Limits {
                endpoint: Stokes3Limits {
                    workspace_values: 1_000_000,
                    momentum: 1e-8,
                    divergence: 1e-9,
                    velocity_imaginary: 1e-9,
                    pressure_imaginary: 1e-9,
                    work_balance: 1e-7,
                },
                max_iterations: 12,
                outgoing_cfl: 0.25,
                source_divergence: 1e-9,
                divergence_inheritance: 1e-9,
                momentum_drift: 1e-7,
                residual_work: 1e-7,
                divergence_work: 1e-7,
                pressure_work: 1e-7,
                external_work: 1e6,
                temporal_loss: 1e6,
                stage_reconstruction: 1e-9,
                derivative_rounding: 1e-9,
                native_work: 1e-7,
                stage_time_error: 1e-12,
            },
            &mut Stokes3Budget::new(50_000_000),
        )
        .unwrap()
}

fn observe<'f, 'a>(
    frame: &'f StokesFrame3<'a>,
    axis: Axis3,
    orientation: PatchOrientation3,
) -> PatchTraction3<'f, 'a> {
    frame
        .stress_flux()
        .patch_traction(
            PeriodicPatch3::new(
                axis,
                orientation,
                RationalTurn3::new(1, 8).unwrap(),
                [RationalTurn3::new(0, 1).unwrap(); 2],
                [TurnSpan3::full(); 2],
            ),
            PatchTraction3Limits {
                workspace_bytes: 1_000_000,
                mode_terms: 10_000,
                phase_evaluations: 10_000,
            },
            &mut Stokes3Budget::new(1_000_000),
        )
        .unwrap()
}

fn q(value: f64) -> BigRational {
    BigRational::from_float(value).unwrap()
}

fn ratio(numerator: i64, denominator: i64) -> BigRational {
    BigRational::new(BigInt::from(numerator), BigInt::from(denominator))
}

#[test]
fn narrow_ratio_matches_reduced_words_and_exact_directed_bounds() {
    use super::super::CertificateRational;

    let largest = u128::MAX;
    let spans = u128::from(u32::MAX) * u128::from(u32::MAX - 1);
    let cases = [
        (0, 0),
        (1, 0),
        (-1, 0),
        (0, largest),
        (6, 24),
        (-6, 24),
        (16, 9),
        (16, 16),
        (16, 25),
        (16, 36),
        (16, 1 << 106),
        (12, 35 * 120),
        (spans as i128, spans * u128::from(u64::MAX / 3)),
        (1, largest),
        (-1, largest),
        (3, 1 << 127),
        (7, largest - 1),
        (i128::MAX, 1),
        (i128::MAX, 3),
        (i128::MAX, largest),
        (i128::MIN, 1),
        (i128::MIN, 3),
        (i128::MIN, largest),
    ];
    for (numerator, denominator) in cases {
        let original = CertificateRational::new(numerator, denominator)
            .and_then(|fraction| Enclosure::from_rational(&fraction));
        let narrow = Enclosure::from_narrow_ratio(numerator, denominator);
        assert_eq!(narrow, original, "{numerator}/{denominator}");
        if denominator > 0 {
            let exact = BigRational::new(BigInt::from(numerator), BigInt::from(denominator));
            let enclosed = narrow.unwrap();
            assert!(dyadic(enclosed.lower()) <= exact && exact <= dyadic(enclosed.upper()));
        } else {
            assert_eq!(narrow, Err(CertificateRefusal::ZeroDenominator));
        }
    }
}

fn dyadic(value: Dyadic) -> BigRational {
    let value = value.to_rational().unwrap();
    let limbs = |words: &[u64]| {
        let bytes: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        BigInt::from_bytes_le(Sign::Plus, &bytes)
    };
    let numerator = limbs(value.numerator().limbs());
    let numerator = if value.is_negative() {
        -numerator
    } else {
        numerator
    };
    BigRational::new(numerator, limbs(value.denominator().register().limbs()))
}

fn exact_laplacian(field: &[BigRational], inverse: &[BigRational; 3], cell: usize) -> BigRational {
    let coordinates = coordinates(cell);
    (0..3)
        .map(|axis| {
            let mut back = coordinates;
            let mut front = coordinates;
            back[axis] = (back[axis] + SHAPE[axis] - 1) % SHAPE[axis];
            front[axis] = (front[axis] + 1) % SHAPE[axis];
            let difference =
                &field[cell] - &field[flatten(back)] + &field[cell] - &field[flatten(front)];
            &inverse[axis] * &inverse[axis] * difference
        })
        .sum()
}

#[test]
fn anisotropic_outward_operands_match_the_rational_periodic_oracle() {
    let op = operator();
    let mut source = state(&op);
    let prepared = prepare(&op, &mut source, 0.125);
    let endpoint = prepared.candidate().pressure().as_slice();
    assert!(endpoint.iter().any(|word| word.abs() > 0.0625));
    let inverse = op.inverse_spacing.map(q);
    // This axis distinguishes the stored reciprocal from exact 6/7.
    assert_ne!(inverse[2], ratio(6, 7));
    let reference: Vec<_> = (0..CELLS)
        .map(|cell| {
            let [x, y, z] = coordinates(cell).map(|v| v as f64);
            (x - 2.0 * y + 3.0 * z) / 64.0
        })
        .collect();
    let dual: Vec<_> = (0..CELLS)
        .map(|cell| {
            let [x, y, z] = coordinates(cell).map(|v| v as f64);
            (2.0 * x - 3.0 * y + z + x * z) / 32.0
        })
        .collect();
    let reference_words: Vec<_> = reference.iter().map(|x| x.to_bits()).collect();
    let dual_words: Vec<_> = dual.iter().map(|x| x.to_bits()).collect();
    let pressure_error: Vec<_> = endpoint
        .iter()
        .zip(&reference)
        .map(|(&p, &r)| q(p) - q(r))
        .collect();
    let dual_exact: Vec<_> = dual.iter().copied().map(q).collect();
    let exact_p: BigRational = (0..CELLS)
        .map(|cell| exact_laplacian(&pressure_error, &inverse, cell).pow(2))
        .sum();
    let exact_gap = (0..3)
        .map(|axis| {
            let n = SHAPE[axis] as i64;
            ratio(16, n * n) * inverse[axis].pow(2)
        })
        .min()
        .unwrap();

    // X half-cell centres at plane 1/8, with only the first strict-band mode.
    // Both full tangent integrals are 1 / n; slot one on X has a distinct phase.
    let point = [ratio(3, 4), ratio(1, 4), ratio(-1, 4), ratio(1, 4)];
    let length_product = q(LENGTHS[1]) * q(LENGTHS[2]);
    let mut exact_defects = Vec::new();
    for orientation in [PatchOrientation3::Positive, PatchOrientation3::Negative] {
        let obs = observe(prepared.candidate(), Axis3::X, orientation);
        let mut budget = Stokes3Budget::new(CREDITS);
        let result = outward(&prepared, &obs, &reference_words, &dual_words, &mut budget).unwrap();
        assert_eq!(budget.remaining(), 0);
        let sign = if orientation == PatchOrientation3::Positive {
            -1
        } else {
            1
        };
        let exact_e: BigRational = (0..CELLS)
            .map(|cell| {
                let x = coordinates(cell)[0];
                let centered = &length_product * (&point[x] * ratio(1, 30) - ratio(1, 120));
                let defect =
                    ratio(sign, 1) * centered - exact_laplacian(&dual_exact, &inverse, cell);
                defect.pow(2)
            })
            .sum();
        let e = dyadic(result.defect_upper);
        let p = dyadic(result.residual_upper);
        let gap = dyadic(result.gap_lower);
        assert!(e >= exact_e && &e - &exact_e <= &exact_e * ratio(1, 10_000_000_000));
        let tight = BigRational::new(BigInt::from(1), BigInt::from(1) << 90);
        assert!(p >= exact_p && &p - &exact_p <= &exact_p * &tight);
        assert!(gap > ratio(0, 1) && gap <= exact_gap && &exact_gap - gap <= &exact_gap * tight);
        exact_defects.push(exact_e);
    }
    assert_ne!(exact_defects[0], exact_defects[1]);
}

#[test]
fn gauges_cancel_and_a_min_subnormal_at_the_periodic_seam_survives() {
    let op = operator();
    let mut source = state(&op);
    let prepared = prepare(&op, &mut source, 0.0);
    assert!(
        prepared
            .candidate()
            .pressure()
            .as_slice()
            .iter()
            .all(|p| *p == 0.0)
    );
    let obs = observe(prepared.candidate(), Axis3::X, PatchOrientation3::Positive);
    let reference: [f64; CELLS] = std::array::from_fn(|i| (i % 7) as f64 / 64.0);
    let dual: [f64; CELLS] = std::array::from_fn(|i| (i % 13) as f64 / 128.0);
    let baseline = outward(
        &prepared,
        &obs,
        &reference.map(f64::to_bits),
        &dual.map(f64::to_bits),
        &mut Stokes3Budget::new(CREDITS),
    )
    .unwrap();
    let gauged = outward(
        &prepared,
        &obs,
        &reference.map(|p| (p + 8.0).to_bits()),
        &dual.map(|w| (w - 4.0).to_bits()),
        &mut Stokes3Budget::new(CREDITS),
    )
    .unwrap();
    assert_eq!(baseline, gauged);

    let mut seam = [0; CELLS];
    seam[CELLS - 1] = 1;
    let result = outward(
        &prepared,
        &obs,
        &seam,
        &[0; CELLS],
        &mut Stokes3Budget::new(CREDITS),
    )
    .unwrap();
    let seam = seam.map(|word| -q(f64::from_bits(word)));
    let inverse = op.inverse_spacing.map(q);
    let p: BigRational = (0..CELLS)
        .map(|cell| exact_laplacian(&seam, &inverse, cell).pow(2))
        .sum();
    let upper = dyadic(result.residual_upper);
    let tight = BigRational::new(BigInt::from(1), BigInt::from(1) << 90);
    assert!(p > ratio(0, 1) && upper >= p && &upper - &p <= &p * tight);
}

#[test]
fn admission_refusals_do_not_spend_work_and_late_failures_keep_debits() {
    let op = operator();
    let mut source = state(&op);
    let other = state(&op);
    let prepared = prepare(&op, &mut source, 0.0);
    let x = observe(prepared.candidate(), Axis3::X, PatchOrientation3::Positive);
    let y = observe(prepared.candidate(), Axis3::Y, PatchOrientation3::Positive);
    let stale = observe(other.current(), Axis3::X, PatchOrientation3::Positive);
    let reference = [0; CELLS];
    let mut dual = [0; CELLS];
    let mut budget = Stokes3Budget::new(CREDITS);
    assert_eq!(
        outward(&prepared, &stale, &reference, &dual, &mut budget),
        Err(Error::Frame)
    );
    assert_eq!(
        outward(&prepared, &y, &reference, &dual, &mut budget),
        Err(Error::Axis)
    );
    assert_eq!(
        outward(&prepared, &x, &reference, &dual[..CELLS - 1], &mut budget),
        Err(Error::FieldLength {
            field: Field::Dual,
            actual: CELLS - 1,
            expected: CELLS
        })
    );
    assert_eq!(budget.remaining(), CREDITS);

    dual[CELLS - 1] = f64::NAN.to_bits();
    assert_eq!(
        outward(&prepared, &x, &reference, &dual, &mut budget),
        Err(Error::Nonfinite {
            field: Field::Dual,
            cell: CELLS - 1
        })
    );
    let remaining = budget.remaining();
    assert!(remaining < CREDITS - 1 && remaining > 0);
    assert_eq!((CREDITS - remaining) % 2, 1);
    dual[CELLS - 1] = 0;

    let mut short = Stokes3Budget::new(4);
    assert_eq!(
        outward(&prepared, &x, &reference, &dual, &mut short),
        Err(Error::Work(Stokes3Error::Work))
    );
    assert_eq!(short.remaining(), 1);

    let cancel = Stokes3Cancellation::default();
    cancel.cancel();
    let mut cancelled = Stokes3Budget::with_cancellation(CREDITS, cancel);
    assert_eq!(
        outward(&prepared, &x, &reference, &dual, &mut cancelled),
        Err(Error::Work(Stokes3Error::Cancelled))
    );
    assert_eq!(cancelled.remaining(), CREDITS);
    let mut retry = Stokes3Budget::new(CREDITS);
    let result = outward(&prepared, &x, &reference, &dual, &mut retry).unwrap();
    assert_eq!(result.residual_upper, Dyadic::ZERO);
    assert_eq!(retry.remaining(), 0);
}

#[test]
fn directed_margin_accepts_exact_equality_and_zero_and_can_straddle() {
    let integer = |n| Enclosure::integer(n).unwrap().lower();
    let bounds = Bounds {
        defect_upper: integer(4),
        residual_upper: integer(9),
        gap_lower: integer(3),
    };
    for (radius, accepted) in [(1.0f64, false), (2.0, true), (3.0, true), (f64::MAX, true)] {
        assert_eq!(
            compare_margin(bounds, radius_word(radius.to_bits()).unwrap()),
            Ok(accepted)
        );
        let exact = dyadic(bounds.defect_upper) * dyadic(bounds.residual_upper)
            <= (dyadic(bounds.gap_lower) * q(radius)).pow(2);
        assert_eq!(accepted, exact);
    }
    for zero in [0, 1_u64 << 63] {
        let radius = radius_word(zero).unwrap();
        assert_eq!(radius, Finite::ZERO);
        assert_eq!(compare_margin(bounds, radius), Ok(false));
        for candidate in [
            Bounds {
                defect_upper: Dyadic::ZERO,
                ..bounds
            },
            Bounds {
                residual_upper: Dyadic::ZERO,
                ..bounds
            },
        ] {
            assert_eq!(compare_margin(candidate, radius), Ok(true));
        }
    }
    assert_eq!(compare_margin(bounds, radius_word(1).unwrap()), Ok(false));
    for bits in [
        (-1.0f64).to_bits(),
        (1_u64 << 63) | 1,
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        f64::NAN.to_bits(),
    ] {
        assert_eq!(radius_word(bits), None);
    }

    // The exact inequality is an equality, but the directional products
    // round on opposite sides of the tiny low square term.
    let almost_one = Enclosure::integer((1_i128 << 119) + 1)
        .unwrap()
        .shifted(-119)
        .unwrap();
    let word = almost_one.lower();
    let exact_square = dyadic(word).pow(2);
    let directed = almost_one.multiply(almost_one).unwrap();
    assert!(dyadic(directed.lower()) < exact_square && exact_square < dyadic(directed.upper()));
    let bounds = Bounds {
        defect_upper: word,
        residual_upper: word,
        gap_lower: word,
    };
    assert_eq!(
        compare_margin(bounds, radius_word(1.0f64.to_bits()).unwrap()),
        Ok(false)
    );
    assert_eq!(
        compare_margin(bounds, radius_word(1.0f64.to_bits() + 1).unwrap()),
        Ok(true)
    );
}

#[test]
fn margin_keeps_the_borrowed_supplier_and_its_spent_work() {
    let op = operator();
    let mut source = state(&op);
    let other = state(&op);
    let prepared = prepare(&op, &mut source, 0.0);
    let x = observe(prepared.candidate(), Axis3::X, PatchOrientation3::Positive);
    let y = observe(prepared.candidate(), Axis3::Y, PatchOrientation3::Positive);
    let stale = observe(other.current(), Axis3::X, PatchOrientation3::Positive);
    let zero = [0; CELLS];
    let mut budget = Stokes3Budget::new(CREDITS + 1);
    assert_eq!(
        within_margin(
            &prepared,
            &stale,
            &zero,
            &zero,
            (-1.0f64).to_bits(),
            &mut budget
        ),
        Err(MarginError::Radius)
    );
    assert_eq!(
        within_margin(&prepared, &stale, &zero, &zero, 0, &mut budget),
        Err(MarginError::Pressure(Error::Frame))
    );
    assert_eq!(
        within_margin(&prepared, &y, &zero, &zero, 0, &mut budget),
        Err(MarginError::Pressure(Error::Axis))
    );
    assert_eq!(budget.remaining(), CREDITS + 1);

    // Cell one is the exact forward X neighbor of the first visited cell.
    let mut nonfinite_reference = zero;
    nonfinite_reference[1] = f64::NAN.to_bits();
    assert_eq!(
        within_margin(&prepared, &x, &nonfinite_reference, &zero, 0, &mut budget),
        Err(MarginError::Pressure(Error::Nonfinite {
            field: Field::Reference,
            cell: 1
        }))
    );
    assert_eq!(budget.remaining(), CREDITS + 1 - 3);

    let mut short = Stokes3Budget::new(CREDITS);
    assert_eq!(
        within_margin(&prepared, &x, &zero, &zero, 0, &mut short),
        Err(MarginError::Pressure(Error::Work(Stokes3Error::Work)))
    );
    assert_eq!(short.remaining(), 0);
    assert_eq!(
        within_margin(
            &prepared,
            &x,
            &zero,
            &zero,
            1_u64 << 63,
            &mut Stokes3Budget::new(CREDITS + 1)
        ),
        Ok(true)
    );
    let mut seam = zero;
    seam[CELLS - 1] = 1;
    let mut declined = Stokes3Budget::new(CREDITS + 1);
    assert_eq!(
        within_margin(&prepared, &x, &seam, &zero, 0, &mut declined),
        Ok(false)
    );
    assert_eq!(declined.remaining(), 0);
}

#[test]
fn margin_completion_cancellation_and_arithmetic_keep_distinct_debits() {
    let very_large = Enclosure::integer(1)
        .unwrap()
        .shifted(i32::MAX)
        .unwrap()
        .lower();
    let bounds = Bounds {
        defect_upper: very_large,
        residual_upper: very_large,
        gap_lower: very_large,
    };
    let radius = radius_word(1.0f64.to_bits()).unwrap();
    let cancel = Stokes3Cancellation::default();
    let mut budget = Stokes3Budget::with_cancellation(CREDITS + 1, cancel.clone());
    budget.charge(CREDITS as usize).unwrap();
    cancel.cancel();
    assert_eq!(
        finish_margin(bounds, radius, &mut budget),
        Err(Error::Work(Stokes3Error::Cancelled))
    );
    assert_eq!(budget.remaining(), 1);
    let mut late = Stokes3Budget::new(1);
    assert_eq!(
        finish_margin(bounds, radius, &mut late),
        Err(Error::Arithmetic(CertificateRefusal::Capacity))
    );
    assert_eq!(late.remaining(), 0);
}

mod checked_publication;

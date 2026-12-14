use super::*;
use navier::{free_surface::phase::TurnCoordinate, reference::Register};
use num_bigint::BigInt;
use num_rational::BigRational as Q;

const ORIGIN: [TurnCoordinate; 2] = [TurnCoordinate::from_word(0); 2];
const ZERO_LOAD: Loads = [Traction::ZERO; MODES];

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn register<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::ZERO, |number, limb| (number << 64) + limb)
}

fn binary_ratio(value: BigInt, denominator: BigInt, exponent: i32) -> Q {
    if exponent >= 0 {
        Q::new(value << exponent, denominator)
    } else {
        Q::new(value, denominator << exponent.unsigned_abs())
    }
}

fn coefficient(value: &VorticityCoefficient) -> Q {
    let magnitude = register(value.numerator());
    let signed = if value.is_negative() {
        assert_ne!(magnitude, BigInt::ZERO);
        -magnitude
    } else {
        magnitude
    };
    binary_ratio(
        signed,
        register(value.denominator()),
        value.binary_exponent(),
    )
}

fn observe<'r, 'o>(receipt: &'r Receipt<'o>, depth: f64, time: f64) -> Vorticity<'r, 'o> {
    receipt
        .vorticity(
            VorticityDepth::new(depth).unwrap(),
            CellLocalTime::new(time).unwrap(),
            &mut Budget::new(VORTICITY_WORK_BOUND),
        )
        .unwrap()
}

fn receipt(
    operator: &Operator,
    source: Coefficients,
    method: Method,
    start: f64,
    duration: f64,
    [before, after]: [Loads; 2],
) -> Receipt<'_> {
    let mut state = operator.state(source, start).unwrap();
    let cell = operator
        .traction_cell(start, duration, before, after)
        .unwrap();
    state
        .prepare(&cell, method, Limits::default(), &mut budget())
        .unwrap()
        .commit()
}

fn depth_weights<const N: usize>(nodes: [f64; N], r: f64) -> [f64; N] {
    // Differentiate the Lagrange products, including at interpolating nodes.
    std::array::from_fn(|i| {
        (0..N)
            .filter(|&j| j != i)
            .map(|j| {
                (0..N)
                    .filter(|&l| l != i && l != j)
                    .map(|l| (r - nodes[l]) / (nodes[i] - nodes[l]))
                    .product::<f64>()
                    / (nodes[i] - nodes[j])
            })
            .sum()
    })
}

fn curl_of_sampled_velocity(
    receipt: &Receipt<'_>,
    time: f64,
    point: [TurnCoordinate; 2],
    depth: f64,
) -> [f64; 3] {
    let [h, _, _, _, _, k0] = receipt.operator().parameters().values();
    let velocity = |point, r| {
        receipt
            .bulk_readout(time, point, r)
            .unwrap()
            .spatial
            .velocity
    };
    let [dx, dy] = std::array::from_fn(|axis| {
        // The sole nonzero frequency in each axis is 1 or 2 cycles per turn.
        // A quarter wave on either side recovers its derivative without truncation.
        let shift = 1_u64 << (62 - axis);
        let mut before = point;
        let mut after = point;
        before[axis] = TurnCoordinate::from_word(point[axis].word().wrapping_sub(shift));
        after[axis] = TurnCoordinate::from_word(point[axis].word().wrapping_add(shift));
        let before = velocity(before, depth);
        let after = velocity(after, depth);
        std::array::from_fn::<_, 3, _>(|j| (after[j] - before[j]) * (axis + 1) as f64 * k0 / 2.0)
    });
    // Ten dyadic nodes recover every velocity polynomial through degree nine.
    let nodes = [
        0.0,
        1.0 / 32.0,
        1.0 / 8.0,
        1.0 / 4.0,
        13.0 / 32.0,
        19.0 / 32.0,
        3.0 / 4.0,
        7.0 / 8.0,
        31.0 / 32.0,
        1.0,
    ];
    let mut dz = [0.0; 3];
    for (r, weight) in nodes.into_iter().zip(depth_weights(nodes, depth)) {
        for (derivative, sample) in dz.iter_mut().zip(velocity(point, r)) {
            *derivative += sample * weight / h;
        }
    }
    [dy[2] - dz[1], dz[0] - dx[2], dx[1] - dy[0]]
}

fn point_agrees(intervals: &[VorticityInterval; 3], expected: [f64; 3], tolerance: f64) {
    for (axis, (interval, value)) in intervals.iter().zip(expected).enumerate() {
        let lower = coefficient(interval.lower());
        let upper = coefficient(interval.upper());
        let allowance = tolerance * (1.0 + value.abs());
        let oracle_lower = Q::from_float(value - allowance).unwrap();
        let oracle_upper = Q::from_float(value + allowance).unwrap();
        assert!(
            oracle_lower <= lower && lower <= upper && upper <= oracle_upper,
            "component {axis} interval [{lower}, {upper}] differs from {value:.17e}"
        );
    }
}

#[test]
fn cartesian_components_differentiate_public_velocity_in_metres() {
    let operator = Operator::new(
        Parameters::new([1.75, 1.25, 0.125, 1.0, 0.25, 0.75]).unwrap(),
        VerticalOrder::new(MAX_VERTICAL, MAX_VERTICAL).unwrap(),
    )
    .unwrap();
    let source = std::array::from_fn(|m| {
        let mut values = ModeCoefficients::ZERO;
        values.height = [0.01 * (m + 1) as f64, -0.02];
        for i in 0..MAX_VERTICAL {
            let a = ((m + 1) * (i + 1)) as f64 / 8192.0;
            values.poloidal[i] = [a, -a / 2.0];
            values.transverse[i] = [-a / 4.0, a * (m + i + 1) as f64];
        }
        values
    });
    let after = std::array::from_fn(|m| Traction {
        normal: [0.03 * (m + 1) as f64, -0.01],
        shear: [[-0.01, 0.02], [0.03, -0.01 * (m + 1) as f64]],
    });
    let points = [
        ORIGIN,
        [
            TurnCoordinate::from_word(3 << 60),
            TurnCoordinate::from_word(1 << 59),
        ],
        [
            TurnCoordinate::from_word(u64::MAX - 8),
            TurnCoordinate::from_word(0x1234_5678_9abc_def0),
        ],
    ];

    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = receipt(
            &operator,
            source,
            method,
            2.0_f64.powi(52),
            4.5,
            [ZERO_LOAD, after],
        );
        assert_ne!(
            receipt.stage_times().last().unwrap() - receipt.start(),
            receipt.duration()
        );
        for theta in [0.0, 1.0 / 3.0, 0.625, 1.0] {
            for depth in [0.0, 0.375, 1.0] {
                let reading = observe(&receipt, depth, theta);
                for point in points {
                    point_agrees(
                        reading.point(point).unwrap().components(),
                        curl_of_sampled_velocity(&receipt, theta, point, depth),
                        4e-11,
                    );
                }
            }
        }
    }
}

#[test]
fn mixed_mode_signed_coefficients_and_eighth_turn_enclosure_are_exact() {
    let operator = Operator::new(
        Parameters::new([2.0, 1.0, 0.125, 1.0, 0.25, 0.5]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap();
    let mut source = [ModeCoefficients::ZERO; MODES];
    source[2].poloidal[0] = [1.0, -0.5];
    source[2].transverse[0] = [3.0, -2.0];
    let receipt = receipt(
        &operator,
        source,
        Method::BackwardEuler,
        0.0,
        0.0625,
        [ZERO_LOAD; 2],
    );
    let reading = observe(&receipt, 0.5, 0.0);
    let mode = reading.mode(2).unwrap();
    // With k=(1/2,1) and h=2, the cosine/sine velocity pairs are
    // u_x=r*(-16/5,8/5), u_y=r*(11/10,-9/5), and u_z=r²*(1,-1/2).
    let cosine = [q(-27, 40), q(-123, 80), q(-5, 4)];
    let sine = [q(13, 20), q(37, 40), q(-15, 8)];
    for (actual, expected) in [(mode.cosine(), &cosine), (mode.sine(), &sine)] {
        assert_eq!(actual.each_ref().map(coefficient), *expected);
    }
    for m in [0, 1] {
        let inactive = reading.mode(m).unwrap();
        assert!(
            inactive
                .cosine()
                .iter()
                .chain(inactive.sine())
                .all(|value| coefficient(value) == q(0, 1))
        );
    }
    assert!(reading.mode(MODES).is_none());

    let root = 2.0_f64.sqrt();
    for (turn, expected) in [
        (0, [-27.0 / 40.0, -123.0 / 80.0, -5.0 / 4.0]),
        (1 << 62, [13.0 / 20.0, 37.0 / 40.0, -15.0 / 8.0]),
    ] {
        let point = [TurnCoordinate::from_word(turn), ORIGIN[1]];
        point_agrees(
            reading.point(point).unwrap().components(),
            expected.map(|x| root * x),
            5e-13,
        );
    }

    // At one eighth of a turn both normalized phase values are exactly 1.
    let point = [TurnCoordinate::from_word(1 << 61), ORIGIN[1]];
    for (i, interval) in reading
        .point(point)
        .unwrap()
        .components()
        .iter()
        .enumerate()
    {
        let expected = &cosine[i] + &sine[i];
        let low = coefficient(interval.lower());
        let high = coefficient(interval.upper());
        assert!(low <= expected && expected <= high);
        assert!(high - low < q(1, 1 << 38));
    }
}

#[test]
fn equal_vertical_enstrophy_and_top_traces_conceal_horizontal_curl() {
    let operator = Operator::new(
        Parameters::new([1.0, 1.0, 0.125, 1.0, 0.25, 1.0]).unwrap(),
        VerticalOrder::new(2, 3).unwrap(),
    )
    .unwrap();
    let mut signatures = Vec::new();
    for (amplitudes, bed_x, middle_z, gradient_square) in [
        ([1.0, 3.0, -1.0], 3, q(1, 4), q(21, 5)),
        ([1.0, 1.0, 1.0], -1, q(-1, 4), q(23, 15)),
    ] {
        let mut source = [ModeCoefficients::ZERO; MODES];
        for (i, amplitude) in amplitudes.into_iter().enumerate() {
            source[0].transverse[i][0] = amplitude;
        }
        let receipt = receipt(
            &operator,
            source,
            Method::BackwardEuler,
            0.0,
            0.0625,
            [ZERO_LOAD; 2],
        );
        let enstrophy = receipt
            .vertical_enstrophy(CellLocalTime::new(0.0).unwrap(), &mut budget())
            .unwrap();
        let total = enstrophy.total();
        assert_eq!(
            binary_ratio(
                register(total.numerator()),
                total.odd_denominator().into(),
                total.binary_exponent()
            ),
            q(3, 35)
        );
        assert!(enstrophy.mode(0).unwrap().numerator() == total.numerator());
        assert!(enstrophy.mode(1).unwrap().numerator().is_zero());
        assert!(enstrophy.mode(2).unwrap().numerator().is_zero());

        let top = receipt.surface_load_readout(0.0, ORIGIN).unwrap();
        assert_eq!(top.applied_traction, [0.0; 3]);
        assert_eq!(top.bulk.dynamic_pressure, 0.0);
        let velocity = top.bulk.spatial.velocity;
        let shear = top.bulk.spatial.tangential_viscous_stress;
        close(velocity[1], 2.0_f64.sqrt(), 1e-13);
        close(shear[1], 3.0 / 8.0 * 2.0_f64.sqrt(), 1e-13);
        signatures.push((velocity, shear, top.bulk.dynamic_pressure));

        // Boole's rule integrates the square of the quadratic depth derivative exactly.
        let x = [0.0, 0.25, 0.5, 0.75, 1.0].map(|r| {
            let reading = observe(&receipt, r, 0.0);
            let mode = reading.mode(0).unwrap();
            if r == 0.5 {
                assert_eq!(coefficient(&mode.sine()[2]), middle_z);
            }
            coefficient(&mode.cosine()[0])
        });
        assert_eq!(x[0], q(bed_x, 1));
        assert_eq!(x[4], q(-3, 1));
        let integral: Q = x
            .into_iter()
            .zip([7, 32, 12, 32, 7])
            .map(|(x, weight)| q(weight, 90) * x.pow(2))
            .sum();
        assert_eq!(integral, gradient_square);
    }
    assert_eq!(signatures[0], signatures[1]);
}

fn transverse_amplitude(receipt: &Receipt<'_>, theta: f64, phase: usize) -> Q {
    let nodes = match receipt.method() {
        Method::BackwardEuler => vec![q(0, 1), q(1, 1)],
        Method::RadauIIA => vec![q(0, 1), q(1, 3), q(1, 1)],
    };
    let theta = Q::from_float(theta).unwrap();
    std::iter::once(receipt.source())
        .chain(receipt.stages())
        .enumerate()
        .map(|(i, values)| {
            let weight: Q = nodes
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != i)
                .map(|(_, other)| (&theta - other) / (&nodes[i] - other))
                .product();
            weight * Q::from_float(values[0].transverse[0][phase]).unwrap()
        })
        .sum()
}

#[test]
fn leading_transverse_shape_keeps_original_words_through_time_and_depth() {
    let operator = Operator::new(
        Parameters::new([1.5, 1.0, 0.125, 1.0, 0.25, 0.75]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap();
    let tiny = f64::from_bits(1);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut source = [ModeCoefficients::ZERO; MODES];
        source[0].transverse[0] = [0.125, -0.0625];
        let receipt = receipt(
            &operator,
            source,
            method,
            2.0_f64.powi(52),
            4.5,
            [ZERO_LOAD; 2],
        );
        for (r, theta) in [(-0.0, -0.0), (tiny, tiny), (0.375, 1.0 / 3.0), (1.0, 1.0)] {
            let reading = observe(&receipt, r, theta);
            assert!(std::ptr::eq(reading.receipt(), &receipt));
            assert_eq!(reading.words().time.bits(), theta.to_bits());
            assert_eq!(reading.words().depth.bits(), r.to_bits());
            for (mode, rows) in reading.words().rows.iter().enumerate() {
                assert_eq!(reading.mode(mode).unwrap().wave(), WAVES[mode]);
                for (phase, row) in rows.iter().enumerate() {
                    assert_eq!(
                        row,
                        &receipt
                            .capture(mode, phase, 0, Equation::Kinematic)
                            .unwrap()
                    );
                }
            }
            let read_point = reading.point(ORIGIN).unwrap();
            assert_eq!(read_point.coordinates(), ORIGIN);
            assert_eq!(read_point.depth(), reading.words().depth);
            assert_eq!(read_point.time(), reading.words().time);

            // Here u=(0, (3/4) r B, 0) and ∂z=(2/3)∂r.
            let depth = Q::from_float(r).unwrap();
            let b = [
                transverse_amplitude(&receipt, theta, 0),
                transverse_amplitude(&receipt, theta, 1),
            ];
            let expected = [
                [q(-1, 2) * &b[0], q(0, 1), q(9, 16) * &depth * &b[1]],
                [q(-1, 2) * &b[1], q(0, 1), q(-9, 16) * &depth * &b[0]],
            ];
            let mode = reading.mode(0).unwrap();
            assert_eq!(mode.cosine().each_ref().map(coefficient), expected[0]);
            assert_eq!(mode.sine().each_ref().map(coefficient), expected[1]);
            if r == tiny {
                assert!(expected[0][2] < q(0, 1));
                assert!(expected[0][2] > -Q::from_float(tiny).unwrap() / q(2, 1));
            }
        }
    }
}

#[test]
fn depth_admission_and_unavailable_work_refuse_without_losing_receipt() {
    for depth in [
        f64::NAN,
        f64::INFINITY,
        -f64::from_bits(1),
        1.0_f64.next_up(),
    ] {
        assert_eq!(VorticityDepth::new(depth), Err(VorticityRefusal::Depth));
    }
    let operator = operator(2);
    let mut state = operator.rest(0.0).unwrap();
    let cell = operator
        .traction_cell(0.0, 0.0625, ZERO_LOAD, ZERO_LOAD)
        .unwrap();
    let prepared = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let depth = VorticityDepth::new(1.0).unwrap();
    let time = CellLocalTime::new(1.0).unwrap();
    let receipt = prepared.receipt();

    let mut short = Budget::new(VORTICITY_WORK_BOUND - 1);
    assert!(matches!(
        receipt.vorticity(depth, time, &mut short),
        Err(VorticityRefusal::Budget)
    ));
    assert_eq!(short.remaining(), VORTICITY_WORK_BOUND - 1);

    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(VORTICITY_WORK_BOUND, cancellation);
    assert!(matches!(
        receipt.vorticity(depth, time, &mut cancelled),
        Err(VorticityRefusal::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);

    let mut exact = Budget::new(VORTICITY_WORK_BOUND);
    assert!(std::ptr::eq(
        receipt
            .vorticity(depth, time, &mut exact)
            .unwrap()
            .receipt(),
        receipt
    ));
    assert_eq!(exact.remaining(), 0);
    let committed = prepared.commit();
    let reading = observe(&committed, 1.0, 1.0);
    let point = reading.point(ORIGIN).unwrap();
    assert!(
        point
            .components()
            .iter()
            .all(|axis| axis.lower().numerator().is_zero() && axis.upper().numerator().is_zero())
    );
    assert_eq!(state.steps(), 1);
}

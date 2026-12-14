use super::*;
use num_bigint::BigInt;
use num_rational::BigRational as Q;

fn q(value: i64) -> Q {
    Q::from_integer(BigInt::from(value))
}
fn integer<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, d| (n << 64_usize) + d)
}
fn signed<const N: usize>(value: &Integer<N>) -> BigInt {
    let magnitude = integer(&value.magnitude);
    if value.negative {
        -magnitude
    } else {
        magnitude
    }
}
fn small<const N: usize>(value: i64) -> Integer<N> {
    Integer::signed(
        arithmetic::natural(value.unsigned_abs()).unwrap(),
        value < 0,
    )
}
fn ratio(value: SquaredRatio<'_>) -> Q {
    Q::new(
        integer(value.numerator()),
        integer(value.denominator().register()),
    )
}
// Independent unnormalized binary64 oracle, including signed zero.
fn dyadic(bits: u64) -> Q {
    let exponent = ((bits >> 52) & 2047) as i32;
    let fraction = bits & ((1_u64 << 52) - 1);
    assert!(exponent < 2047);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        ((1_u64 << 52) | fraction, exponent - 1075)
    };
    let numerator = if bits >> 63 == 0 {
        BigInt::from(mantissa)
    } else {
        -BigInt::from(mantissa)
    };
    if power < 0 {
        Q::new(numerator, BigInt::from(1) << (-power) as usize)
    } else {
        Q::from_integer(numerator << power as usize)
    }
}
fn v(polynomial: &[Q]) -> Vec<Q> {
    let mut result = vec![q(0)];
    for (i, value) in polynomial.iter().enumerate() {
        result.push(value / q((i + 1) as i64));
    }
    result
}
fn j(polynomial: &[Q]) -> Vec<Q> {
    let mut result = vec![q(0); polynomial.len() + 1];
    for (i, value) in polynomial.iter().enumerate() {
        let integral = value / q((i + 1) as i64);
        result[0] += &integral;
        result[i + 1] -= integral;
    }
    result
}
fn add_scaled(target: &mut Vec<Q>, source: &[Q], scale: &Q) {
    target.resize(target.len().max(source.len()), q(0));
    for (to, from) in target.iter_mut().zip(source) {
        *to += from * scale;
    }
}
fn coefficient(polynomial: &[Q], row: usize) -> Q {
    polynomial.get(row).cloned().unwrap_or_else(|| q(0))
}
fn spatial_operator(polynomial: &[Q], channel: usize, component: usize) -> Vec<Q> {
    if component == 0 {
        return polynomial.to_vec();
    }
    if channel == 1 {
        return j(&v(polynomial));
    }
    if component == 2 {
        return j(&j(&v(&v(polynomial))));
    }
    let mut result = Vec::new();
    add_scaled(&mut result, &j(&v(polynomial)), &q(4));
    add_scaled(&mut result, &v(&v(polynomial)), &q(1));
    add_scaled(&mut result, &j(&j(polynomial)), &q(1));
    result
}
// Time-major polynomial pairing, independent full rectangular enumeration.
fn pairing(left: &[Vec<Q>], right: &[Vec<Q>]) -> Q {
    let mut sum = q(0);
    for (i, a) in left.iter().enumerate() {
        for (k, x) in a.iter().enumerate() {
            for (h, b) in right.iter().enumerate() {
                for (l, y) in b.iter().enumerate() {
                    sum += x * y / q(((i + h + 1) * (k + l + 1)) as i64);
                }
            }
        }
    }
    sum
}

#[test]
fn every_monomial_matrix_column_matches_independent_integrations() {
    for column in 0..8 {
        let mut monomial = vec![q(0); 8];
        monomial[column] = q(1);
        for channel in 0..2 {
            for component in 0..if channel == 0 { 3 } else { 2 } {
                let expected = spatial_operator(&monomial, channel, component);
                let constant = if channel == 0 {
                    assembly::C4
                } else {
                    assembly::C2
                };
                for row in 0..if channel == 0 { 12 } else { 10 } {
                    let actual = if channel == 0 {
                        assembly::poloidal_matrix(component, row, column)
                    } else {
                        assembly::transverse_matrix(component, row, column)
                    };
                    assert_eq!(
                        q(actual),
                        coefficient(&expected, row) * q(constant as i64),
                        "channel={channel} component={component} row={row} column={column}"
                    );
                }
            }
        }
    }
    assert_eq!(assembly::poloidal_matrix(3, 0, 0), 0);
    assert_eq!(assembly::poloidal_matrix(0, 12, 0), 0);
    assert_eq!(assembly::transverse_matrix(2, 0, 0), 0);
    assert_eq!(assembly::transverse_matrix(0, 0, 8), 0);
}

#[test]
fn rectangular_mixed_and_triangular_self_grams_retain_signed_cross_terms() {
    let moment = q(super::super::assembly::MOMENT as i64);
    for channel in 0..2 {
        let width = width(channel);
        let count = 3 * width;
        let mut workspace = Workspace::zero();
        let mut coefficients = vec![vec![q(0); width]; 3];
        let mut primitive = vec![vec![q(0); 8]; 3];
        for (t, row) in coefficients.iter_mut().enumerate() {
            for (r, value) in row.iter_mut().enumerate() {
                let n = ((t * width + r) % 9) as i64 - 4;
                *value = q(n);
                if channel == 0 {
                    workspace.fp[t][r] = small(n);
                } else {
                    workspace.ft[t][r] = small(n);
                }
            }
        }
        for (t, row) in primitive.iter_mut().enumerate() {
            for (r, value) in row.iter_mut().enumerate() {
                *value = q(((t * 8 + r) % 7) as i64 - 3);
            }
        }
        let mut mixed = Medium::ZERO;
        let mut gram = Medium::ZERO;
        for i in 0..count {
            let x = residual_coefficient(&workspace, channel, i);
            for k in 0..24 {
                let y = small(((k % 7) as i64) - 3);
                mixed = mixed
                    .add(&assembly::mixed_pair(&x, &y, channel, i, k).unwrap())
                    .unwrap();
            }
            for k in i..count {
                gram = gram
                    .add(&contract_pair(&workspace, channel, i, k).unwrap())
                    .unwrap();
            }
        }
        assert_eq!(
            Q::from_integer(signed(&mixed)),
            &moment * pairing(&coefficients, &primitive)
        );
        assert_eq!(
            Q::from_integer(signed(&gram)),
            &moment * pairing(&coefficients, &coefficients)
        );
        assert!(!gram.negative);
    }
}

fn monomial(inputs: &super::super::assembly::Inputs, powers: [u32; 8], word: u64) -> BigInt {
    inputs
        .values
        .iter()
        .zip(powers)
        .fold(BigInt::from(word), |n, (value, power)| {
            n * integer(value).pow(power)
        })
}

#[test]
fn clearing_factors_widen_before_matrix_words_and_keep_the_large_transverse_factor() {
    let values = [2_u64, 3, 5, 7, 11, 13, 17, 19];
    let inputs = super::super::assembly::Inputs {
        values: values.map(|v| arithmetic::natural(v).unwrap()),
        fractional_bits: 0,
    };
    let l = BigInt::from(super::super::assembly::L);
    let p = BigInt::from(super::super::assembly::P);
    for m in [1, 4, 5] {
        let gp = assembly::channel_factors(&inputs, m, 0).unwrap();
        let gt = assembly::channel_factors(&inputs, m, 1).unwrap();
        for (value, powers, word) in [
            (&gp[0], [0, 0, 1, 0, 0, 0, 1, 9], 23_284_800),
            (&gp[1], [2, 0, 1, 0, 0, 2, 1, 5], m * 23_284_800),
            (&gp[2], [4, 0, 1, 0, 0, 4, 1, 1], m * m * 23_284_800),
            (&gt[0], [0, 0, 1, 0, 0, 2, 1, 5], 2 * m * 27_720),
            (&gt[1], [2, 0, 1, 0, 0, 4, 1, 1], 2 * m * m * 27_720),
        ] {
            assert_eq!(integer(value), monomial(&inputs, powers, word));
        }
        assert_eq!(
            integer(&assembly::b_factor(&inputs, m, 0).unwrap()),
            monomial(&inputs, [0, 0, 1, 0, 0, 0, 1, 13], 320 / m) * &l * p.pow(2)
        );
        assert_eq!(
            integer(&assembly::b_factor(&inputs, m, 1).unwrap()),
            monomial(&inputs, [2, 0, 1, 0, 0, 2, 1, 11], 320) * &l * p.pow(3)
        );
        assert_eq!(
            integer(&assembly::remainder_factor(&inputs, m, 0).unwrap()),
            monomial(&inputs, [0, 0, 0, 0, 0, 0, 0, 4], 340 / m)
        );
        assert_eq!(
            integer(&assembly::remainder_factor(&inputs, m, 1).unwrap()),
            monomial(&inputs, [2, 0, 0, 0, 0, 0, 0, 6], 320 / m) * p.pow(2)
        );
    }
    let high = Integer::signed(Register::from_limbs([0, 0, 0, 1_u64 << 63]), false);
    let mut witness = [const { Integer::ZERO }; 48];
    witness[0] = high;
    let factors = [
        arithmetic::natural(1).unwrap(),
        Register::ZERO,
        Register::ZERO,
    ];
    let output = assembly::stiffness_coefficient(&witness, &factors, 0, 0, 0).unwrap();
    assert_eq!(
        signed(&output),
        (BigInt::from(1) << 255_usize) * assembly::C4
    );
    let high_inputs = super::super::assembly::Inputs {
        values: std::array::from_fn(|_| Register::from_limbs([0, 0, 0, 1_u64 << 63])),
        fractional_bits: 0,
    };
    let factor = assembly::b_factor(&high_inputs, 1, 1).unwrap();
    assert!(integer(&factor).bits() > 4096);
    assert!(arithmetic::widen::<128, 64>(&factor).is_err());
}

fn assessed<'r, 'o>(receipt: &'r Receipt<'o>) -> SquaredResidualCharge<'r, 'o> {
    let mut assessment = receipt.residual_assessment();
    assessment
        .advance(usize::MAX, &mut Budget::new(RESIDUAL_WORK_BOUND))
        .unwrap();
    match assessment.finish() {
        ResidualOutcome::Complete(charge) => charge,
        other => panic!("{other:?}"),
    }
}
fn witness_fixture() -> RieszWitnessProposal {
    let mut f = [[[[0; 8]; 3]; 2]; 3];
    let mut g = f;
    for mode in 0..3 {
        for phase in 0..2 {
            f[mode][phase][0][0] = (0.03125 * (mode + 1) as f64).to_bits();
            f[mode][phase][1][2] = (-0.0625 * (phase + 1) as f64).to_bits();
            f[mode][phase][2][7] = 0.015625_f64.to_bits();
            g[mode][phase][0][1] = (-0.03125 * (phase + 1) as f64).to_bits();
            g[mode][phase][2][6] = 0.0625_f64.to_bits();
        }
    }
    RieszWitnessProposal::from_bits(f, g)
}
fn physical_g(primitive: &[Vec<Q>], channel: usize, h: &Q, mu: &Q, lambda: &Q) -> Vec<Vec<Q>> {
    primitive
        .iter()
        .map(|row| {
            let mut result = Vec::new();
            let factors = if channel == 0 {
                vec![mu / (lambda * h * h * h), mu / h, mu * lambda * h]
            } else {
                vec![mu * lambda / h, mu * h * lambda * lambda]
            };
            for (component, factor) in factors.iter().enumerate() {
                add_scaled(
                    &mut result,
                    &spatial_operator(row, channel, component),
                    factor,
                );
            }
            result
        })
        .collect()
}
fn stage_index(stage: RieszStage) -> usize {
    match stage {
        RieszStage::OriginalAdmission => 0,
        RieszStage::WitnessAdmission => 1,
        RieszStage::Setup => 2,
        RieszStage::ModeFactors => 3,
        RieszStage::WitnessDecode => 4,
        RieszStage::Reconstruction => 5,
        RieszStage::Poloidal => 6,
        RieszStage::Transverse => 7,
        RieszStage::ChannelFactors => 8,
        RieszStage::Remainder => 9,
        RieszStage::Mixed => 10,
        RieszStage::Moments => 11,
        RieszStage::ScaleB => 12,
        RieszStage::ScaleRemainder => 13,
        RieszStage::Combine => 14,
        RieszStage::Complete => 15,
    }
}

#[test]
fn actual_six_visit_pipeline_matches_independent_physical_rational_oracle_and_schedule() {
    let op = Operator::new(Parameters::new([1.0; 6]).unwrap(), VerticalOrder::STARTING).unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut source = [ModeCoefficients::ZERO; MODES];
        for (mode, values) in source.iter_mut().enumerate() {
            values.height = [0.125 * (mode + 1) as f64, -0.0625];
            values.poloidal[0] = [0.03125, -0.0625];
            values.transverse[0] = [-0.125, 0.0625];
        }
        let mut owner = op.state(source, 0.0).unwrap();
        let first = [Traction {
            normal: [0.125, -0.0625],
            shear: [[0.25, -0.125], [-0.03125, 0.0625]],
        }; MODES];
        let last = [Traction {
            normal: [-0.25, 0.125],
            shear: [[-0.125, 0.25], [0.0625, -0.03125]],
        }; MODES];
        let cell = op.traction_cell(0.0, 0.125, first, last).unwrap();
        let pending = owner
            .prepare(
                &cell,
                method,
                Limits::default(),
                &mut Budget::new(100_000_000),
            )
            .unwrap();
        let charge = assessed(pending.receipt());
        let witness = witness_fixture();
        let mut assessment = charge.riesz_assessment(&witness);
        let mut work = Budget::new(RIESZ_WORK_BOUND);
        let mut counts = [0_u64; 16];
        let mut credit_sum = 0;
        let mut expected_b = q(0);
        let mut expected_ns = q(0);
        let mut visits = 0;
        while assessment.state.stage != RieszStage::Complete {
            let state = &assessment.state;
            if state.stage == RieszStage::ChannelFactors && state.channel == 0 {
                let expected_visit = visits;
                visits += 1;
                assert_eq!(state.mode_phase, expected_visit);
                let mode = expected_visit / 2;
                let phase = expected_visit % 2;
                let m = [1_u64, 4, 5][mode];
                let inputs = &state.workspace.inputs;
                let n = inputs.values.each_ref().map(integer);
                let h = Q::new(n[0].clone(), n[7].clone());
                let mu = Q::new(n[2].clone(), n[7].clone());
                let lambda = q(m as i64) * Q::new(n[5].pow(2), n[7].pow(2));
                let duration = dyadic(charge.receipt.duration.to_bits());
                let alpha = &mu / (&lambda * &h * &h * &h);
                for channel in 0..2 {
                    let primitive: Vec<Vec<Q>> = (0..3)
                        .map(|t| {
                            (0..8)
                                .map(|r| {
                                    let words = if channel == 0 {
                                        witness.f_bits()
                                    } else {
                                        witness.g_bits()
                                    };
                                    dyadic(words[mode][phase][t][r])
                                })
                                .collect()
                        })
                        .collect();
                    let g = physical_g(&primitive, channel, &h, &mu, &lambda);
                    let delta = if channel == 0 {
                        BigInt::from(5_040)
                            * &n[6]
                            * m
                            * n[5].pow(2)
                            * n[0].pow(3)
                            * n[7].pow(5)
                            * BigInt::from(27_720).pow(2)
                    } else {
                        BigInt::from(5_040) * &n[6] * &n[0] * n[7].pow(7) * 27_720
                    };
                    let f: Vec<Vec<Q>> = (0..3)
                        .map(|t| {
                            (0..width(channel))
                                .map(|r| {
                                    Q::new(
                                        signed(&residual_coefficient(
                                            &state.workspace,
                                            channel,
                                            t * width(channel) + r,
                                        )),
                                        delta.clone(),
                                    )
                                })
                                .collect()
                        })
                        .collect();
                    let mut c = f.clone();
                    let mut s = f;
                    for t in 0..3 {
                        for r in 0..width(channel) {
                            c[t][r] = q(2) * &c[t][r] - coefficient(&g[t], r);
                            s[t][r] -= coefficient(&g[t], r);
                        }
                    }
                    expected_b += &duration * pairing(&c, &primitive);
                    let coercivity = if channel == 0 {
                        q(17) / (q(16) * &alpha)
                    } else {
                        &h / (&mu * &lambda)
                    };
                    expected_ns += &duration * coercivity * pairing(&s, &s);
                }
            }
            if state.stage == RieszStage::Combine {
                let dstar = integer(state.checked_denominator.as_ref().unwrap().register());
                assert_eq!(Q::new(signed(&state.nb), dstar.clone()), expected_b);
                assert_eq!(
                    Q::new(
                        signed(&state.workspace.charges[0]) + signed(&state.workspace.charges[1]),
                        dstar
                    ),
                    expected_ns
                );
            }
            counts[stage_index(state.stage)] += 1;
            credit_sum += state.stage.cost();
            let before = state.completed_batches;
            assessment.advance(1, &mut work).unwrap();
            assert_eq!(assessment.state.completed_batches, before + 1);
            // Reused storage never lends the old kinematic/total authority.
            assert_eq!(
                signed(&assessment.state.workspace.charges[2]),
                BigInt::from(0)
            );
            assert_eq!(
                signed(&assessment.state.workspace.moments[2]),
                BigInt::from(0)
            );
            assert_eq!(integer(&assessment.state.workspace.total), BigInt::from(0));
            assert!(assessment.state.workspace.checked_denominator.is_none());
        }
        assert_eq!(visits, 6);
        assert_eq!(
            counts,
            [
                349, 288, 1, 3, 288, 360, 216, 180, 12, 396, 9504, 6786, 12, 12, 1, 0
            ]
        );
        assert_eq!(assessment.progress().completed_batches, RIESZ_BATCH_BOUND);
        assert_eq!(credit_sum, RIESZ_WORK_BOUND);
        assert_eq!(work.remaining(), 0);
        eprintln!(
            "riesz actual method={method:?} stage_counts={counts:?} visits={visits} batches={} credits={credit_sum}",
            assessment.progress().completed_batches
        );
        let interval = match assessment.finish() {
            RieszOutcome::Complete(value) => value,
            other => panic!("{other:?}"),
        };
        let q0 = ratio(charge.poloidal()) + ratio(charge.transverse());
        assert_eq!(ratio(interval.lower()), expected_b.clone().max(q(0)));
        assert_eq!(ratio(interval.upper()), q0.min(expected_b + expected_ns));
        assert!(std::ptr::eq(
            interval.lower().denominator(),
            interval.upper().denominator()
        ));
        assert!(std::ptr::eq(interval.charge(), &charge));
        assert!(std::ptr::eq(interval.witness(), &witness));
    }
}

#[test]
fn exact_representer_arithmetic_fixture_collapses_and_refusals_preserve_charge() {
    let op = Operator::new(Parameters::new([1.0; 6]).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut owner = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 1.0, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let pending = owner
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut Budget::new(100_000_000),
        )
        .unwrap();
    let mut charge = assessed(pending.receipt());
    // Private arithmetic fixture: Q0=10 and, at the first visit, F=G for f=1.
    // This does not assert that the original source producer emits R=A(z,.).
    charge.components[0] = arithmetic::mul_word(charge.denominator.register(), 10).unwrap();
    charge.total = charge.components[0].clone();
    let before = format!("{charge:?}");
    let mut f = [[[[0; 8]; 3]; 2]; 3];
    f[0][0][0][0] = 1.0_f64.to_bits();
    let witness = RieszWitnessProposal::from_bits(f, [[[[0; 8]; 3]; 2]; 3]);
    let mut assessment = charge.riesz_assessment(&witness);
    let mut work = Budget::new(RIESZ_WORK_BOUND);
    while assessment.state.stage != RieszStage::Remainder {
        assessment.advance(1, &mut work).unwrap();
    }
    for t in 0..3 {
        for r in 0..12 {
            assessment.state.workspace.fp[t][r] = assembly::stiffness_coefficient(
                &assessment.state.witness_values,
                &assessment.state.g_factors,
                0,
                t,
                r,
            )
            .unwrap();
        }
    }
    assessment.advance(usize::MAX, &mut work).unwrap();
    let interval = match assessment.finish() {
        RieszOutcome::Complete(value) => value,
        other => panic!("{other:?}"),
    };
    let exact_energy = Q::new(BigInt::from(163), BigInt::from(60));
    assert_eq!(ratio(interval.lower()), exact_energy);
    assert_eq!(ratio(interval.upper()), exact_energy);
    assert_eq!(format!("{charge:?}"), before);
    for negative_invariant in [false, true] {
        let mut assessment = charge.riesz_assessment(&witness);
        assessment.state.stage = RieszStage::ScaleRemainder;
        assessment.state.workspace.moments[0] = if negative_invariant {
            small(-1)
        } else {
            Integer::signed(Register::from_limbs([u64::MAX; 128]), false)
        };
        assessment.state.workspace.inputs.values[7] = arithmetic::natural(2).unwrap();
        let expected = if negative_invariant {
            RieszTerminal::ArithmeticInvariant(RieszStage::ScaleRemainder)
        } else {
            assessment.state.workspace.charges[0] =
                Integer::signed(Register::from_limbs([u64::MAX; 160]), false);
            RieszTerminal::ArithmeticCapacity(RieszStage::ScaleRemainder)
        };
        let mut budget = Budget::new(SCALE_WORK);
        assert_eq!(
            assessment.advance(1, &mut budget),
            Err(RieszRefusal::Terminal(expected))
        );
        assert_eq!(budget.remaining(), 0);
        assert_eq!(
            assessment.advance(usize::MAX, &mut Budget::new(u64::MAX)),
            Err(RieszRefusal::Terminal(expected))
        );
        match assessment.finish() {
            RieszOutcome::Refused { assessment, reason } => {
                assert_eq!(reason, expected);
                assert!(std::ptr::eq(assessment.charge(), &charge));
                assert!(std::ptr::eq(assessment.witness(), &witness));
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(format!("{charge:?}"), before);
    }
    // Corrupt private arithmetic states must refuse, rather than clamp an
    // inconsistent NS, negative B+NS, or a lower endpoint above old Q0.
    for case in 0..3 {
        let mut assessment = charge.riesz_assessment(&witness);
        assessment.state.stage = RieszStage::Combine;
        assessment.state.witness_scale = arithmetic::natural(1).unwrap();
        assessment.state.checked_denominator =
            Some(NonZeroRegister::new(arithmetic::natural(1).unwrap()).unwrap());
        if case == 0 {
            assessment.state.workspace.charges[0] = small(-1);
        } else if case == 1 {
            assessment.state.nb = small(-2);
            assessment.state.workspace.charges[0] = small(1);
        } else {
            let n0 = arithmetic::mul_word(&charge.components[0], 8).unwrap();
            assessment.state.nb = Integer::signed(
                arithmetic::add(&n0, &arithmetic::natural::<160>(1).unwrap()).unwrap(),
                false,
            );
        }
        let reason = RieszTerminal::ArithmeticInvariant(RieszStage::Combine);
        assert_eq!(
            assessment.advance(1, &mut Budget::new(SCALE_WORK)),
            Err(RieszRefusal::Terminal(reason))
        );
        assert_eq!(assessment.refusal(), Some(reason));
        assert_eq!(format!("{charge:?}"), before);
    }
}

#[test]
fn layout_and_declared_schedule() {
    let assessment = std::mem::size_of::<RieszAssessment<'static, 'static, 'static, 'static>>();
    let outcome = std::mem::size_of::<RieszOutcome<'static, 'static, 'static, 'static>>();
    let complete = std::mem::size_of::<MomentumRieszInterval<'static, 'static, 'static, 'static>>();
    assert_eq!(std::mem::size_of::<RieszWitnessProposal>(), 2_304);
    assert_eq!(RIESZ_BATCH_BOUND, 18_408);
    assert_eq!(RIESZ_WORK_BOUND, 334_200_448);
    assert_eq!(RIESZ_WORKSPACE_BYTES, outcome + 32 * 1024);
    assert!(assessment <= outcome && complete <= outcome);
    const { assert!(RIESZ_WORKSPACE_BYTES <= 128 * 1024) };
    eprintln!(
        "riesz state={} assessment={assessment} outcome={outcome} completed={complete} owned_plus_scratch={RIESZ_WORKSPACE_BYTES} witness=2304 batches={RIESZ_BATCH_BOUND} work={RIESZ_WORK_BOUND}",
        std::mem::size_of::<RieszState>()
    );
}

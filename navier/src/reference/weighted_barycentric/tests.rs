use super::*;
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use proptest::prelude::*;

fn profile(denominator: u64, cap: u64, samples: usize, groups: usize) -> Profile {
    Profile::new(denominator, 0, cap, samples, groups).unwrap()
}

fn sample(mass: u64, nominal: [i64; 2]) -> Sample {
    Sample {
        mass,
        nominal,
        radius: [0, 0],
    }
}

fn group(
    start: usize,
    end: usize,
    center: [i64; 2],
    declared_mass: u64,
    variance: u128,
    residual: u128,
) -> Group {
    Group {
        start,
        end,
        center,
        declared_mass,
        variance,
        residual,
    }
}

fn invalid(error: InvalidInput) -> Refusal {
    Refusal::Invalid(error)
}

fn outside(error: ProfileLimit) -> Refusal {
    Refusal::OutsideProfile(error)
}

#[test]
fn empty_input_keeps_the_original_denominator_and_all_three_borrows() {
    let profile = Profile::new(17, 63, 0, 0, 0).unwrap();
    let samples = [];
    let groups = [];
    let checked = profile.check(&samples, &groups).unwrap();
    assert!(std::ptr::eq(checked.profile(), &profile));
    assert!(std::ptr::eq(checked.samples(), samples.as_slice()));
    assert!(std::ptr::eq(checked.groups(), groups.as_slice()));
    assert_eq!(checked.profile().denominator(), 17);
    assert_eq!(profile.scale_bits(), 63);
    assert_eq!(profile.scale(), 1_u64 << 63);
    assert_eq!(profile.coordinate_cap(), 0);
    assert_eq!(profile.max_samples(), 0);
    assert_eq!(profile.max_groups(), 0);
    assert_eq!(
        checked.totals(),
        &Totals {
            mass: 0,
            missing_mass: 17,
            variance: 0,
            residual: 0,
            uncertainty: 0,
        }
    );
}

#[test]
fn central_variance_below_displacement_keeps_partial_mass_and_exact_uncertainty() {
    let profile = Profile::new(11, 2, 5, 2, 1).unwrap();
    let samples = [
        Sample {
            radius: [1, 2],
            ..sample(1, [0, 0])
        },
        Sample {
            radius: [1, 0],
            ..sample(1, [2, 0])
        },
    ];
    // A=2, T=4, r=(2,0); v=2 is the exact central variance, strictly below T.
    let groups = [group(0, 2, [0, 0], 2, 2, 2)];
    let original_samples = samples;
    let original_groups = groups;
    let checked = profile.check(&samples, &groups).unwrap();
    assert!(std::ptr::eq(checked.profile(), &profile));
    assert!(std::ptr::eq(checked.samples(), samples.as_slice()));
    assert!(std::ptr::eq(checked.groups(), groups.as_slice()));
    assert_eq!(checked.profile().denominator(), 11);
    assert_eq!(checked.totals().mass(), 2);
    assert_eq!(checked.totals().missing_mass(), 9);
    assert_eq!(checked.totals().variance(), 2);
    assert_eq!(checked.totals().residual(), 2);
    assert_eq!(checked.totals().uncertainty(), 4);
    assert_eq!(samples, original_samples);
    assert_eq!(groups, original_groups);
}

#[test]
fn empty_groups_can_repeat_at_any_partition_boundary() {
    let profile = profile(7, 4, 2, 6);
    let samples = [sample(2, [-1, 1]), sample(0, [0, 0])];
    let groups = [
        group(0, 0, [4, -4], 0, 0, 0),
        group(0, 1, [-1, 1], 2, 0, 0),
        group(1, 1, [0, 0], 0, 0, 0),
        group(1, 1, [-4, 4], 0, 0, 0),
        group(1, 2, [3, -3], 0, 0, 0),
        group(2, 2, [1, 1], 0, 0, 0),
    ];
    let checked = profile.check(&samples, &groups).unwrap();
    assert_eq!(checked.totals().mass(), 2);
    assert_eq!(checked.totals().missing_mass(), 5);
    assert_eq!(checked.totals().variance(), 0);
    assert_eq!(checked.totals().residual(), 0);
}

#[test]
fn partition_must_be_ordered_disjoint_contiguous_and_complete() {
    let profile = profile(2, 0, 2, 3);
    let samples = [sample(1, [0, 0]); 2];
    let cases = [
        (vec![], 0),
        (vec![group(0, 1, [0, 0], 1, 0, 0)], 1),
        (vec![group(1, 2, [0, 0], 1, 0, 0)], 0),
        (
            vec![group(0, 1, [0, 0], 1, 0, 0), group(0, 2, [0, 0], 2, 0, 0)],
            1,
        ),
        (
            vec![group(0, 2, [0, 0], 2, 0, 0), group(1, 1, [0, 0], 0, 0, 0)],
            1,
        ),
        (
            vec![group(0, 1, [0, 0], 1, 0, 0), group(1, 0, [0, 0], 0, 0, 0)],
            1,
        ),
        (vec![group(0, 3, [0, 0], 2, 0, 0)], 0),
        (vec![group(0, usize::MAX, [0, 0], 0, 0, 0)], 0),
        (vec![group(usize::MAX, 0, [0, 0], 0, 0, 0)], 0),
        (vec![group(1, 1, [0, 0], 0, 0, 0)], 0),
        (
            vec![group(0, 1, [0, 0], 1, 0, 0), group(0, 1, [0, 0], 1, 0, 0)],
            1,
        ),
    ];
    for (groups, first_group) in cases {
        assert_eq!(
            profile.check(&samples, &groups).unwrap_err(),
            invalid(InvalidInput::RangePartition { group: first_group }),
            "{groups:?}"
        );
    }
}

#[test]
fn both_work_counts_are_admitted_before_malformed_elements() {
    let samples = [Sample {
        mass: u64::MAX,
        nominal: [i64::MIN, i64::MIN],
        radius: [u64::MAX; 2],
    }];
    let groups = [group(usize::MAX, usize::MAX, [i64::MIN; 2], 0, 0, 0)];
    assert_eq!(
        profile(1, 0, 0, 0).check(&samples, &groups).unwrap_err(),
        outside(ProfileLimit::SampleCount {
            actual: 1,
            limit: 0,
        })
    );
    assert_eq!(
        profile(1, 0, 1, 0).check(&samples, &groups).unwrap_err(),
        outside(ProfileLimit::GroupCount {
            actual: 1,
            limit: 0,
        })
    );
    // Once counts pass, the range precedes center and sample support checks.
    assert_eq!(
        profile(1, 0, 1, 1).check(&samples, &groups).unwrap_err(),
        invalid(InvalidInput::RangePartition { group: 0 })
    );
}

#[test]
fn every_sample_support_is_checked_even_at_zero_mass() {
    let profile = profile(1, 4, 1, 1);
    let groups = [group(0, 1, [0, 0], 0, 0, 0)];
    for (nominal, radius, axis) in [
        ([0, 0], [5, 0], 0),
        ([4, 0], [1, 0], 0),
        ([-4, 0], [1, 0], 0),
        ([0, 0], [0, 5], 1),
        ([0, 0], [u64::MAX, u64::MAX], 0),
        ([i64::MIN, 0], [0, 0], 0),
        ([0, i64::MAX], [0, 0], 1),
    ] {
        let samples = [Sample {
            mass: 0,
            nominal,
            radius,
        }];
        assert_eq!(
            profile.check(&samples, &groups).unwrap_err(),
            outside(ProfileLimit::CoordinateSupport {
                location: Support::Sample { sample: 0 },
                axis,
            })
        );
    }
    let supported = [Sample {
        mass: 0,
        nominal: [-3, 2],
        radius: [1, 2],
    }];
    assert!(profile.check(&supported, &groups).is_ok());
}

#[test]
fn all_centers_are_checked_including_empty_and_zero_mass_groups() {
    for (samples, end) in [(vec![], 0), (vec![sample(0, [0, 0])], 1)] {
        for (center, axis) in [([5, 0], 0), ([0, -5], 1), ([i64::MIN; 2], 0)] {
            let groups = [group(0, end, center, 0, 0, 0)];
            assert_eq!(
                profile(1, 4, 1, 1).check(&samples, &groups).unwrap_err(),
                outside(ProfileLimit::CoordinateSupport {
                    location: Support::Center { group: 0 },
                    axis,
                })
            );
        }
    }
}

#[test]
fn mass_exceeding_original_denominator_is_invalid_before_any_u64_overflow() {
    let samples = [sample(u64::MAX, [0, 0]), sample(1, [0, 0])];
    let groups = [group(0, 2, [0, 0], u64::MAX, 0, 0)];
    assert_eq!(
        profile(u64::MAX, 0, 2, 1)
            .check(&samples, &groups)
            .unwrap_err(),
        invalid(InvalidInput::MassExceedsDenominator { sample: 1 })
    );
    let samples = [sample(2, [0, 0]), sample(2, [0, 0])];
    let groups = [group(0, 1, [0, 0], 2, 0, 0), group(1, 2, [0, 0], 2, 0, 0)];
    assert_eq!(
        profile(3, 0, 2, 2).check(&samples, &groups).unwrap_err(),
        invalid(InvalidInput::MassExceedsDenominator { sample: 1 })
    );
}

#[test]
fn sample_support_precedes_mass_excess_and_earlier_group_failure_precedes_later_samples() {
    let profile = profile(1, 1, 2, 2);
    let samples = [sample(1, [0, 0]), sample(1, [2, 0])];
    let groups = [group(0, 1, [0, 0], 1, 0, 0), group(1, 2, [0, 0], 1, 0, 0)];
    assert_eq!(
        profile.check(&samples, &groups).unwrap_err(),
        outside(ProfileLimit::CoordinateSupport {
            location: Support::Sample { sample: 1 },
            axis: 0,
        })
    );
    let first_group_invalid = [
        Group {
            declared_mass: 0,
            ..groups[0]
        },
        groups[1],
    ];
    assert_eq!(
        profile.check(&samples, &first_group_invalid).unwrap_err(),
        invalid(InvalidInput::DeclaredMassMismatch { group: 0 })
    );
}

#[test]
fn declared_mass_is_checked_before_zero_mass_witnesses() {
    for samples in [vec![], vec![sample(0, [0, 0])], vec![sample(1, [0, 0])]] {
        let groups = [group(0, samples.len(), [0, 0], 2, 1, 1)];
        assert_eq!(
            profile(2, 1, 1, 1).check(&samples, &groups).unwrap_err(),
            invalid(InvalidInput::DeclaredMassMismatch { group: 0 })
        );
    }
}

#[test]
fn zero_mass_requires_both_witnesses_to_be_zero() {
    for samples in [vec![], vec![sample(0, [1, -1])]] {
        for (variance, residual) in [(1, 0), (0, 1), (u128::MAX, u128::MAX)] {
            let groups = [group(0, samples.len(), [0, 0], 0, variance, residual)];
            assert_eq!(
                profile(2, 1, 1, 1).check(&samples, &groups).unwrap_err(),
                invalid(InvalidInput::NonzeroZeroMassWitness { group: 0 })
            );
        }
    }
}

#[test]
fn variance_above_displacement_is_an_explicit_canonical_format_restriction() {
    let samples = [sample(1, [2, 0])];
    let groups = [group(0, 1, [0, 0], 1, 5, u128::MAX)];
    assert_eq!(
        profile(3, 2, 1, 1).check(&samples, &groups).unwrap_err(),
        invalid(InvalidInput::VarianceAboveDisplacement { group: 0 })
    );
}

#[test]
fn variance_underestimate_precedes_a_simultaneous_residual_underestimate() {
    let samples = [sample(1, [0, 0]), sample(1, [2, 0])];
    let groups = [group(0, 2, [0, 0], 2, 1, 0)];
    assert_eq!(
        profile(8, 2, 2, 1).check(&samples, &groups).unwrap_err(),
        invalid(InvalidInput::VarianceUnderestimate { group: 0 })
    );
}

#[test]
fn residual_uses_the_two_component_squared_norm() {
    let profile = profile(5, 1, 1, 1);
    let samples = [sample(1, [1, 1])];
    let too_small = [group(0, 1, [0, 0], 1, 0, 1)];
    assert_eq!(
        profile.check(&samples, &too_small).unwrap_err(),
        invalid(InvalidInput::ResidualUnderestimate { group: 0 })
    );
    let enough = [group(0, 1, [0, 0], 1, 0, 2)];
    assert_eq!(
        profile
            .check(&samples, &enough)
            .unwrap()
            .totals()
            .residual(),
        2
    );
}

#[test]
fn witness_cap_is_a_profile_limit_before_witness_inequalities() {
    let samples = [sample(1, [0, 0])];
    let profile = profile(1, 1, 1, 1);
    let at_cap = [group(0, 1, [0, 0], 1, 0, 4)];
    assert!(profile.check(&samples, &at_cap).is_ok());
    let above_cap = [group(0, 1, [0, 0], 1, 0, 5)];
    assert_eq!(
        profile.check(&samples, &above_cap).unwrap_err(),
        outside(ProfileLimit::ResidualWitnessCap { group: 0 })
    );
    let samples = [sample(1, [-1, 0]), sample(1, [1, 0])];
    let groups = [group(0, 2, [0, 0], 2, 0, 9)];
    assert_eq!(
        super::Profile::new(2, 0, 1, 2, 1)
            .unwrap()
            .check(&samples, &groups)
            .unwrap_err(),
        outside(ProfileLimit::ResidualWitnessCap { group: 0 })
    );
}

#[test]
fn signed_residuals_cancel_exactly_without_losing_displacement() {
    let mass = 1_u64 << 61;
    let cap = 1_i64 << 30;
    let samples = [sample(mass, [-cap, cap]), sample(mass, [cap, -cap])];
    let variance = (u128::from(mass) * 4) << 60;
    let groups = [group(0, 2, [0, 0], 2 * mass, variance, 0)];
    let profile = profile(u64::MAX, cap as u64, 2, 1);
    let checked = profile.check(&samples, &groups).unwrap();
    assert_eq!(checked.totals().variance(), variance);
    assert_eq!(checked.totals().residual(), 0);
    assert_eq!(checked.totals().missing_mass(), u64::MAX - 2 * mass);
}

#[test]
fn zero_coordinate_cap_accepts_maximal_denominator_and_mass() {
    let profile = Profile::new(u64::MAX, 63, 0, 2, 2).unwrap();
    let samples = [sample(u64::MAX, [0, 0]), sample(0, [0, 0])];
    let groups = [
        group(0, 2, [0, 0], u64::MAX, 0, 0),
        group(2, 2, [0, 0], 0, 0, 0),
    ];
    let checked = profile.check(&samples, &groups).unwrap();
    assert_eq!(checked.totals().mass(), u64::MAX);
    assert_eq!(checked.totals().missing_mass(), 0);
    assert_eq!(checked.totals().variance(), 0);
    assert_eq!(checked.totals().residual(), 0);
    assert_eq!(checked.totals().uncertainty(), 0);
}

#[test]
fn profile_restrictions_and_their_first_failure_order_are_explicit() {
    assert_eq!(
        Profile::new(0, 64, u64::MAX, usize::MAX, usize::MAX).unwrap_err(),
        invalid(InvalidInput::ZeroDenominator)
    );
    assert_eq!(
        Profile::new(1, 64, u64::MAX, usize::MAX, usize::MAX).unwrap_err(),
        outside(ProfileLimit::ScaleBits)
    );
    assert_eq!(
        Profile::new(1, 0, u64::MAX, usize::MAX, usize::MAX).unwrap_err(),
        outside(ProfileLimit::CoordinateCap)
    );
    assert_eq!(
        Profile::new(1, 0, 0, SAMPLE_CEILING + 1, GROUP_CEILING + 1).unwrap_err(),
        outside(ProfileLimit::SampleCount {
            actual: SAMPLE_CEILING + 1,
            limit: SAMPLE_CEILING,
        })
    );
    assert_eq!(
        Profile::new(1, 0, 0, 0, GROUP_CEILING + 1).unwrap_err(),
        outside(ProfileLimit::GroupCount {
            actual: GROUP_CEILING + 1,
            limit: GROUP_CEILING,
        })
    );
    for bits in [0, 63] {
        assert_eq!(
            Profile::new(1, bits, 0, 0, 0).unwrap().scale(),
            1_u64 << bits
        );
    }
    assert!(Profile::new(1, u32::MAX, 0, 0, 0).is_err());
    let cap = 1_u64 << 62;
    assert!(Profile::new(1, 0, cap, 0, 0).is_ok());
    assert_eq!(
        Profile::new(2, 0, cap, 0, 0).unwrap_err(),
        capacity(ArithmeticStage::ProfileDisplacement)
    );
    assert_eq!(
        Profile::new(1, 0, i64::MAX as u64, 0, 0).unwrap_err(),
        capacity(ArithmeticStage::ProfileDisplacement)
    );
    assert!(Profile::new(u64::MAX, 0, 0, 0, 0).is_ok());
}

#[test]
fn full_checks_accept_the_large_coordinate_boundary_at_positive_and_zero_mass() {
    let cap = 1_i64 << 62;
    let profile = profile(1, cap as u64, 1, 1);
    for mass in [1, 0] {
        let samples = [sample(mass, [cap, cap])];
        let residual = if mass == 0 { 0 } else { 4 * cap as u128 };
        let groups = [group(0, 1, [-cap, -cap], mass, 0, residual)];
        let checked = profile.check(&samples, &groups).unwrap();
        assert_eq!(checked.totals().mass(), mass);
        assert_eq!(checked.totals().missing_mass(), 1 - mass);
        assert_eq!(checked.totals().variance(), 0);
        assert_eq!(checked.totals().residual(), residual);
        assert_eq!(checked.totals().uncertainty(), 0);
        let model = oracle(&samples, [-cap, -cap]);
        assert_eq!(model.displacement, BigInt::from(mass) << 127_usize);
        let component = BigInt::from(mass) << 63_usize;
        assert_eq!(model.residual, [component.clone(), component]);
    }
}

#[test]
fn reviewed_work_ceiling_accepts_zero_mass_samples_and_repeated_empty_groups() {
    let profile = profile(1, 0, SAMPLE_CEILING, GROUP_CEILING);
    let mut samples = vec![sample(0, [0, 0]); SAMPLE_CEILING];
    let groups = [group(0, samples.len(), [0, 0], 0, 0, 0)];
    assert!(profile.check(&samples, &groups).is_ok());
    samples.push(sample(0, [0, 0]));
    assert_eq!(
        profile.check(&samples, &groups).unwrap_err(),
        outside(ProfileLimit::SampleCount {
            actual: SAMPLE_CEILING + 1,
            limit: SAMPLE_CEILING,
        })
    );
    let mut groups = vec![group(0, 0, [0, 0], 0, 0, 0); GROUP_CEILING];
    assert!(profile.check(&[], &groups).is_ok());
    groups.push(group(usize::MAX, 0, [i64::MIN; 2], 0, 1, 1));
    assert_eq!(
        profile.check(&[], &groups).unwrap_err(),
        outside(ProfileLimit::GroupCount {
            actual: GROUP_CEILING + 1,
            limit: GROUP_CEILING,
        })
    );
}

fn integer(register: &Register<4>) -> BigUint {
    let mut value = BigUint::from(0_u8);
    for limb in register.limbs().iter().rev() {
        value = (value << 64_usize) + BigUint::from(*limb);
    }
    value
}

struct Oracle {
    mass: u64,
    displacement: BigInt,
    residual: [BigInt; 2],
    uncertainty: BigInt,
}

fn oracle(samples: &[Sample], center: [i64; 2]) -> Oracle {
    let mut result = Oracle {
        mass: 0,
        displacement: BigInt::from(0),
        residual: [BigInt::from(0), BigInt::from(0)],
        uncertainty: BigInt::from(0),
    };
    for point in samples {
        result.mass += point.mass;
        for (axis, coordinate) in center.iter().enumerate() {
            let difference = BigInt::from(point.nominal[axis]) - BigInt::from(*coordinate);
            let mass = BigInt::from(point.mass);
            result.residual[axis] += &mass * &difference;
            result.displacement += &mass * &difference * &difference;
            result.uncertainty += mass * BigInt::from(point.radius[axis]);
        }
    }
    result
}

fn squared_residual(model: &Oracle) -> BigInt {
    &model.residual[0] * &model.residual[0] + &model.residual[1] * &model.residual[1]
}

fn canonical_group(samples: &[Sample], start: usize, end: usize, center: [i64; 2]) -> Group {
    let model = oracle(&samples[start..end], center);
    if model.mass == 0 {
        return group(start, end, center, 0, 0, 0);
    }
    // T-floor(||r||²/A) is the least integer upper bound on central variance.
    let variance = &model.displacement - squared_residual(&model) / BigInt::from(model.mass);
    let absolute = |value: &BigInt| {
        if value < &BigInt::from(0) {
            -value
        } else {
            value.clone()
        }
    };
    let residual = absolute(&model.residual[0]) + absolute(&model.residual[1]);
    group(
        start,
        end,
        center,
        model.mass,
        variance.try_into().unwrap(),
        residual.try_into().unwrap(),
    )
}

#[test]
fn wide_variance_and_residual_comparisons_keep_significant_bits_above_u128() {
    let cap = 1_i64 << 30;
    let mass = 1_u64 << 62;
    let samples = [sample(mass, [cap, cap]), sample(mass, [cap - 1, cap])];
    let center = [-cap, -cap];
    let profile = profile(u64::MAX, cap as u64, 2, 1);
    let valid = canonical_group(&samples, 0, 2, center);
    let model = oracle(&samples, center);
    let norm = squared_residual(&model);
    let lower = BigInt::from(model.mass) * (&model.displacement - BigInt::from(valid.variance));
    let upper = BigInt::from(valid.residual) * BigInt::from(valid.residual);
    assert!(lower.bits() > 128 && norm.bits() > 128 && upper.bits() > 128);
    assert!(lower <= norm && norm <= upper);
    assert!(profile.check(&samples, &[valid]).is_ok());
    assert_eq!(valid.variance, 1_u128 << 61);
    let too_small_variance = Group {
        variance: valid.variance - 1,
        ..valid
    };
    assert_eq!(
        profile.check(&samples, &[too_small_variance]).unwrap_err(),
        invalid(InvalidInput::VarianceUnderestimate { group: 0 })
    );
    let too_small_residual = Group {
        residual: model.residual[0].clone().try_into().unwrap(),
        ..valid
    };
    assert_eq!(
        profile.check(&samples, &[too_small_residual]).unwrap_err(),
        invalid(InvalidInput::ResidualUnderestimate { group: 0 })
    );
    assert_eq!(
        integer(
            &residual_squared([
                model.residual[0].clone().try_into().unwrap(),
                model.residual[1].clone().try_into().unwrap(),
            ])
            .unwrap()
        ),
        norm.to_biguint().unwrap()
    );
}

#[test]
fn signed_magnitude_handles_extremes_with_a_typed_refusal() {
    assert_eq!(magnitude(i128::MAX), Ok(i128::MAX as u128));
    assert_eq!(magnitude(-i128::MAX), Ok(i128::MAX as u128));
    assert_eq!(
        magnitude(i128::MIN),
        Err(capacity(ArithmeticStage::CoordinateMagnitude))
    );
    let squared = residual_squared([i128::MAX, -i128::MAX]).unwrap();
    let expected = BigUint::from(i128::MAX as u128).pow(2) * BigUint::from(2_u8);
    assert_eq!(integer(&squared), expected);
}

#[test]
fn small_exhaustive_cases_match_independent_integer_certificate_conditions() {
    for left in -2_i64..=2 {
        for right in -2_i64..=2 {
            for center in -2_i64..=2 {
                let samples = [sample(1, [left, 0]), sample(1, [right, 0])];
                let profile = profile(7, 2, 2, 1);
                let model = oracle(&samples, [center, 0]);
                let norm = squared_residual(&model);
                let displacement: u128 = model.displacement.clone().try_into().unwrap();
                for variance in 0..=displacement + 1 {
                    for residual in 0..=17_u128 {
                        let groups = [group(0, 2, [center, 0], 2, variance, residual)];
                        let expected = variance <= displacement
                            && residual <= 16
                            && BigInt::from(2) * (&model.displacement - BigInt::from(variance))
                                <= norm
                            && norm <= BigInt::from(residual).pow(2);
                        assert_eq!(
                            profile.check(&samples, &groups).is_ok(),
                            expected,
                            "left={left} right={right} center={center} v={variance} e={residual}"
                        );
                    }
                }
            }
        }
    }
}

fn response_bound(profile: &Profile, totals: &Totals, l: u64, h: u64) -> BigRational {
    let d = BigInt::from(profile.denominator());
    let s = BigInt::from(profile.scale());
    BigRational::new(
        BigInt::from(l) * (BigInt::from(totals.residual()) + BigInt::from(totals.uncertainty())),
        &d * &s,
    ) + BigRational::new(
        BigInt::from(h) * BigInt::from(totals.variance()),
        BigInt::from(2) * d * &s * &s,
    )
}

#[test]
fn affine_quadratic_and_uncertainty_examples_charge_distinct_terms_with_original_d() {
    let profile = Profile::new(8, 1, 2, 2, 1).unwrap();
    let d = BigInt::from(profile.denominator());
    let s = BigInt::from(profile.scale());
    let affine = [sample(1, [0, 0]), sample(1, [2, 0])];
    let affine_groups = [group(0, 2, [0, 0], 2, 2, 2)];
    let affine_checked = profile.check(&affine, &affine_groups).unwrap();
    // F(x)=x_0, L=1, H=0: ((0/2)+(2/2))/8 = 1/8.
    let affine_retained: BigRational = affine
        .iter()
        .map(|point| {
            BigRational::new(
                BigInt::from(point.mass) * BigInt::from(point.nominal[0]),
                &d * &s,
            )
        })
        .sum();
    let affine_grouped: BigRational = affine_groups
        .iter()
        .map(|bucket| {
            BigRational::new(
                BigInt::from(bucket.declared_mass) * BigInt::from(bucket.center[0]),
                &d * &s,
            )
        })
        .sum();
    let affine_difference = affine_retained - affine_grouped;
    assert_eq!(
        affine_difference,
        BigRational::new(BigInt::from(1), BigInt::from(8))
    );
    assert_eq!(
        affine_difference,
        response_bound(&profile, affine_checked.totals(), 1, 0)
    );

    let quadratic = [sample(1, [-1, 0]), sample(1, [1, 0])];
    let quadratic_groups = [group(0, 2, [0, 0], 2, 2, 0)];
    let quadratic_checked = profile.check(&quadratic, &quadratic_groups).unwrap();
    // F(x)=x_0², L=2, H=2, exact center: ((-1/2)²+(1/2)²)/8 = 1/16.
    let quadratic_retained: BigRational = quadratic
        .iter()
        .map(|point| {
            BigRational::new(
                BigInt::from(point.mass) * BigInt::from(point.nominal[0]).pow(2),
                &d * &s * &s,
            )
        })
        .sum();
    let quadratic_grouped: BigRational = quadratic_groups
        .iter()
        .map(|bucket| {
            BigRational::new(
                BigInt::from(bucket.declared_mass) * BigInt::from(bucket.center[0]).pow(2),
                &d * &s * &s,
            )
        })
        .sum();
    let quadratic_difference = quadratic_retained - quadratic_grouped;
    assert_eq!(
        quadratic_difference,
        BigRational::new(BigInt::from(1), BigInt::from(16))
    );
    assert_eq!(
        quadratic_difference,
        response_bound(&profile, quadratic_checked.totals(), 2, 2)
    );

    let uncertain = [Sample {
        radius: [1, 0],
        ..sample(1, [0, 0])
    }];
    let uncertain_groups = [group(0, 1, [0, 0], 1, 0, 0)];
    let uncertainty_checked = profile.check(&uncertain, &uncertain_groups).unwrap();
    // F(x)=x_0, actual point (1/2,0) within the supplied radius: (1/2)/8.
    let actual = [
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        BigRational::from_integer(BigInt::from(0)),
    ];
    for (axis, coordinate) in actual.iter().enumerate() {
        let nominal = BigRational::new(BigInt::from(uncertain[0].nominal[axis]), s.clone());
        let radius = BigRational::new(BigInt::from(uncertain[0].radius[axis]), s.clone());
        assert!(coordinate >= &(&nominal - &radius) && coordinate <= &(nominal + radius));
    }
    let uncertain_retained = BigRational::from_integer(BigInt::from(uncertain[0].mass))
        * &actual[0]
        / BigRational::from_integer(d.clone());
    let uncertain_grouped: BigRational = uncertain_groups
        .iter()
        .map(|bucket| {
            BigRational::new(
                BigInt::from(bucket.declared_mass) * BigInt::from(bucket.center[0]),
                &d * &s,
            )
        })
        .sum();
    let uncertain_difference = uncertain_retained - uncertain_grouped;
    assert_eq!(
        uncertain_difference,
        BigRational::new(BigInt::from(1), BigInt::from(16))
    );
    assert_eq!(
        uncertain_difference,
        response_bound(&profile, uncertainty_checked.totals(), 1, 0)
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn arbitrary_small_witnesses_match_a_big_integer_oracle(
        points in prop::collection::vec((0_u64..=5, -8_i64..=8, -8_i64..=8, 0_u64..=4, 0_u64..=4), 0..7),
        center_x in -10_i64..=10, center_y in -10_i64..=10,
        denominator in 1_u64..=40, variance in 0_u128..=1_000,
        residual in 0_u128..=400, false_declared_mass in any::<bool>(),
    ) {
        let samples: Vec<_> = points.into_iter().map(|(mass, x, y, u, v)| Sample {
            mass, nominal: [x,y], radius: [u,v],
        }).collect();
        let model = oracle(&samples, [center_x, center_y]);
        let declared_mass = model.mass + u64::from(false_declared_mass);
        let groups = [group(0, samples.len(), [center_x, center_y], declared_mass, variance, residual)];
        let supported = samples.iter().all(|point| (0..2).all(|axis|
            BigInt::from(point.nominal[axis]).magnitude() + BigUint::from(point.radius[axis]) <= BigUint::from(10_u8)));
        let norm = squared_residual(&model);
        let witness = if model.mass == 0 {
            variance == 0 && residual == 0
        } else {
            BigInt::from(variance) <= model.displacement
                && residual <= 40 * u128::from(model.mass)
                && BigInt::from(model.mass) * (&model.displacement - BigInt::from(variance)) <= norm
                && norm <= BigInt::from(residual).pow(2)
        };
        let expected = supported && model.mass <= denominator && declared_mass == model.mass && witness;
        let result = profile(denominator, 10, samples.len(), 1).check(&samples, &groups).is_ok();
        prop_assert_eq!(result, expected);
    }

    #[test]
    fn canonical_groups_preserve_exact_big_integer_totals_and_partial_mass(
        points in prop::collection::vec((0_u64..=5, -8_i64..=8, -8_i64..=8, 0_u64..=2, 0_u64..=2), 0..9),
        center_x in -10_i64..=10, center_y in -10_i64..=10,
        split_seed in any::<usize>(), missing in 1_u64..=20,
    ) {
        let samples: Vec<_> = points.into_iter().map(|(mass, x, y, u, v)| Sample {
            mass, nominal: [x,y], radius: [u,v],
        }).collect();
        let split = split_seed % (samples.len() + 1);
        let groups = [
            canonical_group(&samples, 0, split, [center_x, center_y]),
            group(split, split, [-center_y, center_x], 0, 0, 0),
            canonical_group(&samples, split, samples.len(), [-center_x, -center_y]),
        ];
        let model = oracle(&samples, [0,0]);
        let profile = profile(model.mass + missing, 10, samples.len(), 3);
        let checked = profile.check(&samples, &groups).unwrap();
        prop_assert_eq!(checked.totals().mass(), model.mass);
        prop_assert_eq!(checked.totals().missing_mass(), missing);
        prop_assert_eq!(BigInt::from(checked.totals().uncertainty()), model.uncertainty);
        prop_assert_eq!(checked.totals().variance(), groups.iter().map(|item| item.variance).sum::<u128>());
        prop_assert_eq!(checked.totals().residual(), groups.iter().map(|item| item.residual).sum::<u128>());
        prop_assert_eq!(checked.profile().denominator(), model.mass + missing);
    }
}

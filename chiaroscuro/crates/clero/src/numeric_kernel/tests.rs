use proptest::prelude::*;
use scuro::{AnalyticalMetricId, Decimal, VendorPeriodicity};

use super::*;
use crate::feature_panel::tests::normalized_panel;
use crate::{
    DecimalScaleExponent, FeaturePanel, PreprocessingProfile, PreprocessingProfileVersion,
    PreprocessingRule,
};

fn rule(
    metric: &str,
    cadence: VendorPeriodicity,
    scale: i8,
    channels: TransformChannels,
) -> PreprocessingRule {
    PreprocessingRule::new(
        PreprocessingFeature::new(AnalyticalMetricId::new(metric).unwrap(), cadence),
        DecimalScaleExponent::new(scale).unwrap(),
        channels,
    )
}

fn profile(format: PreparedScalarFormat) -> PreprocessingProfile {
    PreprocessingProfile::try_new(
        PreprocessingProfileVersion::new("numeric-kernel-v1").unwrap(),
        ScalarPolicy::new(format, SubnormalPolicy::Reject),
        [
            rule(
                "assets",
                VendorPeriodicity::Annual,
                1,
                TransformChannels::Linear,
            ),
            rule(
                "expenses",
                VendorPeriodicity::Annual,
                0,
                TransformChannels::Asinh,
            ),
            rule(
                "revenue",
                VendorPeriodicity::Annual,
                2,
                TransformChannels::LinearAndAsinh,
            ),
            rule(
                "revenue",
                VendorPeriodicity::Quarterly,
                -1,
                TransformChannels::Linear,
            ),
        ],
    )
    .unwrap()
}

#[test]
fn preparation_preserves_sparse_sources_and_channel_identity() {
    let normalized = normalized_panel();
    let features = FeaturePanel::extract(&normalized);
    let profile = profile(PreparedScalarFormat::Binary64);
    let plan = PreprocessingPlan::try_new(&features, &profile).unwrap();
    let prepared = PreparedFeaturePanel::try_new(plan).unwrap();

    assert_eq!(prepared.len(), features.len());
    assert!(!prepared.is_empty());
    assert!(std::ptr::eq(
        prepared.source().source(),
        &raw const features
    ));
    assert!(std::ptr::eq(
        prepared.source().profile(),
        &raw const profile
    ));

    let mut saw_observed_zero = false;
    let mut saw_asinh = false;
    for cell in prepared.cells() {
        let source = cell.source();
        assert_eq!(cell.channels().selected(), source.rule().channels());
        assert_eq!(
            cell.channels()
                .linear()
                .or_else(|| cell.channels().asinh())
                .unwrap()
                .format(),
            PreparedScalarFormat::Binary64
        );
        if source.rule().feature().metric().as_str() == "revenue"
            && source.rule().feature().cadence() == VendorPeriodicity::Annual
        {
            let linear = cell.channels().linear().unwrap().as_binary64().unwrap();
            let asinh = cell.channels().asinh().unwrap().as_binary64().unwrap();
            assert_eq!(linear.to_bits(), 0);
            assert_eq!(asinh.to_bits(), 0);
            saw_observed_zero = true;
        }
        if source.rule().feature().metric().as_str() == "expenses" {
            assert!(cell.channels().linear().is_none());
            assert_eq!(
                cell.channels()
                    .asinh()
                    .unwrap()
                    .as_binary64()
                    .unwrap()
                    .to_bits(),
                0xc002_7fdf_ac4e_4380
            );
            saw_asinh = true;
        }
    }
    assert!(saw_observed_zero);
    assert!(saw_asinh);
}

#[test]
fn binary32_policy_mints_only_binary32_scalars() {
    let normalized = normalized_panel();
    let features = FeaturePanel::extract(&normalized);
    let profile = profile(PreparedScalarFormat::Binary32);
    let plan = PreprocessingPlan::try_new(&features, &profile).unwrap();
    let prepared = PreparedFeaturePanel::try_new(plan).unwrap();

    for cell in prepared.cells() {
        for scalar in [cell.channels().linear(), cell.channels().asinh()]
            .into_iter()
            .flatten()
        {
            assert_eq!(scalar.format(), PreparedScalarFormat::Binary32);
            assert!(scalar.as_binary32().unwrap().get().is_finite());
            assert!(scalar.as_binary64().is_none());
        }
    }
    let expense = prepared
        .cells()
        .find(|cell| cell.source().rule().feature().metric().as_str() == "expenses")
        .unwrap();
    assert_eq!(
        expense
            .channels()
            .asinh()
            .unwrap()
            .as_binary32()
            .unwrap()
            .to_bits(),
        0xc013_fefd
    );
}

#[test]
fn scalar_admission_is_fail_closed_and_canonicalizes_zero() {
    assert_eq!(
        admit_binary32(f32::INFINITY, true, SubnormalPolicy::Allow),
        Err(NumericFailure::Overflow)
    );
    assert_eq!(
        admit_binary64(f64::NAN, true, SubnormalPolicy::Allow),
        Err(NumericFailure::NonFinite)
    );
    assert_eq!(
        admit_binary32(0.0, true, SubnormalPolicy::Allow),
        Err(NumericFailure::Underflow)
    );
    assert_eq!(
        admit_binary64(0.0, true, SubnormalPolicy::Allow),
        Err(NumericFailure::Underflow)
    );

    let binary32_subnormal = f32::from_bits(1);
    assert_eq!(
        admit_binary32(binary32_subnormal, true, SubnormalPolicy::Reject),
        Err(NumericFailure::Subnormal)
    );
    assert_eq!(
        admit_binary32(binary32_subnormal, true, SubnormalPolicy::Allow)
            .unwrap()
            .to_bits(),
        1
    );
    let binary64_subnormal = f64::from_bits(1);
    assert_eq!(
        admit_binary64(binary64_subnormal, true, SubnormalPolicy::Reject),
        Err(NumericFailure::Subnormal)
    );
    assert_eq!(
        admit_binary64(binary64_subnormal, true, SubnormalPolicy::Allow)
            .unwrap()
            .to_bits(),
        1
    );

    assert_eq!(
        admit_binary32(-0.0, false, SubnormalPolicy::Reject)
            .unwrap()
            .to_bits(),
        0
    );
    assert_eq!(
        admit_binary64(-0.0, false, SubnormalPolicy::Reject)
            .unwrap()
            .to_bits(),
        0
    );
}

#[test]
fn exact_decimal_domain_is_normal_in_both_binary_formats() {
    for value in [Decimal::new(1, 28), -Decimal::new(1, 28), Decimal::MAX] {
        let (binary32, _) = decimal_to_binary32(value).unwrap();
        let (binary64, _) = decimal_to_binary64(value).unwrap();
        assert_eq!(binary32.classify(), FpCategory::Normal);
        assert_eq!(binary64.classify(), FpCategory::Normal);
        assert!(
            prepare_binary32(
                binary32,
                true,
                TransformChannels::LinearAndAsinh,
                SubnormalPolicy::Reject,
            )
            .is_ok()
        );
        assert!(
            prepare_binary64(
                binary64,
                true,
                TransformChannels::LinearAndAsinh,
                SubnormalPolicy::Reject,
            )
            .is_ok()
        );
    }
}

#[test]
fn decimal_conversion_rounds_directly_to_nearest_even() {
    let binary32_midpoint: Decimal = "1.000000059604644775390625".parse().unwrap();
    let binary32_above: Decimal = "1.0000000596046447753906250001".parse().unwrap();
    let (rounded_midpoint, midpoint_error) = decimal_to_binary32(binary32_midpoint).unwrap();
    assert_eq!(rounded_midpoint.to_bits(), 0x3f80_0000);
    assert_eq!(midpoint_error.numerator(), 1);
    assert_eq!(midpoint_error.denominator().get(), 2);
    assert_eq!(
        decimal_to_binary32(binary32_above).unwrap().0.to_bits(),
        0x3f80_0001
    );

    let binade_crossing_midpoint: Decimal = "1.999999940395355224609375".parse().unwrap();
    let (rounded_crossing, crossing_error) = decimal_to_binary32(binade_crossing_midpoint).unwrap();
    assert_eq!(rounded_crossing.to_bits(), 2.0_f32.to_bits());
    assert_eq!(crossing_error.numerator(), 1);
    assert_eq!(crossing_error.denominator().get(), 2);

    let binary64_regression: Decimal = "50887.802476877455941854022215".parse().unwrap();
    assert_eq!(
        decimal_to_binary64(binary64_regression)
            .unwrap()
            .0
            .to_bits(),
        0x40e8_d8f9_ade3_fd0f
    );
}

proptest! {
    #[test]
    fn exact_decimal_conversion_matches_lexical_ieee_rounding(
        coefficient in (any::<u32>(), any::<u32>(), any::<u32>()),
        negative in any::<bool>(),
        scale in 0_u32..=28,
    ) {
        let (low, middle, high) = coefficient;
        let magnitude = i128::from(low)
            | (i128::from(middle) << 32)
            | (i128::from(high) << 64);
        let mantissa = if negative { -magnitude } else { magnitude };
        let exact = Decimal::try_from_i128_with_scale(mantissa, scale).unwrap();
        let lexical = exact.to_string();

        prop_assert_eq!(
            decimal_to_binary32(exact).unwrap().0.to_bits(),
            lexical.parse::<f32>().unwrap().to_bits(),
        );
        prop_assert_eq!(
            decimal_to_binary64(exact).unwrap().0.to_bits(),
            lexical.parse::<f64>().unwrap().to_bits(),
        );
    }

    #[test]
    fn asinh_is_finite_sign_preserving_and_magnitude_nonexpanding(
        mantissa in -1_000_000_i32..=1_000_000,
        scale in 0_u32..=6,
    ) {
        let divisor = 10_f64.powi(i32::try_from(scale).unwrap());
        let value = f64::from(mantissa) / divisor;
        let channels = prepare_binary64(
            value,
            value != 0.0,
            TransformChannels::LinearAndAsinh,
            SubnormalPolicy::Reject,
        ).unwrap();
        let linear = channels.linear().unwrap().as_binary64().unwrap().get();
        let asinh = channels.asinh().unwrap().as_binary64().unwrap().get();

        prop_assert!(linear.is_finite());
        prop_assert!(asinh.is_finite());
        prop_assert_eq!(linear == 0.0, asinh == 0.0);
        prop_assert_eq!(linear.is_sign_negative(), asinh.is_sign_negative());
        prop_assert!(asinh.abs() <= linear.abs());
    }
}

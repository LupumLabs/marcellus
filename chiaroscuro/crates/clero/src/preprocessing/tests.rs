use proptest::prelude::*;
use scuro::{Currency, Decimal, Money};

use super::*;
use crate::FeaturePanel;
use crate::feature_panel::tests::normalized_panel;

fn version() -> PreprocessingProfileVersion {
    PreprocessingProfileVersion::new("candidate-v1").unwrap()
}

const fn scalar_policy() -> ScalarPolicy {
    ScalarPolicy::new(PreparedScalarFormat::Binary64, SubnormalPolicy::Allow)
}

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

fn complete_rules() -> [PreprocessingRule; 4] {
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
    ]
}

#[test]
fn profile_is_canonical_bounded_and_identity_is_derived() {
    let forward =
        PreprocessingProfile::try_new(version(), scalar_policy(), complete_rules()).unwrap();
    let reverse = PreprocessingProfile::try_new(
        version(),
        scalar_policy(),
        complete_rules().into_iter().rev(),
    )
    .unwrap();

    assert_eq!(forward, reverse);
    assert_eq!(forward.id(), reverse.id());
    assert_eq!(
        forward.id().to_string(),
        "sha256:1fd6de456625cbce6a06fde4a42c8d907fcb93f11357a9f872cf03eb0109ec36"
    );
    assert_eq!(forward.rules().len(), 4);
    assert_eq!(
        forward.rules().next().unwrap().feature().metric().as_str(),
        "assets"
    );
    assert_eq!(
        PreprocessingProfile::try_new(version(), scalar_policy(), []),
        Err(InvalidPreprocessingProfile::Empty)
    );
    assert_eq!(
        PreprocessingProfile::try_new(
            version(),
            scalar_policy(),
            [
                rule(
                    "revenue",
                    VendorPeriodicity::Annual,
                    0,
                    TransformChannels::Linear,
                ),
                rule(
                    "revenue",
                    VendorPeriodicity::Annual,
                    1,
                    TransformChannels::Asinh,
                ),
            ],
        ),
        Err(InvalidPreprocessingProfile::DuplicateRule {
            feature: PreprocessingFeature::new(
                AnalyticalMetricId::new("revenue").unwrap(),
                VendorPeriodicity::Annual,
            ),
        })
    );
    assert_eq!(
        PreprocessingProfile::try_new_with_limit(version(), scalar_policy(), complete_rules(), 3,),
        Err(InvalidPreprocessingProfile::TooManyRules { maximum: 3 })
    );
}

#[test]
fn serde_revalidates_profile_and_omits_derived_identity() {
    let profile =
        PreprocessingProfile::try_new(version(), scalar_policy(), complete_rules()).unwrap();
    let value = serde_json::to_value(&profile).unwrap();

    assert!(value.get("id").is_none());
    assert_eq!(
        serde_json::from_value::<PreprocessingProfile>(value).unwrap(),
        profile
    );

    let duplicate = serde_json::json!({
        "version": "candidate-v1",
        "scalar_policy": { "format": "binary64", "subnormals": "allow" },
        "rules": [
            {
                "feature": { "metric": "revenue", "cadence": "annual" },
                "scale": 0,
                "channels": "linear"
            },
            {
                "feature": { "metric": "revenue", "cadence": "annual" },
                "scale": 1,
                "channels": "asinh"
            }
        ]
    });
    assert!(serde_json::from_value::<PreprocessingProfile>(duplicate).is_err());
}

#[test]
fn plan_borrows_sources_and_applies_only_exact_scaling() {
    let normalized = normalized_panel();
    let features = FeaturePanel::extract(&normalized);
    let profile =
        PreprocessingProfile::try_new(version(), scalar_policy(), complete_rules()).unwrap();
    let plan = PreprocessingPlan::try_new(&features, &profile).unwrap();

    assert!(std::ptr::eq(plan.source(), &raw const features));
    assert!(std::ptr::eq(plan.profile(), &raw const profile));
    assert_eq!(plan.len(), features.len());
    assert!(!plan.is_empty());
    let amounts = plan
        .cells()
        .map(|cell| {
            let cell = *cell;
            (
                cell.rule().feature().metric().as_str(),
                cell.rule().feature().cadence(),
                cell.exact_scaled().amount(),
                cell.source().observation().value().amount(),
            )
        })
        .collect::<Vec<_>>();
    assert!(amounts.contains(&(
        "revenue",
        VendorPeriodicity::Annual,
        Decimal::ZERO,
        Decimal::ZERO,
    )));
    assert!(amounts.contains(&(
        "expenses",
        VendorPeriodicity::Annual,
        Decimal::from(-5),
        Decimal::from(-5),
    )));
    assert!(amounts.contains(&(
        "revenue",
        VendorPeriodicity::Quarterly,
        Decimal::from(100),
        Decimal::from(10),
    )));
    assert!(amounts.contains(&(
        "assets",
        VendorPeriodicity::Annual,
        Decimal::from(2),
        Decimal::from(20),
    )));
}

#[test]
fn plan_fails_for_missing_rule_before_emitting_partial_output() {
    let normalized = normalized_panel();
    let features = FeaturePanel::extract(&normalized);
    let profile = PreprocessingProfile::try_new(
        version(),
        scalar_policy(),
        [rule(
            "assets",
            VendorPeriodicity::Annual,
            0,
            TransformChannels::Linear,
        )],
    )
    .unwrap();

    assert!(matches!(
        PreprocessingPlan::try_new(&features, &profile),
        Err(PreprocessingPlanError::MissingRule { feature })
            if feature.metric().as_str() == "expenses"
                && feature.cadence() == VendorPeriodicity::Annual
    ));
}

#[test]
fn plan_scaling_failure_names_the_exact_source_coordinate() {
    let normalized = normalized_panel();
    let features = FeaturePanel::extract(&normalized);
    let profile = PreprocessingProfile::try_new(
        version(),
        scalar_policy(),
        [
            rule(
                "assets",
                VendorPeriodicity::Annual,
                -28,
                TransformChannels::Linear,
            ),
            rule(
                "expenses",
                VendorPeriodicity::Annual,
                0,
                TransformChannels::Linear,
            ),
            rule(
                "revenue",
                VendorPeriodicity::Annual,
                0,
                TransformChannels::Linear,
            ),
            rule(
                "revenue",
                VendorPeriodicity::Quarterly,
                0,
                TransformChannels::Linear,
            ),
        ],
    )
    .unwrap();

    assert!(matches!(
        PreprocessingPlan::try_new(&features, &profile),
        Err(PreprocessingPlanError::ExactScale {
            coordinate,
            feature,
            scale: -28,
            failure: ExactScaleFailure::Overflow,
        }) if coordinate.metric().as_str() == "assets"
            && feature.metric().as_str() == "assets"
            && coordinate.cadence() == VendorPeriodicity::Annual
    ));
}

#[test]
fn exact_scaling_classifies_overflow_and_precision_loss() {
    assert_eq!(
        exact_scale(
            Money::new(Decimal::MAX, Currency::USD),
            DecimalScaleExponent::new(-1).unwrap(),
        ),
        Err(ExactScaleFailure::Overflow)
    );
    assert_eq!(
        exact_scale(
            Money::new(Decimal::new(1, 1), Currency::USD),
            DecimalScaleExponent::new(28).unwrap(),
        ),
        Err(ExactScaleFailure::Inexact)
    );
    assert_eq!(
        DecimalScaleExponent::new(29),
        Err(InvalidDecimalScaleExponent {
            value: 29,
            minimum: -28,
            maximum: 28,
        })
    );
}

proptest! {
    #[test]
    fn admitted_exact_scaling_round_trips(
        mantissa in -1_000_000_i64..=1_000_000,
        exponent in 0_i8..=12,
    ) {
        let source = Money::new(Decimal::from(mantissa), Currency::USD);
        let exponent = DecimalScaleExponent::new(exponent).unwrap();
        let scaled = exact_scale(source, exponent).unwrap();
        let inverse = Decimal::try_from_i128_with_scale(
            10_i128.pow(u32::from(exponent.get().unsigned_abs())),
            0,
        ).unwrap();

        prop_assert_eq!(scaled.checked_mul(inverse).unwrap(), source);
    }
}

use scuro::{AnalyticalMetricId, VendorPeriodicity};

use super::*;
use crate::feature_panel::tests::normalized_panel;
use crate::{
    DecimalScaleExponent, FeaturePanel, PreparedScalarFormat, PreprocessingPlan,
    PreprocessingProfile, PreprocessingProfileVersion, PreprocessingRule, ScalarPolicy,
    SubnormalPolicy, TransformChannels,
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

fn profile() -> PreprocessingProfile {
    PreprocessingProfile::try_new(
        PreprocessingProfileVersion::new("numeric-audit-v1").unwrap(),
        ScalarPolicy::new(PreparedScalarFormat::Binary64, SubnormalPolicy::Allow),
        [
            rule(
                "assets",
                VendorPeriodicity::Annual,
                2,
                TransformChannels::Linear,
            ),
            rule(
                "expenses",
                VendorPeriodicity::Annual,
                1,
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
                0,
                TransformChannels::Linear,
            ),
        ],
    )
    .unwrap()
}

#[test]
fn audit_is_source_bound_canonical_and_grouped_by_feature() {
    let normalized = normalized_panel();
    let features = FeaturePanel::extract(&normalized);
    let profile = profile();
    let plan = PreprocessingPlan::try_new(&features, &profile).unwrap();
    let prepared = PreparedFeaturePanel::try_new(plan).unwrap();
    let audit = NumericAudit::try_collect(&prepared).unwrap();

    assert!(std::ptr::eq(audit.source(), &raw const prepared));
    assert_eq!(audit.len(), 4);
    assert!(!audit.is_empty());
    let entries = audit.entries().collect::<Vec<_>>();
    assert!(std::ptr::eq(
        audit.entry_for(entries[0].feature()).unwrap(),
        entries[0]
    ));
    assert_eq!(entries[0].feature().metric().as_str(), "assets");
    assert_eq!(entries[1].feature().metric().as_str(), "expenses");
    assert_eq!(entries[2].feature().metric().as_str(), "revenue");
    assert_eq!(entries[2].feature().cadence(), VendorPeriodicity::Annual);
    assert_eq!(entries[3].feature().cadence(), VendorPeriodicity::Quarterly);

    let assets = entries[0];
    assert_eq!(assets.observed_cells(), 1);
    assert_eq!(assets.exact_conversions(), 0);
    assert_eq!(assets.rounded_conversions(), 1);
    assert_eq!(assets.maximum_rounding_error().numerator(), 2);
    assert_eq!(assets.maximum_rounding_error().denominator().get(), 5);
    assert_eq!(assets.emitted_scalars(), 1);
    assert_eq!(assets.subnormal_scalars(), 0);

    let annual_revenue = entries[2];
    assert_eq!(annual_revenue.observed_cells(), 1);
    assert_eq!(annual_revenue.exact_conversions(), 1);
    assert_eq!(annual_revenue.rounded_conversions(), 0);
    assert!(annual_revenue.maximum_rounding_error().is_exact());
    assert_eq!(annual_revenue.emitted_scalars(), 2);
}

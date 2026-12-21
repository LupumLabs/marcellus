use std::borrow::Cow;
use std::fmt;

use scuro::{AnalyticalMetricId, Decimal, VendorPeriodicity};
use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use sha2::{Digest as _, Sha256};

mod execution;

pub use execution::{
    ExactScaleFailure, PreprocessingCell, PreprocessingPlan, PreprocessingPlanError,
};

#[cfg(test)]
use execution::exact_scale;

/// Version of one immutable preprocessing policy.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct PreprocessingProfileVersion(Box<str>);

impl PreprocessingProfileVersion {
    pub const MAX_BYTES: usize = 256;

    /// Construct a bounded non-blank profile version.
    ///
    /// # Errors
    /// Returns [`InvalidPreprocessingProfileVersion`] for blank or oversized
    /// values.
    pub fn new(value: &str) -> Result<Self, InvalidPreprocessingProfileVersion> {
        if value.trim().is_empty() {
            return Err(InvalidPreprocessingProfileVersion::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidPreprocessingProfileVersion::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        Ok(Self(value.into()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for PreprocessingProfileVersion {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why a preprocessing profile version could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidPreprocessingProfileVersion {
    #[error("preprocessing profile version must not be blank")]
    Empty,
    #[error("preprocessing profile version is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// Canonical identity of one immutable preprocessing profile.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PreprocessingProfileId([u8; 32]);

impl fmt::Display for PreprocessingProfileId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("sha256:")?;
        for byte in self.0 {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for PreprocessingProfileId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

impl Serialize for PreprocessingProfileId {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.collect_str(self)
    }
}

/// Owned key for one metric and cadence preprocessing rule.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreprocessingFeature {
    metric: AnalyticalMetricId,
    cadence: VendorPeriodicity,
}

impl PreprocessingFeature {
    #[must_use]
    pub const fn new(metric: AnalyticalMetricId, cadence: VendorPeriodicity) -> Self {
        Self { metric, cadence }
    }

    #[must_use]
    pub const fn metric(&self) -> &AnalyticalMetricId {
        &self.metric
    }

    #[must_use]
    pub const fn cadence(&self) -> VendorPeriodicity {
        self.cadence
    }
}

/// Decimal exponent `k` in the exact scale operation `x / 10^k`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct DecimalScaleExponent(i8);

impl DecimalScaleExponent {
    pub const MIN: i8 = -28;
    pub const MAX: i8 = 28;

    /// Construct an exponent representable by the exact decimal kernel.
    ///
    /// # Errors
    /// Returns [`InvalidDecimalScaleExponent`] outside the supported range.
    pub const fn new(value: i8) -> Result<Self, InvalidDecimalScaleExponent> {
        if value < Self::MIN || value > Self::MAX {
            Err(InvalidDecimalScaleExponent {
                value,
                minimum: Self::MIN,
                maximum: Self::MAX,
            })
        } else {
            Ok(Self(value))
        }
    }

    #[must_use]
    pub const fn get(self) -> i8 {
        self.0
    }

    fn multiplier(self) -> Decimal {
        if self.0 >= 0 {
            return Decimal::new(1, u32::from(self.0.unsigned_abs()));
        }
        Decimal::try_from_i128_with_scale(10_i128.pow(u32::from(self.0.unsigned_abs())), 0)
            .expect("bounded scale exponent has a representable decimal multiplier")
    }
}

impl<'de> Deserialize<'de> for DecimalScaleExponent {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        Self::new(i8::deserialize(deserializer)?).map_err(serde::de::Error::custom)
    }
}

/// Why a decimal scale exponent was outside the exact kernel's domain.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("decimal scale exponent {value} is outside {minimum}..={maximum}")]
pub struct InvalidDecimalScaleExponent {
    value: i8,
    minimum: i8,
    maximum: i8,
}

impl InvalidDecimalScaleExponent {
    #[must_use]
    pub const fn value(self) -> i8 {
        self.value
    }

    #[must_use]
    pub const fn minimum(self) -> i8 {
        self.minimum
    }

    #[must_use]
    pub const fn maximum(self) -> i8 {
        self.maximum
    }
}

/// Non-empty transform channel set requested for one feature.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TransformChannels {
    Linear,
    Asinh,
    LinearAndAsinh,
}

/// Scalar format requested at the later numeric-kernel boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PreparedScalarFormat {
    Binary32,
    Binary64,
}

/// Treatment of subnormal values at the later scalar-storage boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SubnormalPolicy {
    Allow,
    Reject,
}

/// Explicit scalar policy for a future numeric kernel.
///
/// This type selects no default. [`PreprocessingPlan`] retains it as profile
/// data but does not perform binary conversion or transcendental operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScalarPolicy {
    format: PreparedScalarFormat,
    subnormals: SubnormalPolicy,
}

impl ScalarPolicy {
    #[must_use]
    pub const fn new(format: PreparedScalarFormat, subnormals: SubnormalPolicy) -> Self {
        Self { format, subnormals }
    }

    #[must_use]
    pub const fn format(self) -> PreparedScalarFormat {
        self.format
    }

    #[must_use]
    pub const fn subnormals(self) -> SubnormalPolicy {
        self.subnormals
    }
}

/// One immutable exact-scaling and candidate-channel rule.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreprocessingRule {
    feature: PreprocessingFeature,
    scale: DecimalScaleExponent,
    channels: TransformChannels,
}

impl PreprocessingRule {
    #[must_use]
    pub const fn new(
        feature: PreprocessingFeature,
        scale: DecimalScaleExponent,
        channels: TransformChannels,
    ) -> Self {
        Self {
            feature,
            scale,
            channels,
        }
    }

    #[must_use]
    pub const fn feature(&self) -> &PreprocessingFeature {
        &self.feature
    }

    #[must_use]
    pub const fn scale(&self) -> DecimalScaleExponent {
        self.scale
    }

    #[must_use]
    pub const fn channels(&self) -> TransformChannels {
        self.channels
    }
}

/// Immutable bounded preprocessing policy with a derived canonical identity.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PreprocessingProfile {
    version: PreprocessingProfileVersion,
    scalar_policy: ScalarPolicy,
    rules: Box<[PreprocessingRule]>,
    #[serde(skip)]
    id: PreprocessingProfileId,
}

impl fmt::Debug for PreprocessingProfile {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("PreprocessingProfile")
            .field("version", &self.version)
            .field("id", &self.id)
            .field("scalar_policy", &self.scalar_policy)
            .field("rules", &self.rules.len())
            .finish_non_exhaustive()
    }
}

impl PreprocessingProfile {
    pub const MAX_RULES: usize = 32_768;

    /// Construct a canonical non-empty policy.
    ///
    /// Rules are sorted by metric and cadence before identity derivation.
    ///
    /// # Errors
    /// Returns [`InvalidPreprocessingProfile`] for an empty, oversized, or
    /// duplicate rule set.
    pub fn try_new(
        version: PreprocessingProfileVersion,
        scalar_policy: ScalarPolicy,
        rules: impl IntoIterator<Item = PreprocessingRule>,
    ) -> Result<Self, InvalidPreprocessingProfile> {
        Self::try_new_with_limit(version, scalar_policy, rules, Self::MAX_RULES)
    }

    fn try_new_with_limit(
        version: PreprocessingProfileVersion,
        scalar_policy: ScalarPolicy,
        rules: impl IntoIterator<Item = PreprocessingRule>,
        maximum_rules: usize,
    ) -> Result<Self, InvalidPreprocessingProfile> {
        let rules = rules.into_iter();
        let mut canonical = Vec::with_capacity(rules.size_hint().0.min(maximum_rules));
        for rule in rules {
            if canonical.len() == maximum_rules {
                return Err(InvalidPreprocessingProfile::TooManyRules {
                    maximum: maximum_rules,
                });
            }
            canonical.push(rule);
        }
        if canonical.is_empty() {
            return Err(InvalidPreprocessingProfile::Empty);
        }
        canonical.sort_unstable_by(|left, right| left.feature.cmp(&right.feature));
        if let Some(duplicate) = canonical
            .windows(2)
            .find(|pair| pair[0].feature == pair[1].feature)
        {
            return Err(InvalidPreprocessingProfile::DuplicateRule {
                feature: duplicate[0].feature.clone(),
            });
        }
        let rules = canonical.into_boxed_slice();
        let id = preprocessing_profile_id(&version, scalar_policy, &rules);
        Ok(Self {
            version,
            scalar_policy,
            rules,
            id,
        })
    }

    #[must_use]
    pub const fn version(&self) -> &PreprocessingProfileVersion {
        &self.version
    }

    #[must_use]
    pub const fn id(&self) -> PreprocessingProfileId {
        self.id
    }

    #[must_use]
    pub const fn scalar_policy(&self) -> ScalarPolicy {
        self.scalar_policy
    }

    pub fn rules(&self) -> std::slice::Iter<'_, PreprocessingRule> {
        self.rules.iter()
    }

    #[must_use]
    pub fn rule_for(&self, feature: &PreprocessingFeature) -> Option<&PreprocessingRule> {
        self.rules
            .binary_search_by(|rule| rule.feature.cmp(feature))
            .ok()
            .map(|position| &self.rules[position])
    }
}

impl<'de> Deserialize<'de> for PreprocessingProfile {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = PreprocessingProfileRepr::deserialize(deserializer)?;
        Self::try_new(repr.version, repr.scalar_policy, repr.rules.0)
            .map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PreprocessingProfileRepr {
    version: PreprocessingProfileVersion,
    scalar_policy: ScalarPolicy,
    rules: BoundedPreprocessingRules,
}

struct BoundedPreprocessingRules(Vec<PreprocessingRule>);

impl<'de> Deserialize<'de> for BoundedPreprocessingRules {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedPreprocessingRulesVisitor)
    }
}

struct BoundedPreprocessingRulesVisitor;

impl<'de> Visitor<'de> for BoundedPreprocessingRulesVisitor {
    type Value = BoundedPreprocessingRules;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} preprocessing rules",
            PreprocessingProfile::MAX_RULES,
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut rules = Vec::with_capacity(
            sequence
                .size_hint()
                .unwrap_or(0)
                .min(PreprocessingProfile::MAX_RULES),
        );
        while let Some(rule) = sequence.next_element::<PreprocessingRule>()? {
            if rules.len() == PreprocessingProfile::MAX_RULES {
                return Err(serde::de::Error::custom(format_args!(
                    "preprocessing rule sequence exceeds its {}-rule capacity",
                    PreprocessingProfile::MAX_RULES,
                )));
            }
            rules.push(rule);
        }
        Ok(BoundedPreprocessingRules(rules))
    }
}

/// Why preprocessing profile data was invalid.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidPreprocessingProfile {
    #[error("preprocessing profile must contain at least one rule")]
    Empty,
    #[error("preprocessing profile exceeds its {maximum}-rule capacity")]
    TooManyRules { maximum: usize },
    #[error("duplicate preprocessing rule for {feature:?}")]
    DuplicateRule { feature: PreprocessingFeature },
}

fn preprocessing_profile_id(
    version: &PreprocessingProfileVersion,
    scalar_policy: ScalarPolicy,
    rules: &[PreprocessingRule],
) -> PreprocessingProfileId {
    let mut digest = Sha256::new();
    digest.update(b"chiaroscuro-preprocessing-profile-v1\0");
    update_bounded_bytes(&mut digest, version.as_str().as_bytes());
    digest.update([scalar_format_tag(scalar_policy.format())]);
    digest.update([subnormal_policy_tag(scalar_policy.subnormals())]);
    digest.update(
        u32::try_from(rules.len())
            .expect("bounded preprocessing rule count fits u32")
            .to_be_bytes(),
    );
    for rule in rules {
        update_bounded_bytes(&mut digest, rule.feature.metric.as_str().as_bytes());
        digest.update([cadence_tag(rule.feature.cadence)]);
        digest.update(rule.scale.get().to_be_bytes());
        digest.update([channel_tag(rule.channels)]);
    }
    PreprocessingProfileId(digest.finalize().into())
}

fn update_bounded_bytes(digest: &mut Sha256, value: &[u8]) {
    digest.update(
        u16::try_from(value.len())
            .expect("bounded preprocessing identifier length fits u16")
            .to_be_bytes(),
    );
    digest.update(value);
}

const fn cadence_tag(cadence: VendorPeriodicity) -> u8 {
    match cadence {
        VendorPeriodicity::Annual => 0,
        VendorPeriodicity::Quarterly => 1,
    }
}

const fn channel_tag(channels: TransformChannels) -> u8 {
    match channels {
        TransformChannels::Linear => 0,
        TransformChannels::Asinh => 1,
        TransformChannels::LinearAndAsinh => 2,
    }
}

const fn scalar_format_tag(format: PreparedScalarFormat) -> u8 {
    match format {
        PreparedScalarFormat::Binary32 => 0,
        PreparedScalarFormat::Binary64 => 1,
    }
}

const fn subnormal_policy_tag(policy: SubnormalPolicy) -> u8 {
    match policy {
        SubnormalPolicy::Allow => 0,
        SubnormalPolicy::Reject => 1,
    }
}

#[cfg(test)]
mod tests;

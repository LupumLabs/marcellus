use scuro::{Money, MoneyProductError, NormalizedObservationCoordinate};

use super::{DecimalScaleExponent, PreprocessingFeature, PreprocessingProfile, PreprocessingRule};
use crate::{FeatureCell, FeaturePanel};

/// Why exact decimal scaling failed for one observed feature.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum ExactScaleFailure {
    #[error("scaled value exceeds the exact decimal magnitude range")]
    Overflow,
    #[error("scaled value requires precision beyond the exact decimal range")]
    Inexact,
}

/// Why a feature panel could not be bound to one preprocessing profile.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PreprocessingPlanError {
    #[error("missing preprocessing rule for {feature:?}")]
    MissingRule { feature: PreprocessingFeature },
    #[error(
        "exact decimal scaling failed at {coordinate:?} for {feature:?} at exponent {scale}: {failure}"
    )]
    ExactScale {
        coordinate: NormalizedObservationCoordinate,
        feature: PreprocessingFeature,
        scale: i8,
        failure: ExactScaleFailure,
    },
}

/// One observed cell bound to its immutable rule and exact scaled value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreprocessingCell<'panel, 'profile> {
    source: FeatureCell<'panel>,
    rule: &'profile PreprocessingRule,
    exact_scaled: Money,
}

impl<'panel, 'profile> PreprocessingCell<'panel, 'profile> {
    #[must_use]
    pub const fn source(self) -> FeatureCell<'panel> {
        self.source
    }

    #[must_use]
    pub const fn rule(self) -> &'profile PreprocessingRule {
        self.rule
    }

    #[must_use]
    pub const fn exact_scaled(self) -> Money {
        self.exact_scaled
    }
}

/// Borrowed exact preprocessing plan over one sparse feature panel.
///
/// The plan resolves every observed feature to one profile rule and applies
/// exact power-of-ten scaling. It deliberately produces no model scalar: a
/// later numeric kernel must execute the requested channels and scalar policy.
#[derive(Debug, Clone)]
pub struct PreprocessingPlan<'view, 'panel, 'profile> {
    source: &'view FeaturePanel<'panel>,
    profile: &'profile PreprocessingProfile,
    cells: Box<[PreprocessingCell<'panel, 'profile>]>,
}

impl<'view, 'panel, 'profile> PreprocessingPlan<'view, 'panel, 'profile> {
    /// Bind every observed sparse cell to one rule and exact scaled value.
    ///
    /// # Errors
    /// Returns [`PreprocessingPlanError`] when a feature has no rule or exact
    /// scaling exceeds the decimal representation.
    pub fn try_new(
        source: &'view FeaturePanel<'panel>,
        profile: &'profile PreprocessingProfile,
    ) -> Result<Self, PreprocessingPlanError> {
        let mut cells = Vec::with_capacity(source.len());
        for cell in source.cells().copied() {
            let coordinate = cell.observation().coordinate();
            let feature =
                PreprocessingFeature::new(coordinate.metric().clone(), coordinate.cadence());
            let rule =
                profile
                    .rule_for(&feature)
                    .ok_or_else(|| PreprocessingPlanError::MissingRule {
                        feature: feature.clone(),
                    })?;
            let exact_scaled =
                exact_scale(cell.observation().value(), rule.scale()).map_err(|failure| {
                    PreprocessingPlanError::ExactScale {
                        coordinate: coordinate.clone(),
                        feature,
                        scale: rule.scale().get(),
                        failure,
                    }
                })?;
            cells.push(PreprocessingCell {
                source: cell,
                rule,
                exact_scaled,
            });
        }
        Ok(Self {
            source,
            profile,
            cells: cells.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn source(&self) -> &'view FeaturePanel<'panel> {
        self.source
    }

    #[must_use]
    pub const fn profile(&self) -> &'profile PreprocessingProfile {
        self.profile
    }

    pub fn cells(&self) -> std::slice::Iter<'_, PreprocessingCell<'panel, 'profile>> {
        self.cells.iter()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.cells.is_empty()
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.cells.len()
    }
}

pub(super) fn exact_scale(
    value: Money,
    exponent: DecimalScaleExponent,
) -> Result<Money, ExactScaleFailure> {
    value
        .checked_mul(exponent.multiplier())
        .map_err(|error| match error {
            MoneyProductError::Overflow { .. } => ExactScaleFailure::Overflow,
            MoneyProductError::Inexact { .. } => ExactScaleFailure::Inexact,
        })
}

use std::collections::BTreeMap;
use std::num::FpCategory;

use scuro::NormalizedObservationCoordinate;

use crate::numeric_kernel::decimal_rounding_error;
use crate::{
    BinaryRoundingError, NumericFailure, PreparedFeaturePanel, PreparedScalar,
    PreparedScalarFormat, PreprocessingFeature,
};

/// Numeric audit summary for one observed metric and cadence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NumericAuditEntry {
    feature: PreprocessingFeature,
    observed_cells: usize,
    rounded_conversions: usize,
    maximum_rounding_error: BinaryRoundingError,
    emitted_scalars: usize,
    subnormal_scalars: usize,
}

impl NumericAuditEntry {
    #[must_use]
    pub const fn feature(&self) -> &PreprocessingFeature {
        &self.feature
    }

    #[must_use]
    pub const fn observed_cells(&self) -> usize {
        self.observed_cells
    }

    #[must_use]
    pub const fn exact_conversions(&self) -> usize {
        self.observed_cells - self.rounded_conversions
    }

    #[must_use]
    pub const fn rounded_conversions(&self) -> usize {
        self.rounded_conversions
    }

    #[must_use]
    pub const fn maximum_rounding_error(&self) -> BinaryRoundingError {
        self.maximum_rounding_error
    }

    #[must_use]
    pub const fn emitted_scalars(&self) -> usize {
        self.emitted_scalars
    }

    #[must_use]
    pub const fn subnormal_scalars(&self) -> usize {
        self.subnormal_scalars
    }
}

#[derive(Debug, Default)]
struct AuditAccumulator {
    observed_cells: usize,
    rounded_conversions: usize,
    maximum_rounding_error: BinaryRoundingError,
    emitted_scalars: usize,
    subnormal_scalars: usize,
}

/// Why a prepared panel could not be audited atomically.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("numeric audit failed at {coordinate:?} for {feature:?} as {format:?}: {failure}")]
pub struct NumericAuditError {
    coordinate: NormalizedObservationCoordinate,
    feature: PreprocessingFeature,
    format: PreparedScalarFormat,
    failure: NumericFailure,
}

impl NumericAuditError {
    #[must_use]
    pub const fn coordinate(&self) -> &NormalizedObservationCoordinate {
        &self.coordinate
    }

    #[must_use]
    pub const fn feature(&self) -> &PreprocessingFeature {
        &self.feature
    }

    #[must_use]
    pub const fn format(&self) -> PreparedScalarFormat {
        self.format
    }

    #[must_use]
    pub const fn failure(&self) -> NumericFailure {
        self.failure
    }
}

/// Borrowed deterministic audit over one prepared sparse panel.
///
/// Only observed `(metric, cadence)` groups are present. Collection introduces
/// no thresholds and does not alter the prepared panel or its policy.
#[derive(Debug, Clone)]
pub struct NumericAudit<'prepared, 'view, 'panel, 'profile> {
    source: &'prepared PreparedFeaturePanel<'view, 'panel, 'profile>,
    entries: Box<[NumericAuditEntry]>,
}

impl<'prepared, 'view, 'panel, 'profile> NumericAudit<'prepared, 'view, 'panel, 'profile> {
    /// Compute exact conversion-error summaries without retaining per-cell audit state.
    ///
    /// # Errors
    /// Returns [`NumericAuditError`] without emitting a partial audit if an exact
    /// source value can no longer be converted under the prepared panel's policy.
    pub fn try_collect(
        source: &'prepared PreparedFeaturePanel<'view, 'panel, 'profile>,
    ) -> Result<Self, NumericAuditError> {
        let format = source.source().profile().scalar_policy().format();
        let mut grouped = BTreeMap::<&PreprocessingFeature, AuditAccumulator>::new();
        for cell in source.cells() {
            let source_cell = cell.source();
            let rounding_error =
                decimal_rounding_error(source_cell.exact_scaled().amount(), format).map_err(
                    |failure| NumericAuditError {
                        coordinate: source_cell.source().observation().coordinate().clone(),
                        feature: source_cell.rule().feature().clone(),
                        format,
                        failure,
                    },
                )?;
            let entry = grouped.entry(source_cell.rule().feature()).or_default();
            entry.observed_cells += 1;
            if !rounding_error.is_exact() {
                entry.rounded_conversions += 1;
            }
            entry.maximum_rounding_error = entry.maximum_rounding_error.max(rounding_error);

            for scalar in [cell.channels().linear(), cell.channels().asinh()]
                .into_iter()
                .flatten()
            {
                entry.emitted_scalars += 1;
                if is_subnormal(scalar) {
                    entry.subnormal_scalars += 1;
                }
            }
        }
        let entries = grouped
            .into_iter()
            .map(|(feature, entry)| NumericAuditEntry {
                feature: feature.clone(),
                observed_cells: entry.observed_cells,
                rounded_conversions: entry.rounded_conversions,
                maximum_rounding_error: entry.maximum_rounding_error,
                emitted_scalars: entry.emitted_scalars,
                subnormal_scalars: entry.subnormal_scalars,
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Ok(Self { source, entries })
    }

    #[must_use]
    pub const fn source(&self) -> &'prepared PreparedFeaturePanel<'view, 'panel, 'profile> {
        self.source
    }

    pub fn entries(&self) -> std::slice::Iter<'_, NumericAuditEntry> {
        self.entries.iter()
    }

    #[must_use]
    pub fn entry_for(&self, feature: &PreprocessingFeature) -> Option<&NumericAuditEntry> {
        self.entries
            .binary_search_by(|entry| entry.feature.cmp(feature))
            .ok()
            .map(|position| &self.entries[position])
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.entries.len()
    }
}

fn is_subnormal(scalar: PreparedScalar) -> bool {
    match scalar {
        PreparedScalar::Binary32(value) => value.get().classify() == FpCategory::Subnormal,
        PreparedScalar::Binary64(value) => value.get().classify() == FpCategory::Subnormal,
    }
}

#[cfg(test)]
mod tests;

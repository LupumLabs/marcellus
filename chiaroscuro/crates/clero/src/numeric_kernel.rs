use std::num::FpCategory;

use scuro::NormalizedObservationCoordinate;

use crate::{
    PreparedScalarFormat, PreprocessingCell, PreprocessingFeature, PreprocessingPlan, ScalarPolicy,
    SubnormalPolicy, TransformChannels,
};

mod conversion;

pub use conversion::BinaryRoundingError;
pub(crate) use conversion::{
    SignedWide, decimal_ratio_diff_to_binary64, decimal_ratio_to_binary64, decimal_rounding_error,
    signed_wide_ratio_diff_to_binary64, signed_wide_ratio_to_binary64,
};
use conversion::{decimal_to_binary32, decimal_to_binary64};

/// One channel emitted by the numeric kernel.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TransformChannel {
    Linear,
    Asinh,
}

/// A finite binary32 scalar minted by the numeric kernel.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Binary32Scalar(f32);

impl Eq for Binary32Scalar {}

impl Binary32Scalar {
    #[must_use]
    pub const fn get(self) -> f32 {
        self.0
    }

    #[must_use]
    pub const fn to_bits(self) -> u32 {
        self.0.to_bits()
    }
}

/// A finite binary64 scalar minted by the numeric kernel.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Binary64Scalar(f64);

impl Eq for Binary64Scalar {}

impl Binary64Scalar {
    pub(crate) const ZERO: Self = Self(0.0);
    pub(crate) const ONE: Self = Self(1.0);

    pub(crate) fn try_new(value: f64) -> Option<Self> {
        if !value.is_finite() {
            return None;
        }
        Some(Self(if value == 0.0 { 0.0 } else { value }))
    }

    #[must_use]
    pub const fn get(self) -> f64 {
        self.0
    }

    #[must_use]
    pub const fn to_bits(self) -> u64 {
        self.0.to_bits()
    }
}

/// One finite scalar in the profile-selected binary format.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PreparedScalar {
    Binary32(Binary32Scalar),
    Binary64(Binary64Scalar),
}

impl PreparedScalar {
    #[must_use]
    pub const fn format(self) -> PreparedScalarFormat {
        match self {
            Self::Binary32(_) => PreparedScalarFormat::Binary32,
            Self::Binary64(_) => PreparedScalarFormat::Binary64,
        }
    }

    #[must_use]
    pub const fn as_binary32(self) -> Option<Binary32Scalar> {
        match self {
            Self::Binary32(value) => Some(value),
            Self::Binary64(_) => None,
        }
    }

    #[must_use]
    pub const fn as_binary64(self) -> Option<Binary64Scalar> {
        match self {
            Self::Binary32(_) => None,
            Self::Binary64(value) => Some(value),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PreparedChannelsRepr {
    Linear(PreparedScalar),
    Asinh(PreparedScalar),
    LinearAndAsinh {
        linear: PreparedScalar,
        asinh: PreparedScalar,
    },
}

/// Closed non-empty scalar channels for one observed cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreparedChannels(PreparedChannelsRepr);

impl PreparedChannels {
    #[must_use]
    pub const fn selected(self) -> TransformChannels {
        match self.0 {
            PreparedChannelsRepr::Linear(_) => TransformChannels::Linear,
            PreparedChannelsRepr::Asinh(_) => TransformChannels::Asinh,
            PreparedChannelsRepr::LinearAndAsinh { .. } => TransformChannels::LinearAndAsinh,
        }
    }

    #[must_use]
    pub const fn linear(self) -> Option<PreparedScalar> {
        match self.0 {
            PreparedChannelsRepr::Linear(value)
            | PreparedChannelsRepr::LinearAndAsinh { linear: value, .. } => Some(value),
            PreparedChannelsRepr::Asinh(_) => None,
        }
    }

    #[must_use]
    pub const fn asinh(self) -> Option<PreparedScalar> {
        match self.0 {
            PreparedChannelsRepr::Asinh(value)
            | PreparedChannelsRepr::LinearAndAsinh { asinh: value, .. } => Some(value),
            PreparedChannelsRepr::Linear(_) => None,
        }
    }
}

/// Why a numeric operation could not mint a model scalar.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum NumericFailure {
    #[error("exact decimal could not be converted to the selected binary format")]
    DecimalConversion,
    #[error("numeric operation produced a non-finite value")]
    NonFinite,
    #[error("numeric operation overflowed to a non-finite value")]
    Overflow,
    #[error("non-zero input underflowed to zero")]
    Underflow,
    #[error("numeric operation produced a subnormal rejected by policy")]
    Subnormal,
}

/// Why an exact preprocessing plan could not be prepared as model scalars.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error(
    "numeric preparation failed at {coordinate:?} for {feature:?} in {channel:?} as {format:?}: {failure}"
)]
pub struct PreparedFeaturePanelError {
    coordinate: NormalizedObservationCoordinate,
    feature: PreprocessingFeature,
    channel: TransformChannel,
    format: PreparedScalarFormat,
    failure: NumericFailure,
}

impl PreparedFeaturePanelError {
    #[must_use]
    pub const fn coordinate(&self) -> &NormalizedObservationCoordinate {
        &self.coordinate
    }

    #[must_use]
    pub const fn feature(&self) -> &PreprocessingFeature {
        &self.feature
    }

    #[must_use]
    pub const fn channel(&self) -> TransformChannel {
        self.channel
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

/// One observed exact cell and its prepared scalar channels.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreparedCell<'prepared, 'panel, 'profile> {
    source: &'prepared PreprocessingCell<'panel, 'profile>,
    channels: PreparedChannels,
}

impl<'prepared, 'panel, 'profile> PreparedCell<'prepared, 'panel, 'profile> {
    #[must_use]
    pub const fn source(self) -> &'prepared PreprocessingCell<'panel, 'profile> {
        self.source
    }

    #[must_use]
    pub const fn channels(self) -> PreparedChannels {
        self.channels
    }
}

/// Sparse model scalars prepared from one complete exact plan.
///
/// Each output cell corresponds to one observed input cell. No missing lattice
/// entries, imputation values, clipping, or saturation are introduced.
#[derive(Debug, Clone)]
pub struct PreparedFeaturePanel<'view, 'panel, 'profile> {
    source: PreprocessingPlan<'view, 'panel, 'profile>,
    channels: Box<[PreparedChannels]>,
}

impl<'view, 'panel, 'profile> PreparedFeaturePanel<'view, 'panel, 'profile> {
    /// Execute the profile-selected numeric kernel for every observed cell.
    ///
    /// Binary32 policy converts and transforms in binary32. Binary64 policy
    /// converts and transforms in binary64. Zero is canonicalized to positive
    /// zero in both formats.
    ///
    /// # Errors
    /// Returns [`PreparedFeaturePanelError`] without emitting a partial panel
    /// when conversion, transformation, or subnormal admission fails.
    pub fn try_new(
        source: PreprocessingPlan<'view, 'panel, 'profile>,
    ) -> Result<Self, PreparedFeaturePanelError> {
        let policy = source.profile().scalar_policy();
        let mut channels = Vec::with_capacity(source.len());
        for cell in source.cells() {
            channels.push(
                prepare_channels(*cell, policy).map_err(|(channel, failure)| {
                    let coordinate = cell.source().observation().coordinate();
                    PreparedFeaturePanelError {
                        coordinate: coordinate.clone(),
                        feature: cell.rule().feature().clone(),
                        channel,
                        format: policy.format(),
                        failure,
                    }
                })?,
            );
        }
        Ok(Self {
            source,
            channels: channels.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn source(&self) -> &PreprocessingPlan<'view, 'panel, 'profile> {
        &self.source
    }

    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn cells(
        &self,
    ) -> impl ExactSizeIterator<Item = PreparedCell<'_, 'panel, 'profile>> + DoubleEndedIterator + '_
    {
        self.source
            .cells()
            .zip(self.channels.iter().copied())
            .map(|(source, channels)| PreparedCell { source, channels })
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.channels.is_empty()
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.channels.len()
    }
}

fn prepare_channels(
    cell: PreprocessingCell<'_, '_>,
    policy: ScalarPolicy,
) -> Result<PreparedChannels, (TransformChannel, NumericFailure)> {
    let exact = cell.exact_scaled().amount();
    let source_non_zero = !exact.is_zero();
    match policy.format() {
        PreparedScalarFormat::Binary32 => {
            let (linear, _) = decimal_to_binary32(exact)
                .map_err(|failure| (TransformChannel::Linear, failure))?;
            prepare_binary32(
                linear,
                source_non_zero,
                cell.rule().channels(),
                policy.subnormals(),
            )
        }
        PreparedScalarFormat::Binary64 => {
            let (linear, _) = decimal_to_binary64(exact)
                .map_err(|failure| (TransformChannel::Linear, failure))?;
            prepare_binary64(
                linear,
                source_non_zero,
                cell.rule().channels(),
                policy.subnormals(),
            )
        }
    }
}

fn prepare_binary32(
    linear: f32,
    source_non_zero: bool,
    selected: TransformChannels,
    subnormals: SubnormalPolicy,
) -> Result<PreparedChannels, (TransformChannel, NumericFailure)> {
    let linear = admit_binary32(linear, source_non_zero, subnormals)
        .map_err(|failure| (TransformChannel::Linear, failure))?;
    let asinh = || {
        admit_binary32(libm::asinhf(linear.get()), linear.get() != 0.0, subnormals)
            .map(PreparedScalar::Binary32)
            .map_err(|failure| (TransformChannel::Asinh, failure))
    };
    let linear = PreparedScalar::Binary32(linear);
    Ok(PreparedChannels(match selected {
        TransformChannels::Linear => PreparedChannelsRepr::Linear(linear),
        TransformChannels::Asinh => PreparedChannelsRepr::Asinh(asinh()?),
        TransformChannels::LinearAndAsinh => PreparedChannelsRepr::LinearAndAsinh {
            linear,
            asinh: asinh()?,
        },
    }))
}

fn prepare_binary64(
    linear: f64,
    source_non_zero: bool,
    selected: TransformChannels,
    subnormals: SubnormalPolicy,
) -> Result<PreparedChannels, (TransformChannel, NumericFailure)> {
    let linear = admit_binary64(linear, source_non_zero, subnormals)
        .map_err(|failure| (TransformChannel::Linear, failure))?;
    let asinh = || {
        admit_binary64(libm::asinh(linear.get()), linear.get() != 0.0, subnormals)
            .map(PreparedScalar::Binary64)
            .map_err(|failure| (TransformChannel::Asinh, failure))
    };
    let linear = PreparedScalar::Binary64(linear);
    Ok(PreparedChannels(match selected {
        TransformChannels::Linear => PreparedChannelsRepr::Linear(linear),
        TransformChannels::Asinh => PreparedChannelsRepr::Asinh(asinh()?),
        TransformChannels::LinearAndAsinh => PreparedChannelsRepr::LinearAndAsinh {
            linear,
            asinh: asinh()?,
        },
    }))
}

fn admit_binary32(
    value: f32,
    non_zero_input: bool,
    subnormals: SubnormalPolicy,
) -> Result<Binary32Scalar, NumericFailure> {
    match value.classify() {
        FpCategory::Nan => Err(NumericFailure::NonFinite),
        FpCategory::Infinite => Err(NumericFailure::Overflow),
        FpCategory::Zero if non_zero_input => Err(NumericFailure::Underflow),
        FpCategory::Subnormal if subnormals == SubnormalPolicy::Reject => {
            Err(NumericFailure::Subnormal)
        }
        FpCategory::Zero => Ok(Binary32Scalar(0.0)),
        FpCategory::Subnormal | FpCategory::Normal => Ok(Binary32Scalar(value)),
    }
}

fn admit_binary64(
    value: f64,
    non_zero_input: bool,
    subnormals: SubnormalPolicy,
) -> Result<Binary64Scalar, NumericFailure> {
    match value.classify() {
        FpCategory::Nan => Err(NumericFailure::NonFinite),
        FpCategory::Infinite => Err(NumericFailure::Overflow),
        FpCategory::Zero if non_zero_input => Err(NumericFailure::Underflow),
        FpCategory::Subnormal if subnormals == SubnormalPolicy::Reject => {
            Err(NumericFailure::Subnormal)
        }
        FpCategory::Zero => Ok(Binary64Scalar(0.0)),
        FpCategory::Subnormal | FpCategory::Normal => Ok(Binary64Scalar(value)),
    }
}

#[cfg(test)]
mod tests;

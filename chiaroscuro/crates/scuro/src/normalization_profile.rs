use std::borrow::Cow;
use std::fmt;
use std::io;
use std::mem;

use serde::{Deserialize, Deserializer, Serialize};
use sha2::{Digest as _, Sha256};

use crate::{
    Currency, CurrencyResolutions, EconomicTimes, EntityBindingSelection, EntityBindings,
    KnowledgeTime, MetricDispositionError, MetricDispositions, NormalizedObservationCoordinate,
    ObservationDisposition, PanelCollisionPolicies, PanelCollisionPolicy,
    VendorStatementObservation,
};

mod fx_profile;
mod observation;

pub use fx_profile::{
    CanonicalMonetaryAmount, FxNormalizationProfile, FxNormalizationProfileAt,
    FxNormalizationProfileSpec, FxNormalizedObservation, FxNormalizedObservationError,
    FxProfileExcludedObservation, FxProfileMappedObservation, FxProfileObservationDisposition,
    InvalidFxNormalizationProfile,
};
pub use observation::{
    InitialUsdObservation, InitialUsdObservationError, ProfileExcludedObservation,
    ProfileMappedObservation, ProfileObservationDisposition,
};

/// Version of one immutable normalization policy dataset.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct NormalizationProfileVersion(Box<str>);

impl NormalizationProfileVersion {
    pub const MAX_BYTES: usize = 256;

    /// Construct a bounded non-blank profile version.
    ///
    /// # Errors
    /// Returns [`InvalidNormalizationProfileVersion`] for blank or oversized
    /// values.
    pub fn new(value: &str) -> Result<Self, InvalidNormalizationProfileVersion> {
        if value.trim().is_empty() {
            return Err(InvalidNormalizationProfileVersion::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidNormalizationProfileVersion::TooLong {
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

impl<'de> Deserialize<'de> for NormalizationProfileVersion {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why a normalization profile version could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidNormalizationProfileVersion {
    #[error("normalization profile version must not be blank")]
    Empty,
    #[error("normalization profile version is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// Canonical identity of one cutoff-selected normalization policy view.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NormalizationProfileId([u8; 32]);

impl NormalizationProfileId {
    pub(super) const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Display for NormalizationProfileId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("sha256:")?;
        for byte in self.0 {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for NormalizationProfileId {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, formatter)
    }
}

impl Serialize for NormalizationProfileId {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.collect_str(self)
    }
}

/// Initial immutable profile data for USD-only normalization.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct InitialUsdNormalizationProfile {
    version: NormalizationProfileVersion,
    entity_bindings: EntityBindings,
    metric_dispositions: MetricDispositions,
    economic_times: EconomicTimes,
    currency_resolutions: CurrencyResolutions,
    collision_policies: PanelCollisionPolicies,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for InitialUsdNormalizationProfile {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("InitialUsdNormalizationProfile")
            .field("version", &self.version)
            .field("canonical_currency", &Currency::USD)
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl InitialUsdNormalizationProfile {
    pub const MAX_RETAINED_BYTES: usize = 256 * 1_024 * 1_024;

    /// Construct one bounded USD-only normalization policy dataset.
    ///
    /// # Errors
    /// Returns [`InvalidUsdNormalizationProfile`] when aggregate retained
    /// policy data exceeds the profile bound.
    pub fn try_new(
        version: NormalizationProfileVersion,
        entity_bindings: EntityBindings,
        metric_dispositions: MetricDispositions,
        economic_times: EconomicTimes,
        currency_resolutions: CurrencyResolutions,
        collision_policies: PanelCollisionPolicies,
    ) -> Result<Self, InvalidUsdNormalizationProfile> {
        Self::try_new_with_limit(
            version,
            entity_bindings,
            metric_dispositions,
            economic_times,
            currency_resolutions,
            collision_policies,
            Self::MAX_RETAINED_BYTES,
        )
    }

    fn try_new_with_limit(
        version: NormalizationProfileVersion,
        entity_bindings: EntityBindings,
        metric_dispositions: MetricDispositions,
        economic_times: EconomicTimes,
        currency_resolutions: CurrencyResolutions,
        collision_policies: PanelCollisionPolicies,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidUsdNormalizationProfile> {
        let retained_bytes = mem::size_of::<Self>()
            .checked_add(version.as_str().len())
            .and_then(|bytes| bytes.checked_add(entity_bindings.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(metric_dispositions.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(economic_times.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(currency_resolutions.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(collision_policies.retained_bytes()))
            .filter(|bytes| *bytes <= maximum_retained_bytes)
            .ok_or(InvalidUsdNormalizationProfile::TooManyBytes {
                maximum: maximum_retained_bytes,
            })?;
        Ok(Self {
            version,
            entity_bindings,
            metric_dispositions,
            economic_times,
            currency_resolutions,
            collision_policies,
            retained_bytes,
        })
    }

    #[must_use]
    pub const fn version(&self) -> &NormalizationProfileVersion {
        &self.version
    }

    #[must_use]
    pub const fn canonical_currency(&self) -> Currency {
        Currency::USD
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }

    /// Select the immutable causal profile view at `as_of`.
    ///
    /// # Errors
    /// Returns [`NormalizationProfileSelectionError`] if valid policy state
    /// cannot be encoded into its canonical selected identity.
    pub fn at(
        &self,
        as_of: KnowledgeTime,
    ) -> Result<InitialUsdNormalizationProfileAt<'_>, NormalizationProfileSelectionError> {
        let id = selected_profile_id(self, as_of)?;
        Ok(InitialUsdNormalizationProfileAt {
            profile: self,
            as_of,
            id,
        })
    }
}

impl<'de> Deserialize<'de> for InitialUsdNormalizationProfile {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = InitialUsdNormalizationProfileRepr::deserialize(deserializer)?;
        Self::try_new(
            repr.version,
            repr.entity_bindings,
            repr.metric_dispositions,
            repr.economic_times,
            repr.currency_resolutions,
            repr.collision_policies,
        )
        .map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct InitialUsdNormalizationProfileRepr {
    version: NormalizationProfileVersion,
    entity_bindings: EntityBindings,
    metric_dispositions: MetricDispositions,
    economic_times: EconomicTimes,
    currency_resolutions: CurrencyResolutions,
    collision_policies: PanelCollisionPolicies,
}

/// Why initial USD normalization profile data was invalid.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidUsdNormalizationProfile {
    #[error("USD normalization profile exceeds its {maximum}-byte retained policy capacity")]
    TooManyBytes { maximum: usize },
}

/// Why a cutoff-selected profile identity could not be produced.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum NormalizationProfileSelectionError {
    #[error("valid normalization policy could not be encoded into its selected identity")]
    IdentityEncoding,
}

/// Why a selected profile could not classify one source observation.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum NormalizationProfileDispositionError {
    #[error("vendor source observed at {observed_at} is unavailable at cutoff {as_of}")]
    SourceAfterCutoff {
        observed_at: KnowledgeTime,
        as_of: KnowledgeTime,
    },
    #[error(transparent)]
    Metric(#[from] MetricDispositionError),
}

/// Borrowed cutoff-selected capability for the initial USD-only profile.
#[derive(Clone, Copy)]
pub struct InitialUsdNormalizationProfileAt<'profile> {
    profile: &'profile InitialUsdNormalizationProfile,
    as_of: KnowledgeTime,
    id: NormalizationProfileId,
}

impl fmt::Debug for InitialUsdNormalizationProfileAt<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("InitialUsdNormalizationProfileAt")
            .field("version", &self.profile.version)
            .field("id", &self.id)
            .field("as_of", &self.as_of)
            .field("canonical_currency", &Currency::USD)
            .finish()
    }
}

impl<'profile> InitialUsdNormalizationProfileAt<'profile> {
    #[must_use]
    pub const fn version(self) -> &'profile NormalizationProfileVersion {
        &self.profile.version
    }

    #[must_use]
    pub const fn id(self) -> NormalizationProfileId {
        self.id
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }

    #[must_use]
    pub const fn canonical_currency(self) -> Currency {
        Currency::USD
    }

    pub(crate) fn collision_policy(
        self,
        coordinate: &NormalizedObservationCoordinate,
    ) -> Option<&'profile PanelCollisionPolicy> {
        self.profile.collision_policies.policy_for(coordinate)
    }

    /// Bind this selected profile to one exact source observation.
    ///
    /// # Errors
    /// Returns [`NormalizationProfileDispositionError`] when the observation
    /// was unavailable at the selected cutoff or metric policy cannot classify
    /// it.
    pub fn disposition_for<'observation>(
        self,
        observation: VendorStatementObservation<'observation>,
    ) -> Result<
        ProfileObservationDisposition<'profile, 'observation>,
        NormalizationProfileDispositionError,
    > {
        let observed_at = observation.statement().source().observed_at();
        if observed_at > self.as_of {
            return Err(NormalizationProfileDispositionError::SourceAfterCutoff {
                observed_at,
                as_of: self.as_of,
            });
        }
        match self
            .profile
            .metric_dispositions
            .disposition_for(observation)?
        {
            ObservationDisposition::Mapped(mapped) => Ok(ProfileObservationDisposition::Mapped(
                ProfileMappedObservation::new(self, mapped),
            )),
            ObservationDisposition::Excluded(excluded) => {
                Ok(ProfileObservationDisposition::Excluded(
                    ProfileExcludedObservation::new(self, excluded),
                ))
            }
        }
    }
}

fn selected_profile_id(
    profile: &InitialUsdNormalizationProfile,
    as_of: KnowledgeTime,
) -> Result<NormalizationProfileId, NormalizationProfileSelectionError> {
    let mut digest = Sha256::new();
    digest.update(b"chiaroscuro-initial-usd-profile-v2\0");
    hash_serialized(&mut digest, b"version", &profile.version)?;
    hash_serialized(&mut digest, b"canonical-currency", &Currency::USD)?;
    for entry in profile.metric_dispositions.entries() {
        hash_serialized(&mut digest, b"metric-disposition", entry)?;
    }
    for entry in profile.collision_policies.entries() {
        hash_serialized(&mut digest, b"panel-collision-policy", entry)?;
    }
    for stream in profile.entity_bindings.streams() {
        let EntityBindingSelection::Available(selected) = stream.latest_known_at(as_of) else {
            continue;
        };
        hash_serialized(&mut digest, b"entity-vendor", selected.vendor())?;
        hash_serialized(&mut digest, b"entity-key", selected.entity())?;
        hash_serialized(&mut digest, b"entity-binding-id", selected.id())?;
        hash_serialized(&mut digest, b"entity-revision", selected.revision())?;
    }
    for stream in profile.economic_times.streams() {
        let crate::EconomicTimeSelection::Available(selected) = stream.latest_known_at(as_of)
        else {
            continue;
        };
        hash_serialized(&mut digest, b"economic-coordinate", selected.coordinate())?;
        hash_serialized(&mut digest, b"economic-revision", selected.revision())?;
    }
    for stream in profile.currency_resolutions.streams() {
        let crate::CurrencyResolutionSelection::Available(selected) = stream.latest_known_at(as_of)
        else {
            continue;
        };
        hash_serialized(&mut digest, b"currency-coordinate", selected.coordinate())?;
        hash_serialized(&mut digest, b"currency-revision", selected.revision())?;
    }
    Ok(NormalizationProfileId(digest.finalize().into()))
}

fn hash_serialized<T: Serialize + ?Sized>(
    digest: &mut Sha256,
    tag: &[u8],
    value: &T,
) -> Result<(), NormalizationProfileSelectionError> {
    let mut counter = CountingWriter::default();
    serde_json::to_writer(&mut counter, value)
        .map_err(|_| NormalizationProfileSelectionError::IdentityEncoding)?;
    let tag_bytes = u64::try_from(tag.len())
        .map_err(|_| NormalizationProfileSelectionError::IdentityEncoding)?;
    digest.update(tag_bytes.to_be_bytes());
    digest.update(tag);
    digest.update(counter.bytes.to_be_bytes());
    serde_json::to_writer(DigestWriter(digest), value)
        .map_err(|_| NormalizationProfileSelectionError::IdentityEncoding)
}

#[derive(Default)]
struct CountingWriter {
    bytes: u64,
}

impl io::Write for CountingWriter {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        let buffer_bytes = u64::try_from(buffer.len())
            .map_err(|_| io::Error::other("serialized profile identity length overflow"))?;
        self.bytes = self
            .bytes
            .checked_add(buffer_bytes)
            .ok_or_else(|| io::Error::other("serialized profile identity length overflow"))?;
        Ok(buffer.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

struct DigestWriter<'digest>(&'digest mut Sha256);

impl io::Write for DigestWriter<'_> {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        self.0.update(buffer);
        Ok(buffer.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests;

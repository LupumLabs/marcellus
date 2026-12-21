use std::fmt;

use scuro::{Currency, FirmId, KnowledgeTime, NormalizationProfileId, VendorPeriodicity};
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::Binary64Scalar;
use crate::heads::{PeerHomogeneity, SixHeadFirmSnapshot};

/// Fixed slot count across all six encoder heads before mask pairing.
pub const LATENT_SIGNAL_SLOTS: usize = 25;

/// Fixed fused vector length (`2 * LATENT_SIGNAL_SLOTS`: value + mask per slot).
pub const FUSED_LATENT_DIM: usize = LATENT_SIGNAL_SLOTS * 2;

/// Content-derived SHA-256 digest of a [`LatentIntrinsicState`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct LatentStateDigest([u8; 32]);

impl LatentStateDigest {
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Display for LatentStateDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// One latent signal slot carrying a finite compressed value and an explicit
/// observation presence mask.
///
/// Absence never masquerades as an observed numeric zero: when `observed` is
/// `false`, `value` is canonical `+0.0` and the mask channel explicitly marks
/// the coordinate absent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LatentFeatureSlot {
    value: Binary64Scalar,
    observed: bool,
}

impl LatentFeatureSlot {
    pub(crate) fn from_optional_signal(raw: Option<Binary64Scalar>) -> Self {
        match raw.and_then(|scalar| Binary64Scalar::try_new(libm::asinh(scalar.get()))) {
            Some(compressed) => Self {
                value: compressed,
                observed: true,
            },
            None => Self {
                value: Binary64Scalar::ZERO,
                observed: false,
            },
        }
    }

    pub(crate) const fn from_optional_unit(raw: Option<Binary64Scalar>) -> Self {
        match raw {
            Some(scalar) => Self {
                value: scalar,
                observed: true,
            },
            None => Self {
                value: Binary64Scalar::ZERO,
                observed: false,
            },
        }
    }

    #[must_use]
    pub const fn value(self) -> Binary64Scalar {
        self.value
    }

    #[must_use]
    pub const fn is_observed(self) -> bool {
        self.observed
    }
}

/// Deterministic, cutoff-anchored latent intrinsic-value state `z` fused from
/// all six Graham and Dodd encoder heads.
///
/// Every coordinate is finite, platform-reproducible (using pinned `libm`
/// transforms), and paired with an explicit presence mask so sparse missingness
/// survives cleanly to downstream Burn modules or decoders.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatentIntrinsicState {
    firm: FirmId,
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    slots: [LatentFeatureSlot; LATENT_SIGNAL_SLOTS],
    fused: [Binary64Scalar; FUSED_LATENT_DIM],
    digest: LatentStateDigest,
}

impl LatentIntrinsicState {
    #[must_use]
    pub fn from_snapshot(snapshot: &SixHeadFirmSnapshot) -> Self {
        let structure = snapshot.structure();
        let flow = snapshot.flow();
        let near = snapshot.near_horizon();
        let cycle = snapshot.cycle();
        let cross = snapshot.cross_section();
        let regime = snapshot.regime();

        let homogeneity_code = match cross.peer_homogeneity() {
            PeerHomogeneity::Homogeneous => Some(Binary64Scalar::ONE),
            PeerHomogeneity::Intermediate => Binary64Scalar::try_new(0.5),
            PeerHomogeneity::Heterogeneous => Some(Binary64Scalar::ZERO),
            PeerHomogeneity::Unspecified => None,
        };
        let deficit_flag = flow.is_operating_deficit().map(|deficit| {
            if deficit {
                Binary64Scalar::ONE
            } else {
                Binary64Scalar::ZERO
            }
        });

        let near_horizon_cadence_code = if near.prior_period().is_some() {
            match near.cadence() {
                Some(VendorPeriodicity::Quarterly) => Some(Binary64Scalar::ONE),
                Some(VendorPeriodicity::Annual) => Some(Binary64Scalar::ZERO),
                None => None,
            }
        } else {
            None
        };

        let slots = [
            // Structure head (6 slots: 0..=5)
            LatentFeatureSlot::from_optional_signal(structure.current_ratio()),
            LatentFeatureSlot::from_optional_signal(structure.quick_ratio()),
            LatentFeatureSlot::from_optional_unit(
                structure.short_term_debt_to_current_liabilities(),
            ),
            LatentFeatureSlot::from_optional_signal(structure.total_debt_to_total_capital()),
            LatentFeatureSlot::from_optional_signal(structure.ncav_to_total_assets()),
            LatentFeatureSlot::from_optional_signal(structure.cash_asset_value_to_total_assets()),
            // Flow head (6 slots: 6..=11)
            LatentFeatureSlot::from_optional_signal(flow.operating_margin()),
            LatentFeatureSlot::from_optional_signal(flow.depreciation_to_net_ppe()),
            LatentFeatureSlot::from_optional_signal(flow.capex_to_depreciation()),
            LatentFeatureSlot::from_optional_unit(deficit_flag),
            LatentFeatureSlot::from_optional_signal(flow.senior_coverage_multiple()),
            LatentFeatureSlot::from_optional_signal(flow.senior_shortfall_to_capital()),
            // Near-horizon head (4 slots: 12..=15; slot 12 encodes quarterly=1.0 vs annual=0.0)
            LatentFeatureSlot::from_optional_unit(near_horizon_cadence_code),
            LatentFeatureSlot::from_optional_signal(near.revenue_growth()),
            LatentFeatureSlot::from_optional_signal(near.operating_margin_change()),
            LatentFeatureSlot::from_optional_signal(near.inventory_to_revenue_change()),
            // Cycle head (4 slots: 16..=19)
            LatentFeatureSlot::from_optional_unit(cycle.deficit_year_fraction()),
            LatentFeatureSlot::from_optional_signal(cycle.modal_stability_ratio()),
            LatentFeatureSlot::from_optional_signal(cycle.average_return_on_total_capital()),
            LatentFeatureSlot::from_optional_signal(
                cycle.incremental_return_on_reinvested_capital(),
            ),
            // Cross-section head (3 slots: 20..=22)
            LatentFeatureSlot::from_optional_unit(homogeneity_code),
            LatentFeatureSlot::from_optional_unit(cross.operating_margin_rank()),
            LatentFeatureSlot::from_optional_unit(cross.return_on_total_capital_rank()),
            // Regime head (2 slots: 23..=24)
            LatentFeatureSlot::from_optional_unit(Some(regime.canonical_metric_coverage())),
            LatentFeatureSlot::from_optional_signal(regime.mean_vendor_capture_age_days()),
        ];

        let mut fused = [Binary64Scalar::ZERO; FUSED_LATENT_DIM];
        for (index, slot) in slots.iter().enumerate() {
            fused[2 * index] = slot.value();
            fused[2 * index + 1] = if slot.is_observed() {
                Binary64Scalar::ONE
            } else {
                Binary64Scalar::ZERO
            };
        }

        let digest = compute_digest(
            snapshot.firm(),
            snapshot.cutoff(),
            snapshot.profile_id(),
            snapshot.currency(),
            &fused,
        );

        Self {
            firm: snapshot.firm().clone(),
            cutoff: snapshot.cutoff(),
            profile_id: snapshot.profile_id(),
            currency: snapshot.currency(),
            slots,
            fused,
            digest,
        }
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn profile_id(&self) -> NormalizationProfileId {
        self.profile_id
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn slots(&self) -> &[LatentFeatureSlot; LATENT_SIGNAL_SLOTS] {
        &self.slots
    }

    #[must_use]
    pub const fn fused_vector(&self) -> &[Binary64Scalar; FUSED_LATENT_DIM] {
        &self.fused
    }

    #[must_use]
    pub const fn digest(&self) -> LatentStateDigest {
        self.digest
    }

    #[must_use]
    pub fn observed_slot_count(&self) -> usize {
        self.slots.iter().filter(|slot| slot.is_observed()).count()
    }
}

fn compute_digest(
    firm: &FirmId,
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    fused: &[Binary64Scalar; FUSED_LATENT_DIM],
) -> LatentStateDigest {
    let mut hasher = Sha256::new();
    hasher.update(b"chiaroscuro.clero.latent_intrinsic_state.v1\0");
    let firm_bytes = firm.as_str().as_bytes();
    hasher.update((firm_bytes.len() as u64).to_le_bytes());
    hasher.update(firm_bytes);
    hasher.update(cutoff.as_unix_nanoseconds().to_le_bytes());
    let profile_bytes = profile_id.as_bytes();
    hasher.update((profile_bytes.len() as u64).to_le_bytes());
    hasher.update(profile_bytes);
    hasher.update(currency.as_str().as_bytes());
    for scalar in fused {
        hasher.update(scalar.to_bits().to_le_bytes());
    }
    let digest: [u8; 32] = hasher.finalize().into();
    LatentStateDigest(digest)
}

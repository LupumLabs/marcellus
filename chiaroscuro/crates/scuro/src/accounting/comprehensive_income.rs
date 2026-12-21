use serde::Serialize;

use crate::{Currency, EquityBridge, Money, MoneyError};

/// Roll-forward of Accumulated Other Comprehensive Income (AOCI) separating
/// newly arising period OCI from reclassification adjustments recycled into net
/// income (ASC 220 / IAS 1).
///
/// Sign convention:
/// - `oci_arising_in_period`: positive for unrealized gains recognized in OCI,
///   negative for unrealized losses.
/// - `reclassified_to_net_income`: positive when a previously accumulated AOCI
///   gain is recycled out of AOCI and into net income (reducing AOCI), and
///   negative when a previously accumulated AOCI loss is recycled into net
///   income (increasing AOCI).
///
/// Derived invariants:
/// - `net_other_comprehensive_income == oci_arising_in_period - reclassified_to_net_income`
/// - `ending_aoci == beginning_aoci + net_other_comprehensive_income`
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct AccumulatedOciRollForward {
    beginning_aoci: Money,
    oci_arising_in_period: Money,
    reclassified_to_net_income: Money,
    net_other_comprehensive_income: Money,
    ending_aoci: Money,
}

impl AccumulatedOciRollForward {
    /// Derive period net OCI and ending AOCI exactly.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if currencies differ or any exact sum or
    /// difference overflows or requires rounding.
    pub fn try_new(
        beginning_aoci: Money,
        oci_arising_in_period: Money,
        reclassified_to_net_income: Money,
    ) -> Result<Self, MoneyError> {
        let net_other_comprehensive_income =
            oci_arising_in_period.checked_sub(reclassified_to_net_income)?;
        let ending_aoci = beginning_aoci.checked_add(net_other_comprehensive_income)?;
        Ok(Self {
            beginning_aoci,
            oci_arising_in_period,
            reclassified_to_net_income,
            net_other_comprehensive_income,
            ending_aoci,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.beginning_aoci.currency()
    }

    #[must_use]
    pub const fn beginning_aoci(self) -> Money {
        self.beginning_aoci
    }

    #[must_use]
    pub const fn oci_arising_in_period(self) -> Money {
        self.oci_arising_in_period
    }

    #[must_use]
    pub const fn reclassified_to_net_income(self) -> Money {
        self.reclassified_to_net_income
    }

    #[must_use]
    pub const fn net_other_comprehensive_income(self) -> Money {
        self.net_other_comprehensive_income
    }

    #[must_use]
    pub const fn ending_aoci(self) -> Money {
        self.ending_aoci
    }
}

/// Comprehensive-income articulation pairing pre-reclassification net income
/// with [`AccumulatedOciRollForward`] so OCI reclassifications recycled into
/// net income can never be double-counted in total comprehensive income or
/// ending shareholders' equity.
///
/// Derived identities:
/// - `net_income == net_income_before_reclassifications + aoci_roll_forward.reclassified_to_net_income()`
/// - `comprehensive_income == net_income + aoci_roll_forward.net_other_comprehensive_income()`
/// - Equivalently, `comprehensive_income == net_income_before_reclassifications + aoci_roll_forward.oci_arising_in_period()`
///   (invariant to the magnitude or sign of `reclassified_to_net_income`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ComprehensiveIncomeBridge {
    net_income_before_reclassifications: Money,
    aoci_roll_forward: AccumulatedOciRollForward,
    net_income: Money,
    comprehensive_income: Money,
}

impl ComprehensiveIncomeBridge {
    /// Derive reported net income and total comprehensive income exactly
    /// without OCI reclassification double-counting.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if currencies differ or any exact sum is not
    /// representable.
    pub fn try_new(
        net_income_before_reclassifications: Money,
        aoci_roll_forward: AccumulatedOciRollForward,
    ) -> Result<Self, MoneyError> {
        let net_income = net_income_before_reclassifications
            .checked_add(aoci_roll_forward.reclassified_to_net_income())?;
        let comprehensive_income = Money::checked_sum(
            net_income,
            [aoci_roll_forward.net_other_comprehensive_income()],
        )?;
        Ok(Self {
            net_income_before_reclassifications,
            aoci_roll_forward,
            net_income,
            comprehensive_income,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.net_income.currency()
    }

    #[must_use]
    pub const fn net_income_before_reclassifications(self) -> Money {
        self.net_income_before_reclassifications
    }

    #[must_use]
    pub const fn aoci_roll_forward(self) -> AccumulatedOciRollForward {
        self.aoci_roll_forward
    }

    #[must_use]
    pub const fn net_income(self) -> Money {
        self.net_income
    }

    #[must_use]
    pub const fn net_other_comprehensive_income(self) -> Money {
        self.aoci_roll_forward.net_other_comprehensive_income()
    }

    #[must_use]
    pub const fn comprehensive_income(self) -> Money {
        self.comprehensive_income
    }

    /// Project this articulated comprehensive-income bridge into an
    /// [`EquityBridge`] without double-counting OCI reclassifications.
    ///
    /// `other_reclassifications` captures non-OCI equity reclassifications
    /// (for example between mezzanine/temporary equity and permanent equity).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if currencies differ or the exact ending equity
    /// is not representable.
    pub fn into_equity_bridge(
        self,
        beginning_equity: Money,
        owner_transactions: Money,
        other_reclassifications: Money,
        corrections: Money,
    ) -> Result<EquityBridge, MoneyError> {
        EquityBridge::try_new(
            beginning_equity,
            self.net_income,
            self.aoci_roll_forward.net_other_comprehensive_income(),
            owner_transactions,
            other_reclassifications,
            corrections,
        )
    }
}

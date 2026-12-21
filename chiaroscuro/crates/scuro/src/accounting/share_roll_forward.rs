use std::fmt;
use std::num::NonZeroU64;

use num_bigint::BigUint;
use num_integer::Integer as _;
use num_traits::{CheckedSub as _, Zero as _};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::accounting::dilution::{
    ExactDecimalError, decimal_scaled_biguint, exact_scaled_biguint_to_decimal,
    round_rational_biguint_to_decimal,
};
use crate::accounting::inclusive_period_days;
use crate::{
    BasicWeightedAverageShares, CivilDate, EconomicPeriod, FirmId, OutstandingShares,
    ShareQuantity, ShareQuantityArithmeticError,
};

/// Maximum UTF-8 byte length admitted for a [`ShareClassId`].
pub const MAX_SHARE_CLASS_ID_LEN: usize = 64;

/// Maximum corporate-action events admitted in one
/// [`CorporateActionShareRollForward`].
pub const MAX_SHARE_ROLL_FORWARD_EVENTS: usize = 64;

/// Bounded opaque identifier for one equity share class of an issuer (for
/// example `"common"`, `"class-a"`, or `"ordinary"`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct ShareClassId(String);

impl ShareClassId {
    /// Construct a validated [`ShareClassId`].
    ///
    /// # Errors
    /// Returns [`InvalidShareClassId`] if `raw` is empty, exceeds
    /// [`MAX_SHARE_CLASS_ID_LEN`] bytes, or contains characters outside ASCII
    /// alphanumerics and `._:-`.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidShareClassId> {
        let s = raw.into();
        if s.is_empty() {
            return Err(InvalidShareClassId::Empty);
        }
        if s.len() > MAX_SHARE_CLASS_ID_LEN {
            return Err(InvalidShareClassId::TooLong {
                limit: MAX_SHARE_CLASS_ID_LEN,
            });
        }
        if !s
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b':'))
        {
            return Err(InvalidShareClassId::InvalidCharacter);
        }
        Ok(Self(s))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for ShareClassId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for ShareClassId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = String::deserialize(deserializer)?;
        Self::try_new(raw).map_err(D::Error::custom)
    }
}

/// Why a [`ShareClassId`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidShareClassId {
    #[error("share class id must not be empty")]
    Empty,
    #[error("share class id exceeds the limit of {limit} bytes")]
    TooLong { limit: usize },
    #[error("share class id must contain only ASCII alphanumerics or ._:-")]
    InvalidCharacter,
}

/// Analytical share-identity coordinate binding a share series to one issuer
/// (`FirmId`) and one share class (`ShareClassId`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ShareCoordinate {
    firm: FirmId,
    share_class: ShareClassId,
}

impl ShareCoordinate {
    #[must_use]
    pub const fn new(firm: FirmId, share_class: ShareClassId) -> Self {
        Self { firm, share_class }
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn share_class(&self) -> &ShareClassId {
        &self.share_class
    }
}

/// Exact canonical reduced positive split factor (`numerator / denominator`).
///
/// A 2-for-1 forward split is `2 / 1`; a 3-for-2 stock dividend is `3 / 2`; a
/// 1-for-10 reverse split is `1 / 10`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct SplitRatio {
    numerator: NonZeroU64,
    denominator: NonZeroU64,
}

impl SplitRatio {
    /// Identity split factor (`1 / 1`).
    #[must_use]
    pub const fn identity() -> Self {
        Self {
            numerator: NonZeroU64::MIN,
            denominator: NonZeroU64::MIN,
        }
    }

    /// Construct a canonical reduced positive split ratio `numerator / denominator`.
    ///
    /// # Errors
    /// Returns [`InvalidSplitRatio::ZeroTerm`] if either term is zero.
    pub fn try_new(numerator: u64, denominator: u64) -> Result<Self, InvalidSplitRatio> {
        if numerator == 0 || denominator == 0 {
            return Err(InvalidSplitRatio::ZeroTerm);
        }
        let g = gcd_u64(numerator, denominator);
        let num = NonZeroU64::new(numerator / g).ok_or(InvalidSplitRatio::ZeroTerm)?;
        let den = NonZeroU64::new(denominator / g).ok_or(InvalidSplitRatio::ZeroTerm)?;
        Ok(Self {
            numerator: num,
            denominator: den,
        })
    }

    #[must_use]
    pub const fn numerator(self) -> NonZeroU64 {
        self.numerator
    }

    #[must_use]
    pub const fn denominator(self) -> NonZeroU64 {
        self.denominator
    }

    /// Exact reciprocal split ratio (`denominator / numerator`).
    #[must_use]
    pub const fn inverse(self) -> Self {
        Self {
            numerator: self.denominator,
            denominator: self.numerator,
        }
    }

    /// Compose two split ratios exactly (`self * other`) in reduced form.
    ///
    /// # Errors
    /// Returns [`InvalidSplitRatio::Overflow`] if the reduced product exceeds
    /// `u64::MAX`.
    pub fn checked_compose(self, other: Self) -> Result<Self, InvalidSplitRatio> {
        let num = u128::from(self.numerator.get()) * u128::from(other.numerator.get());
        let den = u128::from(self.denominator.get()) * u128::from(other.denominator.get());
        let g = gcd_u128(num, den);
        let red_num = u64::try_from(num / g).map_err(|_| InvalidSplitRatio::Overflow)?;
        let red_den = u64::try_from(den / g).map_err(|_| InvalidSplitRatio::Overflow)?;
        Self::try_new(red_num, red_den)
    }

    /// Apply this split factor to a [`ShareQuantity`] without rounding.
    ///
    /// # Errors
    /// Returns [`ShareQuantityArithmeticError::Inexact`] if the exact scaled
    /// share count is not representable as a finite base-10 `Decimal`, or
    /// [`ShareQuantityArithmeticError::Overflow`] if it exceeds `Decimal::MAX`.
    pub fn apply_exact(
        self,
        shares: ShareQuantity,
    ) -> Result<ShareQuantity, ShareQuantityArithmeticError> {
        let scaled = decimal_scaled_biguint(shares.amount()) * BigUint::from(self.numerator.get());
        let den = BigUint::from(self.denominator.get());
        let (quotient, remainder) = scaled.div_rem(&den);
        if !remainder.is_zero() {
            return Err(ShareQuantityArithmeticError::Inexact);
        }
        let decimal = exact_scaled_biguint_to_decimal(&quotient).map_err(|err| match err {
            ExactDecimalError::Overflow => ShareQuantityArithmeticError::Overflow,
            ExactDecimalError::Inexact => ShareQuantityArithmeticError::Inexact,
        })?;
        ShareQuantity::new(decimal).map_err(|_| ShareQuantityArithmeticError::Negative)
    }
}

impl<'de> Deserialize<'de> for SplitRatio {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawSplitRatio {
            numerator: u64,
            denominator: u64,
        }
        let raw = RawSplitRatio::deserialize(deserializer)?;
        Self::try_new(raw.numerator, raw.denominator).map_err(D::Error::custom)
    }
}

/// Why a [`SplitRatio`] could not be constructed or composed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSplitRatio {
    #[error("split ratio numerator and denominator must both be strictly positive")]
    ZeroTerm,
    #[error("composed split ratio exceeds u64 bounds")]
    Overflow,
}

const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// One chronological corporate-action or capital-share event affecting
/// outstanding share count within an [`EconomicPeriod`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CorporateActionEvent {
    /// Forward split, stock dividend, or reverse split applied to all then-outstanding shares.
    Split {
        effective_date: CivilDate,
        ratio: SplitRatio,
    },
    /// New share issuance (secondary offering, equity award vesting, conversion, or exercise).
    Issuance {
        effective_date: CivilDate,
        shares: ShareQuantity,
    },
    /// Share repurchase or retirement reducing outstanding shares.
    Repurchase {
        effective_date: CivilDate,
        shares: ShareQuantity,
    },
    /// Explicit retirement of fractional shares settled in cash (typically after a reverse split).
    FractionalShareCashOut {
        effective_date: CivilDate,
        retired_shares: ShareQuantity,
    },
}

impl CorporateActionEvent {
    #[must_use]
    pub const fn effective_date(self) -> CivilDate {
        match self {
            Self::Split { effective_date, .. }
            | Self::Issuance { effective_date, .. }
            | Self::Repurchase { effective_date, .. }
            | Self::FractionalShareCashOut { effective_date, .. } => effective_date,
        }
    }
}

/// Corporate-action-aware share stock roll-forward deriving ending outstanding
/// shares, cumulative split factor, split-adjusted period movements, and exact
/// ASC 260 / IAS 33 day-weighted basic average share numerators on an
/// ending-split basis.
///
/// Split events retroactively rescale pre-split opening shares and earlier
/// in-period issuances/repurchases so the split-adjusted conservation identity
/// `split_adjusted_beginning + total_split_adjusted_issuances -
/// total_split_adjusted_repurchases == ending_shares` holds identically.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CorporateActionShareRollForward {
    coordinate: ShareCoordinate,
    period: EconomicPeriod,
    beginning_shares: OutstandingShares,
    ending_shares: OutstandingShares,
    cumulative_split_factor: SplitRatio,
    split_adjusted_beginning_shares: OutstandingShares,
    total_split_adjusted_issuances: ShareQuantity,
    total_split_adjusted_repurchases: ShareQuantity,
    weighted_share_days_ending_basis: ShareQuantity,
    period_days: u32,
    events: Box<[CorporateActionEvent]>,
}

impl CorporateActionShareRollForward {
    /// Replay chronological corporate actions over `period` and derive exact
    /// ending shares and ending-split-basis weighted share-days.
    ///
    /// # Errors
    /// Returns [`InvalidShareRollForward`] if event count exceeds
    /// [`MAX_SHARE_ROLL_FORWARD_EVENTS`], any event lies outside `period`,
    /// events are out of chronological order, any issuance/repurchase/cash-out
    /// is zero, a split composition overflows, or exact share arithmetic
    /// overflows, requires rounding, or crosses zero.
    pub fn try_new(
        coordinate: ShareCoordinate,
        period: EconomicPeriod,
        beginning_shares: OutstandingShares,
        events: impl IntoIterator<Item = CorporateActionEvent>,
    ) -> Result<Self, InvalidShareRollForward> {
        let period_days_i64 = inclusive_period_days(period);
        let period_days =
            u32::try_from(period_days_i64).map_err(|_| InvalidShareRollForward::PeriodTooLong)?;
        let collected = collect_validated_events(period, events)?;

        // Replay exact chronological balance to enforce the zero floor and
        // exact representability at every corporate-action boundary.
        let mut running = beginning_shares.quantity();
        for &event in &collected {
            running = match event {
                CorporateActionEvent::Split { ratio, .. } => ratio.apply_exact(running)?,
                CorporateActionEvent::Issuance { shares, .. } => running.checked_add(shares)?,
                CorporateActionEvent::Repurchase { shares, .. }
                | CorporateActionEvent::FractionalShareCashOut {
                    retired_shares: shares,
                    ..
                } => running.checked_sub(shares)?,
            };
        }
        let ending_shares = OutstandingShares::new(running);

        // Compute suffix split factors (product of splits strictly after index i)
        // and cumulative period split factor.
        let (suffix_splits, cumulative_split_factor) = compute_suffix_splits(&collected)?;

        // Compute ending-split-basis opening stock, split-adjusted flows, and
        // ASC 260 / IAS 33 day-weighted share-days in exact rational BigUint
        // arithmetic so aggregation never depends on event grouping before
        // converting the exposed totals to Decimal.
        let split_adj_begin_qty =
            cumulative_split_factor.apply_exact(beginning_shares.quantity())?;
        let mut adj_issuances = ScaledRational::zero();
        let mut adj_repurchases = ScaledRational::zero();
        let mut weighted_days = ScaledRational::from_scaled(
            decimal_scaled_biguint(split_adj_begin_qty.amount()) * BigUint::from(period_days),
        );

        for (event, suffix_ratio) in collected.iter().zip(suffix_splits.iter().copied()) {
            let active_days_i64 = period.end().days_since(event.effective_date()) + 1;
            let active_days = u32::try_from(active_days_i64)
                .map_err(|_| InvalidShareRollForward::PeriodTooLong)?;
            match *event {
                CorporateActionEvent::Split { .. } => {}
                CorporateActionEvent::Issuance { shares, .. } => {
                    let adj = ScaledRational::from_scaled_mul_ratio(
                        decimal_scaled_biguint(shares.amount()),
                        suffix_ratio,
                    );
                    weighted_days = weighted_days.add(&adj.mul_u32(active_days));
                    adj_issuances = adj_issuances.add(&adj);
                }
                CorporateActionEvent::Repurchase { shares, .. }
                | CorporateActionEvent::FractionalShareCashOut {
                    retired_shares: shares,
                    ..
                } => {
                    let adj = ScaledRational::from_scaled_mul_ratio(
                        decimal_scaled_biguint(shares.amount()),
                        suffix_ratio,
                    );
                    let delta = adj.mul_u32(active_days);
                    weighted_days = weighted_days
                        .checked_sub(&delta)
                        .ok_or(ShareQuantityArithmeticError::Negative)?;
                    adj_repurchases = adj_repurchases.add(&adj);
                }
            }
        }

        let total_split_adjusted_issuances = adj_issuances.to_exact_share_quantity()?;
        let total_split_adjusted_repurchases = adj_repurchases.to_exact_share_quantity()?;
        let weighted_share_days_ending_basis = weighted_days.to_exact_share_quantity()?;

        Ok(Self {
            coordinate,
            period,
            beginning_shares,
            ending_shares,
            cumulative_split_factor,
            split_adjusted_beginning_shares: OutstandingShares::new(split_adj_begin_qty),
            total_split_adjusted_issuances,
            total_split_adjusted_repurchases,
            weighted_share_days_ending_basis,
            period_days,
            events: collected.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn coordinate(&self) -> &ShareCoordinate {
        &self.coordinate
    }

    #[must_use]
    pub const fn period(&self) -> EconomicPeriod {
        self.period
    }

    #[must_use]
    pub const fn beginning_shares(&self) -> OutstandingShares {
        self.beginning_shares
    }

    #[must_use]
    pub const fn ending_shares(&self) -> OutstandingShares {
        self.ending_shares
    }

    #[must_use]
    pub const fn cumulative_split_factor(&self) -> SplitRatio {
        self.cumulative_split_factor
    }

    #[must_use]
    pub const fn split_adjusted_beginning_shares(&self) -> OutstandingShares {
        self.split_adjusted_beginning_shares
    }

    #[must_use]
    pub const fn total_split_adjusted_issuances(&self) -> ShareQuantity {
        self.total_split_adjusted_issuances
    }

    #[must_use]
    pub const fn total_split_adjusted_repurchases(&self) -> ShareQuantity {
        self.total_split_adjusted_repurchases
    }

    /// Exact numerator (`weighted_share_days`) and denominator (`period_days`)
    /// of the ASC 260 / IAS 33 day-weighted basic average share count on an
    /// ending-split basis.
    #[must_use]
    pub const fn exact_basic_weighted_average_components(&self) -> (ShareQuantity, u32) {
        (self.weighted_share_days_ending_basis, self.period_days)
    }

    /// Derive the exact base-10 [`BasicWeightedAverageShares`] on an
    /// ending-split basis without rounding.
    ///
    /// # Errors
    /// Returns [`ShareQuantityArithmeticError::Inexact`] when
    /// `weighted_share_days / period_days` does not terminate in base-10, or
    /// [`ShareQuantityArithmeticError::Overflow`] on decimal overflow.
    pub fn basic_weighted_average_exact(
        &self,
    ) -> Result<BasicWeightedAverageShares, ShareQuantityArithmeticError> {
        let scaled = decimal_scaled_biguint(self.weighted_share_days_ending_basis.amount());
        let den = BigUint::from(self.period_days);
        let (quotient, remainder) = scaled.div_rem(&den);
        if !remainder.is_zero() {
            return Err(ShareQuantityArithmeticError::Inexact);
        }
        let qty = scaled_biguint_to_share_qty(&quotient)?;
        Ok(BasicWeightedAverageShares::new(qty))
    }

    /// Derive [`BasicWeightedAverageShares`] on an ending-split basis rounded
    /// via banker's midpoint-nearest-even rounding to `scale` decimal places
    /// (`scale <= 28`).
    ///
    /// # Errors
    /// Returns [`ShareQuantityArithmeticError::Overflow`] if `scale > 28` or
    /// the rounded value exceeds `Decimal::MAX`.
    pub fn basic_weighted_average_rounded(
        &self,
        scale: u32,
    ) -> Result<BasicWeightedAverageShares, ShareQuantityArithmeticError> {
        let num = BigUint::from(
            self.weighted_share_days_ending_basis
                .amount()
                .mantissa()
                .unsigned_abs(),
        );
        let den = BigUint::from(self.period_days)
            * BigUint::from(10_u8).pow(self.weighted_share_days_ending_basis.amount().scale());
        let dec =
            round_rational_biguint_to_decimal(&num, &den, scale).map_err(|err| match err {
                ExactDecimalError::Overflow => ShareQuantityArithmeticError::Overflow,
                ExactDecimalError::Inexact => ShareQuantityArithmeticError::Inexact,
            })?;
        let qty = ShareQuantity::new(dec).map_err(|_| ShareQuantityArithmeticError::Negative)?;
        Ok(BasicWeightedAverageShares::new(qty))
    }

    #[must_use]
    pub fn events(&self) -> &[CorporateActionEvent] {
        &self.events
    }
}

fn collect_validated_events(
    period: EconomicPeriod,
    events: impl IntoIterator<Item = CorporateActionEvent>,
) -> Result<Vec<CorporateActionEvent>, InvalidShareRollForward> {
    let mut collected = Vec::new();
    let mut prev_date: Option<CivilDate> = None;
    for event in events {
        if collected.len() >= MAX_SHARE_ROLL_FORWARD_EVENTS {
            return Err(InvalidShareRollForward::TooManyEvents {
                limit: MAX_SHARE_ROLL_FORWARD_EVENTS,
            });
        }
        let date = event.effective_date();
        if date < period.start() || date > period.end() {
            return Err(InvalidShareRollForward::EventOutsidePeriod {
                effective_date: date,
                period,
            });
        }
        if let Some(prev) = prev_date
            && date < prev
        {
            return Err(InvalidShareRollForward::OutOfOrderEvent {
                previous_date: prev,
                effective_date: date,
            });
        }
        match event {
            CorporateActionEvent::Issuance { shares, .. }
            | CorporateActionEvent::Repurchase { shares, .. }
            | CorporateActionEvent::FractionalShareCashOut {
                retired_shares: shares,
                ..
            } if shares.amount().is_zero() => {
                return Err(InvalidShareRollForward::ZeroEventShares);
            }
            _ => {}
        }
        prev_date = Some(date);
        collected.push(event);
    }
    Ok(collected)
}

fn compute_suffix_splits(
    events: &[CorporateActionEvent],
) -> Result<(Vec<SplitRatio>, SplitRatio), InvalidSplitRatio> {
    let mut suffix_splits = vec![SplitRatio::identity(); events.len()];
    let mut running_suffix = SplitRatio::identity();
    for (idx, event) in events.iter().enumerate().rev() {
        suffix_splits[idx] = running_suffix;
        if let CorporateActionEvent::Split { ratio, .. } = *event {
            running_suffix = running_suffix.checked_compose(ratio)?;
        }
    }
    Ok((suffix_splits, running_suffix))
}

/// Exact non-negative rational representing `num / (den * 10^28)` in reduced form.
struct ScaledRational {
    num: BigUint,
    den: BigUint,
}

impl ScaledRational {
    fn zero() -> Self {
        Self {
            num: BigUint::zero(),
            den: BigUint::from(1_u8),
        }
    }

    fn from_scaled(num: BigUint) -> Self {
        Self {
            num,
            den: BigUint::from(1_u8),
        }
    }

    fn from_scaled_mul_ratio(scaled: BigUint, ratio: SplitRatio) -> Self {
        Self::reduced(
            scaled * BigUint::from(ratio.numerator().get()),
            BigUint::from(ratio.denominator().get()),
        )
    }

    fn reduced(num: BigUint, den: BigUint) -> Self {
        if num.is_zero() {
            return Self::zero();
        }
        let g = num.gcd(&den);
        Self {
            num: num / &g,
            den: den / g,
        }
    }

    fn mul_u32(&self, factor: u32) -> Self {
        Self::reduced(&self.num * BigUint::from(factor), self.den.clone())
    }

    fn add(&self, other: &Self) -> Self {
        Self::reduced(
            &self.num * &other.den + &other.num * &self.den,
            &self.den * &other.den,
        )
    }

    fn checked_sub(&self, other: &Self) -> Option<Self> {
        let lhs = &self.num * &other.den;
        let rhs = &other.num * &self.den;
        let diff = lhs.checked_sub(&rhs)?;
        Some(Self::reduced(diff, &self.den * &other.den))
    }

    fn to_exact_share_quantity(&self) -> Result<ShareQuantity, ShareQuantityArithmeticError> {
        let (quotient, remainder) = self.num.div_rem(&self.den);
        if !remainder.is_zero() {
            return Err(ShareQuantityArithmeticError::Inexact);
        }
        scaled_biguint_to_share_qty(&quotient)
    }
}

fn scaled_biguint_to_share_qty(
    scaled: &BigUint,
) -> Result<ShareQuantity, ShareQuantityArithmeticError> {
    let dec = exact_scaled_biguint_to_decimal(scaled).map_err(|err| match err {
        ExactDecimalError::Overflow => ShareQuantityArithmeticError::Overflow,
        ExactDecimalError::Inexact => ShareQuantityArithmeticError::Inexact,
    })?;
    ShareQuantity::new(dec).map_err(|_| ShareQuantityArithmeticError::Negative)
}

/// Why a [`CorporateActionShareRollForward`] could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidShareRollForward {
    #[error("corporate-action events exceed the limit of {limit}")]
    TooManyEvents { limit: usize },
    #[error(
        "corporate-action event date {effective_date} falls outside period {}..={}",
        period.start(),
        period.end()
    )]
    EventOutsidePeriod {
        effective_date: CivilDate,
        period: EconomicPeriod,
    },
    #[error(
        "corporate-action events must be chronologically ordered: {effective_date} precedes {previous_date}"
    )]
    OutOfOrderEvent {
        previous_date: CivilDate,
        effective_date: CivilDate,
    },
    #[error(
        "issuance, repurchase, and fractional cash-out events require strictly positive shares"
    )]
    ZeroEventShares,
    #[error("economic period duration exceeds u32 day count bounds")]
    PeriodTooLong,
    #[error(transparent)]
    SplitRatio(#[from] InvalidSplitRatio),
    #[error(transparent)]
    Shares(#[from] ShareQuantityArithmeticError),
}

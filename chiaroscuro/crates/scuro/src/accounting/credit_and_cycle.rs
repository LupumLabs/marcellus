use std::borrow::Cow;
use std::collections::BTreeSet;
use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use serde::de::{Error as _, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use crate::{CivilDate, Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum UTF-8 byte length admitted for a [`DebtTrancheLabel`].
pub const MAX_DEBT_TRANCHE_LABEL_LEN: usize = 64;

/// Maximum debt tranches admitted in one [`DebtMaturityLadder`].
pub const MAX_DEBT_TRANCHES: usize = 64;

/// Maximum refinancing horizon in calendar days admitted in one
/// [`RefinancingRateRegime`] (10 years).
pub const MAX_REFINANCING_HORIZON_DAYS: u32 = 3_650;

/// Maximum inclusive period length in calendar days admitted in one
/// [`WorkingCapitalCycle`].
pub const MAX_WORKING_CAPITAL_CYCLE_DAYS: u16 = 730;

const DAYS_PER_MATURITY_YEAR: i64 = 365;
const THREE_YEAR_DAYS: i64 = 3 * DAYS_PER_MATURITY_YEAR;
const FIVE_YEAR_DAYS: i64 = 5 * DAYS_PER_MATURITY_YEAR;

/// Bounded identifier for one debt instrument tranche in a
/// [`DebtMaturityLadder`] (for example `"2028 Senior Notes"` or
/// `"Term Loan B"`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct DebtTrancheLabel(Box<str>);

impl DebtTrancheLabel {
    /// Validate a non-empty printable ASCII tranche label up to
    /// [`MAX_DEBT_TRANCHE_LABEL_LEN`] bytes without leading or trailing spaces.
    ///
    /// # Errors
    /// Returns [`InvalidDebtTrancheLabel`] when empty, oversized, or containing
    /// disallowed bytes.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidDebtTrancheLabel> {
        let s = raw.into();
        if s.is_empty() {
            return Err(InvalidDebtTrancheLabel::Empty);
        }
        if s.len() > MAX_DEBT_TRANCHE_LABEL_LEN {
            return Err(InvalidDebtTrancheLabel::TooLong {
                limit: MAX_DEBT_TRANCHE_LABEL_LEN,
            });
        }
        if s.trim().len() != s.len() || !s.bytes().all(|b| (0x20..=0x7e).contains(&b)) {
            return Err(InvalidDebtTrancheLabel::InvalidCharacter);
        }
        Ok(Self(s.into_boxed_str()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for DebtTrancheLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for DebtTrancheLabel {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = Cow::<'de, str>::deserialize(deserializer)?;
        if raw.len() > MAX_DEBT_TRANCHE_LABEL_LEN {
            return Err(D::Error::custom(InvalidDebtTrancheLabel::TooLong {
                limit: MAX_DEBT_TRANCHE_LABEL_LEN,
            }));
        }
        Self::try_new(raw.into_owned()).map_err(D::Error::custom)
    }
}

/// Why a [`DebtTrancheLabel`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDebtTrancheLabel {
    #[error("debt tranche label must not be empty")]
    Empty,
    #[error("debt tranche label exceeds the limit of {limit} bytes")]
    TooLong { limit: usize },
    #[error("debt tranche label must be printable ASCII without leading or trailing spaces")]
    InvalidCharacter,
}

/// Priority rank of a debt tranche in the capital structure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DebtSeniority {
    Secured,
    SeniorUnsecured,
    Subordinated,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DebtRateKind {
    Fixed {
        coupon_rate: Decimal,
    },
    Floating {
        spread: Decimal,
        floor_rate: Decimal,
    },
}

/// Validated interest-rate structure for a [`DebtTranche`].
///
/// Fixed tranches lock in a non-negative `coupon_rate` until maturity; floating
/// tranches reprice immediately with `max(floor_rate, benchmark_rate + spread)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DebtRateType(DebtRateKind);

impl DebtRateType {
    /// Construct a validated fixed-rate coupon specification (`coupon_rate >= 0`).
    ///
    /// # Errors
    /// Returns [`InvalidDebtTranche::NegativeCouponRate`] if `coupon_rate < 0`.
    pub fn try_fixed(coupon_rate: Decimal) -> Result<Self, InvalidDebtTranche> {
        if coupon_rate < Decimal::ZERO {
            return Err(InvalidDebtTranche::NegativeCouponRate);
        }
        Ok(Self(DebtRateKind::Fixed {
            coupon_rate: coupon_rate.normalize(),
        }))
    }

    /// Construct a validated floating-rate specification (`spread >= 0`,
    /// `floor_rate >= 0`).
    ///
    /// # Errors
    /// Returns [`InvalidDebtTranche`] if `spread < 0` or `floor_rate < 0`.
    pub fn try_floating(spread: Decimal, floor_rate: Decimal) -> Result<Self, InvalidDebtTranche> {
        if spread < Decimal::ZERO {
            return Err(InvalidDebtTranche::NegativeSpread);
        }
        if floor_rate < Decimal::ZERO {
            return Err(InvalidDebtTranche::NegativeFloorRate);
        }
        Ok(Self(DebtRateKind::Floating {
            spread: spread.normalize(),
            floor_rate: floor_rate.normalize(),
        }))
    }

    #[must_use]
    pub const fn is_fixed(self) -> bool {
        matches!(self.0, DebtRateKind::Fixed { .. })
    }

    #[must_use]
    pub const fn is_floating(self) -> bool {
        matches!(self.0, DebtRateKind::Floating { .. })
    }

    /// Return the fixed coupon rate when this tranche is fixed-rate.
    #[must_use]
    pub const fn fixed_coupon_rate(self) -> Option<Decimal> {
        match self.0 {
            DebtRateKind::Fixed { coupon_rate } => Some(coupon_rate),
            DebtRateKind::Floating { .. } => None,
        }
    }

    /// Return `(spread, floor_rate)` when this tranche is floating-rate.
    #[must_use]
    pub const fn floating_terms(self) -> Option<(Decimal, Decimal)> {
        match self.0 {
            DebtRateKind::Fixed { .. } => None,
            DebtRateKind::Floating { spread, floor_rate } => Some((spread, floor_rate)),
        }
    }

    fn effective_rate_rational(self, benchmark_rate: &ExactRational) -> ExactRational {
        match self.0 {
            DebtRateKind::Fixed { coupon_rate } => ExactRational::from_decimal(coupon_rate),
            DebtRateKind::Floating { spread, floor_rate } => {
                let candidate = benchmark_rate.add(&ExactRational::from_decimal(spread));
                let floor = ExactRational::from_decimal(floor_rate);
                if candidate > floor { candidate } else { floor }
            }
        }
    }
}

impl Serialize for DebtRateType {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        #[derive(Serialize)]
        #[serde(tag = "kind", rename_all = "snake_case")]
        enum WireRate {
            Fixed {
                #[serde(with = "rust_decimal::serde::str")]
                coupon_rate: Decimal,
            },
            Floating {
                #[serde(with = "rust_decimal::serde::str")]
                spread: Decimal,
                #[serde(with = "rust_decimal::serde::str")]
                floor_rate: Decimal,
            },
        }
        let wire = match self.0 {
            DebtRateKind::Fixed { coupon_rate } => WireRate::Fixed { coupon_rate },
            DebtRateKind::Floating { spread, floor_rate } => {
                WireRate::Floating { spread, floor_rate }
            }
        };
        wire.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for DebtRateType {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(field_identifier, rename_all = "snake_case")]
        enum Field {
            Kind,
            CouponRate,
            Spread,
            FloorRate,
        }

        #[derive(Deserialize)]
        #[serde(rename_all = "snake_case")]
        enum RateKindTag {
            Fixed,
            Floating,
        }

        struct ExactDecimalValue(Decimal);

        impl<'de> Deserialize<'de> for ExactDecimalValue {
            fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
            where
                D: Deserializer<'de>,
            {
                deserialize_exact_decimal(deserializer).map(Self)
            }
        }

        struct RateVisitor;

        impl<'de> Visitor<'de> for RateVisitor {
            type Value = DebtRateType;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a debt rate object with kind `fixed` or `floating`")
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: MapAccess<'de>,
            {
                let mut kind: Option<RateKindTag> = None;
                let mut coupon_rate: Option<Decimal> = None;
                let mut spread: Option<Decimal> = None;
                let mut floor_rate: Option<Decimal> = None;

                while let Some(field) = map.next_key::<Field>()? {
                    match field {
                        Field::Kind => {
                            if kind.is_some() {
                                return Err(A::Error::duplicate_field("kind"));
                            }
                            kind = Some(map.next_value()?);
                        }
                        Field::CouponRate => {
                            if coupon_rate.is_some() {
                                return Err(A::Error::duplicate_field("coupon_rate"));
                            }
                            coupon_rate = Some(map.next_value::<ExactDecimalValue>()?.0);
                        }
                        Field::Spread => {
                            if spread.is_some() {
                                return Err(A::Error::duplicate_field("spread"));
                            }
                            spread = Some(map.next_value::<ExactDecimalValue>()?.0);
                        }
                        Field::FloorRate => {
                            if floor_rate.is_some() {
                                return Err(A::Error::duplicate_field("floor_rate"));
                            }
                            floor_rate = Some(map.next_value::<ExactDecimalValue>()?.0);
                        }
                    }
                }

                match kind.ok_or_else(|| A::Error::missing_field("kind"))? {
                    RateKindTag::Fixed => {
                        if spread.is_some() {
                            return Err(A::Error::custom(
                                "field `spread` is not allowed for fixed debt rate",
                            ));
                        }
                        if floor_rate.is_some() {
                            return Err(A::Error::custom(
                                "field `floor_rate` is not allowed for fixed debt rate",
                            ));
                        }
                        let coupon =
                            coupon_rate.ok_or_else(|| A::Error::missing_field("coupon_rate"))?;
                        DebtRateType::try_fixed(coupon).map_err(A::Error::custom)
                    }
                    RateKindTag::Floating => {
                        if coupon_rate.is_some() {
                            return Err(A::Error::custom(
                                "field `coupon_rate` is not allowed for floating debt rate",
                            ));
                        }
                        let spread = spread.ok_or_else(|| A::Error::missing_field("spread"))?;
                        let floor =
                            floor_rate.ok_or_else(|| A::Error::missing_field("floor_rate"))?;
                        DebtRateType::try_floating(spread, floor).map_err(A::Error::custom)
                    }
                }
            }
        }

        deserializer.deserialize_struct(
            "DebtRateType",
            &["kind", "coupon_rate", "spread", "floor_rate"],
            RateVisitor,
        )
    }
}

/// Why a [`DebtTranche`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDebtTranche {
    #[error("debt tranche principal must be strictly positive")]
    ZeroPrincipal,
    #[error("fixed debt coupon rate must not be negative")]
    NegativeCouponRate,
    #[error("floating debt spread must not be negative")]
    NegativeSpread,
    #[error("floating debt floor rate must not be negative")]
    NegativeFloorRate,
}

/// One validated debt instrument tranche in a [`DebtMaturityLadder`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DebtTranche {
    label: DebtTrancheLabel,
    principal: NonNegativeMoney,
    maturity_date: CivilDate,
    seniority: DebtSeniority,
    rate_type: DebtRateType,
}

impl DebtTranche {
    /// Construct a validated debt tranche with strictly positive principal.
    ///
    /// # Errors
    /// Returns [`InvalidDebtTranche::ZeroPrincipal`] if `principal == 0`.
    pub fn try_new(
        label: DebtTrancheLabel,
        principal: NonNegativeMoney,
        maturity_date: CivilDate,
        seniority: DebtSeniority,
        rate_type: DebtRateType,
    ) -> Result<Self, InvalidDebtTranche> {
        if principal.amount().is_zero() {
            return Err(InvalidDebtTranche::ZeroPrincipal);
        }
        Ok(Self {
            label,
            principal,
            maturity_date,
            seniority,
            rate_type,
        })
    }

    #[must_use]
    pub fn label(&self) -> &DebtTrancheLabel {
        &self.label
    }

    #[must_use]
    pub const fn principal(&self) -> NonNegativeMoney {
        self.principal
    }

    #[must_use]
    pub const fn maturity_date(&self) -> CivilDate {
        self.maturity_date
    }

    #[must_use]
    pub const fn seniority(&self) -> DebtSeniority {
        self.seniority
    }

    #[must_use]
    pub const fn rate_type(&self) -> DebtRateType {
        self.rate_type
    }
}

impl<'de> Deserialize<'de> for DebtTranche {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawTranche {
            label: DebtTrancheLabel,
            #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
            principal: NonNegativeMoney,
            maturity_date: CivilDate,
            seniority: DebtSeniority,
            rate_type: DebtRateType,
        }
        let raw = RawTranche::deserialize(deserializer)?;
        Self::try_new(
            raw.label,
            raw.principal,
            raw.maturity_date,
            raw.seniority,
            raw.rate_type,
        )
        .map_err(D::Error::custom)
    }
}

/// Why a [`DebtMaturityLadder`] was rejected.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDebtMaturityLadder {
    #[error("debt maturity ladder exceeds maximum of {limit} tranches")]
    TooManyTranches { limit: usize },
    #[error("duplicate debt tranche label `{label}` in maturity ladder")]
    DuplicateLabel { label: DebtTrancheLabel },
    #[error(transparent)]
    Money(#[from] MoneyError),
}

/// Validated debt maturity wall and seniority/rate-type schedule as of a single
/// civil date.
///
/// Partitions total principal across five disjoint maturity buckets
/// (`past_due`, `<= 1y`, `1y..=3y`, `3y..=5y`, `> 5y`), three seniority tiers
/// (`secured`, `senior_unsecured`, `subordinated`), and fixed vs. floating rate
/// structures. An empty tranche list is valid and represents a debt-free firm.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DebtMaturityLadder {
    as_of: CivilDate,
    currency: Currency,
    tranches: Vec<DebtTranche>,
    total_principal: NonNegativeMoney,
    past_due_principal: NonNegativeMoney,
    maturing_within_1y_principal: NonNegativeMoney,
    maturing_1y_to_3y_principal: NonNegativeMoney,
    maturing_3y_to_5y_principal: NonNegativeMoney,
    maturing_beyond_5y_principal: NonNegativeMoney,
    secured_principal: NonNegativeMoney,
    senior_unsecured_principal: NonNegativeMoney,
    subordinated_principal: NonNegativeMoney,
    fixed_rate_principal: NonNegativeMoney,
    floating_rate_principal: NonNegativeMoney,
    weighted_average_years_to_maturity: Option<Decimal>,
    secured_share: Option<Decimal>,
    floating_rate_share: Option<Decimal>,
    due_within_1y_share: Option<Decimal>,
    due_within_3y_share: Option<Decimal>,
}

struct LadderTotals {
    total: NonNegativeMoney,
    past_due: NonNegativeMoney,
    within_1y: NonNegativeMoney,
    one_to_three: NonNegativeMoney,
    three_to_five: NonNegativeMoney,
    beyond_5y: NonNegativeMoney,
    secured: NonNegativeMoney,
    senior_unsecured: NonNegativeMoney,
    subordinated: NonNegativeMoney,
    fixed: NonNegativeMoney,
    floating: NonNegativeMoney,
    total_rat: ExactRational,
    secured_rat: ExactRational,
    floating_rat: ExactRational,
    due_1y_rat: ExactRational,
    due_3y_rat: ExactRational,
    weighted_days_rat: ExactRational,
}

impl DebtMaturityLadder {
    /// Validate single-currency tranche coherence, unique tranche labels, and
    /// bounded tranche count, then derive maturity, seniority, and rate splits.
    ///
    /// # Errors
    /// Returns [`InvalidDebtMaturityLadder`] if the tranche count exceeds
    /// [`MAX_DEBT_TRANCHES`], labels duplicate, currencies mismatch, or
    /// monetary totals overflow.
    pub fn try_new(
        as_of: CivilDate,
        currency: Currency,
        mut tranches: Vec<DebtTranche>,
    ) -> Result<Self, InvalidDebtMaturityLadder> {
        if tranches.len() > MAX_DEBT_TRANCHES {
            return Err(InvalidDebtMaturityLadder::TooManyTranches {
                limit: MAX_DEBT_TRANCHES,
            });
        }
        let mut seen_labels = BTreeSet::new();
        for tranche in &tranches {
            if !seen_labels.insert(tranche.label.clone()) {
                return Err(InvalidDebtMaturityLadder::DuplicateLabel {
                    label: tranche.label.clone(),
                });
            }
        }
        tranches.sort_by(|a, b| {
            a.maturity_date
                .cmp(&b.maturity_date)
                .then_with(|| a.label.cmp(&b.label))
        });

        let totals = accumulate_ladder_totals(as_of, currency, &tranches)?;
        let (wam_years, secured_share, floating_share, due_1y_share, due_3y_share) =
            compute_ladder_ratios(currency, &totals)?;

        Ok(Self {
            as_of,
            currency,
            tranches,
            total_principal: totals.total,
            past_due_principal: totals.past_due,
            maturing_within_1y_principal: totals.within_1y,
            maturing_1y_to_3y_principal: totals.one_to_three,
            maturing_3y_to_5y_principal: totals.three_to_five,
            maturing_beyond_5y_principal: totals.beyond_5y,
            secured_principal: totals.secured,
            senior_unsecured_principal: totals.senior_unsecured,
            subordinated_principal: totals.subordinated,
            fixed_rate_principal: totals.fixed,
            floating_rate_principal: totals.floating,
            weighted_average_years_to_maturity: wam_years,
            secured_share,
            floating_rate_share: floating_share,
            due_within_1y_share: due_1y_share,
            due_within_3y_share: due_3y_share,
        })
    }

    #[must_use]
    pub const fn as_of(&self) -> CivilDate {
        self.as_of
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn tranches(&self) -> &[DebtTranche] {
        &self.tranches
    }

    #[must_use]
    pub const fn total_principal(&self) -> NonNegativeMoney {
        self.total_principal
    }

    #[must_use]
    pub const fn past_due_principal(&self) -> NonNegativeMoney {
        self.past_due_principal
    }

    #[must_use]
    pub const fn maturing_within_1y_principal(&self) -> NonNegativeMoney {
        self.maturing_within_1y_principal
    }

    #[must_use]
    pub const fn maturing_1y_to_3y_principal(&self) -> NonNegativeMoney {
        self.maturing_1y_to_3y_principal
    }

    #[must_use]
    pub const fn maturing_3y_to_5y_principal(&self) -> NonNegativeMoney {
        self.maturing_3y_to_5y_principal
    }

    #[must_use]
    pub const fn maturing_beyond_5y_principal(&self) -> NonNegativeMoney {
        self.maturing_beyond_5y_principal
    }

    /// Principal already past due or maturing within 365 calendar days of
    /// `as_of`.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if the exact sum overflows or cannot be
    /// represented without rounding.
    pub fn due_within_1y_including_past_due(&self) -> Result<NonNegativeMoney, MoneyError> {
        let sum = Money::checked_sum(
            self.past_due_principal.money(),
            [self.maturing_within_1y_principal.money()],
        )?;
        Ok(NonNegativeMoney::try_from(sum)
            .unwrap_or_else(|_| NonNegativeMoney::zero(self.currency)))
    }

    /// Principal already past due or maturing within 1,095 calendar days (3
    /// years) of `as_of`.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if the exact sum overflows or cannot be
    /// represented without rounding.
    pub fn due_within_3y_including_past_due(&self) -> Result<NonNegativeMoney, MoneyError> {
        let sum = Money::checked_sum(
            self.past_due_principal.money(),
            [
                self.maturing_within_1y_principal.money(),
                self.maturing_1y_to_3y_principal.money(),
            ],
        )?;
        Ok(NonNegativeMoney::try_from(sum)
            .unwrap_or_else(|_| NonNegativeMoney::zero(self.currency)))
    }

    #[must_use]
    pub const fn secured_principal(&self) -> NonNegativeMoney {
        self.secured_principal
    }

    #[must_use]
    pub const fn senior_unsecured_principal(&self) -> NonNegativeMoney {
        self.senior_unsecured_principal
    }

    #[must_use]
    pub const fn subordinated_principal(&self) -> NonNegativeMoney {
        self.subordinated_principal
    }

    #[must_use]
    pub const fn fixed_rate_principal(&self) -> NonNegativeMoney {
        self.fixed_rate_principal
    }

    #[must_use]
    pub const fn floating_rate_principal(&self) -> NonNegativeMoney {
        self.floating_rate_principal
    }

    /// Principal-weighted average remaining years to maturity (365-day year,
    /// past-due tranches clamped at 0 remaining days), or `None` when debt-free.
    #[must_use]
    pub const fn weighted_average_years_to_maturity(&self) -> Option<Decimal> {
        self.weighted_average_years_to_maturity
    }

    #[must_use]
    pub const fn secured_share(&self) -> Option<Decimal> {
        self.secured_share
    }

    #[must_use]
    pub const fn floating_rate_share(&self) -> Option<Decimal> {
        self.floating_rate_share
    }

    /// Share of total principal already past due or maturing within 365 days.
    #[must_use]
    pub const fn due_within_1y_share(&self) -> Option<Decimal> {
        self.due_within_1y_share
    }

    /// Share of total principal already past due or maturing within 3 years.
    #[must_use]
    pub const fn due_within_3y_share(&self) -> Option<Decimal> {
        self.due_within_3y_share
    }

    #[must_use]
    pub fn has_past_due_debt(&self) -> bool {
        !self.past_due_principal.amount().is_zero()
    }
}

fn accumulate_ladder_totals(
    as_of: CivilDate,
    currency: Currency,
    tranches: &[DebtTranche],
) -> Result<LadderTotals, MoneyError> {
    let mut total_rat = ExactRational::zero();
    let mut past_due_rat = ExactRational::zero();
    let mut within_1y_rat = ExactRational::zero();
    let mut one_to_three_rat = ExactRational::zero();
    let mut three_to_five_rat = ExactRational::zero();
    let mut beyond_5y_rat = ExactRational::zero();
    let mut secured_rat = ExactRational::zero();
    let mut senior_unsecured_rat = ExactRational::zero();
    let mut subordinated_rat = ExactRational::zero();
    let mut fixed_rat = ExactRational::zero();
    let mut floating_rat = ExactRational::zero();
    let mut weighted_days_rat = ExactRational::zero();

    let reference = Money::zero(currency);
    for tranche in tranches {
        let _ = tranche.principal.money().checked_cmp(reference)?;
        let p_rat = ExactRational::from_decimal(tranche.principal.amount());
        total_rat = total_rat.add(&p_rat);

        let days = tranche.maturity_date.days_since(as_of);
        if days < 0 {
            past_due_rat = past_due_rat.add(&p_rat);
        } else if days <= DAYS_PER_MATURITY_YEAR {
            within_1y_rat = within_1y_rat.add(&p_rat);
        } else if days <= THREE_YEAR_DAYS {
            one_to_three_rat = one_to_three_rat.add(&p_rat);
        } else if days <= FIVE_YEAR_DAYS {
            three_to_five_rat = three_to_five_rat.add(&p_rat);
        } else {
            beyond_5y_rat = beyond_5y_rat.add(&p_rat);
        }

        let clamped_days = days.max(0);
        let term = p_rat.mul(&ExactRational::new_reduced(
            BigInt::from(clamped_days),
            BigInt::from(1u8),
        ));
        weighted_days_rat = weighted_days_rat.add(&term);

        match tranche.seniority {
            DebtSeniority::Secured => secured_rat = secured_rat.add(&p_rat),
            DebtSeniority::SeniorUnsecured => {
                senior_unsecured_rat = senior_unsecured_rat.add(&p_rat);
            }
            DebtSeniority::Subordinated => subordinated_rat = subordinated_rat.add(&p_rat),
        }
        if tranche.rate_type.is_fixed() {
            fixed_rat = fixed_rat.add(&p_rat);
        } else {
            floating_rat = floating_rat.add(&p_rat);
        }
    }

    let due_1y_rat = past_due_rat.add(&within_1y_rat);
    let due_3y_rat = due_1y_rat.add(&one_to_three_rat);

    Ok(LadderTotals {
        total: exact_rational_to_non_negative(&total_rat, currency)?,
        past_due: exact_rational_to_non_negative(&past_due_rat, currency)?,
        within_1y: exact_rational_to_non_negative(&within_1y_rat, currency)?,
        one_to_three: exact_rational_to_non_negative(&one_to_three_rat, currency)?,
        three_to_five: exact_rational_to_non_negative(&three_to_five_rat, currency)?,
        beyond_5y: exact_rational_to_non_negative(&beyond_5y_rat, currency)?,
        secured: exact_rational_to_non_negative(&secured_rat, currency)?,
        senior_unsecured: exact_rational_to_non_negative(&senior_unsecured_rat, currency)?,
        subordinated: exact_rational_to_non_negative(&subordinated_rat, currency)?,
        fixed: exact_rational_to_non_negative(&fixed_rat, currency)?,
        floating: exact_rational_to_non_negative(&floating_rat, currency)?,
        total_rat,
        secured_rat,
        floating_rat,
        due_1y_rat,
        due_3y_rat,
        weighted_days_rat,
    })
}

#[allow(clippy::type_complexity)]
fn compute_ladder_ratios(
    currency: Currency,
    totals: &LadderTotals,
) -> Result<
    (
        Option<Decimal>,
        Option<Decimal>,
        Option<Decimal>,
        Option<Decimal>,
        Option<Decimal>,
    ),
    MoneyError,
> {
    if !totals.total_rat.is_positive() {
        return Ok((None, None, None, None, None));
    }
    let denom_days = totals.total_rat.mul(&ExactRational::new_reduced(
        BigInt::from(DAYS_PER_MATURITY_YEAR),
        BigInt::from(1u8),
    ));
    let wam = totals
        .weighted_days_rat
        .div(&denom_days)
        .and_then(|r| r.to_rounded_decimal())
        .ok_or(MoneyError::Overflow { currency })?;

    let share_of = |part: &ExactRational| -> Result<Decimal, MoneyError> {
        part.div(&totals.total_rat)
            .and_then(|r| r.to_rounded_decimal())
            .ok_or(MoneyError::Overflow { currency })
    };
    Ok((
        Some(wam),
        Some(share_of(&totals.secured_rat)?),
        Some(share_of(&totals.floating_rat)?),
        Some(share_of(&totals.due_1y_rat)?),
        Some(share_of(&totals.due_3y_rat)?),
    ))
}

impl Serialize for DebtMaturityLadder {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        #[derive(Serialize)]
        struct WireLadder<'a> {
            as_of: CivilDate,
            currency: Currency,
            tranches: &'a [DebtTranche],
        }
        WireLadder {
            as_of: self.as_of,
            currency: self.currency,
            tranches: &self.tranches,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for DebtMaturityLadder {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawLadder {
            as_of: CivilDate,
            currency: Currency,
            #[serde(deserialize_with = "deserialize_bounded_tranches")]
            tranches: Vec<DebtTranche>,
        }
        let raw = RawLadder::deserialize(deserializer)?;
        Self::try_new(raw.as_of, raw.currency, raw.tranches).map_err(D::Error::custom)
    }
}

fn deserialize_bounded_tranches<'de, D>(deserializer: D) -> Result<Vec<DebtTranche>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedVisitor;
    impl<'de> Visitor<'de> for BoundedVisitor {
        type Value = Vec<DebtTranche>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "a sequence of at most {MAX_DEBT_TRANCHES} debt tranches")
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut out = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(MAX_DEBT_TRANCHES));
            while let Some(item) = seq.next_element()? {
                if out.len() >= MAX_DEBT_TRANCHES {
                    return Err(A::Error::custom(
                        InvalidDebtMaturityLadder::TooManyTranches {
                            limit: MAX_DEBT_TRANCHES,
                        },
                    ));
                }
                out.push(item);
            }
            Ok(out)
        }
    }
    deserializer.deserialize_seq(BoundedVisitor)
}

/// Explicit caller-supplied rate and refinancing spread regime for assessing a
/// [`DebtMaturityLadder`]'s refinancing wall.
///
/// Zero ambient defaults: callers specify the benchmark rate (which may be
/// negative under negative-rate policy regimes), the non-negative corporate
/// refinancing spread, and the refinancing horizon in calendar days.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct RefinancingRateRegime {
    #[serde(with = "rust_decimal::serde::str")]
    benchmark_rate: Decimal,
    #[serde(with = "rust_decimal::serde::str")]
    refinancing_spread: Decimal,
    refinancing_horizon_days: u32,
}

impl RefinancingRateRegime {
    /// Construct a validated refinancing rate regime.
    ///
    /// # Errors
    /// Returns [`InvalidRefinancingAssessment`] if `refinancing_spread < 0`,
    /// `benchmark_rate + refinancing_spread < 0`, or `refinancing_horizon_days`
    /// is outside `1..=MAX_REFINANCING_HORIZON_DAYS`.
    pub fn try_new(
        benchmark_rate: Decimal,
        refinancing_spread: Decimal,
        refinancing_horizon_days: u32,
    ) -> Result<Self, InvalidRefinancingAssessment> {
        if refinancing_spread < Decimal::ZERO {
            return Err(InvalidRefinancingAssessment::NegativeRefinancingSpread);
        }
        if refinancing_horizon_days == 0 || refinancing_horizon_days > MAX_REFINANCING_HORIZON_DAYS
        {
            return Err(InvalidRefinancingAssessment::InvalidHorizonDays {
                days: refinancing_horizon_days,
                max: MAX_REFINANCING_HORIZON_DAYS,
            });
        }
        let all_in_rat = ExactRational::from_decimal(benchmark_rate)
            .add(&ExactRational::from_decimal(refinancing_spread));
        if all_in_rat < ExactRational::zero() {
            return Err(InvalidRefinancingAssessment::NegativeRefinancingRate);
        }
        Ok(Self {
            benchmark_rate: benchmark_rate.normalize(),
            refinancing_spread: refinancing_spread.normalize(),
            refinancing_horizon_days,
        })
    }

    #[must_use]
    pub const fn benchmark_rate(self) -> Decimal {
        self.benchmark_rate
    }

    #[must_use]
    pub const fn refinancing_spread(self) -> Decimal {
        self.refinancing_spread
    }

    #[must_use]
    pub const fn refinancing_horizon_days(self) -> u32 {
        self.refinancing_horizon_days
    }
}

impl<'de> Deserialize<'de> for RefinancingRateRegime {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawRegime {
            #[serde(deserialize_with = "deserialize_exact_decimal")]
            benchmark_rate: Decimal,
            #[serde(deserialize_with = "deserialize_exact_decimal")]
            refinancing_spread: Decimal,
            refinancing_horizon_days: u32,
        }
        let raw = RawRegime::deserialize(deserializer)?;
        Self::try_new(
            raw.benchmark_rate,
            raw.refinancing_spread,
            raw.refinancing_horizon_days,
        )
        .map_err(D::Error::custom)
    }
}

/// Why a [`RefinancingRateRegime`] or [`RefinancingWallAssessment`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidRefinancingAssessment {
    #[error("refinancing spread must not be negative")]
    NegativeRefinancingSpread,
    #[error("all-in refinancing rate (benchmark + spread) must not be negative")]
    NegativeRefinancingRate,
    #[error("refinancing horizon {days} days must be within 1..={max}")]
    InvalidHorizonDays { days: u32, max: u32 },
    #[error(transparent)]
    Money(#[from] MoneyError),
}

/// Exact-arithmetic refinancing wall and interest-coverage shock assessment
/// for a [`DebtMaturityLadder`] under an explicit [`RefinancingRateRegime`].
///
/// Tranches already past due or maturing within `refinancing_horizon_days` roll
/// onto `benchmark_rate + refinancing_spread`; unmatured floating tranches
/// reprice at `max(floor_rate, benchmark_rate + spread)`; unmatured fixed
/// tranches retain their contractual coupon.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct RefinancingWallAssessment {
    currency: Currency,
    regime: RefinancingRateRegime,
    total_principal: NonNegativeMoney,
    maturing_principal: NonNegativeMoney,
    available_liquidity: NonNegativeMoney,
    refinancing_liquidity_gap: NonNegativeMoney,
    current_annual_interest: NonNegativeMoney,
    post_refinancing_annual_interest: NonNegativeMoney,
    annual_interest_change: Money,
    current_weighted_average_interest_rate: Option<Decimal>,
    post_refinancing_weighted_average_interest_rate: Option<Decimal>,
    current_interest_coverage: Option<Decimal>,
    post_refinancing_interest_coverage: Option<Decimal>,
    covers_post_refinancing_interest: bool,
    has_refinancing_liquidity_gap: bool,
}

impl RefinancingWallAssessment {
    /// Evaluate refinancing liquidity and interest-coverage exposure for
    /// `ladder` under `regime`, given caller-supplied `recurring_ebit` and
    /// `available_liquidity`.
    ///
    /// # Errors
    /// Returns [`InvalidRefinancingAssessment::Money`] on currency mismatch,
    /// overflow, or non-exact monetary interest totals.
    pub fn try_new(
        ladder: &DebtMaturityLadder,
        regime: RefinancingRateRegime,
        recurring_ebit: Money,
        available_liquidity: NonNegativeMoney,
    ) -> Result<Self, InvalidRefinancingAssessment> {
        let currency = ladder.currency();
        let reference = Money::zero(currency);
        let _ = recurring_ebit
            .checked_cmp(reference)
            .map_err(MoneyError::from)?;
        let _ = available_liquidity
            .money()
            .checked_cmp(reference)
            .map_err(MoneyError::from)?;

        let benchmark_rat = ExactRational::from_decimal(regime.benchmark_rate);
        let refi_rate_rat =
            benchmark_rat.add(&ExactRational::from_decimal(regime.refinancing_spread));
        let horizon = i64::from(regime.refinancing_horizon_days);

        let mut maturing_principal_rat = ExactRational::zero();
        let mut current_interest_rat = ExactRational::zero();
        let mut post_interest_rat = ExactRational::zero();

        for tranche in ladder.tranches() {
            let p_rat = ExactRational::from_decimal(tranche.principal.amount());
            let cur_rate = tranche.rate_type.effective_rate_rational(&benchmark_rat);
            current_interest_rat = current_interest_rat.add(&p_rat.mul(&cur_rate));

            let days = tranche.maturity_date.days_since(ladder.as_of());
            let post_rate = if days <= horizon {
                maturing_principal_rat = maturing_principal_rat.add(&p_rat);
                refi_rate_rat.clone()
            } else {
                cur_rate
            };
            post_interest_rat = post_interest_rat.add(&p_rat.mul(&post_rate));
        }

        let maturing_principal = exact_rational_to_non_negative(&maturing_principal_rat, currency)?;
        let current_annual_interest =
            exact_rational_to_non_negative(&current_interest_rat, currency)?;
        let post_refinancing_annual_interest =
            exact_rational_to_non_negative(&post_interest_rat, currency)?;
        let annual_interest_change = post_refinancing_annual_interest
            .money()
            .checked_sub(current_annual_interest.money())?;

        let has_refinancing_liquidity_gap =
            maturing_principal.amount() > available_liquidity.amount();
        let refinancing_liquidity_gap = if has_refinancing_liquidity_gap {
            let gap = maturing_principal
                .money()
                .checked_sub(available_liquidity.money())?;
            NonNegativeMoney::try_from(gap).unwrap_or_else(|_| NonNegativeMoney::zero(currency))
        } else {
            NonNegativeMoney::zero(currency)
        };

        let ebit_rat = ExactRational::from_decimal(recurring_ebit.amount());
        let covers_post_refinancing_interest = ebit_rat >= post_interest_rat;

        let total_rat = ExactRational::from_decimal(ladder.total_principal().amount());
        let current_weighted_average_interest_rate =
            div_ratio_if_positive(&current_interest_rat, &total_rat, currency)?;
        let post_refinancing_weighted_average_interest_rate =
            div_ratio_if_positive(&post_interest_rat, &total_rat, currency)?;
        let current_interest_coverage =
            div_ratio_if_positive(&ebit_rat, &current_interest_rat, currency)?;
        let post_refinancing_interest_coverage =
            div_ratio_if_positive(&ebit_rat, &post_interest_rat, currency)?;

        Ok(Self {
            currency,
            regime,
            total_principal: ladder.total_principal(),
            maturing_principal,
            available_liquidity,
            refinancing_liquidity_gap,
            current_annual_interest,
            post_refinancing_annual_interest,
            annual_interest_change,
            current_weighted_average_interest_rate,
            post_refinancing_weighted_average_interest_rate,
            current_interest_coverage,
            post_refinancing_interest_coverage,
            covers_post_refinancing_interest,
            has_refinancing_liquidity_gap,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn regime(&self) -> RefinancingRateRegime {
        self.regime
    }

    #[must_use]
    pub const fn total_principal(&self) -> NonNegativeMoney {
        self.total_principal
    }

    #[must_use]
    pub const fn maturing_principal(&self) -> NonNegativeMoney {
        self.maturing_principal
    }

    #[must_use]
    pub const fn available_liquidity(&self) -> NonNegativeMoney {
        self.available_liquidity
    }

    #[must_use]
    pub const fn refinancing_liquidity_gap(&self) -> NonNegativeMoney {
        self.refinancing_liquidity_gap
    }

    #[must_use]
    pub const fn current_annual_interest(&self) -> NonNegativeMoney {
        self.current_annual_interest
    }

    #[must_use]
    pub const fn post_refinancing_annual_interest(&self) -> NonNegativeMoney {
        self.post_refinancing_annual_interest
    }

    #[must_use]
    pub const fn annual_interest_change(&self) -> Money {
        self.annual_interest_change
    }

    #[must_use]
    pub const fn current_weighted_average_interest_rate(&self) -> Option<Decimal> {
        self.current_weighted_average_interest_rate
    }

    #[must_use]
    pub const fn post_refinancing_weighted_average_interest_rate(&self) -> Option<Decimal> {
        self.post_refinancing_weighted_average_interest_rate
    }

    #[must_use]
    pub const fn current_interest_coverage(&self) -> Option<Decimal> {
        self.current_interest_coverage
    }

    #[must_use]
    pub const fn post_refinancing_interest_coverage(&self) -> Option<Decimal> {
        self.post_refinancing_interest_coverage
    }

    /// Exact unrounded check that `recurring_ebit >= post_refinancing_annual_interest`.
    #[must_use]
    pub const fn covers_post_refinancing_interest(&self) -> bool {
        self.covers_post_refinancing_interest
    }

    /// True when `maturing_principal > available_liquidity`.
    #[must_use]
    pub const fn has_refinancing_liquidity_gap(&self) -> bool {
        self.has_refinancing_liquidity_gap
    }
}

/// Inputs for deriving a firm's cash conversion cycle in calendar days
/// (`DSO`, `DIO`, `DPO`, `deferred_revenue_days`, and net cash cycles).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WorkingCapitalCycleInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub revenue: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cost_of_goods_sold: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub receivables: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub inventories: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub trade_payables: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub deferred_revenue: NonNegativeMoney,
    pub period_days: u16,
}

/// Why a [`WorkingCapitalCycle`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWorkingCapitalCycle {
    #[error("period length {days} days must be within 1..={max}")]
    InvalidPeriodDays { days: u16, max: u16 },
    #[error(transparent)]
    Money(#[from] MoneyError),
}

/// Validated working-capital cash conversion cycle in calendar days.
///
/// Computes exact rational `DSO = period_days * receivables / revenue`,
/// `DIO = period_days * inventories / cost_of_goods_sold`,
/// `DPO = period_days * trade_payables / cost_of_goods_sold`,
/// `deferred_revenue_days = period_days * deferred_revenue / revenue`,
/// `cash_conversion_cycle_days = DSO + DIO - DPO`, and
/// `all_in_cash_cycle_days = DSO + DIO - DPO - deferred_revenue_days` with a
/// single nearest-even rounding at `Decimal` precision and exact unrounded sign
/// classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct WorkingCapitalCycle {
    currency: Currency,
    period_days: u16,
    trade_working_capital: Money,
    all_in_working_capital: Money,
    dso_days: Option<Decimal>,
    dio_days: Option<Decimal>,
    dpo_days: Option<Decimal>,
    deferred_revenue_days: Option<Decimal>,
    cash_conversion_cycle_days: Option<Decimal>,
    all_in_cash_cycle_days: Option<Decimal>,
    is_negative_cash_conversion_cycle: Option<bool>,
    is_negative_all_in_cash_cycle: Option<bool>,
}

impl WorkingCapitalCycle {
    /// Validate single-currency inputs and `period_days`, then derive exact
    /// trade and all-in working capital and cash-conversion days.
    ///
    /// # Errors
    /// Returns [`InvalidWorkingCapitalCycle`] if `period_days` is outside
    /// `1..=MAX_WORKING_CAPITAL_CYCLE_DAYS`, currencies mismatch, or arithmetic
    /// overflows.
    pub fn try_new(input: WorkingCapitalCycleInput) -> Result<Self, InvalidWorkingCapitalCycle> {
        if input.period_days == 0 || input.period_days > MAX_WORKING_CAPITAL_CYCLE_DAYS {
            return Err(InvalidWorkingCapitalCycle::InvalidPeriodDays {
                days: input.period_days,
                max: MAX_WORKING_CAPITAL_CYCLE_DAYS,
            });
        }
        let currency = input.revenue.currency();
        let reference = Money::zero(currency);
        let _ = input
            .cost_of_goods_sold
            .money()
            .checked_cmp(reference)
            .map_err(MoneyError::from)?;
        let trade_working_capital = Money::checked_sum(
            input.receivables.money(),
            [input.inventories.money(), -input.trade_payables.money()],
        )?;
        let _ = trade_working_capital
            .checked_cmp(reference)
            .map_err(MoneyError::from)?;
        let all_in_working_capital =
            trade_working_capital.checked_sub(input.deferred_revenue.money())?;

        let days_rat =
            ExactRational::new_reduced(BigInt::from(input.period_days), BigInt::from(1u8));
        let rev_rat = ExactRational::from_decimal(input.revenue.amount());
        let cogs_rat = ExactRational::from_decimal(input.cost_of_goods_sold.amount());

        let receivable_days_rat = days_ratio(&days_rat, input.receivables, &rev_rat, currency)?;
        let deferred_days_rat = days_ratio(&days_rat, input.deferred_revenue, &rev_rat, currency)?;
        let inventory_days_rat = days_ratio(&days_rat, input.inventories, &cogs_rat, currency)?;
        let payable_days_rat = days_ratio(&days_rat, input.trade_payables, &cogs_rat, currency)?;

        let receivable_days = round_optional_rational(receivable_days_rat.as_ref(), currency)?;
        let inventory_days = round_optional_rational(inventory_days_rat.as_ref(), currency)?;
        let payable_days = round_optional_rational(payable_days_rat.as_ref(), currency)?;
        let deferred_revenue_days = round_optional_rational(deferred_days_rat.as_ref(), currency)?;

        let (
            cash_conversion_cycle_days,
            all_in_cash_cycle_days,
            is_negative_cash_conversion_cycle,
            is_negative_all_in_cash_cycle,
        ) = match (
            &receivable_days_rat,
            &inventory_days_rat,
            &payable_days_rat,
            &deferred_days_rat,
        ) {
            (Some(receivables), Some(inventories), Some(payables), Some(deferred)) => {
                let ccc = receivables.add(inventories).sub(payables);
                let all_in = ccc.sub(deferred);
                let ccc_dec = ccc
                    .to_rounded_decimal()
                    .ok_or(MoneyError::Overflow { currency })?;
                let all_in_dec = all_in
                    .to_rounded_decimal()
                    .ok_or(MoneyError::Overflow { currency })?;
                (
                    Some(ccc_dec),
                    Some(all_in_dec),
                    Some(ccc < ExactRational::zero()),
                    Some(all_in < ExactRational::zero()),
                )
            }
            _ => (None, None, None, None),
        };

        Ok(Self {
            currency,
            period_days: input.period_days,
            trade_working_capital,
            all_in_working_capital,
            dso_days: receivable_days,
            dio_days: inventory_days,
            dpo_days: payable_days,
            deferred_revenue_days,
            cash_conversion_cycle_days,
            all_in_cash_cycle_days,
            is_negative_cash_conversion_cycle,
            is_negative_all_in_cash_cycle,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn period_days(&self) -> u16 {
        self.period_days
    }

    /// `receivables + inventories - trade_payables`.
    #[must_use]
    pub const fn trade_working_capital(&self) -> Money {
        self.trade_working_capital
    }

    /// `receivables + inventories - trade_payables - deferred_revenue`.
    #[must_use]
    pub const fn all_in_working_capital(&self) -> Money {
        self.all_in_working_capital
    }

    #[must_use]
    pub const fn dso_days(&self) -> Option<Decimal> {
        self.dso_days
    }

    #[must_use]
    pub const fn dio_days(&self) -> Option<Decimal> {
        self.dio_days
    }

    #[must_use]
    pub const fn dpo_days(&self) -> Option<Decimal> {
        self.dpo_days
    }

    #[must_use]
    pub const fn deferred_revenue_days(&self) -> Option<Decimal> {
        self.deferred_revenue_days
    }

    #[must_use]
    pub const fn cash_conversion_cycle_days(&self) -> Option<Decimal> {
        self.cash_conversion_cycle_days
    }

    #[must_use]
    pub const fn all_in_cash_cycle_days(&self) -> Option<Decimal> {
        self.all_in_cash_cycle_days
    }

    /// Exact unrounded indicator for `DSO + DIO - DPO < 0`.
    #[must_use]
    pub const fn is_negative_cash_conversion_cycle(&self) -> Option<bool> {
        self.is_negative_cash_conversion_cycle
    }

    /// Exact unrounded indicator for `DSO + DIO - DPO - deferred_revenue_days < 0`.
    #[must_use]
    pub const fn is_negative_all_in_cash_cycle(&self) -> Option<bool> {
        self.is_negative_all_in_cash_cycle
    }
}

/// Inputs for deriving operating breakeven revenue, revenue margin of safety,
/// and degree of operating leverage from fixed vs. variable cost separation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OperatingBreakevenInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub revenue: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub variable_operating_costs: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fixed_cash_operating_costs: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub depreciation_and_amortization: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fixed_financing_charges: NonNegativeMoney,
}

/// Exact unrounded position of a firm relative to EBIT breakeven.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OperatingBreakevenStatus {
    /// Positive contribution margin and strictly positive operating EBIT.
    AboveBreakeven,
    /// Positive contribution margin and zero operating EBIT.
    AtBreakeven,
    /// Positive contribution margin, but insufficient to cover fixed operating
    /// costs (`EBIT < 0`).
    BelowBreakeven,
    /// Contribution margin is zero or negative, so volume expansion cannot
    /// cover fixed costs.
    NonPositiveContributionMargin,
}

/// Validated operating-leverage breakeven and revenue margin-of-safety
/// analysis.
///
/// Breakeven revenue levels are derived via exact rational division
/// `fixed_costs * revenue / contribution_margin` with a single nearest-even
/// rounding at `Decimal` precision, while `revenue_margin_of_safety`
/// (`operating_ebit / contribution_margin`), `degree_of_operating_leverage`
/// (`contribution_margin / operating_ebit`), and [`OperatingBreakevenStatus`]
/// are computed directly from exact unrounded inputs so intermediate breakeven
/// rounding never distorts them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct OperatingBreakevenAnalysis {
    currency: Currency,
    contribution_margin: Money,
    total_fixed_operating_costs: NonNegativeMoney,
    operating_ebitda: Money,
    operating_ebit: Money,
    pre_tax_after_financing: Money,
    contribution_margin_ratio: Option<Decimal>,
    ebit_breakeven_revenue: Option<NonNegativeMoney>,
    cash_ebitda_breakeven_revenue: Option<NonNegativeMoney>,
    financing_breakeven_revenue: Option<NonNegativeMoney>,
    revenue_margin_of_safety: Option<Decimal>,
    financing_revenue_margin_of_safety: Option<Decimal>,
    degree_of_operating_leverage: Option<Decimal>,
    status: OperatingBreakevenStatus,
}

impl OperatingBreakevenAnalysis {
    /// Validate single-currency inputs and derive contribution margin,
    /// operating breakeven revenues, margin of safety, and operating leverage.
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn try_new(input: OperatingBreakevenInput) -> Result<Self, MoneyError> {
        let currency = input.revenue.currency();
        let contribution_margin = input
            .revenue
            .money()
            .checked_sub(input.variable_operating_costs.money())?;
        let total_fixed_operating_costs = add_non_negative(
            input.fixed_cash_operating_costs,
            input.depreciation_and_amortization,
            currency,
        )?;
        let operating_ebitda =
            contribution_margin.checked_sub(input.fixed_cash_operating_costs.money())?;
        let operating_ebit =
            contribution_margin.checked_sub(total_fixed_operating_costs.money())?;
        let pre_tax_after_financing =
            operating_ebit.checked_sub(input.fixed_financing_charges.money())?;

        let rev_rat = ExactRational::from_decimal(input.revenue.amount());
        let cm_rat = ExactRational::from_decimal(contribution_margin.amount());
        let ebit_rat = ExactRational::from_decimal(operating_ebit.amount());
        let pre_tax_rat = ExactRational::from_decimal(pre_tax_after_financing.amount());

        let contribution_margin_ratio = div_ratio_if_positive(&cm_rat, &rev_rat, currency)?;

        let status = if !cm_rat.is_positive() {
            OperatingBreakevenStatus::NonPositiveContributionMargin
        } else if ebit_rat.is_positive() {
            OperatingBreakevenStatus::AboveBreakeven
        } else if ebit_rat.is_zero() {
            OperatingBreakevenStatus::AtBreakeven
        } else {
            OperatingBreakevenStatus::BelowBreakeven
        };

        let (
            ebit_breakeven_revenue,
            cash_ebitda_breakeven_revenue,
            financing_breakeven_revenue,
            revenue_margin_of_safety,
            financing_revenue_margin_of_safety,
            degree_of_operating_leverage,
        ) = if cm_rat.is_positive() {
            let fixed_cash_rat =
                ExactRational::from_decimal(input.fixed_cash_operating_costs.amount());
            let total_fixed_rat = ExactRational::from_decimal(total_fixed_operating_costs.amount());
            let total_with_fin_rat = total_fixed_rat.add(&ExactRational::from_decimal(
                input.fixed_financing_charges.amount(),
            ));

            let be_money = |fixed: &ExactRational| -> Result<NonNegativeMoney, MoneyError> {
                let dec = fixed
                    .mul(&rev_rat)
                    .div(&cm_rat)
                    .and_then(|r| r.to_rounded_decimal())
                    .ok_or(MoneyError::Overflow { currency })?;
                Ok(NonNegativeMoney::try_from(Money::new(dec, currency))
                    .unwrap_or_else(|_| NonNegativeMoney::zero(currency)))
            };

            let mos = ebit_rat
                .div(&cm_rat)
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?;
            let fin_mos = pre_tax_rat
                .div(&cm_rat)
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?;
            let dol = if ebit_rat.is_positive() {
                Some(
                    cm_rat
                        .div(&ebit_rat)
                        .and_then(|r| r.to_rounded_decimal())
                        .ok_or(MoneyError::Overflow { currency })?,
                )
            } else {
                None
            };
            (
                Some(be_money(&total_fixed_rat)?),
                Some(be_money(&fixed_cash_rat)?),
                Some(be_money(&total_with_fin_rat)?),
                Some(mos),
                Some(fin_mos),
                dol,
            )
        } else {
            (None, None, None, None, None, None)
        };

        Ok(Self {
            currency,
            contribution_margin,
            total_fixed_operating_costs,
            operating_ebitda,
            operating_ebit,
            pre_tax_after_financing,
            contribution_margin_ratio,
            ebit_breakeven_revenue,
            cash_ebitda_breakeven_revenue,
            financing_breakeven_revenue,
            revenue_margin_of_safety,
            financing_revenue_margin_of_safety,
            degree_of_operating_leverage,
            status,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn contribution_margin(&self) -> Money {
        self.contribution_margin
    }

    #[must_use]
    pub const fn total_fixed_operating_costs(&self) -> NonNegativeMoney {
        self.total_fixed_operating_costs
    }

    #[must_use]
    pub const fn operating_ebitda(&self) -> Money {
        self.operating_ebitda
    }

    #[must_use]
    pub const fn operating_ebit(&self) -> Money {
        self.operating_ebit
    }

    #[must_use]
    pub const fn pre_tax_after_financing(&self) -> Money {
        self.pre_tax_after_financing
    }

    #[must_use]
    pub const fn contribution_margin_ratio(&self) -> Option<Decimal> {
        self.contribution_margin_ratio
    }

    /// Revenue required for `EBIT == 0` under the observed contribution margin
    /// ratio, rounded once nearest-even at `Decimal` precision, or `None` when
    /// contribution margin is non-positive.
    #[must_use]
    pub const fn ebit_breakeven_revenue(&self) -> Option<NonNegativeMoney> {
        self.ebit_breakeven_revenue
    }

    /// Revenue required for `EBITDA == 0`, rounded once nearest-even at
    /// `Decimal` precision, or `None` when contribution margin is non-positive.
    #[must_use]
    pub const fn cash_ebitda_breakeven_revenue(&self) -> Option<NonNegativeMoney> {
        self.cash_ebitda_breakeven_revenue
    }

    /// Revenue required to cover fixed operating costs plus fixed financing
    /// charges (`pre_tax_after_financing == 0`), rounded once nearest-even at
    /// `Decimal` precision, or `None` when contribution margin is non-positive.
    #[must_use]
    pub const fn financing_breakeven_revenue(&self) -> Option<NonNegativeMoney> {
        self.financing_breakeven_revenue
    }

    /// Fractional revenue decline the firm can absorb before EBIT turns
    /// negative (`operating_ebit / contribution_margin`), or `None` when
    /// contribution margin is non-positive.
    #[must_use]
    pub const fn revenue_margin_of_safety(&self) -> Option<Decimal> {
        self.revenue_margin_of_safety
    }

    /// Fractional revenue decline the firm can absorb before pre-tax earnings
    /// after fixed financing charges turn negative
    /// (`pre_tax_after_financing / contribution_margin`).
    #[must_use]
    pub const fn financing_revenue_margin_of_safety(&self) -> Option<Decimal> {
        self.financing_revenue_margin_of_safety
    }

    /// Degree of operating leverage (`contribution_margin / operating_ebit`)
    /// when strictly above EBIT breakeven, or `None` otherwise.
    #[must_use]
    pub const fn degree_of_operating_leverage(&self) -> Option<Decimal> {
        self.degree_of_operating_leverage
    }

    #[must_use]
    pub const fn status(&self) -> OperatingBreakevenStatus {
        self.status
    }
}

fn exact_rational_to_non_negative(
    value: &ExactRational,
    currency: Currency,
) -> Result<NonNegativeMoney, MoneyError> {
    let dec = value.to_exact_decimal(currency)?;
    Ok(NonNegativeMoney::try_from(Money::new(dec, currency))
        .unwrap_or_else(|_| NonNegativeMoney::zero(currency)))
}

fn deserialize_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
where
    D: Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawMoney {
        #[serde(deserialize_with = "deserialize_exact_decimal")]
        amount: Decimal,
        currency: Currency,
    }
    let raw = RawMoney::deserialize(deserializer)?;
    NonNegativeMoney::new(raw.amount, raw.currency).map_err(D::Error::custom)
}

fn add_non_negative(
    lhs: NonNegativeMoney,
    rhs: NonNegativeMoney,
    currency: Currency,
) -> Result<NonNegativeMoney, MoneyError> {
    let sum = lhs.money().checked_add(rhs.money())?;
    Ok(NonNegativeMoney::try_from(sum).unwrap_or_else(|_| NonNegativeMoney::zero(currency)))
}

fn div_ratio_if_positive(
    numerator: &ExactRational,
    denominator: &ExactRational,
    currency: Currency,
) -> Result<Option<Decimal>, MoneyError> {
    if !denominator.is_positive() {
        return Ok(None);
    }
    let ratio = numerator
        .div(denominator)
        .and_then(|r| r.to_rounded_decimal())
        .ok_or(MoneyError::Overflow { currency })?;
    Ok(Some(ratio))
}

fn days_ratio(
    days_rat: &ExactRational,
    stock: NonNegativeMoney,
    flow_rat: &ExactRational,
    currency: Currency,
) -> Result<Option<ExactRational>, MoneyError> {
    if !flow_rat.is_positive() {
        return Ok(None);
    }
    let ratio = days_rat
        .mul(&ExactRational::from_decimal(stock.amount()))
        .div(flow_rat)
        .ok_or(MoneyError::Overflow { currency })?;
    Ok(Some(ratio))
}

fn round_optional_rational(
    value: Option<&ExactRational>,
    currency: Currency,
) -> Result<Option<Decimal>, MoneyError> {
    match value {
        None => Ok(None),
        Some(r) => r
            .to_rounded_decimal()
            .map(Some)
            .ok_or(MoneyError::Overflow { currency }),
    }
}

use std::cmp::Ordering;

use rust_decimal::Decimal;
use scuro::{CivilDate, Currency, DebtMaturityLadder, DebtRateType, Month};
use serde::de::{Error as _, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::dynamics::{ExactRat, MacroCreditRegime};
use crate::exact_decimal::{WideSumError, exact_sum_decimals_iter};
use crate::flow_builder::checked_add;
use crate::{CorporateDynamicsError, InvalidCorporateDynamicsParameters};

const MAX_DECIMAL_TEXT_BYTES: usize = 64;

/// Maximum rollover tenor in years admitted for newly refinanced debt tranches.
pub const MAX_ROLLOVER_TENOR_YEARS: u16 = 30;

fn deserialize_bounded_exact_decimal<'de, D>(deserializer: D) -> Result<Decimal, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedDecimalVisitor;
    impl Visitor<'_> for BoundedDecimalVisitor {
        type Value = Decimal;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                f,
                "an exact base-10 decimal string of at most {MAX_DECIMAL_TEXT_BYTES} bytes"
            )
        }

        fn visit_str<E: serde::de::Error>(self, text: &str) -> Result<Self::Value, E> {
            if text.len() > MAX_DECIMAL_TEXT_BYTES {
                return Err(E::custom(
                    "decimal string exceeds maximum length of 64 bytes",
                ));
            }
            Decimal::from_str_exact(text)
                .map_err(|_| E::custom("expected an exact base-10 decimal string"))
        }
    }
    deserializer.deserialize_str(BoundedDecimalVisitor)
}

/// Raw constructor input for [`DebtRolloverSchedule`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DebtRolloverScheduleInput {
    pub ladder: DebtMaturityLadder,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub expansion_benchmark_rate: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub recession_benchmark_rate: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub refinancing_spread: Decimal,
    pub rollover_tenor_years: u16,
}

/// Explicit multi-tranche debt maturity and refinancing schedule for
/// [`crate::CorporateDynamicsModel`].
///
/// Couples a validated [`scuro::DebtMaturityLadder`] with explicit macro-regime
/// benchmark rates (`expansion_benchmark_rate`, `recession_benchmark_rate`), a
/// base `refinancing_spread`, and a fixed `rollover_tenor_years` (zero ambient
/// defaults).
///
/// When attached via [`crate::CorporateDynamicsModel::try_with_debt_schedule`]:
/// - Supersedes aggregate debt proxies (`base_debt_interest_rate`,
///   `annual_lt_debt_maturity_fraction`, `short_term_debt_paydown_fraction`)
///   while continuing to honor credit-distress coverage thresholds, recession
///   and distress spread add-ons, refinancing-gate booleans, and excess-cash
///   debt sweep fractions from [`crate::CorporateDynamicsParameters`].
/// - Fixed tranches accrue their contractual coupon until maturity; floating
///   tranches reprice each period to
///   `max(floor_rate, benchmark_rate(regime) + spread)`.
/// - Tranches with `maturity_date <= period.end()` form the exact refinancing
///   wall. When the refinancing gate is open, excess-cash sweeps retire
///   maturing tranches first (then non-maturing tranches by ascending
///   `maturity_date`, descending effective coupon, and deterministic sequence)
///   and roll only the unpaid maturing remainder into one fixed-rate
///   replacement tranche maturing `rollover_tenor_years` later at
///   `benchmark_rate(regime) + refinancing_spread + recession_addon + distress_addon`.
/// - Ending active tranches are reclassified each step at
///   `add_calendar_years(period.end(), 1)` into GAAP `short_term_debt`
///   (current portion) and `long_term_debt` without phantom cash flows.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DebtRolloverSchedule {
    ladder: DebtMaturityLadder,
    #[serde(with = "crate::exact_decimal")]
    expansion_benchmark_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    recession_benchmark_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    refinancing_spread: Decimal,
    rollover_tenor_years: u16,
}

impl DebtRolloverSchedule {
    /// Validate benchmark rates, refinancing spread, rollover tenor, and
    /// forward-maturity invariants for a multi-tranche debt rollover schedule.
    ///
    /// Every positive-principal tranche in `input.ladder` must mature strictly
    /// after `input.ladder.as_of()` so already-expired obligations cannot accrue
    /// contractual coupons in future projected periods.
    ///
    /// # Errors
    /// Returns [`InvalidCorporateDynamicsParameters`] if any rate lies outside
    /// `[0, 1]`, `rollover_tenor_years` lies outside `1..=30`, or any tranche
    /// matures on or before `input.ladder.as_of()`.
    pub fn try_new(
        input: DebtRolloverScheduleInput,
    ) -> Result<Self, InvalidCorporateDynamicsParameters> {
        let as_of = input.ladder.as_of();
        if input
            .ladder
            .tranches()
            .iter()
            .any(|tr| tr.maturity_date() <= as_of)
        {
            return Err(InvalidCorporateDynamicsParameters::PastDueDebtTranche);
        }
        if input.expansion_benchmark_rate < Decimal::ZERO
            || input.expansion_benchmark_rate > Decimal::ONE
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "expansion_benchmark_rate",
            ));
        }
        if input.recession_benchmark_rate < Decimal::ZERO
            || input.recession_benchmark_rate > Decimal::ONE
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "recession_benchmark_rate",
            ));
        }
        if input.refinancing_spread < Decimal::ZERO || input.refinancing_spread > Decimal::ONE {
            return Err(InvalidCorporateDynamicsParameters::OutOfUnitInterval(
                "refinancing_spread",
            ));
        }
        if input.rollover_tenor_years == 0 || input.rollover_tenor_years > MAX_ROLLOVER_TENOR_YEARS
        {
            return Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "rollover_tenor_years",
            ));
        }
        Ok(Self {
            ladder: input.ladder,
            expansion_benchmark_rate: input.expansion_benchmark_rate.normalize(),
            recession_benchmark_rate: input.recession_benchmark_rate.normalize(),
            refinancing_spread: input.refinancing_spread.normalize(),
            rollover_tenor_years: input.rollover_tenor_years,
        })
    }

    #[must_use]
    pub const fn ladder(&self) -> &DebtMaturityLadder {
        &self.ladder
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.ladder.currency()
    }

    #[must_use]
    pub const fn expansion_benchmark_rate(&self) -> Decimal {
        self.expansion_benchmark_rate
    }

    #[must_use]
    pub const fn recession_benchmark_rate(&self) -> Decimal {
        self.recession_benchmark_rate
    }

    #[must_use]
    pub const fn refinancing_spread(&self) -> Decimal {
        self.refinancing_spread
    }

    #[must_use]
    pub const fn rollover_tenor_years(&self) -> u16 {
        self.rollover_tenor_years
    }

    pub(crate) const fn benchmark_rate(&self, regime: MacroCreditRegime) -> Decimal {
        match regime {
            MacroCreditRegime::Expansion => self.expansion_benchmark_rate,
            MacroCreditRegime::Recession => self.recession_benchmark_rate,
        }
    }

    pub(crate) fn validate_against_opening_state(
        &self,
        as_of: CivilDate,
        currency: Currency,
        opening_short_debt: Decimal,
        opening_long_debt: Decimal,
    ) -> Result<(), CorporateDynamicsError> {
        if self.ladder.currency() != currency {
            return Err(CorporateDynamicsError::CurrencyMismatch {
                expected: self.ladder.currency(),
                actual: currency,
            });
        }
        if self.ladder.as_of() != as_of {
            return Err(CorporateDynamicsError::DebtScheduleDateMismatch {
                schedule_as_of: self.ladder.as_of(),
                state_as_of: as_of,
            });
        }
        let cutoff =
            add_calendar_years(as_of, 1).ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
        let mut short_terms = Vec::new();
        let mut long_terms = Vec::new();
        for tranche in self.ladder.tranches() {
            if tranche.maturity_date() <= cutoff {
                short_terms.push(tranche.principal().amount());
            } else {
                long_terms.push(tranche.principal().amount());
            }
        }
        let ladder_short = sum_exact(&short_terms)?;
        let ladder_long = sum_exact(&long_terms)?;
        if ladder_short != opening_short_debt || ladder_long != opening_long_debt {
            return Err(CorporateDynamicsError::DebtSchedulePrincipalMismatch);
        }
        Ok(())
    }

    pub(crate) fn initial_active_tranches(&self) -> ActiveDebtBook {
        let tranches = self
            .ladder
            .tranches()
            .iter()
            .enumerate()
            .filter(|(_, tr)| !tr.principal().amount().is_zero())
            .map(|(idx, tr)| ActiveTranche {
                principal: tr.principal().amount(),
                maturity_date: tr.maturity_date(),
                rate_type: tr.rate_type(),
                seq: idx as u64,
            })
            .collect();
        ActiveDebtBook {
            tranches,
            next_seq: self.ladder.tranches().len() as u64,
        }
    }
}

impl<'de> Deserialize<'de> for DebtRolloverSchedule {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = DebtRolloverScheduleInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

#[derive(Debug, Clone)]
pub(crate) struct ActiveTranche {
    principal: Decimal,
    maturity_date: CivilDate,
    rate_type: DebtRateType,
    seq: u64,
}

#[derive(Debug, Clone)]
pub(crate) struct ActiveDebtBook {
    tranches: Vec<ActiveTranche>,
    next_seq: u64,
}

pub(crate) struct ScheduleAccrual {
    pub(crate) total_debt_rat: ExactRat,
    pub(crate) total_interest_rat: ExactRat,
    pub(crate) interest_amt: Decimal,
    pub(crate) weighted_avg_rate: Decimal,
    pub(crate) maturing_principal: Decimal,
}

pub(crate) struct ScheduleSettlement {
    pub(crate) next_book: ActiveDebtBook,
    pub(crate) total_sweep: Decimal,
    pub(crate) refinanced_principal: Decimal,
    pub(crate) ending_short_debt: Decimal,
    pub(crate) ending_long_debt: Decimal,
}

impl ActiveDebtBook {
    pub(crate) fn accrue_period(
        &self,
        schedule: &DebtRolloverSchedule,
        regime: MacroCreditRegime,
        period_end: CivilDate,
    ) -> Result<ScheduleAccrual, CorporateDynamicsError> {
        let benchmark_rat = ExactRat::from_decimal(schedule.benchmark_rate(regime));
        let mut total_debt_rat = ExactRat::from_decimal(Decimal::ZERO);
        let mut total_interest_rat = ExactRat::from_decimal(Decimal::ZERO);
        let mut maturing_terms = Vec::new();

        for tr in &self.tranches {
            if tr.principal.is_zero() {
                continue;
            }
            let p_rat = ExactRat::from_decimal(tr.principal);
            let r_rat = contractual_rate_rat(tr.rate_type, &benchmark_rat);
            total_debt_rat = total_debt_rat.add(&p_rat);
            total_interest_rat = total_interest_rat.add(&p_rat.mul(&r_rat));
            if tr.maturity_date <= period_end {
                maturing_terms.push(tr.principal);
            }
        }

        let interest_amt = total_interest_rat
            .round_non_negative_dp2()
            .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
        let weighted_avg_rate = if total_debt_rat.is_zero() {
            Decimal::ZERO
        } else {
            total_interest_rat
                .div(&total_debt_rat)
                .and_then(|r| r.round_non_negative_dp(6))
                .ok_or(CorporateDynamicsError::ArithmeticOverflow)?
        };
        let maturing_principal = sum_exact(&maturing_terms)?;

        Ok(ScheduleAccrual {
            total_debt_rat,
            total_interest_rat,
            interest_amt,
            weighted_avg_rate,
            maturing_principal,
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn settle_period(
        &self,
        schedule: &DebtRolloverSchedule,
        regime: MacroCreditRegime,
        period_end: CivilDate,
        refinancing_blocked: bool,
        sweep_budget: Decimal,
        recession_credit_spread_addon: Decimal,
        distress_credit_spread_addon: Decimal,
        is_distressed: bool,
    ) -> Result<ScheduleSettlement, CorporateDynamicsError> {
        let benchmark = schedule.benchmark_rate(regime);
        let benchmark_rat = ExactRat::from_decimal(benchmark);

        let mut remaining: Vec<ActiveTranche> = self
            .tranches
            .iter()
            .filter(|tr| !tr.principal.is_zero())
            .filter(|tr| !(refinancing_blocked && tr.maturity_date <= period_end))
            .cloned()
            .collect();

        // Deterministic sweep order: nearest maturity first (retiring maturing
        // debt ahead of later tranches when the refinancing gate is open),
        // highest effective coupon second, sequence third.
        remaining.sort_by(|a, b| {
            a.maturity_date
                .cmp(&b.maturity_date)
                .then_with(|| {
                    let ra = contractual_rate_rat(a.rate_type, &benchmark_rat);
                    let rb = contractual_rate_rat(b.rate_type, &benchmark_rat);
                    cmp_rat(&rb, &ra)
                })
                .then_with(|| a.seq.cmp(&b.seq))
        });

        let total_sweep = apply_exact_sweep(&mut remaining, sweep_budget)?;

        let mut next_seq = self.next_seq;
        let mut refinanced_principal = Decimal::ZERO;
        if !refinancing_blocked {
            let mut refi_terms = Vec::new();
            remaining.retain(|tr| {
                if tr.maturity_date <= period_end {
                    refi_terms.push(tr.principal);
                    false
                } else {
                    true
                }
            });
            refinanced_principal = sum_exact(&refi_terms)?;
            if !refinanced_principal.is_zero() {
                let mut refi_coupon = checked_add(benchmark, schedule.refinancing_spread)?;
                if regime == MacroCreditRegime::Recession {
                    refi_coupon = checked_add(refi_coupon, recession_credit_spread_addon)?;
                }
                if is_distressed {
                    refi_coupon = checked_add(refi_coupon, distress_credit_spread_addon)?;
                }
                let new_maturity = add_calendar_years(period_end, schedule.rollover_tenor_years)
                    .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
                let rate_type = DebtRateType::try_fixed(refi_coupon)
                    .map_err(|_| CorporateDynamicsError::ArithmeticOverflow)?;
                remaining.push(ActiveTranche {
                    principal: refinanced_principal,
                    maturity_date: new_maturity,
                    rate_type,
                    seq: next_seq,
                });
                next_seq = next_seq
                    .checked_add(1)
                    .ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
            }
        }

        let next_cutoff =
            add_calendar_years(period_end, 1).ok_or(CorporateDynamicsError::ArithmeticOverflow)?;
        let mut short_terms = Vec::new();
        let mut long_terms = Vec::new();
        for tr in &remaining {
            if tr.maturity_date <= next_cutoff {
                short_terms.push(tr.principal);
            } else {
                long_terms.push(tr.principal);
            }
        }
        let ending_short_debt = sum_exact(&short_terms)?;
        let ending_long_debt = sum_exact(&long_terms)?;

        Ok(ScheduleSettlement {
            next_book: ActiveDebtBook {
                tranches: remaining,
                next_seq,
            },
            total_sweep,
            refinanced_principal,
            ending_short_debt,
            ending_long_debt,
        })
    }
}

fn apply_exact_sweep(
    remaining: &mut Vec<ActiveTranche>,
    sweep_budget: Decimal,
) -> Result<Decimal, CorporateDynamicsError> {
    if sweep_budget.is_zero() || remaining.is_empty() {
        return Ok(Decimal::ZERO);
    }
    let mut total_eligible_rat = ExactRat::from_decimal(Decimal::ZERO);
    for tr in remaining.iter() {
        total_eligible_rat = total_eligible_rat.add(&ExactRat::from_decimal(tr.principal));
    }
    let mut budget_left_rat = ExactRat::from_decimal(sweep_budget);
    if !budget_left_rat.lt(&total_eligible_rat) {
        let principals: Vec<Decimal> = remaining.iter().map(|tr| tr.principal).collect();
        let total_sweep = sum_exact(&principals)?;
        remaining.clear();
        return Ok(total_sweep);
    }

    for tr in remaining.iter_mut() {
        if budget_left_rat.is_zero() {
            break;
        }
        let tr_rat = ExactRat::from_decimal(tr.principal);
        if budget_left_rat.lt(&tr_rat) {
            let residual_rat = tr_rat.sub(&budget_left_rat);
            tr.principal = residual_rat
                .to_exact_non_negative_decimal()
                .ok_or(CorporateDynamicsError::InexactBalance)?;
            break;
        }
        budget_left_rat = budget_left_rat.sub(&tr_rat);
        tr.principal = Decimal::ZERO;
    }
    remaining.retain(|tr| !tr.principal.is_zero());
    Ok(sweep_budget)
}

fn contractual_rate_rat(rate_type: DebtRateType, benchmark_rat: &ExactRat) -> ExactRat {
    if let Some(coupon) = rate_type.fixed_coupon_rate() {
        ExactRat::from_decimal(coupon)
    } else if let Some((spread, floor_rate)) = rate_type.floating_terms() {
        let candidate = benchmark_rat.add(&ExactRat::from_decimal(spread));
        let floor = ExactRat::from_decimal(floor_rate);
        if floor.lt(&candidate) {
            candidate
        } else {
            floor
        }
    } else {
        ExactRat::from_decimal(Decimal::ZERO)
    }
}

fn cmp_rat(lhs: &ExactRat, rhs: &ExactRat) -> Ordering {
    if lhs.lt(rhs) {
        Ordering::Less
    } else if rhs.lt(lhs) {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

fn sum_exact(values: &[Decimal]) -> Result<Decimal, CorporateDynamicsError> {
    exact_sum_decimals_iter(values.iter().copied()).map_err(|err| match err {
        WideSumError::Overflow => CorporateDynamicsError::ArithmeticOverflow,
        WideSumError::Inexact => CorporateDynamicsError::InexactBalance,
    })
}

/// Exact calendar-year addition, clamping Feb 29 to Feb 28 on non-leap target
/// years and returning `None` when the target year exceeds 9999.
pub(crate) fn add_calendar_years(date: CivilDate, years: u16) -> Option<CivilDate> {
    let target_year = date.year().checked_add(years)?;
    if target_year > 9999 {
        return None;
    }
    CivilDate::new(target_year, date.month(), date.day())
        .ok()
        .or_else(|| CivilDate::new(target_year, Month::FEBRUARY, 28).ok())
}

#[cfg(test)]
#[path = "debt_schedule_tests.rs"]
mod tests;

//! Indenture protective covenants and exact dividend-distribution ceiling
//! kernel (Graham and Dodd, *Security Analysis*, Ch. 19, pp. 242-248:
//! B. F. Goodrich First 4 1/4s, Fairbanks Morse Debenture 4s, Wheeling Steel
//! First 4 1/2s, Republic Steel General 4 1/2s, New York Edison First Lien,
//! American Machine & Foundry 6s, and U.S. Radiator 5s).

use alloc::vec::Vec;

use crate::wide::{RatioOrdering, cmp_u256, mul_u128_wide, non_negative_i128_to_u128};

/// Maximum number of protective covenant clauses evaluated in one audit.
pub const MAX_COVENANT_CLAUSES: usize = 32;

/// Balance-sheet and earnings snapshot evaluated against indenture covenants,
/// in common-scale integer monetary units.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCovenantBalanceSheet {
    /// Spendable cash assets (`<= current_assets`).
    pub cash_assets: u128,
    /// Total current assets.
    pub current_assets: u128,
    /// Total current liabilities (`<= total_liabilities`).
    pub current_liabilities: u128,
    /// Total balance-sheet liabilities.
    pub total_liabilities: u128,
    /// Funded debt base defined by the indenture (may include subsidiary
    /// preferred stock per West Virginia Pulp and Paper, Ch. 19, p. 245).
    pub funded_debt: u128,
    /// Earnings available before interest charges (may be negative).
    pub earnings_before_charges: i128,
    /// Aggregate interest charges (including proposed new debt when evaluating
    /// an additional-bonds earnings-coverage covenant).
    pub total_interest_charges: u128,
}

/// Contractual remedy attached to a protective covenant clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelCovenantRemedy {
    /// Breach prohibits common-stock dividends until compliance is restored.
    DividendStopper,
    /// Breach constitutes an event of default (and blocks dividends).
    EventOfDefault,
    /// Breach bars issuance of additional parity or senior debt only.
    NewDebtIssuanceBar,
}

/// Protective ratio test specified by an indenture clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelCovenantKind {
    /// `current_assets / current_liabilities >= min_num / min_den`.
    CurrentRatioMinimum,
    /// `(current_assets - current_liabilities) / funded_debt >= min_num / min_den`.
    NetCurrentAssetsToFundedDebt,
    /// `current_assets / total_liabilities >= min_num / min_den`.
    CurrentAssetsToTotalLiabilities,
    /// `earnings_before_charges / total_interest_charges >= min_num / min_den`
    /// with `earnings_before_charges >= 0`.
    EarningsCoverageMinimum,
}

/// Single indenture covenant clause with explicit rational threshold `min_num / min_den`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCovenantClause {
    pub kind: KernelCovenantKind,
    pub remedy: KernelCovenantRemedy,
    pub min_num: u128,
    pub min_den: u128,
}

/// Compliance verdict and exact dividend headroom for one covenant clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCovenantEvaluation {
    pub kind: KernelCovenantKind,
    pub remedy: KernelCovenantRemedy,
    pub min_num: u128,
    pub min_den: u128,
    pub satisfied: bool,
    /// Maximum cash dividend (`<= cash_assets`) preserving this clause (`0` if
    /// already breached).
    pub clause_max_dividend: u128,
}

/// Multi-clause indenture covenant compliance audit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelCovenantAudit {
    pub clauses: Vec<KernelCovenantEvaluation>,
    pub breached_clause_count: usize,
    pub dividend_blocked: bool,
    pub event_of_default: bool,
    pub new_debt_barred: bool,
    /// Exact maximum cash dividend (`<= cash_assets`) that preserves compliance
    /// with every `DividendStopper` and `EventOfDefault` clause.
    pub max_compliant_dividend: u128,
}

/// Rejection reasons for [`evaluate_indenture_covenants`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CovenantKernelError {
    EmptyClauses,
    TooManyClauses,
    ZeroDenominator(usize),
    CashExceedsCurrentAssets,
    CurrentLiabilitiesExceedTotal,
}

/// Compute the exact maximum integer `d <= available` satisfying
/// `(available - d) * min_den >= rhs * min_num`, assuming `min_den > 0`.
///
/// Uses exact 256-bit multiplication and binary search (at most 128 steps,
/// overflow-free for all `u128` inputs). When `0 < d < available`, `d + 1`
/// strictly violates the inequality.
pub fn max_slack_preserving_ratio(
    available: u128,
    rhs: u128,
    min_num: u128,
    min_den: u128,
) -> u128 {
    let target = mul_u128_wide(rhs, min_num);
    if matches!(
        cmp_u256(mul_u128_wide(available, min_den), target),
        RatioOrdering::Less
    ) {
        return 0;
    }
    if !matches!(
        cmp_u256(mul_u128_wide(0, min_den), target),
        RatioOrdering::Less
    ) {
        return available;
    }

    let mut lo: u128 = 0;
    let mut hi: u128 = available;
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        let lhs = mul_u128_wide(available - mid, min_den);
        if matches!(cmp_u256(lhs, target), RatioOrdering::Less) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    lo
}

fn clamp_to_cash(cash_assets: u128, raw_slack: u128) -> u128 {
    if raw_slack < cash_assets {
        raw_slack
    } else {
        cash_assets
    }
}

/// Evaluate one validated covenant clause (`clause.min_den > 0`) against a
/// validated balance sheet (`cash_assets <= current_assets`,
/// `current_liabilities <= total_liabilities`).
pub fn evaluate_covenant_clause(
    bs: KernelCovenantBalanceSheet,
    clause: KernelCovenantClause,
) -> KernelCovenantEvaluation {
    let (satisfied, clause_max_dividend) = match clause.kind {
        KernelCovenantKind::CurrentRatioMinimum => {
            let lhs = mul_u128_wide(bs.current_assets, clause.min_den);
            let rhs = mul_u128_wide(bs.current_liabilities, clause.min_num);
            let ok = !matches!(cmp_u256(lhs, rhs), RatioOrdering::Less);
            let slack = max_slack_preserving_ratio(
                bs.current_assets,
                bs.current_liabilities,
                clause.min_num,
                clause.min_den,
            );
            (ok, clamp_to_cash(bs.cash_assets, slack))
        }
        KernelCovenantKind::CurrentAssetsToTotalLiabilities => {
            let lhs = mul_u128_wide(bs.current_assets, clause.min_den);
            let rhs = mul_u128_wide(bs.total_liabilities, clause.min_num);
            let ok = !matches!(cmp_u256(lhs, rhs), RatioOrdering::Less);
            let slack = max_slack_preserving_ratio(
                bs.current_assets,
                bs.total_liabilities,
                clause.min_num,
                clause.min_den,
            );
            (ok, clamp_to_cash(bs.cash_assets, slack))
        }
        KernelCovenantKind::NetCurrentAssetsToFundedDebt => {
            if bs.current_assets < bs.current_liabilities {
                (false, 0)
            } else {
                let nca = bs.current_assets - bs.current_liabilities;
                let lhs = mul_u128_wide(nca, clause.min_den);
                let rhs = mul_u128_wide(bs.funded_debt, clause.min_num);
                let ok = !matches!(cmp_u256(lhs, rhs), RatioOrdering::Less);
                let slack =
                    max_slack_preserving_ratio(nca, bs.funded_debt, clause.min_num, clause.min_den);
                (ok, clamp_to_cash(bs.cash_assets, slack))
            }
        }
        KernelCovenantKind::EarningsCoverageMinimum => {
            let ok = match non_negative_i128_to_u128(bs.earnings_before_charges) {
                Some(earnings) => !matches!(
                    cmp_u256(
                        mul_u128_wide(earnings, clause.min_den),
                        mul_u128_wide(bs.total_interest_charges, clause.min_num),
                    ),
                    RatioOrdering::Less
                ),
                None => false,
            };
            let cap = if ok { bs.cash_assets } else { 0 };
            (ok, cap)
        }
    };

    KernelCovenantEvaluation {
        kind: clause.kind,
        remedy: clause.remedy,
        min_num: clause.min_num,
        min_den: clause.min_den,
        satisfied,
        clause_max_dividend,
    }
}

/// Audit a non-empty list of protective covenant clauses against a balance
/// sheet and compute exact remedy flags and `max_compliant_dividend`.
pub fn evaluate_indenture_covenants(
    bs: KernelCovenantBalanceSheet,
    clauses: &[KernelCovenantClause],
) -> Result<KernelCovenantAudit, CovenantKernelError> {
    if clauses.is_empty() {
        return Err(CovenantKernelError::EmptyClauses);
    }
    if clauses.len() > MAX_COVENANT_CLAUSES {
        return Err(CovenantKernelError::TooManyClauses);
    }
    if bs.cash_assets > bs.current_assets {
        return Err(CovenantKernelError::CashExceedsCurrentAssets);
    }
    if bs.current_liabilities > bs.total_liabilities {
        return Err(CovenantKernelError::CurrentLiabilitiesExceedTotal);
    }

    let mut evals = Vec::new();
    let mut breached_clause_count: usize = 0;
    let mut dividend_blocked = false;
    let mut event_of_default = false;
    let mut new_debt_barred = false;
    let mut max_compliant_dividend = bs.cash_assets;

    let mut idx: usize = 0;
    while idx < clauses.len() {
        let clause = clauses[idx];
        if clause.min_den == 0 {
            return Err(CovenantKernelError::ZeroDenominator(idx));
        }
        let eval = evaluate_covenant_clause(bs, clause);
        if !eval.satisfied {
            breached_clause_count += 1;
            match clause.remedy {
                KernelCovenantRemedy::DividendStopper => {
                    dividend_blocked = true;
                }
                KernelCovenantRemedy::EventOfDefault => {
                    dividend_blocked = true;
                    event_of_default = true;
                }
                KernelCovenantRemedy::NewDebtIssuanceBar => {
                    new_debt_barred = true;
                }
            }
        }
        match clause.remedy {
            KernelCovenantRemedy::DividendStopper | KernelCovenantRemedy::EventOfDefault => {
                if eval.clause_max_dividend < max_compliant_dividend {
                    max_compliant_dividend = eval.clause_max_dividend;
                }
            }
            KernelCovenantRemedy::NewDebtIssuanceBar => {}
        }
        evals.push(eval);
        idx += 1;
    }

    Ok(KernelCovenantAudit {
        clauses: evals,
        breached_clause_count,
        dividend_blocked,
        event_of_default,
        new_debt_barred,
        max_compliant_dividend,
    })
}

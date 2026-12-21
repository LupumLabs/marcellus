//! Guaranteed obligations, joint-and-several vs. several pro-rata guarantees,
//! consolidated vs. standalone double-barreled coverage, and unguaranteed
//! subsidiary asymmetry (Graham and Dodd, *Security Analysis*, Ch. 16-17,
//! pp. 208-228: Indiana Harbor Belt Railway, Anacostia and Potomac River
//! Railroad, Kansas City Terminal Railway 12-railroad guaranty, Federal Land
//! Banks, and United Drug / Drug, Inc.).
//!
//! Strictly price-free of market quotes. All arithmetic is exact 128-bit and
//! 256-bit integer and rational arithmetic with zero floating point.

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256,
    add_u256_u128, cmp_u256, div_rem_u256_by_u128, gcd_u128, gcd_u256_u128, mul_u128_wide,
    negate_u128_to_i128, non_negative_i128_to_u128, reduce_signed_u256_over_u128,
    reduce_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Maximum number of guarantors in one obligation audit (matching Kansas City
/// Terminal Railway's 12 railroads and the 12 Federal Land Banks, pp. 212-214).
pub const MAX_GUARANTORS: usize = 12;

/// Contractual guaranty regime governing an obligation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelGuarantyRegime {
    /// No legal parent or affiliate guaranty (United Drug / Drug, Inc., pp. 227-228).
    /// Parent earnings are audited for comparison only and never credited to the issue.
    Unguaranteed,
    /// Joint-and-several guaranty (single guarantor when `n = 1`, or syndicate
    /// such as Kansas City Terminal when `n > 1`, pp. 209-214). Each solvent
    /// guarantor's excess cushion above its own pari-passu charges backs up to
    /// 100% of the obligation, and distressed guarantors never detract.
    JointAndSeveral,
    /// Several pro-rata guaranty: each guarantor `j` guarantees only its
    /// fractional slice `several_weight_j / sum_k several_weight_k` of the
    /// obligation's charges and shortfall.
    SeveralProRata,
}

/// Standalone financial profile of one guarantor (or unguaranteed parent).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelGuarantorSpec {
    /// Standalone pre-interest earnings of the guarantor (excluding the issuer).
    pub guarantor_ebit: i128,
    /// Guarantor's own senior/debenture fixed charges ranking pari passu with
    /// the guaranty (excluding the guaranteed issue's charges).
    pub guarantor_own_fixed_charges: u128,
    /// Fractional weight under [`KernelGuarantyRegime::SeveralProRata`]
    /// (must be strictly positive for every guarantor when `SeveralProRata`;
    /// ignored in other regimes).
    pub several_weight: u128,
}

/// Top-level parameters for a guaranteed-obligation audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelGuaranteedObligationInput {
    /// Legal guaranty regime.
    pub regime: KernelGuarantyRegime,
    /// Standalone pre-interest earnings of the issuing subsidiary or leased line.
    pub issuer_ebit: i128,
    /// Annual fixed charges of the target obligation (strictly positive).
    pub issuer_fixed_charges: u128,
}

/// Exact audit of standalone, consolidated, and guaranty-backed coverage.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelGuaranteedObligationAudit {
    /// Number of guarantor (or unguaranteed parent) entries evaluated.
    pub guarantor_count: usize,
    /// Sum of `guarantor_ebit` across all entries.
    pub total_guarantor_ebit: i128,
    /// Sum of `guarantor_own_fixed_charges` across all entries.
    pub total_guarantor_fixed_charges: u128,
    /// Aggregate positive excess earnings cushion across all entries
    /// (`sum_j max(0, guarantor_ebit_j - guarantor_own_fixed_charges_j)`).
    pub total_syndicate_excess_cushion: u128,
    /// Count of entries with strictly positive excess earnings cushion.
    pub solvent_guarantor_count: usize,
    /// Issuer's standalone charge deficiency (`max(0, issuer_fixed_charges - issuer_ebit)`).
    pub issuer_charge_shortfall: u128,
    /// Standalone issuer coverage (`issuer_ebit / issuer_fixed_charges`).
    pub standalone_coverage: RationalI128,
    /// Naive consolidated system coverage
    /// (`(issuer_ebit + total_guarantor_ebit) / (issuer_fixed_charges + total_guarantor_fixed_charges)`).
    pub naive_consolidated_coverage: RationalI128,
    /// Effective guarantor earnings support legally creditable to the issue:
    /// `0` when `Unguaranteed`, `total_syndicate_excess_cushion` when
    /// `JointAndSeveral`, and `sum_j min(cushion_j, (w_j / W) * issuer_fixed_charges)`
    /// when `SeveralProRata`.
    pub effective_guarantor_support: RationalU128,
    /// Effective coverage including creditable guarantor support
    /// (`(issuer_ebit + effective_guarantor_support) / issuer_fixed_charges`).
    pub effective_backed_coverage: RationalI128,
    /// Portion of `issuer_charge_shortfall` absorbed by guarantors under `regime`.
    pub shortfall_covered_by_guarantors: RationalU128,
    /// Remaining uncovered shortfall after legally enforceable guarantor support
    /// (`issuer_charge_shortfall - shortfall_covered_by_guarantors`).
    pub uncovered_charge_shortfall: RationalU128,
    /// Double-barreled consolidated coverage: `standalone_coverage` when
    /// `Unguaranteed`, and `max(standalone_coverage, naive_consolidated_coverage)`
    /// under a binding guaranty (Indiana Harbor Belt / Anacostia law).
    pub double_barreled_consolidated_coverage: RationalI128,
    /// `true` iff legally creditable guarantor support is strictly positive.
    pub guaranty_adds_value: bool,
    /// `true` iff a binding guaranty exists and `naive_consolidated_coverage` is
    /// strictly below `standalone_coverage` (distressed guarantor masking a
    /// stronger underlying issuer, p. 209 & p. 226).
    pub guarantor_distress_masked: bool,
}

/// Rejection reasons for [`evaluate_guaranteed_obligations`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GuaranteedObligationKernelError {
    ZeroIssuerFixedCharges,
    TooManyGuarantors,
    MissingGuarantors,
    ZeroSeveralWeight(usize),
    Overflow,
}

/// Reduce unsigned 256-bit `mag` over product `d1 * d2` (`d1 > 0`, `d2 > 0`).
#[allow(clippy::question_mark)]
fn reduce_u256_over_product(mag: U256, d1: u128, d2: u128) -> Option<RationalU128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    let Some(g1) = gcd_u256_u128(mag, d1) else {
        return None;
    };
    let Some((m1, _)) = div_rem_u256_by_u128(mag, g1) else {
        return None;
    };
    let d1_red = d1 / g1;
    let Some(g2) = gcd_u256_u128(m1, d2) else {
        return None;
    };
    let Some((m2, _)) = div_rem_u256_by_u128(m1, g2) else {
        return None;
    };
    let d2_red = d2 / g2;
    if m2.hi != 0 {
        return None;
    }
    let Some(den) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    Some(RationalU128 { num: m2.lo, den })
}

/// Reduce signed 256-bit difference `(pos - neg)` over product `d1 * d2`.
#[allow(clippy::question_mark)]
fn reduce_signed_u256_over_product(
    pos: U256,
    neg: U256,
    d1: u128,
    d2: u128,
) -> Option<RationalI128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    match cmp_u256(pos, neg) {
        RatioOrdering::Equal => Some(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(m) = sub_u256(pos, neg) else {
                return None;
            };
            let Some(reduced) = reduce_u256_over_product(m, d1, d2) else {
                return None;
            };
            let Some(n) = u128_to_non_negative_i128(reduced.num) else {
                return None;
            };
            Some(RationalI128 {
                num: n,
                den: reduced.den,
            })
        }
        RatioOrdering::Less => {
            let Some(m) = sub_u256(neg, pos) else {
                return None;
            };
            let Some(reduced) = reduce_u256_over_product(m, d1, d2) else {
                return None;
            };
            let Some(n) = negate_u128_to_i128(reduced.num) else {
                return None;
            };
            Some(RationalI128 {
                num: n,
                den: reduced.den,
            })
        }
    }
}

/// Scale a signed `i128` by an unsigned `u128` into a exact `SignedAcc256`.
fn scale_i128_acc(value: i128, factor: u128) -> SignedAcc256 {
    let mag = abs_i128_to_u128(value);
    let prod = mul_u128_wide(mag, factor);
    if value >= 0 {
        SignedAcc256 {
            pos: prod,
            neg: U256 { hi: 0, lo: 0 },
        }
    } else {
        SignedAcc256 {
            pos: U256 { hi: 0, lo: 0 },
            neg: prod,
        }
    }
}

/// Exact comparison `lhs < rhs` for two `RationalI128` values with positive denominators.
fn rational_i128_lt(lhs: RationalI128, rhs: RationalI128) -> bool {
    if lhs.num < 0 && rhs.num >= 0 {
        return true;
    }
    if lhs.num >= 0 && rhs.num < 0 {
        return false;
    }
    let lm = abs_i128_to_u128(lhs.num);
    let rm = abs_i128_to_u128(rhs.num);
    let lp = mul_u128_wide(lm, rhs.den);
    let rp = mul_u128_wide(rm, lhs.den);
    if lhs.num >= 0 {
        matches!(cmp_u256(lp, rp), RatioOrdering::Less)
    } else {
        matches!(cmp_u256(lp, rp), RatioOrdering::Greater)
    }
}

/// Compute `max(0, ebit - fixed_charges)` as an exact `u128`.
fn positive_cushion(ebit: i128, fixed_charges: u128) -> u128 {
    match non_negative_i128_to_u128(ebit) {
        Some(ebit_u) => ebit_u.saturating_sub(fixed_charges),
        None => 0,
    }
}

/// Compute `max(0, fixed_charges - ebit)` as an exact `u128`, returning `None`
/// only if `fixed_charges - ebit > u128::MAX`.
fn issuer_shortfall(ebit: i128, fixed_charges: u128) -> Option<u128> {
    if let Some(ebit_u) = non_negative_i128_to_u128(ebit) {
        Some(fixed_charges.saturating_sub(ebit_u))
    } else {
        let loss_mag = abs_i128_to_u128(ebit);
        fixed_charges.checked_add(loss_mag)
    }
}

/// Validate guarantor several-weights before any overflowable arithmetic.
fn validate_several_weights(guarantors: &[KernelGuarantorSpec]) -> Result<(), usize> {
    let mut i = 0;
    while i < guarantors.len() {
        if guarantors[i].several_weight == 0 {
            return Err(i);
        }
        i += 1;
    }
    Ok(())
}

/// Aggregated syndicate totals from pass 1 over `guarantors`.
struct SyndicateTotals {
    total_ebit: i128,
    total_fc: u128,
    total_cushion: u128,
    solvent_count: usize,
    weight_gcd: u128,
    total_weight: u128,
}

/// Compute the common GCD of `several_weight` across a non-empty guarantor slice
/// so equivalent scaled weights normalize identically before summation.
fn several_weight_gcd(guarantors: &[KernelGuarantorSpec]) -> u128 {
    let mut g = guarantors[0].several_weight;
    let mut i = 1;
    while i < guarantors.len() {
        g = gcd_u128(g, guarantors[i].several_weight);
        i += 1;
    }
    g
}

#[allow(clippy::question_mark)]
fn accumulate_syndicate_totals(
    regime: KernelGuarantyRegime,
    guarantors: &[KernelGuarantorSpec],
) -> Option<SyndicateTotals> {
    let weight_gcd = if matches!(regime, KernelGuarantyRegime::SeveralProRata) {
        several_weight_gcd(guarantors)
    } else {
        1
    };
    let mut ebit_acc = SignedAcc256::ZERO;
    let mut total_fc: u128 = 0;
    let mut total_cushion: u128 = 0;
    let mut solvent_count: usize = 0;
    let mut total_weight: u128 = 0;
    let mut i = 0;
    while i < guarantors.len() {
        let g = guarantors[i];
        let Some(next_acc) = acc_add_i128(ebit_acc, g.guarantor_ebit) else {
            return None;
        };
        ebit_acc = next_acc;
        let Some(next_fc) = total_fc.checked_add(g.guarantor_own_fixed_charges) else {
            return None;
        };
        total_fc = next_fc;
        let cushion = positive_cushion(g.guarantor_ebit, g.guarantor_own_fixed_charges);
        if cushion > 0 {
            solvent_count += 1;
        }
        let Some(next_cushion) = total_cushion.checked_add(cushion) else {
            return None;
        };
        total_cushion = next_cushion;
        if matches!(regime, KernelGuarantyRegime::SeveralProRata) {
            let norm_w = g.several_weight / weight_gcd;
            let Some(next_w) = total_weight.checked_add(norm_w) else {
                return None;
            };
            total_weight = next_w;
        }
        i += 1;
    }
    let Some(total_ebit) = acc_to_i128(ebit_acc) else {
        return None;
    };
    Some(SyndicateTotals {
        total_ebit,
        total_fc,
        total_cushion,
        solvent_count,
        weight_gcd,
        total_weight,
    })
}

/// Exact scaled accumulators for `SeveralProRata` over common denominator `total_weight`.
struct SeveralScaledOutputs {
    support: U256,
    covered: U256,
    uncovered: U256,
}

#[allow(clippy::question_mark)]
fn accumulate_several_pro_rata(
    guarantors: &[KernelGuarantorSpec],
    issuer_fixed_charges: u128,
    shortfall: u128,
    weight_gcd: u128,
    total_weight: u128,
) -> Option<SeveralScaledOutputs> {
    // Each several guarantor's legal guaranty is capped at its pro-rata slice of
    // fixed charges, never exceeding that cap even when issuer EBIT is negative.
    let capped_shortfall = if shortfall < issuer_fixed_charges {
        shortfall
    } else {
        issuer_fixed_charges
    };
    let mut support = U256 { hi: 0, lo: 0 };
    let mut covered = U256 { hi: 0, lo: 0 };
    let mut uncovered = U256 { hi: 0, lo: 0 };
    let mut i = 0;
    while i < guarantors.len() {
        let g = guarantors[i];
        let norm_w = g.several_weight / weight_gcd;
        let cushion = positive_cushion(g.guarantor_ebit, g.guarantor_own_fixed_charges);
        let cushion_w = mul_u128_wide(cushion, total_weight);

        let charge_slice = mul_u128_wide(norm_w, issuer_fixed_charges);
        let support_term = match cmp_u256(cushion_w, charge_slice) {
            RatioOrdering::Less | RatioOrdering::Equal => cushion_w,
            RatioOrdering::Greater => charge_slice,
        };
        let Some(next_sup) = add_u256(support, support_term) else {
            return None;
        };
        support = next_sup;

        let capped_sf_slice = mul_u128_wide(norm_w, capped_shortfall);
        let cov_term = match cmp_u256(cushion_w, capped_sf_slice) {
            RatioOrdering::Less | RatioOrdering::Equal => cushion_w,
            RatioOrdering::Greater => capped_sf_slice,
        };
        let full_sf_slice = mul_u128_wide(norm_w, shortfall);
        let Some(uncov_term) = sub_u256(full_sf_slice, cov_term) else {
            return None;
        };
        let Some(next_cov) = add_u256(covered, cov_term) else {
            return None;
        };
        covered = next_cov;
        let Some(next_uncov) = add_u256(uncovered, uncov_term) else {
            return None;
        };
        uncovered = next_uncov;
        i += 1;
    }
    Some(SeveralScaledOutputs {
        support,
        covered,
        uncovered,
    })
}

/// Regime-dependent support, effective coverage, and shortfall splits.
struct RegimeOutputs {
    effective_guarantor_support: RationalU128,
    effective_backed_coverage: RationalI128,
    shortfall_covered_by_guarantors: RationalU128,
    uncovered_charge_shortfall: RationalU128,
}

#[allow(clippy::question_mark)]
fn compute_several_regime_outputs(
    input: KernelGuaranteedObligationInput,
    guarantors: &[KernelGuarantorSpec],
    weight_gcd: u128,
    total_weight: u128,
    shortfall: u128,
) -> Option<RegimeOutputs> {
    let Some(sev) = accumulate_several_pro_rata(
        guarantors,
        input.issuer_fixed_charges,
        shortfall,
        weight_gcd,
        total_weight,
    ) else {
        return None;
    };
    let Some((sup_num, sup_den)) = reduce_u256_over_u128(sev.support, total_weight) else {
        return None;
    };
    let Some((cov_num, cov_den)) = reduce_u256_over_u128(sev.covered, total_weight) else {
        return None;
    };
    let Some((uncov_num, uncov_den)) = reduce_u256_over_u128(sev.uncovered, total_weight) else {
        return None;
    };
    let ebit_scaled = scale_i128_acc(input.issuer_ebit, total_weight);
    let Some(eff_pos) = add_u256(ebit_scaled.pos, sev.support) else {
        return None;
    };
    let Some(effective_backed_coverage) = reduce_signed_u256_over_product(
        eff_pos,
        ebit_scaled.neg,
        total_weight,
        input.issuer_fixed_charges,
    ) else {
        return None;
    };
    Some(RegimeOutputs {
        effective_guarantor_support: RationalU128 {
            num: sup_num,
            den: sup_den,
        },
        effective_backed_coverage,
        shortfall_covered_by_guarantors: RationalU128 {
            num: cov_num,
            den: cov_den,
        },
        uncovered_charge_shortfall: RationalU128 {
            num: uncov_num,
            den: uncov_den,
        },
    })
}

#[allow(clippy::question_mark)]
fn compute_regime_outputs(
    input: KernelGuaranteedObligationInput,
    guarantors: &[KernelGuarantorSpec],
    totals: &SyndicateTotals,
    shortfall: u128,
    standalone_coverage: RationalI128,
) -> Option<RegimeOutputs> {
    match input.regime {
        KernelGuarantyRegime::Unguaranteed => Some(RegimeOutputs {
            effective_guarantor_support: RationalU128 { num: 0, den: 1 },
            effective_backed_coverage: standalone_coverage,
            shortfall_covered_by_guarantors: RationalU128 { num: 0, den: 1 },
            uncovered_charge_shortfall: RationalU128 {
                num: shortfall,
                den: 1,
            },
        }),
        KernelGuarantyRegime::JointAndSeveral => {
            let ebit_acc = scale_i128_acc(input.issuer_ebit, 1);
            let cushion_wide = U256 {
                hi: 0,
                lo: totals.total_cushion,
            };
            let Some(eff_pos) = add_u256(ebit_acc.pos, cushion_wide) else {
                return None;
            };
            let Some((ec_num, ec_den)) =
                reduce_signed_u256_over_u128(eff_pos, ebit_acc.neg, input.issuer_fixed_charges)
            else {
                return None;
            };
            let covered = if totals.total_cushion < shortfall {
                totals.total_cushion
            } else {
                shortfall
            };
            let uncovered = shortfall - covered;
            Some(RegimeOutputs {
                effective_guarantor_support: RationalU128 {
                    num: totals.total_cushion,
                    den: 1,
                },
                effective_backed_coverage: RationalI128 {
                    num: ec_num,
                    den: ec_den,
                },
                shortfall_covered_by_guarantors: RationalU128 {
                    num: covered,
                    den: 1,
                },
                uncovered_charge_shortfall: RationalU128 {
                    num: uncovered,
                    den: 1,
                },
            })
        }
        KernelGuarantyRegime::SeveralProRata => compute_several_regime_outputs(
            input,
            guarantors,
            totals.weight_gcd,
            totals.total_weight,
            shortfall,
        ),
    }
}

/// Reduce `(pos - neg) / (d1 + d2)` (`d1 > 0`) without premature `u128` overflow
/// when `d1 + d2` crosses `2^128` but shares a common factor with `|pos - neg|`.
#[allow(clippy::question_mark)]
fn reduce_signed_u256_over_u128_sum(
    pos: U256,
    neg: U256,
    d1: u128,
    d2: u128,
) -> Option<RationalI128> {
    let Some(den_wide) = add_u256_u128(U256 { hi: 0, lo: d1 }, d2) else {
        return None;
    };
    if den_wide.hi == 0 {
        let Some((num, den)) = reduce_signed_u256_over_u128(pos, neg, den_wide.lo) else {
            return None;
        };
        return Some(RationalI128 { num, den });
    }
    let (is_neg, mag) = match cmp_u256(pos, neg) {
        RatioOrdering::Equal => return Some(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(m) = sub_u256(pos, neg) else {
                return None;
            };
            (false, m)
        }
        RatioOrdering::Less => {
            let Some(m) = sub_u256(neg, pos) else {
                return None;
            };
            (true, m)
        }
    };
    let (num_u, den_u) = if mag.hi == 0 {
        let Some((_, rem)) = div_rem_u256_by_u128(den_wide, mag.lo) else {
            return None;
        };
        let g = gcd_u128(mag.lo, rem);
        let Some((den_red, _)) = div_rem_u256_by_u128(den_wide, g) else {
            return None;
        };
        if den_red.hi != 0 {
            return None;
        }
        (mag.lo / g, den_red.lo)
    } else if mag.hi == 1 && mag.lo == 0 {
        if den_wide.lo == 0 {
            (1, 1)
        } else {
            let Some(g) = gcd_u256_u128(mag, den_wide.lo) else {
                return None;
            };
            let Some((num_red, _)) = div_rem_u256_by_u128(mag, g) else {
                return None;
            };
            let Some((den_red, _)) = div_rem_u256_by_u128(den_wide, g) else {
                return None;
            };
            if num_red.hi != 0 || den_red.hi != 0 {
                return None;
            }
            (num_red.lo, den_red.lo)
        }
    } else {
        return None;
    };
    if is_neg {
        let Some(num) = negate_u128_to_i128(num_u) else {
            return None;
        };
        Some(RationalI128 { num, den: den_u })
    } else {
        let Some(num) = u128_to_non_negative_i128(num_u) else {
            return None;
        };
        Some(RationalI128 { num, den: den_u })
    }
}

/// Evaluate Ch. 16-17 guaranteed obligations under exact integer and rational
/// arithmetic.
///
/// Validation precedence:
/// 1. [`GuaranteedObligationKernelError::ZeroIssuerFixedCharges`]
/// 2. [`GuaranteedObligationKernelError::TooManyGuarantors`]
/// 3. [`GuaranteedObligationKernelError::MissingGuarantors`]
/// 4. [`GuaranteedObligationKernelError::ZeroSeveralWeight`] (first invalid index)
/// 5. [`GuaranteedObligationKernelError::Overflow`]
pub fn evaluate_guaranteed_obligations(
    input: KernelGuaranteedObligationInput,
    guarantors: &[KernelGuarantorSpec],
) -> Result<KernelGuaranteedObligationAudit, GuaranteedObligationKernelError> {
    if input.issuer_fixed_charges == 0 {
        return Err(GuaranteedObligationKernelError::ZeroIssuerFixedCharges);
    }
    if guarantors.len() > MAX_GUARANTORS {
        return Err(GuaranteedObligationKernelError::TooManyGuarantors);
    }
    if !matches!(input.regime, KernelGuarantyRegime::Unguaranteed) && guarantors.is_empty() {
        return Err(GuaranteedObligationKernelError::MissingGuarantors);
    }
    #[allow(clippy::collapsible_if)]
    if matches!(input.regime, KernelGuarantyRegime::SeveralProRata) {
        if let Err(idx) = validate_several_weights(guarantors) {
            return Err(GuaranteedObligationKernelError::ZeroSeveralWeight(idx));
        }
    }

    let Some(totals) = accumulate_syndicate_totals(input.regime, guarantors) else {
        return Err(GuaranteedObligationKernelError::Overflow);
    };
    let Some(shortfall) = issuer_shortfall(input.issuer_ebit, input.issuer_fixed_charges) else {
        return Err(GuaranteedObligationKernelError::Overflow);
    };
    let Ok(standalone_coverage) =
        reduce_rational_i128(input.issuer_ebit, input.issuer_fixed_charges)
    else {
        return Err(GuaranteedObligationKernelError::Overflow);
    };

    // Naive consolidated coverage = (issuer_ebit + total_guarantor_ebit) /
    // (issuer_fixed_charges + total_guarantor_fixed_charges).
    let Some(cons_ebit_acc1) = acc_add_i128(SignedAcc256::ZERO, input.issuer_ebit) else {
        return Err(GuaranteedObligationKernelError::Overflow);
    };
    let Some(cons_ebit_acc2) = acc_add_i128(cons_ebit_acc1, totals.total_ebit) else {
        return Err(GuaranteedObligationKernelError::Overflow);
    };
    let Some(naive_consolidated_coverage) = reduce_signed_u256_over_u128_sum(
        cons_ebit_acc2.pos,
        cons_ebit_acc2.neg,
        input.issuer_fixed_charges,
        totals.total_fc,
    ) else {
        return Err(GuaranteedObligationKernelError::Overflow);
    };

    let Some(reg) =
        compute_regime_outputs(input, guarantors, &totals, shortfall, standalone_coverage)
    else {
        return Err(GuaranteedObligationKernelError::Overflow);
    };

    let (double_barreled_consolidated_coverage, guarantor_distress_masked) = match input.regime {
        KernelGuarantyRegime::Unguaranteed => (standalone_coverage, false),
        KernelGuarantyRegime::JointAndSeveral | KernelGuarantyRegime::SeveralProRata => {
            if rational_i128_lt(naive_consolidated_coverage, standalone_coverage) {
                (standalone_coverage, true)
            } else {
                (naive_consolidated_coverage, false)
            }
        }
    };

    Ok(KernelGuaranteedObligationAudit {
        guarantor_count: guarantors.len(),
        total_guarantor_ebit: totals.total_ebit,
        total_guarantor_fixed_charges: totals.total_fc,
        total_syndicate_excess_cushion: totals.total_cushion,
        solvent_guarantor_count: totals.solvent_count,
        issuer_charge_shortfall: shortfall,
        standalone_coverage,
        naive_consolidated_coverage,
        effective_guarantor_support: reg.effective_guarantor_support,
        effective_backed_coverage: reg.effective_backed_coverage,
        shortfall_covered_by_guarantors: reg.shortfall_covered_by_guarantors,
        uncovered_charge_shortfall: reg.uncovered_charge_shortfall,
        double_barreled_consolidated_coverage,
        guaranty_adds_value: reg.effective_guarantor_support.num > 0,
        guarantor_distress_masked,
    })
}

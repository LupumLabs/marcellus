//! New-issue financing cost and three-way public investor dilution audit
//! (Graham and Dodd, *Security Analysis*, Ch. 47, pp. 633-641: Petroleum
//! Corp. of America, American Bantam Car Corp., and Aeronautical Corp. of
//! America).
//!
//! Strictly price-free of market quotes: all quantities derive from
//! contractual prospectus terms (offering price, cash underwriting commission,
//! promoter equity, bonus shares, warrant strike price) and an explicit
//! caller-supplied fundamental success-value multiple of post-offering
//! tangible assets.

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256,
    add_u256_u128, cmp_u256, div_rem_u256_by_u128, gcd_u128, gcd_u256_u128, mul_u128_wide,
    negate_u128_to_i128, reduce_signed_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Contractual new-issue financing inputs (common-scale integer units).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelFinancingCostInput {
    /// Net tangible assets contributed by or backing existing/promoter shares
    /// prior to the public offering (signed to allow pre-offering deficits).
    pub prior_net_tangible_assets: i128,
    /// Existing/promoter shares held before the public offering (may be zero).
    pub promoter_shares: u128,
    /// New shares subscribed by the public (strictly positive).
    pub public_shares: u128,
    /// Contractual public offering price per share (strictly positive).
    pub offering_price_per_share: u128,
    /// Total cash underwriting commission and financing expenses deducted from
    /// gross public proceeds (`<= gross_public_proceeds`).
    pub cash_commission_total: u128,
    /// Additional bonus shares issued to underwriters for zero cash.
    pub underwriter_bonus_shares: u128,
    /// Option warrants granted to underwriters and officers (total shares).
    pub warrant_shares: u128,
    /// Contractual exercise strike price per warrant share.
    pub warrant_strike_per_share: u128,
    /// Numerator of caller-supplied fundamental success-value multiple of
    /// post-offering tangible assets (strictly positive; e.g., `2 / 1` for
    /// Aeronca p. 640).
    pub success_value_multiple_num: u128,
    /// Denominator of caller-supplied success-value multiple (strictly positive).
    pub success_value_multiple_den: u128,
}

/// Complete three-way public dilution and warrant-siphon audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelFinancingCostAudit {
    /// Total cash paid by public subscribers (`public_shares * offering_price_per_share`).
    pub gross_public_proceeds: u128,
    /// Net cash received by the enterprise (`gross_public_proceeds - cash_commission_total`).
    pub net_cash_proceeds: u128,
    /// Cash underwriting spread fraction (`cash_commission_total / gross_public_proceeds`).
    pub cash_commission_rate: RationalU128,
    /// Pre-offering tangible book value per promoter share (`None` if `promoter_shares == 0`).
    pub pre_offering_bvps: Option<RationalI128>,
    /// Total basic shares post-offering (`promoter_shares + public_shares + underwriter_bonus_shares`).
    pub post_offering_basic_shares: u128,
    /// Total diluted shares post-offering (`post_offering_basic_shares + warrant_shares`).
    pub post_offering_fully_diluted_shares: u128,
    /// Post-offering tangible equity (`prior_net_tangible_assets + net_cash_proceeds`).
    pub post_offering_tangible_assets: i128,
    /// Immediate post-offering tangible book value per basic share.
    pub post_offering_bvps: RationalI128,
    /// Immediate book-value dilution per public share (`offering_price_per_share - post_offering_bvps`).
    pub public_immediate_dilution_per_share: RationalI128,
    /// Total immediate tangible book loss suffered by public subscribers
    /// (`gross_public_proceeds - public_shares * post_offering_bvps`).
    pub public_immediate_book_loss: RationalI128,
    /// Total immediate tangible book gain captured by promoter shares
    /// (`promoter_shares * post_offering_bvps - prior_net_tangible_assets`).
    pub promoter_book_value_gain: RationalI128,
    /// Immediate tangible book value transferred to underwriter bonus shares
    /// (`underwriter_bonus_shares * post_offering_bvps`).
    pub underwriter_bonus_book_value: RationalI128,
    /// Public basic ownership fraction (`public_shares / post_offering_basic_shares`).
    pub public_ownership_share_basic: RationalU128,
    /// Public fully-diluted ownership fraction (`public_shares / post_offering_fully_diluted_shares`).
    pub public_ownership_share_diluted: RationalU128,
    /// Fundamental success value per basic share before warrant exercise
    /// (`None` if `post_offering_tangible_assets <= 0`).
    pub pre_warrant_success_value_per_share: Option<RationalI128>,
    /// Fundamental success value per share after in-the-money warrant exercise
    /// (`None` if `post_offering_tangible_assets <= 0`).
    pub post_warrant_success_value_per_share: Option<RationalI128>,
    /// Per-share fundamental value siphoned by in-the-money warrants
    /// (`pre_warrant_success_value_per_share - post_warrant_success_value_per_share`).
    pub warrant_siphon_per_share: Option<RationalU128>,
    /// `true` iff `post_offering_tangible_assets > 0`, `warrant_shares > 0`, and
    /// `warrant_strike_per_share < pre_warrant_success_value_per_share`.
    pub warrants_dilutive_at_success_value: bool,
}

/// Rejection reasons for [`evaluate_financing_cost`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FinancingCostKernelError {
    ZeroPublicShares,
    ZeroOfferingPrice,
    ZeroSuccessMultiple,
    CommissionExceedsProceeds,
    Overflow,
}

/// Reduce `(n0 * n1) / (d0 * d1)` to lowest terms via complete four-way
/// pairwise `gcd` cancellation before multiplication so common factors never
/// trigger spurious intermediate overflow.
#[allow(clippy::question_mark)]
fn reduce_product_ratio_u128(n0: u128, n1: u128, d0: u128, d1: u128) -> Option<RationalU128> {
    if d0 == 0 || d1 == 0 {
        return None;
    }
    if n0 == 0 || n1 == 0 {
        return Some(RationalU128 { num: 0, den: 1 });
    }
    let g00 = gcd_u128(n0, d0);
    let n0_a = n0 / g00;
    let d0_a = d0 / g00;
    let g01 = gcd_u128(n0_a, d1);
    let n0_b = n0_a / g01;
    let d1_a = d1 / g01;
    let g10 = gcd_u128(n1, d0_a);
    let n1_a = n1 / g10;
    let d0_b = d0_a / g10;
    let g11 = gcd_u128(n1_a, d1_a);
    let n1_b = n1_a / g11;
    let d1_b = d1_a / g11;
    let Some(num) = n0_b.checked_mul(n1_b) else {
        return None;
    };
    let Some(den) = d0_b.checked_mul(d1_b) else {
        return None;
    };
    Some(RationalU128 { num, den })
}

/// Reduce `mag / (d1 * d2)` to lowest terms via sequential `gcd` cancellation.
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

/// Reduce `(pos - neg) / (d1 * d2)` to lowest terms via sequential `gcd` cancellation.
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
    let ord = cmp_u256(pos, neg);
    let (mag, is_neg) = match ord {
        RatioOrdering::Equal => return Some(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(m) = sub_u256(pos, neg) else {
                return None;
            };
            (m, false)
        }
        RatioOrdering::Less => {
            let Some(m) = sub_u256(neg, pos) else {
                return None;
            };
            (m, true)
        }
    };
    let Some(reduced) = reduce_u256_over_product(mag, d1, d2) else {
        return None;
    };
    let num = if is_neg {
        let Some(n) = negate_u128_to_i128(reduced.num) else {
            return None;
        };
        n
    } else {
        let Some(n) = u128_to_non_negative_i128(reduced.num) else {
            return None;
        };
        n
    };
    Some(RationalI128 {
        num,
        den: reduced.den,
    })
}

/// Scale a signed `i128` value by a `u128` factor into a `SignedAcc256`.
fn scale_i128_wide(value: i128, factor: u128) -> SignedAcc256 {
    let mag = abs_i128_to_u128(value);
    if value >= 0 {
        SignedAcc256 {
            pos: mul_u128_wide(mag, factor),
            neg: U256 { hi: 0, lo: 0 },
        }
    } else {
        SignedAcc256 {
            pos: U256 { hi: 0, lo: 0 },
            neg: mul_u128_wide(mag, factor),
        }
    }
}

/// Book-value dilution decomposition outputs.
struct BookDilutionOutputs {
    post_offering_bvps: RationalI128,
    public_immediate_dilution_per_share: RationalI128,
    public_immediate_book_loss: RationalI128,
    promoter_book_value_gain: RationalI128,
    underwriter_bonus_book_value: RationalI128,
}

/// Compute immediate post-offering BVPS and the three-way book-transfer decomposition.
#[allow(clippy::question_mark)]
fn compute_book_dilution_outputs(
    input: KernelFinancingCostInput,
    gross_public_proceeds: u128,
    post_offering_basic_shares: u128,
    post_offering_tangible_assets: i128,
) -> Option<BookDilutionOutputs> {
    let Ok(post_offering_bvps) =
        reduce_rational_i128(post_offering_tangible_assets, post_offering_basic_shares)
    else {
        return None;
    };
    // offering_price - post_offering_bvps = (offering_price * basic_shares - post_assets) / basic_shares
    let off_scaled = mul_u128_wide(input.offering_price_per_share, post_offering_basic_shares);
    let post_acc = scale_i128_wide(post_offering_tangible_assets, 1);
    let Some(dil_pos) = add_u256(off_scaled, post_acc.neg) else {
        return None;
    };
    let Some((dil_n, dil_d)) =
        reduce_signed_u256_over_u128(dil_pos, post_acc.pos, post_offering_basic_shares)
    else {
        return None;
    };
    // public_immediate_book_loss = (gross * basic_shares - public_shares * post_assets) / basic_shares
    let gross_scaled = mul_u128_wide(gross_public_proceeds, post_offering_basic_shares);
    let pub_post = scale_i128_wide(post_offering_tangible_assets, input.public_shares);
    let Some(loss_pos) = add_u256(gross_scaled, pub_post.neg) else {
        return None;
    };
    let Some((loss_n, loss_d)) =
        reduce_signed_u256_over_u128(loss_pos, pub_post.pos, post_offering_basic_shares)
    else {
        return None;
    };
    // promoter_book_value_gain = (promoter_shares * post_assets - prior_assets * basic_shares) / basic_shares
    let prom_post = scale_i128_wide(post_offering_tangible_assets, input.promoter_shares);
    let prior_scaled = scale_i128_wide(input.prior_net_tangible_assets, post_offering_basic_shares);
    let Some(gain_pos) = add_u256(prom_post.pos, prior_scaled.neg) else {
        return None;
    };
    let Some(gain_neg) = add_u256(prom_post.neg, prior_scaled.pos) else {
        return None;
    };
    let Some((gain_n, gain_d)) =
        reduce_signed_u256_over_u128(gain_pos, gain_neg, post_offering_basic_shares)
    else {
        return None;
    };
    // underwriter_bonus_book_value = (underwriter_bonus_shares * post_assets) / basic_shares
    let bonus_post = scale_i128_wide(
        post_offering_tangible_assets,
        input.underwriter_bonus_shares,
    );
    let Some((bonus_n, bonus_d)) =
        reduce_signed_u256_over_u128(bonus_post.pos, bonus_post.neg, post_offering_basic_shares)
    else {
        return None;
    };
    Some(BookDilutionOutputs {
        post_offering_bvps,
        public_immediate_dilution_per_share: RationalI128 {
            num: dil_n,
            den: dil_d,
        },
        public_immediate_book_loss: RationalI128 {
            num: loss_n,
            den: loss_d,
        },
        promoter_book_value_gain: RationalI128 {
            num: gain_n,
            den: gain_d,
        },
        underwriter_bonus_book_value: RationalI128 {
            num: bonus_n,
            den: bonus_d,
        },
    })
}

/// Fundamental success-value and warrant-siphon outputs.
struct WarrantSiphonOutputs {
    pre_warrant_success_value_per_share: Option<RationalI128>,
    post_warrant_success_value_per_share: Option<RationalI128>,
    warrant_siphon_per_share: Option<RationalU128>,
    warrants_dilutive_at_success_value: bool,
}

/// Compute fundamental success values before and after warrant exercise.
///
/// Compares the warrant strike against the already reduced pre-exercise value
/// and cancels common factors across `(warrant_shares, spread)` and
/// `(pre_den, fully_diluted_shares)` before multiplication so representable
/// large-share offerings never hit spurious triple-product overflow.
#[allow(clippy::question_mark)]
fn compute_warrant_siphon_outputs(
    input: KernelFinancingCostInput,
    post_offering_basic_shares: u128,
    post_offering_fully_diluted_shares: u128,
    post_offering_tangible_assets: i128,
) -> Option<WarrantSiphonOutputs> {
    if post_offering_tangible_assets <= 0 {
        return Some(WarrantSiphonOutputs {
            pre_warrant_success_value_per_share: None,
            post_warrant_success_value_per_share: None,
            warrant_siphon_per_share: None,
            warrants_dilutive_at_success_value: false,
        });
    }
    let assets_u = abs_i128_to_u128(post_offering_tangible_assets);
    // pre_val = (assets_u * mult_num) / (mult_den * basic_shares), reduced upfront.
    let Some(pre_u) = reduce_product_ratio_u128(
        assets_u,
        input.success_value_multiple_num,
        input.success_value_multiple_den,
        post_offering_basic_shares,
    ) else {
        return None;
    };
    let Some(pre_num_i) = u128_to_non_negative_i128(pre_u.num) else {
        return None;
    };
    let pre_val = RationalI128 {
        num: pre_num_i,
        den: pre_u.den,
    };
    if input.warrant_shares == 0 {
        return Some(WarrantSiphonOutputs {
            pre_warrant_success_value_per_share: Some(pre_val),
            post_warrant_success_value_per_share: Some(pre_val),
            warrant_siphon_per_share: Some(RationalU128 { num: 0, den: 1 }),
            warrants_dilutive_at_success_value: false,
        });
    }
    // Warrants are in the money iff strike * pre_u.den < pre_u.num.
    let strike_scaled = mul_u128_wide(input.warrant_strike_per_share, pre_u.den);
    let pre_wide = U256 {
        hi: 0,
        lo: pre_u.num,
    };
    let is_itm = matches!(cmp_u256(strike_scaled, pre_wide), RatioOrdering::Less);
    if !is_itm {
        return Some(WarrantSiphonOutputs {
            pre_warrant_success_value_per_share: Some(pre_val),
            post_warrant_success_value_per_share: Some(pre_val),
            warrant_siphon_per_share: Some(RationalU128 { num: 0, den: 1 }),
            warrants_dilutive_at_success_value: false,
        });
    }
    // Since strike_scaled < U256 { hi: 0, lo: pre_u.num }, strike_scaled.hi == 0
    // and strike_scaled.lo < pre_u.num, so spread fits in u128 without overflow.
    let spread = pre_u.num - strike_scaled.lo;
    // siphon = (warrant_shares * spread) / (pre_u.den * fully_diluted_shares).
    let Some(siphon) = reduce_product_ratio_u128(
        input.warrant_shares,
        spread,
        pre_u.den,
        post_offering_fully_diluted_shares,
    ) else {
        return None;
    };
    // post_val = pre_val - siphon = (pre_u.num * q_s - siphon.num * sd_s) / (pre_u.den * q_s).
    let g_den = gcd_u128(pre_u.den, siphon.den);
    let q_s = siphon.den / g_den;
    let sd_s = pre_u.den / g_den;
    let lhs = mul_u128_wide(pre_u.num, q_s);
    let rhs = mul_u128_wide(siphon.num, sd_s);
    let Some(post_val) = reduce_signed_u256_over_product(lhs, rhs, pre_u.den, q_s) else {
        return None;
    };
    Some(WarrantSiphonOutputs {
        pre_warrant_success_value_per_share: Some(pre_val),
        post_warrant_success_value_per_share: Some(post_val),
        warrant_siphon_per_share: Some(siphon),
        warrants_dilutive_at_success_value: true,
    })
}

/// Basic post-offering share counts, tangible equity, and ownership fractions.
struct PostOfferingBasics {
    pre_offering_bvps: Option<RationalI128>,
    post_offering_basic_shares: u128,
    post_offering_fully_diluted_shares: u128,
    post_offering_tangible_assets: i128,
    public_ownership_share_basic: RationalU128,
    public_ownership_share_diluted: RationalU128,
}

/// Compute post-offering share counts, tangible equity, and public ownership shares.
#[allow(clippy::question_mark)]
fn compute_post_offering_basics(
    input: KernelFinancingCostInput,
    net_cash_proceeds: u128,
) -> Option<PostOfferingBasics> {
    let pre_offering_bvps = if input.promoter_shares == 0 {
        None
    } else {
        let Ok(bvps) = reduce_rational_i128(input.prior_net_tangible_assets, input.promoter_shares)
        else {
            return None;
        };
        Some(bvps)
    };
    let Some(s01) = input.promoter_shares.checked_add(input.public_shares) else {
        return None;
    };
    let Some(post_offering_basic_shares) = s01.checked_add(input.underwriter_bonus_shares) else {
        return None;
    };
    let Some(post_offering_fully_diluted_shares) =
        post_offering_basic_shares.checked_add(input.warrant_shares)
    else {
        return None;
    };
    let Some(acc0) = acc_add_i128(SignedAcc256::ZERO, input.prior_net_tangible_assets) else {
        return None;
    };
    let Some(post_pos) = add_u256_u128(acc0.pos, net_cash_proceeds) else {
        return None;
    };
    let Some(post_offering_tangible_assets) = acc_to_i128(SignedAcc256 {
        pos: post_pos,
        neg: acc0.neg,
    }) else {
        return None;
    };
    let Ok(public_ownership_share_basic) =
        reduce_rational_u128(input.public_shares, post_offering_basic_shares)
    else {
        return None;
    };
    let Ok(public_ownership_share_diluted) =
        reduce_rational_u128(input.public_shares, post_offering_fully_diluted_shares)
    else {
        return None;
    };
    Some(PostOfferingBasics {
        pre_offering_bvps,
        post_offering_basic_shares,
        post_offering_fully_diluted_shares,
        post_offering_tangible_assets,
        public_ownership_share_basic,
        public_ownership_share_diluted,
    })
}

/// Evaluate Ch. 47 new-issue financing cost, three-way public book dilution,
/// and warrant overhang siphon at a caller-supplied fundamental success multiple.
pub fn evaluate_financing_cost(
    input: KernelFinancingCostInput,
) -> Result<KernelFinancingCostAudit, FinancingCostKernelError> {
    if input.public_shares == 0 {
        return Err(FinancingCostKernelError::ZeroPublicShares);
    }
    if input.offering_price_per_share == 0 {
        return Err(FinancingCostKernelError::ZeroOfferingPrice);
    }
    if input.success_value_multiple_num == 0 || input.success_value_multiple_den == 0 {
        return Err(FinancingCostKernelError::ZeroSuccessMultiple);
    }
    let gross_wide = mul_u128_wide(input.public_shares, input.offering_price_per_share);
    let comm_wide = U256 {
        hi: 0,
        lo: input.cash_commission_total,
    };
    if matches!(cmp_u256(gross_wide, comm_wide), RatioOrdering::Less) {
        return Err(FinancingCostKernelError::CommissionExceedsProceeds);
    }
    if gross_wide.hi != 0 {
        return Err(FinancingCostKernelError::Overflow);
    }
    let gross_public_proceeds = gross_wide.lo;
    let net_cash_proceeds = gross_public_proceeds - input.cash_commission_total;
    let Ok(cash_commission_rate) =
        reduce_rational_u128(input.cash_commission_total, gross_public_proceeds)
    else {
        return Err(FinancingCostKernelError::Overflow);
    };
    let Some(basics) = compute_post_offering_basics(input, net_cash_proceeds) else {
        return Err(FinancingCostKernelError::Overflow);
    };
    let Some(book) = compute_book_dilution_outputs(
        input,
        gross_public_proceeds,
        basics.post_offering_basic_shares,
        basics.post_offering_tangible_assets,
    ) else {
        return Err(FinancingCostKernelError::Overflow);
    };
    let Some(warrants) = compute_warrant_siphon_outputs(
        input,
        basics.post_offering_basic_shares,
        basics.post_offering_fully_diluted_shares,
        basics.post_offering_tangible_assets,
    ) else {
        return Err(FinancingCostKernelError::Overflow);
    };
    Ok(KernelFinancingCostAudit {
        gross_public_proceeds,
        net_cash_proceeds,
        cash_commission_rate,
        pre_offering_bvps: basics.pre_offering_bvps,
        post_offering_basic_shares: basics.post_offering_basic_shares,
        post_offering_fully_diluted_shares: basics.post_offering_fully_diluted_shares,
        post_offering_tangible_assets: basics.post_offering_tangible_assets,
        post_offering_bvps: book.post_offering_bvps,
        public_immediate_dilution_per_share: book.public_immediate_dilution_per_share,
        public_immediate_book_loss: book.public_immediate_book_loss,
        promoter_book_value_gain: book.promoter_book_value_gain,
        underwriter_bonus_book_value: book.underwriter_bonus_book_value,
        public_ownership_share_basic: basics.public_ownership_share_basic,
        public_ownership_share_diluted: basics.public_ownership_share_diluted,
        pre_warrant_success_value_per_share: warrants.pre_warrant_success_value_per_share,
        post_warrant_success_value_per_share: warrants.post_warrant_success_value_per_share,
        warrant_siphon_per_share: warrants.warrant_siphon_per_share,
        warrants_dilutive_at_success_value: warrants.warrants_dilutive_at_success_value,
    })
}

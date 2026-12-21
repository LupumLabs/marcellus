//! Exact rational convertible anti-dilution and split-adjustment kernel
//! (Graham and Dodd, *Security Analysis*, Ch. 24, pp. 313-314).

use crate::wide::{RatioOrdering, cmp_u128_ratio, gcd_u128};

/// Exact non-negative rational `num / den` (`den > 0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RationalU128 {
    pub num: u128,
    pub den: u128,
}

/// Contractual anti-dilution protection clause on a convertible senior issue.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AntiDilutionClause {
    /// Standard Graham and Dodd formula: `C' = (C * O + N * P) / (O + N)`.
    WeightedAverage,
    /// Full-ratchet clause: reduces conversion price directly to `P` whenever
    /// new shares are issued below `C`.
    FullRatchet,
}

/// Why a convertible anti-dilution adjustment failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AntiDilutionKernelError {
    ZeroDenominator,
    ZeroConversionPrice,
    ZeroExistingShares,
    Overflow,
}

/// Reduce a non-negative rational `num / den` (`den > 0`) to lowest terms.
pub fn reduce_rational_u128(num: u128, den: u128) -> Result<RationalU128, AntiDilutionKernelError> {
    if den == 0 {
        return Err(AntiDilutionKernelError::ZeroDenominator);
    }
    if num == 0 {
        return Ok(RationalU128 { num: 0, den: 1 });
    }
    let g = gcd_u128(num, den);
    Ok(RationalU128 {
        num: num / g,
        den: den / g,
    })
}

/// Adjust a convertible's contractual conversion price `C` after issuing
/// `new_shares` (`N`) at contractual issue price `P` alongside `existing_shares`
/// (`O`).
///
/// Anti-dilution clauses only reduce conversion price when `N > 0` and `P < C`;
/// issuances at or above `C` leave `C` unchanged (in reduced form). All
/// common factors are canceled before and after multiplication to prevent
/// avoidable denominator blow-up across chained corporate actions.
pub fn adjust_conversion_price(
    clause: AntiDilutionClause,
    conversion_price: RationalU128,
    existing_shares: u128,
    new_shares: u128,
    issue_price: RationalU128,
) -> Result<RationalU128, AntiDilutionKernelError> {
    if conversion_price.den == 0 || issue_price.den == 0 {
        return Err(AntiDilutionKernelError::ZeroDenominator);
    }
    if conversion_price.num == 0 {
        return Err(AntiDilutionKernelError::ZeroConversionPrice);
    }
    if existing_shares == 0 {
        return Err(AntiDilutionKernelError::ZeroExistingShares);
    }

    let c_red = reduce_rational_u128(conversion_price.num, conversion_price.den)?;
    let p_red = reduce_rational_u128(issue_price.num, issue_price.den)?;

    if new_shares == 0 {
        return Ok(c_red);
    }

    // Never adjust upward when new shares are issued at or above C.
    if !matches!(
        cmp_u128_ratio(p_red.num, p_red.den, c_red.num, c_red.den),
        RatioOrdering::Less
    ) {
        return Ok(c_red);
    }

    match clause {
        AntiDilutionClause::FullRatchet => Ok(p_red),
        AntiDilutionClause::WeightedAverage => {
            if p_red.num == 0 {
                return stock_split_adjust(c_red, existing_shares, new_shares);
            }
            // Cancel common factors between existing and newly issued shares.
            let g_shares = gcd_u128(existing_shares, new_shares);
            let o_red = existing_shares / g_shares;
            let n_red = new_shares / g_shares;
            let Some(total_shares) = o_red.checked_add(n_red) else {
                return Err(AntiDilutionKernelError::Overflow);
            };

            // Use lcm(c_red.den, p_red.den) as the common price denominator.
            let g_den = gcd_u128(c_red.den, p_red.den);
            let p_scale = p_red.den / g_den;
            let c_scale = c_red.den / g_den;

            let Some(c_term_a) = c_red.num.checked_mul(p_scale) else {
                return Err(AntiDilutionKernelError::Overflow);
            };
            let Some(c_term) = c_term_a.checked_mul(o_red) else {
                return Err(AntiDilutionKernelError::Overflow);
            };
            let Some(p_term_a) = p_red.num.checked_mul(c_scale) else {
                return Err(AntiDilutionKernelError::Overflow);
            };
            let Some(p_term) = p_term_a.checked_mul(n_red) else {
                return Err(AntiDilutionKernelError::Overflow);
            };
            let Some(num) = c_term.checked_add(p_term) else {
                return Err(AntiDilutionKernelError::Overflow);
            };
            let Some(den_lcm) = c_red.den.checked_mul(p_scale) else {
                return Err(AntiDilutionKernelError::Overflow);
            };
            let Some(den) = den_lcm.checked_mul(total_shares) else {
                return Err(AntiDilutionKernelError::Overflow);
            };
            reduce_rational_u128(num, den)
        }
    }
}

/// Exact stock-split / stock-dividend conversion price adjustment (`P = 0`):
/// `C' = C * O / (O + N)`, with cross-cancellation so chained splits stay in
/// lowest terms.
pub fn stock_split_adjust(
    conversion_price: RationalU128,
    existing_shares: u128,
    added_shares: u128,
) -> Result<RationalU128, AntiDilutionKernelError> {
    if conversion_price.den == 0 {
        return Err(AntiDilutionKernelError::ZeroDenominator);
    }
    if conversion_price.num == 0 {
        return Err(AntiDilutionKernelError::ZeroConversionPrice);
    }
    if existing_shares == 0 {
        return Err(AntiDilutionKernelError::ZeroExistingShares);
    }

    let c_red = reduce_rational_u128(conversion_price.num, conversion_price.den)?;
    if added_shares == 0 {
        return Ok(c_red);
    }

    // Cancel common factors between O and N before forming O + N.
    let g_shares = gcd_u128(existing_shares, added_shares);
    let o_red = existing_shares / g_shares;
    let n_red = added_shares / g_shares;
    let Some(total_red) = o_red.checked_add(n_red) else {
        return Err(AntiDilutionKernelError::Overflow);
    };

    // Cross-cancel `(c_red.num / c_red.den) * (o_red / total_red)`.
    let g1 = gcd_u128(c_red.num, total_red);
    let g2 = gcd_u128(o_red, c_red.den);

    let num_left = c_red.num / g1;
    let num_right = o_red / g2;
    let den_left = c_red.den / g2;
    let den_right = total_red / g1;

    let Some(num) = num_left.checked_mul(num_right) else {
        return Err(AntiDilutionKernelError::Overflow);
    };
    let Some(den) = den_left.checked_mul(den_right) else {
        return Err(AntiDilutionKernelError::Overflow);
    };
    reduce_rational_u128(num, den)
}

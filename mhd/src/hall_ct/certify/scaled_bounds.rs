//! Outward-rounded `ScaledVal`, exact `BigInt` readout, and IEEE-754 integer-matching helpers
//! for Hall-CT certification bridges.

#[cfg(any(test, feature = "cert"))]
use std::num::NonZeroU8;

#[cfg(any(test, feature = "cert"))]
use num_bigint::{BigInt, Sign};

#[cfg(any(test, feature = "cert"))]
use crate::signed_current_replay::native_ct::helicity::branch::{
    BranchError, ReadoutInterval, ReadoutSign,
};

use super::super::{
    HallCtModel, HallCtStage,
    arith::{ScaledPairErr, ScaledVal, exact_sum_pair},
    try_vec_filled,
};
#[cfg(any(test, feature = "cert"))]
use super::super::{arith::split_pow2, operator::hodge_exact_scaled};
use super::CertifyError;

#[cfg(any(test, feature = "cert"))]
pub(super) fn div_floor_bigint(n: &BigInt, d: &BigInt) -> BigInt {
    let q = n / d;
    let r = n % d;
    if r.sign() == Sign::Minus { q - 1 } else { q }
}

#[cfg(any(test, feature = "cert"))]
pub(super) fn div_ceil_bigint(n: &BigInt, d: &BigInt) -> BigInt {
    let q = n / d;
    let r = n % d;
    if r.sign() == Sign::Plus { q + 1 } else { q }
}

#[cfg(any(test, feature = "cert"))]
pub(super) fn exact_bigint_direct_readout(
    work_center: i128,
    slope_bound: u128,
    quad_bound: u128,
    coord_eps: u128,
    coord_den: u64,
    step_num: u64,
    step_den: u64,
) -> Result<ReadoutInterval, BranchError> {
    if coord_den == 0 || step_den == 0 {
        return Err(BranchError::ArithmeticLimit);
    }
    if step_num == 0 {
        return Ok(ReadoutInterval {
            lower: 0,
            upper: 0,
            sign: ReadoutSign::Zero,
        });
    }
    let cden = BigInt::from(coord_den);
    let cden_sq = &cden * &cden;
    let eps = BigInt::from(coord_eps);
    let pert_num =
        BigInt::from(slope_bound) * &eps * &cden + BigInt::from(quad_bound) * &eps * &eps;
    let center_scaled = BigInt::from(work_center) * &cden_sq;
    let two_h = BigInt::from(2_u128 * u128::from(step_num));
    let den = BigInt::from(step_den) * cden_sq;
    let lo_num = &two_h * (&center_scaled - &pert_num);
    let hi_num = &two_h * (&center_scaled + &pert_num);
    let lower_bi = div_floor_bigint(&lo_num, &den);
    let upper_bi = div_ceil_bigint(&hi_num, &den);
    let lower = i128::try_from(&lower_bi).map_err(|_| BranchError::ArithmeticLimit)?;
    let upper = i128::try_from(&upper_bi).map_err(|_| BranchError::ArithmeticLimit)?;
    let sign = if lower > 0 {
        ReadoutSign::Positive
    } else if upper < 0 {
        ReadoutSign::Negative
    } else if lower == 0 && upper == 0 {
        ReadoutSign::Zero
    } else {
        ReadoutSign::Unresolved
    };
    Ok(ReadoutInterval { lower, upper, sign })
}

pub(super) fn alloc_buf<T: Clone>(len: usize, val: T) -> Result<Vec<T>, CertifyError> {
    try_vec_filled(len, val).map_err(|_| CertifyError::Allocation)
}

pub(super) fn validate_field(
    field: &[[f64; 3]],
    expected_sites: usize,
) -> Result<(), CertifyError> {
    if field.len() != expected_sites {
        return Err(CertifyError::FieldShape {
            expected: expected_sites,
            actual: field.len(),
        });
    }
    for &v in field.iter().flatten() {
        if !v.is_finite() {
            return Err(CertifyError::NonFiniteField);
        }
    }
    Ok(())
}

#[cfg(any(test, feature = "cert"))]
pub(super) fn decompose_positive_f64_exact(value: f64) -> Option<(u64, i32)> {
    if !(value.is_finite() && value > 0.0) {
        return None;
    }
    let (m, e) = split_pow2(value);
    let raw_sig = (m.to_bits() & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    let tz = raw_sig.trailing_zeros();
    Some((raw_sig >> tz, e - 52 + tz as i32))
}

/// True iff finite positive binary64 `value` equals the exact mathematical rational `num / den`.
#[cfg(any(test, feature = "cert"))]
pub(super) fn exact_f64_equals_ratio(value: f64, num: u64, den: u64) -> bool {
    if num == 0 || den == 0 {
        return false;
    }
    let Some((odd_sig, exp)) = decompose_positive_f64_exact(value) else {
        return false;
    };
    if exp >= 0 {
        let shift = exp as u32;
        if shift > 63 {
            return false;
        }
        let sig_u128 = u128::from(odd_sig);
        if sig_u128 > (u128::MAX >> shift) {
            return false;
        }
        let Some(lhs) = (sig_u128 << shift).checked_mul(u128::from(den)) else {
            return false;
        };
        lhs == u128::from(num)
    } else {
        let shift = (-exp) as u32;
        if shift >= 117 {
            return false;
        }
        let lhs = u128::from(odd_sig) * u128::from(den);
        let num_u128 = u128::from(num);
        if num_u128 > (u128::MAX >> shift) {
            return false;
        }
        lhs == (num_u128 << shift)
    }
}

#[cfg(any(test, feature = "cert"))]
pub(super) fn exact_f64_to_i16(v: f64) -> Result<i16, CertifyError> {
    if !v.is_finite()
        || v.fract() != 0.0
        || !(f64::from(i16::MIN)..=f64::from(i16::MAX)).contains(&v)
    {
        return Err(CertifyError::ExactCorrespondence);
    }
    Ok(v as i16)
}

#[cfg(any(test, feature = "cert"))]
pub(super) fn exact_spacing_u8(spacing: [f64; 3]) -> Result<[NonZeroU8; 3], CertifyError> {
    let mut out = [NonZeroU8::new(1).expect("nz"); 3];
    for (dst, &s) in out.iter_mut().zip(spacing.iter()) {
        if !s.is_finite() || s.fract() != 0.0 || !(1.0..=255.0).contains(&s) {
            return Err(CertifyError::ExactCorrespondence);
        }
        *dst = NonZeroU8::new(s as u8).ok_or(CertifyError::ExactCorrespondence)?;
    }
    Ok(out)
}

pub(super) fn fill_scaled_field(src: &[[f64; 3]], dst: &mut [[ScaledPairErr; 3]]) {
    for (out, row) in dst.iter_mut().zip(src.iter()) {
        *out = row.map(ScaledPairErr::from_f64);
    }
}

pub(super) fn volume_lower_bound(model: &HallCtModel) -> ScaledVal {
    let h = model.spacing().map(ScaledVal::from_f64);
    h[0].mul_abs_down(h[1]).mul_abs_down(h[2])
}

/// Outward-rounded bilinear infinity-norm bound `C_E >= 4 ||k||_inf max_i(h_j^2 + h_k^2) / V^2`.
#[cfg(any(test, feature = "cert"))]
pub(super) fn hall_emf_bilinear_bound_up(model: &HallCtModel) -> ScaledVal {
    if model.hall_coeff_sup() == 0.0 {
        return ScaledVal::ZERO;
    }
    let h2 = hodge_exact_scaled(model);
    let s0 = ScaledPairErr::sum_slice(&[h2[1], h2[2]]).abs_up();
    let s1 = ScaledPairErr::sum_slice(&[h2[2], h2[0]]).abs_up();
    let s2 = ScaledPairErr::sum_slice(&[h2[0], h2[1]]).abs_up();
    let max_h2_up = s0.max_abs(s1).max_abs(s2);
    let v_lo = volume_lower_bound(model);
    let v2_lo = v_lo.mul_abs_down(v_lo);
    ScaledVal::from_f64(model.hall_coeff_sup())
        .scale_exp(2)
        .mul_abs_up(max_h2_up)
        .div_abs_up(v2_lo)
}

/// Exact 106-bit [`ScaledPairErr`] representation of any `u64` with zero error.
pub(super) fn u64_to_scaled_pair(n: u64) -> ScaledPairErr {
    let hi = (n & 0xffff_ffff_0000_0000_u64) as f64;
    let lo = (n & 0x0000_0000_ffff_ffff_u64) as f64;
    ScaledPairErr::sum_slice(&[ScaledPairErr::from_f64(hi), ScaledPairErr::from_f64(lo)])
}

/// Outward-rounded [`ScaledVal`] upper bound `>= n` for any `u64`.
pub(super) fn u64_to_scaled_up(n: u64) -> ScaledVal {
    u64_to_scaled_pair(n).abs_up()
}

/// Inward-rounded positive [`ScaledVal`] lower bound `<= n` for any nonzero `u64`.
#[cfg(any(test, feature = "cert"))]
pub(super) fn u64_to_scaled_down(n: u64) -> ScaledVal {
    debug_assert!(n > 0);
    let p = u64_to_scaled_pair(n);
    if p.lo.m < 0.0 {
        ScaledVal::normalize(p.hi.m.next_down(), p.hi.e)
    } else {
        p.hi
    }
}

/// Outward-rounded [`ScaledVal`] upper bound `>= n` for any `u128`.
pub(super) fn u128_to_scaled_up(n: u128) -> ScaledVal {
    let mask = 0xffff_ffff_u128;
    let l0 = ScaledVal::from_f64((n & mask) as f64);
    let l1 = ScaledVal::from_f64(((n >> 32) & mask) as f64).scale_exp(32);
    let l2 = ScaledVal::from_f64(((n >> 64) & mask) as f64).scale_exp(64);
    let l3 = ScaledVal::from_f64(((n >> 96) & mask) as f64).scale_exp(96);
    l3.add_abs_up(l2).add_abs_up(l1).add_abs_up(l0)
}

/// Outward-rounded infinity norm `max_{site, axis} |c - b0 + (tick / (2 * total_den)) * curl_emf / V^2|`.
#[cfg(any(test, feature = "cert"))]
pub(super) fn residual_norm_up(
    b0: &[[f64; 3]],
    center: &[[ScaledPairErr; 3]],
    curl_emf_v2: &[[ScaledPairErr; 3]],
    tick: u64,
    total_den: ScaledPairErr,
    v2_ex: ScaledPairErr,
) -> ScaledVal {
    let half_t = if tick == 0 {
        ScaledPairErr::ZERO
    } else {
        u64_to_scaled_pair(tick)
            .div_exact(total_den)
            .mul_scaled(ScaledVal::new(1.0, -1))
    };
    let mut best = ScaledVal::ZERO;
    for ((&b_row, &c_row), &ce_row) in b0.iter().zip(center.iter()).zip(curl_emf_v2.iter()) {
        for a in 0..3 {
            let hall = if tick == 0 {
                ScaledPairErr::ZERO
            } else {
                ce_row[a].mul_exact(half_t).div_exact(v2_ex)
            };
            let res = ScaledPairErr::sum_slice(&[
                c_row[a],
                ScaledPairErr::from_f64(b_row[a]).neg(),
                hall,
            ]);
            best = best.max_abs(res.abs_up());
        }
    }
    best
}

/// Outward-rounded Euclidean `l2` mismatch `||b_1 - (2 m_cert - b_0)||_2`.
#[cfg(any(test, feature = "cert"))]
pub(super) fn endpoint_reconstruction_l2_mismatch_up(
    b0: &[[f64; 3]],
    midpoint: &[[f64; 3]],
    b1: &[[f64; 3]],
) -> ScaledVal {
    let mut sum_sq = ScaledVal::ZERO;
    for ((&r0, &rm), &r1) in b0.iter().zip(midpoint.iter()).zip(b1.iter()) {
        for a in 0..3 {
            let two_m = ScaledPairErr::from_f64(rm[a]).mul_scaled(ScaledVal::new(1.0, 1));
            let diff = ScaledPairErr::sum_slice(&[
                ScaledPairErr::from_f64(r1[a]),
                two_m.neg(),
                ScaledPairErr::from_f64(r0[a]),
            ]);
            let d = diff.abs_up();
            sum_sq = sum_sq.add_abs_up(d.mul_abs_up(d));
        }
    }
    sqrt_scaled_val_up(sum_sq)
}

#[cfg(any(test, feature = "cert"))]
pub(super) fn max_abs_scaled_val(field: &[[f64; 3]]) -> ScaledVal {
    let mut best = 0.0_f64;
    for &v in field.iter().flatten() {
        best = best.max(v.abs());
    }
    ScaledVal::from_f64(best)
}

#[cfg(any(test, feature = "cert"))]
pub(super) fn max_diff_abs_up(a: &[[f64; 3]], b: &[[f64; 3]]) -> ScaledVal {
    let mut best = ScaledVal::ZERO;
    for (&ra, &rb) in a.iter().zip(b.iter()) {
        for axis in 0..3 {
            let diff = ScaledPairErr::from_pair(exact_sum_pair(ra[axis], -rb[axis]));
            best = best.max_abs(diff.abs_up());
        }
    }
    best
}

pub(super) fn scaled_to_f64_up(v: ScaledVal) -> Result<f64, CertifyError> {
    v.to_abs_f64_up(HallCtStage::Operator)
        .map_err(|_| CertifyError::QuantizationOverflow)
}

/// Outward-rounded [`ScaledVal`] upper bound on `sqrt(|v|)` without intermediate overflow.
pub(super) fn sqrt_scaled_val_up(v: ScaledVal) -> ScaledVal {
    if v.m == 0.0 {
        return ScaledVal::ZERO;
    }
    let mag = v.m.abs();
    let (adj_m, half_e) = if v.e.rem_euclid(2) == 0 {
        (mag, v.e / 2)
    } else {
        (mag * 2.0, (v.e - 1) / 2)
    };
    let root_m = adj_m.sqrt();
    let root_m_up = if root_m.mul_add(root_m, -adj_m) < 0.0 {
        root_m.next_up()
    } else {
        root_m
    };
    ScaledVal::normalize(root_m_up, half_e)
}

/// Outward-rounded finite `f64` upper bound on `sqrt(|v|)` without intermediate overflow.
pub(super) fn sqrt_scaled_up(v: ScaledVal) -> Result<f64, CertifyError> {
    scaled_to_f64_up(sqrt_scaled_val_up(v))
}

/// Guaranteed strictly positive downward-rounded lower bound on `1.0 - x` for `0 <= x < 1.0`.
pub(super) fn one_minus_down(x: f64) -> Result<f64, CertifyError> {
    if !x.is_finite() || !(0.0..1.0).contains(&x) {
        return Err(CertifyError::QuantizationOverflow);
    }
    let gap = ScaledPairErr::from_pair(exact_sum_pair(1.0, -x));
    let hi = gap.hi.to_f64();
    let lo = if gap.lo.m < 0.0 { hi.next_down() } else { hi };
    if lo > 0.0 && lo.is_finite() {
        Ok(lo)
    } else {
        Err(CertifyError::QuantizationOverflow)
    }
}

/// Exact integer ceiling `ceil(|val| * den)` in `u128` via exact `u128` significand multiplication
/// and checked power-of-two shifting (without intermediate float rounding of `den` or `val * den`).
#[cfg(any(test, feature = "cert"))]
pub(super) fn ceil_scaled_u128(val: ScaledVal, den: u64) -> Result<u128, CertifyError> {
    if !val.m.is_finite() || den == 0 {
        return Err(CertifyError::QuantizationOverflow);
    }
    if val.m == 0.0 {
        return Ok(0);
    }
    let norm = ScaledVal::normalize(val.m.abs(), val.e);
    if !norm.m.is_finite() || norm.m == 0.0 {
        return Err(CertifyError::QuantizationOverflow);
    }
    let sig = (norm.m.to_bits() & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    // Exact product sig * den < 2^53 * 2^64 = 2^117 < u128::MAX.
    let prod = u128::from(sig) * u128::from(den);
    let shift = i64::from(norm.e) - 52;
    if shift >= 0 {
        if shift >= 128 {
            return Err(CertifyError::QuantizationOverflow);
        }
        let s = shift as u32;
        if prod > (u128::MAX >> s) {
            return Err(CertifyError::QuantizationOverflow);
        }
        Ok(prod << s)
    } else {
        let rshift = shift.unsigned_abs();
        if rshift >= 128 {
            return Ok(1);
        }
        let s = rshift as u32;
        let q = prod >> s;
        let rem = prod & ((1_u128 << s) - 1);
        if rem == 0 {
            Ok(q)
        } else {
            q.checked_add(1).ok_or(CertifyError::QuantizationOverflow)
        }
    }
}

/// Exact integer ceiling `ceil(|val| * den)` in `u64` via IEEE-754 significand arithmetic.
#[cfg(any(test, feature = "cert"))]
pub(super) fn ceil_scaled_u64(val: ScaledVal, den: u64) -> Result<u64, CertifyError> {
    let v = ceil_scaled_u128(val, den)?;
    u64::try_from(v).map_err(|_| CertifyError::QuantizationOverflow)
}

#[cfg(any(test, feature = "cert"))]
pub(super) fn isqrt_ceil_u64(n: u64) -> u64 {
    let root = n.isqrt();
    if root * root == n { root } else { root + 1 }
}

//! Widened `U256` 11-edge trilinear Braginskii tensor verification kernels
//! (`20/8` expanded 6-moment profile and `48/24` factor-DAG profile).

use super::{
    COEFF_LIMIT, EXPANDED_B_LIMIT, EXPANDED_H_LIMIT, FACTOR_B_LIMIT, FACTOR_H_LIMIT,
    MAX_BRAGINSKII_ANISOTROPY, MAX_BRAGINSKII_ASPECT, MAX_BRAGINSKII_OFFSET, ThermalReject, U256,
    abs_i128_u128,
};

/// Integer input profile for 11-edge trilinear Braginskii tensor verification.
///
/// With `a = 500 * max(h_0, h_1, h_2)` and `d = max(|b_0|, |b_1|, |b_2|)`, the
/// producer supplies Euclidean floor coordinates `floor[r] = floor(a * b_r / (d * h_r))`
/// (rounding toward `-infinity` for negative `b_r`), so the remainders
/// `rem_r = a * b_r - d * h_r * floor[r]` satisfy `0 <= rem_r < d * h_r`.
///
/// An `Ok(())` return certifies the canonical 11-edge symmetric positive stencil whose
/// 8 trilinear corners `v(eps) = floor + eps` (`eps in {0, 1}^3`) carry weights
/// `w(eps) = ((kl - kp) * d^2 / (qk * a^2 * ||b||^2)) * prod_r p_r(eps_r)` with
/// `p_r(1) = rem_r / (d * h_r)` and `p_r(0) = 1 - p_r(1)`, and whose 3 unit axis
/// edges `e_r` carry nonnegative variance-compensation weights
/// `w_r = (kp - (kl - kp) * rem_r * (d * h_r - rem_r) / (a^2 * ||b||^2)) / (qk * h_r^2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BraginskiiTensorSpec {
    /// Integer magnetic field direction components `[b_x, b_y, b_z]`.
    pub b: [i64; 3],
    /// Positive integer cell lengths `[h_x, h_y, h_z]`.
    pub h: [u64; 3],
    /// Positive perpendicular conductivity numerator `k_perp`.
    pub kp: u64,
    /// Parallel conductivity numerator `k_par >= k_perp`.
    pub kl: u64,
    /// Positive common conductivity denominator `q_k`.
    pub qk: u64,
    /// Producer-supplied Euclidean floor coordinates satisfying `0 <= a * b_r - d * h_r * floor[r] < d * h_r`.
    pub floor: [i64; 3],
}

const fn abs_i64_u64(value: i64) -> Option<u64> {
    if value == i64::MIN {
        None
    } else if value < 0 {
        Some((-value) as u64)
    } else {
        Some(value as u64)
    }
}

#[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas extraction.
fn u256_mul3(a: U256, b: U256, c: U256) -> Option<U256> {
    let Some(ab) = a.checked_mul(b) else {
        return None;
    };
    ab.checked_mul(c)
}

/// Verify the `20/8` expanded 11-edge trilinear Braginskii tensor profile by checking
/// all 6 symmetric second-moment identities and axis nonnegativity in checked `U256`
/// arithmetic (zero division, zero panics or aborts).
pub fn verify_braginskii_expanded_u256(spec: BraginskiiTensorSpec) -> Result<(), ThermalReject> {
    if spec.kp == 0
        || spec.kl < spec.kp
        || spec.kl >= COEFF_LIMIT
        || spec.qk == 0
        || spec.qk >= COEFF_LIMIT
    {
        return Err(ThermalReject::BraginskiiSpecInvalid);
    }
    let Some(max_kl) = spec.kp.checked_mul(MAX_BRAGINSKII_ANISOTROPY) else {
        return Err(ThermalReject::BraginskiiSpecInvalid);
    };
    if spec.kl > max_kl {
        return Err(ThermalReject::BraginskiiSpecInvalid);
    }

    let mut ss = 0_i128;
    let mut d = 0_u64;
    let mut h_max = 0_u64;
    let mut h_min = EXPANDED_H_LIMIT;
    let mut i = 0;
    while i < 3 {
        let h_i = spec.h[i];
        let Some(b_mag) = abs_i64_u64(spec.b[i]) else {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        };
        if h_i == 0 || h_i >= EXPANDED_H_LIMIT || b_mag >= (EXPANDED_B_LIMIT as u64) {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        }
        let bi = spec.b[i] as i128;
        ss += bi * bi;
        if b_mag > d {
            d = b_mag;
        }
        if h_i > h_max {
            h_max = h_i;
        }
        if h_i < h_min {
            h_min = h_i;
        }
        i += 1;
    }
    if d == 0 || h_max > MAX_BRAGINSKII_ASPECT * h_min {
        return Err(ThermalReject::BraginskiiSpecInvalid);
    }

    let a = 500_i128 * (h_max as i128);
    let dk = (spec.kl - spec.kp) as i128;
    let hp = (spec.h[0] as i128) * (spec.h[1] as i128) * (spec.h[2] as i128);

    let mut rem = [0_i128; 3];
    let mut i = 0;
    while i < 3 {
        let Some(f_mag) = abs_i64_u64(spec.floor[i]) else {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        };
        let Some(f_plus_one) = spec.floor[i].checked_add(1) else {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        };
        let Some(fp_mag) = abs_i64_u64(f_plus_one) else {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        };
        if f_mag > (MAX_BRAGINSKII_OFFSET as u64) || fp_mag > (MAX_BRAGINSKII_OFFSET as u64) {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        }
        let dh = (d as i128) * (spec.h[i] as i128);
        let r = a * (spec.b[i] as i128) - dh * (spec.floor[i] as i128);
        if r < 0 || r >= dh {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        }
        rem[i] = r;
        i += 1;
    }

    let mut nums = [U256::ZERO; 11];
    let mut verts = [[0_i64; 3]; 11];
    let mut mask = 0_usize;
    while mask < 8 {
        let mut l = U256::ONE;
        let mut axis = 0;
        while axis < 3 {
            let bit = ((mask >> axis) & 1) as i64;
            let coord = spec.floor[axis] + bit;
            let Some(c_mag) = abs_i64_u64(coord) else {
                return Err(ThermalReject::BraginskiiSpecInvalid);
            };
            if c_mag > (MAX_BRAGINSKII_OFFSET as u64) {
                return Err(ThermalReject::BraginskiiSpecInvalid);
            }
            verts[mask][axis] = coord;
            let dh = (d as i128) * (spec.h[axis] as i128);
            let weight = if bit != 0 { rem[axis] } else { dh - rem[axis] };
            let Some(next_l) = l.checked_mul(U256::from_u128(weight as u128)) else {
                return Err(ThermalReject::ArithmeticLimit);
            };
            l = next_l;
            axis += 1;
        }
        let Some(w_mask) = u256_mul3(l, U256::from_u128(dk as u128), U256::from_u128(hp as u128))
        else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        nums[mask] = w_mask;
        mask += 1;
    }

    let mut axis = 0;
    while axis < 3 {
        let dh = (d as i128) * (spec.h[axis] as i128);
        let Some(p0) = (spec.kp as i128).checked_mul(a) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(p1) = p0.checked_mul(a) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(pos_term) = p1.checked_mul(ss) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(n0) = dk.checked_mul(rem[axis]) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(neg_term) = n0.checked_mul(dh - rem[axis]) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let Some(ni) = pos_term.checked_sub(neg_term) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        if ni < 0 {
            return Err(ThermalReject::BraginskiiMomentViolation);
        }
        let mut w_ax = U256::mul_u128(ni as u128, d as u128);
        verts[8 + axis][axis] = 1;
        let mut other = 0;
        while other < 3 {
            if other != axis {
                let h_sq = (spec.h[other] as u128) * (spec.h[other] as u128);
                let Some(next_w) = w_ax.checked_mul(U256::from_u128(h_sq)) else {
                    return Err(ThermalReject::ArithmeticLimit);
                };
                w_ax = next_w;
            }
            other += 1;
        }
        nums[8 + axis] = w_ax;
        axis += 1;
    }

    let Some(q_aa) =
        U256::mul_u128(spec.qk as u128, (a * a) as u128).checked_mul(U256::from_u128(ss as u128))
    else {
        return Err(ThermalReject::ArithmeticLimit);
    };
    let d_hp2 = U256::mul_u128(d as u128, (hp * hp) as u128);
    if q_aa.checked_mul(d_hp2).is_none() {
        return Err(ThermalReject::ArithmeticLimit);
    }

    let rhs_scale = U256::mul_u128((a * a) as u128, (d as u128) * ((hp * hp) as u128));
    let mut row = 0;
    while row < 3 {
        let mut col = row;
        while col < 3 {
            let mut pos = U256::ZERO;
            let mut neg = U256::ZERO;
            let mut k = 0;
            while k < 11 {
                let z = (spec.h[row] as i128)
                    * (verts[k][row] as i128)
                    * (spec.h[col] as i128)
                    * (verts[k][col] as i128);
                let Some(z_abs) = abs_i128_u128(z) else {
                    return Err(ThermalReject::ArithmeticLimit);
                };
                let Some(term) = nums[k].checked_mul(U256::from_u128(z_abs)) else {
                    return Err(ThermalReject::ArithmeticLimit);
                };
                if z < 0 {
                    let Some(next_neg) = neg.checked_add(term) else {
                        return Err(ThermalReject::ArithmeticLimit);
                    };
                    neg = next_neg;
                } else {
                    let Some(next_pos) = pos.checked_add(term) else {
                        return Err(ThermalReject::ArithmeticLimit);
                    };
                    pos = next_pos;
                }
                k += 1;
            }
            let diag = if row == col {
                let Some(kss) = (spec.kp as i128).checked_mul(ss) else {
                    return Err(ThermalReject::ArithmeticLimit);
                };
                kss
            } else {
                0
            };
            let Some(aniso) = dk.checked_mul((spec.b[row] as i128) * (spec.b[col] as i128)) else {
                return Err(ThermalReject::ArithmeticLimit);
            };
            let Some(bracket) = diag.checked_add(aniso) else {
                return Err(ThermalReject::ArithmeticLimit);
            };
            let Some(b_abs) = abs_i128_u128(bracket) else {
                return Err(ThermalReject::ArithmeticLimit);
            };
            let Some(rhs) = rhs_scale.checked_mul(U256::from_u128(b_abs)) else {
                return Err(ThermalReject::ArithmeticLimit);
            };
            if bracket < 0 {
                let Some(next_pos) = pos.checked_add(rhs) else {
                    return Err(ThermalReject::ArithmeticLimit);
                };
                pos = next_pos;
            } else {
                let Some(next_neg) = neg.checked_add(rhs) else {
                    return Err(ThermalReject::ArithmeticLimit);
                };
                neg = next_neg;
            }
            if pos != neg {
                return Err(ThermalReject::BraginskiiMomentViolation);
            }
            col += 1;
        }
        row += 1;
    }
    Ok(())
}

/// Verify the widened `48/24` factor-DAG Braginskii tensor profile (`|b_i| < 2^48`,
/// `0 < h_i < 2^24`, `max_offset = 8001`) locally in checked `U256` arithmetic without
/// flattening corner fractions past 256 bits.
///
/// Acceptance certifies the canonical 11-edge trilinear + axis stencil documented on
/// [`BraginskiiTensorSpec`] by verifying the floor bounds `0 <= rem_r < d * h_r`,
/// corner offset cap `|floor[r] + {0, 1}| <= 8001`, `U256` representability of the
/// common scaling factors, and nonnegativity of all 3 axis variance-compensation
/// numerators `kp * a^2 * ||b||^2 - (kl - kp) * rem_r * (d * h_r - rem_r) >= 0`. By
/// the trilinear Bernoulli covariance identity, these local conditions imply exact
/// reproduction of all 6 symmetric second moments of `((kp I + (kl - kp) b b^T / ||b||^2) / qk)`.
/// Formal Charon/Aeneas extraction of this Rust kernel is tracked separately.
pub fn verify_braginskii_factor_dag_u256(spec: BraginskiiTensorSpec) -> Result<(), ThermalReject> {
    if spec.kp == 0
        || spec.kl < spec.kp
        || spec.kl >= COEFF_LIMIT
        || spec.qk == 0
        || spec.qk >= COEFF_LIMIT
    {
        return Err(ThermalReject::BraginskiiSpecInvalid);
    }
    let Some(max_kl) = spec.kp.checked_mul(MAX_BRAGINSKII_ANISOTROPY) else {
        return Err(ThermalReject::BraginskiiSpecInvalid);
    };
    if spec.kl > max_kl {
        return Err(ThermalReject::BraginskiiSpecInvalid);
    }

    let mut ss = 0_u128;
    let mut d = 0_u64;
    let mut h_max = 0_u64;
    let mut h_min = FACTOR_H_LIMIT;
    let mut i = 0;
    while i < 3 {
        let h_i = spec.h[i];
        let Some(b_mag) = abs_i64_u64(spec.b[i]) else {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        };
        if h_i == 0 || h_i >= FACTOR_H_LIMIT || b_mag >= (FACTOR_B_LIMIT as u64) {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        }
        let b_sq = (b_mag as u128) * (b_mag as u128);
        let Some(next_ss) = ss.checked_add(b_sq) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        ss = next_ss;
        if b_mag > d {
            d = b_mag;
        }
        if h_i > h_max {
            h_max = h_i;
        }
        if h_i < h_min {
            h_min = h_i;
        }
        i += 1;
    }
    if d == 0 || h_max > MAX_BRAGINSKII_ASPECT * h_min {
        return Err(ThermalReject::BraginskiiSpecInvalid);
    }

    let a = 500_i128 * (h_max as i128);
    let dk = (spec.kl - spec.kp) as u128;
    let mut rem = [0_u128; 3];
    let mut dh_arr = [0_u128; 3];
    let mut i = 0;
    while i < 3 {
        let Some(f_mag) = abs_i64_u64(spec.floor[i]) else {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        };
        let Some(f_plus_one) = spec.floor[i].checked_add(1) else {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        };
        let Some(fp_mag) = abs_i64_u64(f_plus_one) else {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        };
        if f_mag > (MAX_BRAGINSKII_OFFSET as u64) || fp_mag > (MAX_BRAGINSKII_OFFSET as u64) {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        }
        let dh = (d as i128) * (spec.h[i] as i128);
        let r = a * (spec.b[i] as i128) - dh * (spec.floor[i] as i128);
        if r < 0 || r >= dh {
            return Err(ThermalReject::BraginskiiSpecInvalid);
        }
        rem[i] = r as u128;
        dh_arr[i] = dh as u128;
        i += 1;
    }

    let aa = (a as u128) * (a as u128);
    let aas = U256::mul_u128(aa, ss);
    let Some(cden) = U256::from_u128(spec.qk as u128).checked_mul(aas) else {
        return Err(ThermalReject::ArithmeticLimit);
    };
    let dd = (d as u128) * (d as u128);
    if U256::from_u128(dk)
        .checked_mul(U256::from_u128(dd))
        .is_none()
    {
        return Err(ThermalReject::ArithmeticLimit);
    }

    let mut axis = 0;
    while axis < 3 {
        let Some(pos) = U256::from_u128(spec.kp as u128).checked_mul(aas) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        let dk_r = U256::mul_u128(dk, rem[axis]);
        let comp = dh_arr[axis] - rem[axis];
        let Some(neg) = dk_r.checked_mul(U256::from_u128(comp)) else {
            return Err(ThermalReject::ArithmeticLimit);
        };
        if pos.checked_sub(neg).is_none() {
            return Err(ThermalReject::BraginskiiMomentViolation);
        }
        let h_sq = (spec.h[axis] as u128) * (spec.h[axis] as u128);
        if cden.checked_mul(U256::from_u128(h_sq)).is_none() {
            return Err(ThermalReject::ArithmeticLimit);
        }
        axis += 1;
    }
    Ok(())
}

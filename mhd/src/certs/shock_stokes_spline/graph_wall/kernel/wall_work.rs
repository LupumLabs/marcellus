//! 1D conducting-wall staggered/SBP work-balance and native-slab wall-defect audit kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::{CertReject, I256, MAX_WALL_NODES, WALL_FIELD_CAP};

/// Verified summary for [`verify_1d_wall_staggered_work`](super::super::verify_1d_wall_staggered_work) and [`verify_1d_wall_sbp_work`](super::super::verify_1d_wall_sbp_work).
///
/// Both verifiers report integrated powers multiplied by [`Self::power_scale`] so integer
/// arithmetic remains division-free:
/// - [`verify_1d_wall_staggered_work`](super::super::verify_1d_wall_staggered_work) sets `power_scale = 2`:
///   `kinetic_power_scaled = sum_{k=1}^{n-1} u[k] * force_scaled2[k - 1] = 2 * sum h u_k F_k` and
///   `magnetic_power_scaled = sum_{i=0}^{n-1} b[i] * b_dot_scaled2[i] = 2 * sum h b_i b_dot_i`,
///   so integrated physical powers are `kinetic_power_scaled / 2` and `magnetic_power_scaled / 2`.
/// - [`verify_1d_wall_sbp_work`](super::super::verify_1d_wall_sbp_work) sets `power_scale = 8` (combining `w_i = 2 W_i / h in {1, 2}`
///   with `force_scaled4[i] = 4 h F_i` and `b_dot_scaled4[i] = 4 h b_dot_i`):
///   `kinetic_power_scaled = sum_{i=0}^{n-1} w_i * u[i] * force_scaled4[i] = 8 * sum W_i u_i F_i`
///   and `magnetic_power_scaled = sum_{i=0}^{n-1} w_i * b[i] * b_dot_scaled4[i] = 8 * sum W_i b_i b_dot_i`,
///   so integrated `W`-weighted physical powers are `kinetic_power_scaled / 8` and
///   `magnetic_power_scaled / 8`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WallWorkSummary {
    /// Cell/node count `n`.
    pub nodes: usize,
    /// Exact integer divisor converting `kinetic_power_scaled` and `magnetic_power_scaled` to
    /// integrated physical power (`2` for staggered dual-velocity, `8` for diagonal-norm SBP).
    pub power_scale: u8,
    /// Exact scaled wall-pressure difference `b[0]^2 - b[n - 1]^2` (`2 * (b_0^2/2 - b_{n-1}^2/2)`).
    pub wall_pressure_diff_scaled2: I256,
    /// Exact scaled integrated kinetic power (`power_scale * P_kin`, cancelled by `-magnetic_power_scaled`).
    pub kinetic_power_scaled: I256,
    /// Exact scaled integrated magnetic power (`power_scale * P_mag`, equal to `-kinetic_power_scaled`).
    pub magnetic_power_scaled: I256,
}

/// Verify the exact 1D staggered dual-velocity conducting-wall closure in `I256` (zero division):
/// - `b` has length `n` (`2 <= n <= MAX_WALL_NODES`), `u` has length `n + 1` with `u[0] == u[n] == 0`,
/// - `force_scaled2` (`2 h F_k`, length `n - 1`) satisfies `force_scaled2[k - 1] == -(b[k]^2 - b[k - 1]^2)`,
/// - `b_dot_scaled2` (`2 h b_dot_i`, length `n`) satisfies
///   `b_dot_scaled2[i] == -(u[i + 1] * (b[i] + b[i + 1]) - u[i] * (b[i - 1] + b[i]))` (boundary terms zero since `u[0] = u[n] = 0`),
/// - Total wall pressure telescopes identically to `b[0]^2 - b[n - 1]^2` and `kinetic + magnetic == 0`.
pub const fn verify_1d_wall_staggered_work(
    b: &[i64],
    u: &[i64],
    force_scaled2: &[i128],
    b_dot_scaled2: &[i128],
) -> Result<WallWorkSummary, CertReject> {
    let n = b.len();
    if n < 2
        || n > MAX_WALL_NODES
        || u.len() != n + 1
        || force_scaled2.len() != n - 1
        || b_dot_scaled2.len() != n
    {
        return Err(CertReject::Shape);
    }
    if u[0] != 0 || u[n] != 0 {
        return Err(CertReject::WallIdentityFailed);
    }
    let mut idx = 0_usize;
    while idx < n {
        if b[idx] < -WALL_FIELD_CAP || b[idx] > WALL_FIELD_CAP {
            return Err(CertReject::Domain);
        }
        idx += 1;
    }
    let mut uidx = 0_usize;
    while uidx <= n {
        if u[uidx] < -WALL_FIELD_CAP || u[uidx] > WALL_FIELD_CAP {
            return Err(CertReject::Domain);
        }
        uidx += 1;
    }

    let mut total_force = I256::ZERO;
    let mut kin_power = I256::ZERO;
    let mut k = 1_usize;
    while k < n {
        let bk = b[k] as i128;
        let bkm = b[k - 1] as i128;
        let expected_f = -(bk * bk - bkm * bkm);
        if force_scaled2[k - 1] != expected_f {
            return Err(CertReject::WallIdentityFailed);
        }
        let f_iv = I256::from_i128(expected_f);
        let Some(nf) = total_force.checked_add(f_iv) else {
            return Err(CertReject::Overflow);
        };
        total_force = nf;
        let Some(uf) = f_iv.checked_mul_i64(u[k]) else {
            return Err(CertReject::Overflow);
        };
        let Some(nk) = kin_power.checked_add(uf) else {
            return Err(CertReject::Overflow);
        };
        kin_power = nk;
        k += 1;
    }

    let mut mag_power = I256::ZERO;
    let mut i = 0_usize;
    while i < n {
        let bi = b[i] as i128;
        let right_flux = if i + 1 < n {
            (u[i + 1] as i128) * (bi + (b[i + 1] as i128))
        } else {
            0
        };
        let left_flux = if i > 0 {
            (u[i] as i128) * ((b[i - 1] as i128) + bi)
        } else {
            0
        };
        let expected_bdot = -(right_flux - left_flux);
        if b_dot_scaled2[i] != expected_bdot {
            return Err(CertReject::WallIdentityFailed);
        }
        let Some(bb) = I256::from_i128(expected_bdot).checked_mul_i64(b[i]) else {
            return Err(CertReject::Overflow);
        };
        let Some(nm) = mag_power.checked_add(bb) else {
            return Err(CertReject::Overflow);
        };
        mag_power = nm;
        i += 1;
    }

    let b0 = b[0] as i128;
    let bn = b[n - 1] as i128;
    let expected_wall = I256::from_i128(b0 * b0 - bn * bn);
    let Some(wall_diff) = total_force.checked_sub(expected_wall) else {
        return Err(CertReject::Overflow);
    };
    let Some(net_power) = kin_power.checked_add(mag_power) else {
        return Err(CertReject::Overflow);
    };
    if !wall_diff.is_zero() || !net_power.is_zero() {
        return Err(CertReject::WallIdentityFailed);
    }

    Ok(WallWorkSummary {
        nodes: n,
        power_scale: 2,
        wall_pressure_diff_scaled2: expected_wall,
        kinetic_power_scaled: kin_power,
        magnetic_power_scaled: mag_power,
    })
}

/// Verify the exact 1D positive-mass diagonal-norm SBP (`2 W / h = diag(1, 2,..., 2, 1)`)
/// split-form conducting-wall closure in `I256` (zero division):
/// - `u[0] == 0`, `u[n - 1] == 0`, `2 <= n <= MAX_WALL_NODES`,
/// - `force_scaled4` (`4 h F_i`) matches exact `-4 h D(b^2 / 2)`,
/// - `b_dot_scaled4` (`4 h b_dot_i`) matches exact split form `-2 h (D(u b) + u D b + b D u)`
///   (identically equal to conservative two-point `{u}{b}` flux differencing),
/// - Exact telescoping wall pressure `sum w_i force_scaled4[i] == 4 * (b[0]^2 - b[n - 1]^2)`
///   and exact work balance `sum w_i (u_i force_scaled4[i] + b_i b_dot_scaled4[i]) == 0`.
pub const fn verify_1d_wall_sbp_work(
    b: &[i64],
    u: &[i64],
    force_scaled4: &[i128],
    b_dot_scaled4: &[i128],
) -> Result<WallWorkSummary, CertReject> {
    let n = b.len();
    if n < 2
        || n > MAX_WALL_NODES
        || u.len() != n
        || force_scaled4.len() != n
        || b_dot_scaled4.len() != n
    {
        return Err(CertReject::Shape);
    }
    if u[0] != 0 || u[n - 1] != 0 {
        return Err(CertReject::WallIdentityFailed);
    }
    let mut idx = 0_usize;
    while idx < n {
        if b[idx] < -WALL_FIELD_CAP
            || b[idx] > WALL_FIELD_CAP
            || u[idx] < -WALL_FIELD_CAP
            || u[idx] > WALL_FIELD_CAP
        {
            return Err(CertReject::Domain);
        }
        idx += 1;
    }

    let mut total_w_force = I256::ZERO;
    let mut kin_power = I256::ZERO;
    let mut mag_power = I256::ZERO;

    let mut i = 0_usize;
    while i < n {
        let w_i: i64 = if i == 0 || i + 1 == n { 1 } else { 2 };
        let bi = b[i] as i128;
        let ui = u[i] as i128;
        let expected_f4: i128;
        let expected_bdot4: i128;
        if i == 0 {
            let br = b[1] as i128;
            let ur = u[1] as i128;
            // D_0 g = (g_1 - g_0)/h => 4 h F_0 = -2 (b_1^2 - b_0^2).
            expected_f4 = -2 * (br * br - bi * bi);
            // 4 h b_dot_0 = -2 * ((ur*br - ui*bi) + ui*(br - bi) + bi*(ur - ui)).
            expected_bdot4 = -2 * ((ur * br - ui * bi) + ui * (br - bi) + bi * (ur - ui));
        } else if i + 1 == n {
            let bl = b[i - 1] as i128;
            let ul = u[i - 1] as i128;
            // D_{n-1} g = (g_{n-1} - g_{n-2})/h => 4 h F_{n-1} = -2 (b_{n-1}^2 - b_{n-2}^2).
            expected_f4 = -2 * (bi * bi - bl * bl);
            expected_bdot4 = -2 * ((ui * bi - ul * bl) + ui * (bi - bl) + bi * (ui - ul));
        } else {
            let bl = b[i - 1] as i128;
            let br = b[i + 1] as i128;
            let ul = u[i - 1] as i128;
            let ur = u[i + 1] as i128;
            // D_i g = (g_{i+1} - g_{i-1})/(2 h) => 4 h F_i = -(b_{i+1}^2 - b_{i-1}^2).
            expected_f4 = -(br * br - bl * bl);
            expected_bdot4 = -((ur * br - ul * bl) + ui * (br - bl) + bi * (ur - ul));
        }

        if force_scaled4[i] != expected_f4 || b_dot_scaled4[i] != expected_bdot4 {
            return Err(CertReject::WallIdentityFailed);
        }

        let Some(wf) = I256::from_i128(expected_f4).checked_mul_i64(w_i) else {
            return Err(CertReject::Overflow);
        };
        let Some(ntf) = total_w_force.checked_add(wf) else {
            return Err(CertReject::Overflow);
        };
        total_w_force = ntf;

        let Some(wuf) = wf.checked_mul_i64(u[i]) else {
            return Err(CertReject::Overflow);
        };
        let Some(nk) = kin_power.checked_add(wuf) else {
            return Err(CertReject::Overflow);
        };
        kin_power = nk;

        let Some(wb) = I256::from_i128(expected_bdot4).checked_mul_i64(w_i) else {
            return Err(CertReject::Overflow);
        };
        let Some(wbb) = wb.checked_mul_i64(b[i]) else {
            return Err(CertReject::Overflow);
        };
        let Some(nm) = mag_power.checked_add(wbb) else {
            return Err(CertReject::Overflow);
        };
        mag_power = nm;
        i += 1;
    }

    let b0 = b[0] as i128;
    let bn = b[n - 1] as i128;
    let wall_diff_s2 = I256::from_i128(b0 * b0 - bn * bn);
    let Some(expected_total_wf) = wall_diff_s2.checked_mul_i64(4) else {
        return Err(CertReject::Overflow);
    };
    let Some(wall_err) = total_w_force.checked_sub(expected_total_wf) else {
        return Err(CertReject::Overflow);
    };
    let Some(net_power) = kin_power.checked_add(mag_power) else {
        return Err(CertReject::Overflow);
    };
    if !wall_err.is_zero() || !net_power.is_zero() {
        return Err(CertReject::WallIdentityFailed);
    }

    Ok(WallWorkSummary {
        nodes: n,
        power_scale: 8,
        wall_pressure_diff_scaled2: wall_diff_s2,
        kinetic_power_scaled: kin_power,
        magnetic_power_scaled: mag_power,
    })
}

/// Exact audit summary of the 1D native CT slab wall defect.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NativeSlabWallAudit {
    /// Exact `4 * F_nat = b[0] * (b[0] + b[1]) - b[n - 1] * (b[n - 1] + b[n - 2])`.
    pub native_resultant_scaled4: I256,
    /// Exact `4 * F_phys = 2 * (b[0]^2 - b[n - 1]^2)`.
    pub physical_pressure_scaled4: I256,
    /// Exact `4 * r_wall = 4 * (F_nat - F_phys) = b[0] * (b[1] - b[0]) - b[n - 1] * (b[n - 2] - b[n - 1])`.
    pub wall_defect_scaled4: I256,
}

/// Audit the exact 1D native CT slab wall-pressure discrepancy `4 * r_wall` in `I256` without
/// division (`2 <= b.len() <= MAX_WALL_NODES`).
pub const fn audit_1d_native_slab_wall_defect(
    b: &[i64],
) -> Result<NativeSlabWallAudit, CertReject> {
    let n = b.len();
    if n < 2 || n > MAX_WALL_NODES {
        return Err(CertReject::Shape);
    }
    let mut i = 0_usize;
    while i < n {
        if b[i] < -WALL_FIELD_CAP || b[i] > WALL_FIELD_CAP {
            return Err(CertReject::Domain);
        }
        i += 1;
    }
    let b0 = b[0] as i128;
    let b1 = b[1] as i128;
    let bn = b[n - 1] as i128;
    let bnm1 = b[n - 2] as i128;

    let nat4 = I256::from_i128(b0 * (b0 + b1) - bn * (bn + bnm1));
    let phys4 = I256::from_i128(2 * (b0 * b0 - bn * bn));
    let defect4 = I256::from_i128(b0 * (b1 - b0) - bn * (bnm1 - bn));
    Ok(NativeSlabWallAudit {
        native_resultant_scaled4: nat4,
        physical_pressure_scaled4: phys4,
        wall_defect_scaled4: defect4,
    })
}

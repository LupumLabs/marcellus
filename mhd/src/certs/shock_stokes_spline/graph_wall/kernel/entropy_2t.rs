//! Closed two-temperature entropy-step certification kernels with outward dyadic log bounds.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use crate::exact_limbs::{u256_add, u256_from_u128, u256_mul_u64, u256_mul_u128};
use crate::outward_log::kernel::{LogPrecision, LogRatioOutcome, U256, log_ratio};

use super::{CertReject, ENTROPY_STATE_CAP, EOS_SIGNED_CAP, I256, MAX_ENTROPY_CELLS};

/// Scale-aligned positive integer 2T monatomic (`gamma = 5/3, Z = 1, R_i = R_e = 1`) cell state
/// for [`verify_2t_closed_entropy_step`](super::super::verify_2t_closed_entropy_step).
///
/// Cross-multiplied monatomic EOS and kinetic-energy identities verified per cell:
/// - `2 * e_i == 3 * rho * t_i` and `2 * e_e == 3 * rho * t_e`,
/// - `2 * rho * (total_energy - e_i - e_e - mag_energy) == mx^2 + my^2 + mz^2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoTempCellState {
    /// Positive cell volume `V_K` (`1 <= volume <= ENTROPY_STATE_CAP`).
    pub volume: u64,
    /// Positive mass density `rho_K` (`1 <= rho <= ENTROPY_STATE_CAP`).
    pub rho: u64,
    /// Positive ion temperature `T_{i,K}` (`1 <= t_i <= ENTROPY_STATE_CAP`).
    pub t_i: u64,
    /// Positive electron temperature `T_{e,K}` (`1 <= t_e <= ENTROPY_STATE_CAP`).
    pub t_e: u64,
    /// Positive ion internal energy density `e_{i,K}` (`1 <= e_i <= EOS_SIGNED_CAP as u64`).
    pub e_i: u64,
    /// Positive electron internal energy density `e_{e,K}` (`1 <= e_e <= EOS_SIGNED_CAP as u64`).
    pub e_e: u64,
    /// Nonnegative magnetic energy density `W_{B,K}` (`0 <= mag_energy <= EOS_SIGNED_CAP`).
    pub mag_energy: i64,
    /// Total energy density `U_K` (`|total_energy| <= EOS_SIGNED_CAP`).
    pub total_energy: i64,
    /// Signed momentum density components `(m_x, m_y, m_z)` (`|m_a| <= EOS_SIGNED_CAP`).
    pub momentum: [i64; 3],
}

/// Three-valued outward-interval verdict for [`verify_2t_closed_entropy_step`](super::super::verify_2t_closed_entropy_step).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EntropyStepVerdict {
    /// Strictly certified `Delta S_tot >= 0` (`delta_2s_lo >= 0`).
    Certified,
    /// Strictly refuted `Delta S_tot < 0` (`delta_2s_hi < 0`).
    Refuted,
    /// Outward `2 Delta S_tot` enclosure straddles zero (`delta_2s_lo < 0 <= delta_2s_hi`).
    Inconclusive,
}

/// Entropy diagnostics from [`TwoTempEntropyReceipt::summary`](super::super::TwoTempEntropyReceipt::summary).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoTempEntropySummary {
    /// Three-valued total-entropy verdict.
    pub verdict: EntropyStepVerdict,
    /// Cell count verified.
    pub cells: usize,
    /// Exact conserved total mass `sum_K rho_K * V_K`.
    pub total_mass: U256,
    /// Exact conserved total energy `sum_K U_K * V_K`.
    pub total_energy: I256,
    /// Outward lower bound on `2 * Delta S_tot * 2^p`.
    pub delta_2s_lo: I256,
    /// Outward upper bound on `2 * Delta S_tot * 2^p`.
    pub delta_2s_hi: I256,
}

/// Check strict positivity and exact cross-multiplied 2T monatomic EOS + kinetic identity on one cell.
const fn check_cell_positivity_and_eos(cell: TwoTempCellState) -> Result<(), CertReject> {
    let e_cap = EOS_SIGNED_CAP as u64;
    if cell.volume == 0
        || cell.volume > ENTROPY_STATE_CAP
        || cell.rho == 0
        || cell.rho > ENTROPY_STATE_CAP
        || cell.t_i == 0
        || cell.t_i > ENTROPY_STATE_CAP
        || cell.t_e == 0
        || cell.t_e > ENTROPY_STATE_CAP
        || cell.e_i == 0
        || cell.e_i > e_cap
        || cell.e_e == 0
        || cell.e_e > e_cap
        || cell.mag_energy < 0
        || cell.mag_energy > EOS_SIGNED_CAP
        || cell.total_energy < -EOS_SIGNED_CAP
        || cell.total_energy > EOS_SIGNED_CAP
    {
        return Err(CertReject::Domain);
    }
    let mut a = 0_usize;
    while a < 3 {
        let ma = cell.momentum[a];
        if ma < -EOS_SIGNED_CAP || ma > EOS_SIGNED_CAP {
            return Err(CertReject::Domain);
        }
        a += 1;
    }
    // Ideal monatomic 2T thermal EOS: 2 * e_i == 3 * rho * T_i and 2 * e_e == 3 * rho * T_e.
    let ei_lhs = (cell.e_i as u128) * 2;
    let ei_rhs = 3_u128 * (cell.rho as u128) * (cell.t_i as u128);
    let ee_lhs = (cell.e_e as u128) * 2;
    let ee_rhs = 3_u128 * (cell.rho as u128) * (cell.t_e as u128);
    if ei_lhs != ei_rhs || ee_lhs != ee_rhs {
        return Err(CertReject::ConservationFailed);
    }
    // Kinetic energy density residual: U - e_i - e_e - W_B >= 0,
    // and exact 2 * rho * (U - e_i - e_e - W_B) == mx^2 + my^2 + mz^2.
    let kin_num = (cell.total_energy as i128)
        - (cell.e_i as i128)
        - (cell.e_e as i128)
        - (cell.mag_energy as i128);
    if kin_num < 0 {
        return Err(CertReject::ConservationFailed);
    }
    let Some(two_rho) = (cell.rho as u128).checked_mul(2) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_u128) = two_rho.checked_mul(kin_num as u128) else {
        return Err(CertReject::Overflow);
    };
    let mx = cell.momentum[0].unsigned_abs() as u128;
    let my = cell.momentum[1].unsigned_abs() as u128;
    let mz = cell.momentum[2].unsigned_abs() as u128;
    let Some(mx2) = mx.checked_mul(mx) else {
        return Err(CertReject::Overflow);
    };
    let Some(my2) = my.checked_mul(my) else {
        return Err(CertReject::Overflow);
    };
    let Some(mz2) = mz.checked_mul(mz) else {
        return Err(CertReject::Overflow);
    };
    let Some(s12) = mx2.checked_add(my2) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs_u128) = s12.checked_add(mz2) else {
        return Err(CertReject::Overflow);
    };
    if lhs_u128 != rhs_u128 {
        return Err(CertReject::ConservationFailed);
    }
    Ok(())
}

/// Accumulate `scale * ln(num / den)` in `2^-p` units into `(lo, hi)` using one signed outward
/// `log_ratio(num, den, precision)` call (`scale > 0`).
const fn accumulate_scaled_log_ratio(
    num: u64,
    den: u64,
    scale: u128,
    precision: LogPrecision,
    lo: I256,
    hi: I256,
) -> Result<(I256, I256), CertReject> {
    let b = match log_ratio(num, den, precision) {
        LogRatioOutcome::Accepted(b) => b,
        LogRatioOutcome::Rejected(_) => return Err(CertReject::Domain),
    };
    let Some(lo_mag) = u256_mul_u128(b.abs_lo(), scale) else {
        return Err(CertReject::Overflow);
    };
    let Some(hi_mag) = u256_mul_u128(b.abs_hi(), scale) else {
        return Err(CertReject::Overflow);
    };
    let (term_lo, term_hi) = if b.is_negative() {
        (
            I256::from_parts(true, hi_mag),
            I256::from_parts(true, lo_mag),
        )
    } else {
        (
            I256::from_parts(false, lo_mag),
            I256::from_parts(false, hi_mag),
        )
    };
    let Some(new_lo) = lo.checked_add(term_lo) else {
        return Err(CertReject::Overflow);
    };
    let Some(new_hi) = hi.checked_add(term_hi) else {
        return Err(CertReject::Overflow);
    };
    Ok((new_lo, new_hi))
}

/// Accumulate outward `2 * m_K * s_K = m_K * (3 ln T_i + 3 ln T_e - 4 ln rho)` in `2^-p` units
/// into `(lo, hi)` with sign `+1` (new state) or `-1` (old state).
const fn accumulate_cell_entropy(
    cell: TwoTempCellState,
    precision: LogPrecision,
    add_positive: bool,
    lo: I256,
    hi: I256,
) -> Result<(I256, I256), CertReject> {
    let b_ti = match log_ratio(cell.t_i, 1, precision) {
        LogRatioOutcome::Accepted(b) => b,
        LogRatioOutcome::Rejected(_) => return Err(CertReject::Domain),
    };
    let b_te = match log_ratio(cell.t_e, 1, precision) {
        LogRatioOutcome::Accepted(b) => b,
        LogRatioOutcome::Rejected(_) => return Err(CertReject::Domain),
    };
    let b_rho = match log_ratio(cell.rho, 1, precision) {
        LogRatioOutcome::Accepted(b) => b,
        LogRatioOutcome::Rejected(_) => return Err(CertReject::Domain),
    };

    // Since t_i, t_e, rho >= 1, all three log brackets are nonnegative!
    let Some(ti3_lo) = u256_mul_u64(b_ti.abs_lo(), 3) else {
        return Err(CertReject::Overflow);
    };
    let Some(ti3_hi) = u256_mul_u64(b_ti.abs_hi(), 3) else {
        return Err(CertReject::Overflow);
    };
    let Some(te3_lo) = u256_mul_u64(b_te.abs_lo(), 3) else {
        return Err(CertReject::Overflow);
    };
    let Some(te3_hi) = u256_mul_u64(b_te.abs_hi(), 3) else {
        return Err(CertReject::Overflow);
    };
    let Some(rho4_lo) = u256_mul_u64(b_rho.abs_lo(), 4) else {
        return Err(CertReject::Overflow);
    };
    let Some(rho4_hi) = u256_mul_u64(b_rho.abs_hi(), 4) else {
        return Err(CertReject::Overflow);
    };

    let Some(pos_lo) = u256_add(ti3_lo, te3_lo) else {
        return Err(CertReject::Overflow);
    };
    let Some(pos_hi) = u256_add(ti3_hi, te3_hi) else {
        return Err(CertReject::Overflow);
    };

    // s_lo = pos_lo - rho4_hi, s_hi = pos_hi - rho4_lo.
    let Some(s_lo) = I256::from_parts(false, pos_lo).checked_sub(I256::from_parts(false, rho4_hi))
    else {
        return Err(CertReject::Overflow);
    };
    let Some(s_hi) = I256::from_parts(false, pos_hi).checked_sub(I256::from_parts(false, rho4_lo))
    else {
        return Err(CertReject::Overflow);
    };

    let mass_k = (cell.rho as u128) * (cell.volume as u128);
    let Some(ms_lo) = s_lo.checked_mul_u128(mass_k) else {
        return Err(CertReject::Overflow);
    };
    let Some(ms_hi) = s_hi.checked_mul_u128(mass_k) else {
        return Err(CertReject::Overflow);
    };

    if add_positive {
        let Some(new_lo) = lo.checked_add(ms_lo) else {
            return Err(CertReject::Overflow);
        };
        let Some(new_hi) = hi.checked_add(ms_hi) else {
            return Err(CertReject::Overflow);
        };
        Ok((new_lo, new_hi))
    } else {
        let Some(new_lo) = lo.checked_sub(ms_hi) else {
            return Err(CertReject::Overflow);
        };
        let Some(new_hi) = hi.checked_sub(ms_lo) else {
            return Err(CertReject::Overflow);
        };
        Ok((new_lo, new_hi))
    }
}

/// Evaluate closed-domain 2T monatomic (`gamma = 5/3, Z = 1, R_i = R_e = 1`) endpoint
/// positivity, fixed-mesh pairwise volume equality, exact total mass and total energy
/// conservation, cross-multiplied EOS/kinetic balance, and the outward total-entropy enclosure
/// using [`crate::outward_log::log_ratio`] and exact `I256` accumulation.
///
/// Requires fixed per-cell volumes (`old_cells[i].volume == new_cells[i].volume` for every `i`);
/// any volume mismatch returns `Err(CertReject::Shape)`. Returns `Ok` for all three entropy
/// verdicts (`Certified`, `Refuted`, `Inconclusive`) once shape, domain, mass/energy conservation,
/// and EOS checks pass; callers must inspect `summary.verdict == EntropyStepVerdict::Certified`
/// before accepting entropy non-decrease.
pub const fn verify_2t_closed_entropy_step(
    old_cells: &[TwoTempCellState],
    new_cells: &[TwoTempCellState],
    precision: LogPrecision,
) -> Result<TwoTempEntropySummary, CertReject> {
    let n = old_cells.len();
    if n == 0 || n > MAX_ENTROPY_CELLS || new_cells.len() != n {
        return Err(CertReject::Shape);
    }

    let mut mass_old: U256 = [0; 4];
    let mut mass_new: U256 = [0; 4];
    let mut energy_old = I256::ZERO;
    let mut energy_new = I256::ZERO;

    // Pass 1: fail fast on shape, domain, EOS/kinetic balance, and global mass/energy
    // conservation before spending any outward logarithm evaluations.
    let mut i = 0_usize;
    while i < n {
        let oc = old_cells[i];
        let nc = new_cells[i];
        if oc.volume != nc.volume {
            return Err(CertReject::Shape);
        }
        if let Err(e) = check_cell_positivity_and_eos(oc) {
            return Err(e);
        }
        if let Err(e) = check_cell_positivity_and_eos(nc) {
            return Err(e);
        }

        let mo = (oc.rho as u128) * (oc.volume as u128);
        let mn = (nc.rho as u128) * (nc.volume as u128);
        let Some(next_mo) = u256_add(mass_old, u256_from_u128(mo)) else {
            return Err(CertReject::Overflow);
        };
        let Some(next_mn) = u256_add(mass_new, u256_from_u128(mn)) else {
            return Err(CertReject::Overflow);
        };
        mass_old = next_mo;
        mass_new = next_mn;

        let eo = (oc.total_energy as i128) * (oc.volume as i128);
        let en = (nc.total_energy as i128) * (nc.volume as i128);
        let Some(next_eo) = energy_old.checked_add(I256::from_i128(eo)) else {
            return Err(CertReject::Overflow);
        };
        let Some(next_en) = energy_new.checked_add(I256::from_i128(en)) else {
            return Err(CertReject::Overflow);
        };
        energy_old = next_eo;
        energy_new = next_en;
        i += 1;
    }

    if mass_old[0] != mass_new[0]
        || mass_old[1] != mass_new[1]
        || mass_old[2] != mass_new[2]
        || mass_old[3] != mass_new[3]
    {
        return Err(CertReject::ConservationFailed);
    }
    let Some(energy_diff) = energy_new.checked_sub(energy_old) else {
        return Err(CertReject::Overflow);
    };
    if !energy_diff.is_zero() {
        return Err(CertReject::ConservationFailed);
    }

    // Pass 2: accumulate outward 2 * Delta S_tot * 2^p only after conservation holds.
    // When density is unchanged on a cell, cancel the identical rho and unchanged temperature
    // terms algebraically via a single signed log_ratio per changed temperature.
    let mut lo = I256::ZERO;
    let mut hi = I256::ZERO;
    let mut j = 0_usize;
    while j < n {
        let oc = old_cells[j];
        let nc = new_cells[j];
        if oc.rho == nc.rho {
            if oc.t_i != nc.t_i || oc.t_e != nc.t_e {
                let scale = 3_u128 * (oc.rho as u128) * (oc.volume as u128);
                if oc.t_i != nc.t_i {
                    let (lo1, hi1) =
                        match accumulate_scaled_log_ratio(nc.t_i, oc.t_i, scale, precision, lo, hi)
                        {
                            Ok(pair) => pair,
                            Err(e) => return Err(e),
                        };
                    lo = lo1;
                    hi = hi1;
                }
                if oc.t_e != nc.t_e {
                    let (lo1, hi1) =
                        match accumulate_scaled_log_ratio(nc.t_e, oc.t_e, scale, precision, lo, hi)
                        {
                            Ok(pair) => pair,
                            Err(e) => return Err(e),
                        };
                    lo = lo1;
                    hi = hi1;
                }
            }
        } else {
            let (lo1, hi1) = match accumulate_cell_entropy(nc, precision, true, lo, hi) {
                Ok(pair) => pair,
                Err(e) => return Err(e),
            };
            let (lo2, hi2) = match accumulate_cell_entropy(oc, precision, false, lo1, hi1) {
                Ok(pair) => pair,
                Err(e) => return Err(e),
            };
            lo = lo2;
            hi = hi2;
        }
        j += 1;
    }

    let verdict = if !lo.is_negative() {
        EntropyStepVerdict::Certified
    } else if hi.is_negative() {
        EntropyStepVerdict::Refuted
    } else {
        EntropyStepVerdict::Inconclusive
    };

    Ok(TwoTempEntropySummary {
        verdict,
        cells: n,
        total_mass: mass_new,
        total_energy: energy_new,
        delta_2s_lo: lo,
        delta_2s_hi: hi,
    })
}

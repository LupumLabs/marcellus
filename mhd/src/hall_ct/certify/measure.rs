//! Two-pass enclosures for flux defects and current variation.

use super::{
    CertifyError,
    geometry::{Geometry, square},
    scaled_bounds::{sqrt_scaled_val_up, u128_to_scaled_up},
    square::add_square,
};
use crate::hall_ct::{
    HallCtBudget, HallCtModel,
    arith::{ScaledPairErr, ScaledVal},
    operator::transverse_sum_exact,
};

// With per-axis peak exponent p, a nonzero sample is m * 2^(p-lag-52).
// One accumulated unit therefore represents 2^(2p-62) squared webers.
fn charge(sum: u128, value: ScaledVal, peak: ScaledVal) -> Result<u128, CertifyError> {
    if value.m == 0.0 {
        return Ok(sum);
    }
    let m = (value.m * ((1_u64 << 52) as f64)) as u64;
    let lag = u32::try_from(i64::from(peak.e) - i64::from(value.e))
        .map_err(|_| CertifyError::QuantizationOverflow)?;
    add_square(sum, m, lag).ok_or(CertifyError::QuantizationOverflow)
}

fn stress_cap(d: [[ScaledVal; 3]; 3], spacing: [ScaledVal; 3]) -> ScaledVal {
    let mut cap = ScaledVal::ZERO;
    for (i, row) in d.into_iter().enumerate() {
        let widths: [_; 3] = std::array::from_fn(|a| row[a].mul_abs_up(spacing[a]).scale_exp(-1));
        let mut width = ScaledVal::ZERO;
        for j in 0..3 {
            width = width.max_abs(widths[j].add_abs_up(widths[(j + 1) % 3]));
        }
        let transverse = square(row[(i + 1) % 3]).add_abs_up(square(row[(i + 2) % 3]));
        cap = cap
            .add_abs_up(row[i])
            .add_abs_up(width.div_abs_up(spacing[i]))
            .add_abs_up(sqrt_scaled_val_up(transverse));
    }
    cap
}

type Row = [ScaledPairErr; 3];

/// First find one shared exponent per axis, then charge the captured sum.
pub(super) struct FluxNorm {
    peak: [ScaledVal; 3],
    sums: [u128; 3],
}

impl FluxNorm {
    pub fn new() -> Self {
        Self {
            peak: [ScaledVal::ZERO; 3],
            sums: [0; 3],
        }
    }

    pub fn observe(&mut self, row: &Row) {
        for (peak, x) in self.peak.iter_mut().zip(row) {
            *peak = peak.max_abs(x.abs_up());
        }
    }

    pub fn enclose(
        self,
        geometry: &Geometry,
        field: &[Row],
        budget: &mut HallCtBudget,
    ) -> Result<ScaledVal, CertifyError> {
        let mut norm = self;
        budget.charge(field.len() as u64)?;
        for row in field {
            norm.add(row)?;
        }
        Ok(norm.finish(geometry))
    }

    fn add(&mut self, row: &Row) -> Result<(), CertifyError> {
        for ((sum, peak), x) in self.sums.iter_mut().zip(self.peak).zip(row) {
            *sum = charge(*sum, x.abs_up(), peak)?;
        }
        Ok(())
    }

    fn finish(self, geometry: &Geometry) -> ScaledVal {
        let mut sq = ScaledVal::ZERO;
        for a in 0..3 {
            let flux_sq = u128_to_scaled_up(self.sums[a]).scale_exp(2 * self.peak[a].e - 62);
            sq = sq.add_abs_up(flux_sq.mul_abs_up(square(geometry.inverse_area[a])));
        }
        sqrt_scaled_val_up(sq)
    }
}

fn current_row(model: &HallCtModel, raw: &[Row], p: usize) -> Row {
    let k = model.hall_coefficient()[p];
    // A zero-Hall solve does not populate raw current scratch.
    if k == 0.0 {
        [ScaledPairErr::ZERO; 3]
    } else {
        transverse_sum_exact(model, raw, p, true).map(|x| x.mul_scaled(ScaledVal::from_f64(k)))
    }
}

fn variation(
    model: &HallCtModel,
    geometry: &Geometry,
    weighted: &[Row],
    mut residual: Option<(&mut FluxNorm, &[Row])>,
    budget: &mut HallCtBudget,
) -> Result<ScaledVal, CertifyError> {
    budget.charge(model.site_count() as u64)?;
    let mut differences = [[ScaledVal::ZERO; 3]; 3];
    for (p, row) in weighted.iter().enumerate() {
        if let Some((norm, field)) = &mut residual {
            norm.add(&field[p])?;
        }
        let neighbors = model.plus(p);
        for a in 0..3 {
            for (j, &next) in neighbors.iter().enumerate() {
                if next != p {
                    // Subtract before scaling to retain cancellation in smooth currents.
                    let delta = ScaledPairErr::sum_slice(&[weighted[next][a], row[a].neg()]);
                    differences[a][j] = differences[a][j].max_abs(delta.abs_up());
                }
            }
        }
    }
    for (row, scale) in differences.iter_mut().zip(geometry.current_scale()) {
        for (diff, spacing) in row.iter_mut().zip(geometry.spacing) {
            *diff = diff.mul_abs_up(scale).div_abs_up(spacing);
        }
    }
    budget.check_cancellation()?;
    Ok(stress_cap(differences, geometry.spacing))
}

pub(super) fn stress(
    model: &HallCtModel,
    geometry: &Geometry,
    raw: &[Row],
    weighted: &mut [Row],
    budget: &mut HallCtBudget,
) -> Result<ScaledVal, CertifyError> {
    budget.charge(model.site_count() as u64)?;
    for (p, row) in weighted.iter_mut().enumerate() {
        *row = current_row(model, raw, p);
    }
    variation(model, geometry, weighted, None, budget)
}

pub(super) struct Measurements {
    pub stress: ScaledVal,
    pub current: ScaledVal,
    pub residual: ScaledVal,
}

/// Fuse the two traversals when a defect and current are both required.
pub(super) fn measure(
    model: &HallCtModel,
    geometry: &Geometry,
    raw: &[Row],
    faraday: &[Row],
    weighted: &mut [Row],
    budget: &mut HallCtBudget,
) -> Result<Measurements, CertifyError> {
    let scale = geometry.current_scale();
    let mut norm = FluxNorm::new();
    let mut current_sq = ScaledVal::ZERO;
    budget.charge(model.site_count() as u64)?;
    for (p, row) in weighted.iter_mut().enumerate() {
        *row = current_row(model, raw, p);
        norm.observe(&faraday[p]);
        let mut j_sq = ScaledVal::ZERO;
        for a in 0..3 {
            j_sq = j_sq.add_abs_up(square(row[a].abs_up().mul_abs_up(scale[a])));
        }
        current_sq = current_sq.max_abs(j_sq);
    }
    let stress = variation(
        model,
        geometry,
        weighted,
        Some((&mut norm, faraday)),
        budget,
    )?;
    Ok(Measurements {
        stress,
        current: sqrt_scaled_val_up(current_sq),
        residual: norm.finish(geometry),
    })
}

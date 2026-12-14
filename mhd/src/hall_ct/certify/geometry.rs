//! Outward geometry shared by the pure-Hall midpoint checks.

use super::CertifyError;
use crate::hall_ct::{HallCtModel, arith::ScaledVal};

pub(super) fn square(x: ScaledVal) -> ScaledVal {
    x.mul_abs_up(x)
}

pub(super) struct Geometry {
    pub spacing: [ScaledVal; 3],
    pub inverse_area: [ScaledVal; 3],
    pub curl_sq: ScaledVal,
    pub half: ScaledVal,
    pub slope: ScaledVal,
}

impl Geometry {
    pub fn new(model: &HallCtModel, unforced: bool, duration: f64) -> Result<Self, CertifyError> {
        if model.resistivity() != 0.0 {
            return Err(CertifyError::NonzeroResistivity);
        }
        if !unforced {
            return Err(CertifyError::NonzeroExternalEmf);
        }
        let one = ScaledVal::from_f64(1.0);
        let spacing = model.spacing().map(ScaledVal::from_f64);
        let mut curl_sq = ScaledVal::ZERO;
        let inverse_area = std::array::from_fn(|a| {
            if model.extents()[a] > 1 {
                curl_sq = curl_sq.add_abs_up(square(one.div_abs_up(spacing[a])).scale_exp(2));
            }
            one.div_abs_up(spacing[(a + 1) % 3].mul_abs_down(spacing[(a + 2) % 3]))
        });
        let half = ScaledVal::from_f64(duration).scale_exp(-1);
        let slope = half
            .mul_abs_up(ScaledVal::from_f64(model.hall_coeff_sup()))
            .mul_abs_up(curl_sq);
        Ok(Self {
            spacing,
            inverse_area,
            curl_sq,
            half,
            slope,
        })
    }

    /// The raw adjoint curl is V * area[a] times the edge current.
    /// The transverse gather sums four edges, including periodic repeats.
    pub fn current_scale(&self) -> [ScaledVal; 3] {
        let volume = self
            .spacing
            .into_iter()
            .fold(ScaledVal::from_f64(1.0), ScaledVal::mul_abs_down);
        self.inverse_area
            .map(|x| x.div_abs_up(volume).scale_exp(-2))
    }
}

//! The contiguous comparison path is the first transverse x-line. Its
//! undivided residual includes both constant modes on even grids.

use super::{Link, ScaledVal, WaveError, WaveGraph, WaveReference, sqrt, square};
use crate::hall_ct::{
    HallCtBudget,
    arith::{ScaledPairErr as Pair, exact_sum_pair, midpoint_exact},
};

#[derive(Debug)]
pub(super) struct Line {
    links: Vec<Link>,
    graph: WaveGraph,
    dx: ScaledVal,
    area: [Pair; 2],
    guide: ScaledVal,
    unit: ScaledVal,
}

fn difference(x: f64, y: f64) -> Pair {
    Pair::from_pair(exact_sum_pair(x, -y))
}

impl Line {
    pub(super) fn new([dx, dy, dz]: [f64; 3], links: Vec<Link>, reference: WaveReference) -> Self {
        let dx = ScaledVal::from_f64(dx);
        Self {
            links,
            graph: reference.graph,
            dx,
            area: [dz, dy].map(|h| Pair::from_f64(h).mul_scaled(dx)),
            guide: ScaledVal::from_f64(reference.guide),
            unit: ScaledVal::from_f64(reference.resistance_unit),
        }
    }

    pub(super) fn width(&self) -> ScaledVal {
        self.dx.scale_exp(1)
    }

    // Half the sum of circuit squares equals dx times the site sum on
    // both parities. On an odd grid the one circuit covers two periods.
    fn mass(&self, sum: ScaledVal) -> ScaledVal {
        sqrt(self.dx.mul_abs_up(sum))
    }

    pub(super) fn initial(
        &self,
        field: &[[f64; 3]],
        samples: &[[f64; 2]],
        budget: &mut HallCtBudget,
    ) -> Result<ScaledVal, WaveError> {
        budget.charge(samples.len() as u64)?;
        let mut sum = ScaledVal::ZERO;
        for (i, (sample, flux)) in samples.iter().zip(field).enumerate() {
            if i.is_multiple_of(1024) {
                budget.check_cancellation()?;
            }
            for (k, &density) in sample.iter().enumerate() {
                if !density.is_finite() {
                    return Err(WaveError::Sample(i));
                }
                let a = self.area[k];
                let gap = Pair::sum_slice(&[
                    Pair::from_f64(flux[k + 1]),
                    Pair::from_f64(-density).mul_exact(a),
                ]);
                sum = sum.add_abs_up(square(gap.div_exact(a).abs_up()));
            }
        }
        Ok(self.mass(sum))
    }

    pub(super) fn observation(
        &self,
        field: &[[f64; 3]],
        budget: &mut HallCtBudget,
    ) -> Result<ScaledVal, WaveError> {
        budget.charge(field.len() as u64)?;
        let mut worst = ScaledVal::ZERO;
        let n = self.links.len();
        for (line, copy) in field.chunks_exact(n).enumerate() {
            let mut sum = ScaledVal::ZERO;
            for (i, (flux, base)) in copy.iter().zip(field).enumerate() {
                if (line * n + i).is_multiple_of(1024) {
                    budget.check_cancellation()?;
                }
                for (k, area) in self.area.iter().enumerate() {
                    let gap = difference(flux[k + 1], base[k + 1]).div_exact(*area);
                    sum = sum.add_abs_up(square(gap.abs_up()));
                }
            }
            worst = worst.max_abs(sum);
        }
        Ok(self.mass(worst))
    }

    fn resistance(&self, center: usize) -> Pair {
        let link = self.links[center];
        let word = match self.graph {
            WaveGraph::Raw => link.reference,
            WaveGraph::Corrected => link.discrete,
        };
        Pair::from_f64(f64::from(word)).mul_scaled(self.unit)
    }

    pub(super) fn defect(
        &self,
        old: &[[f64; 3]],
        new: &[[f64; 3]],
        duration: f64,
        budget: &mut HallCtBudget,
    ) -> Result<ScaledVal, WaveError> {
        let n = self.links.len();
        budget.charge(n as u64)?;
        let d = Pair::from_f64(duration).mul_scaled(self.guide);
        let mut sum = ScaledVal::ZERO;
        for i in 0..n {
            if i.is_multiple_of(1024) {
                budget.check_cancellation()?;
            }
            let l = (i + n - 1) % n;
            let r = (i + 1) % n;
            let incoming = self.resistance(l);
            let outgoing = self.resistance(r);
            let action = |k: usize| {
                let mid = |j: usize| midpoint_exact(old[j][k + 1], new[j][k + 1]);
                let center = mid(i);
                let left =
                    Pair::sum_slice(&[center, mid((l + n - 1) % n).neg()]).div_exact(incoming);
                let right = Pair::sum_slice(&[mid((r + 1) % n), center.neg()]).div_exact(outgoing);
                Pair::sum_slice(&[left, right.neg()])
                    .div_exact(self.area[k])
                    .div_exact(Pair::from_scaled(self.width()))
                    .mul_exact(d)
            };
            // Δ(By + i Bz) - i d A(mid), with A positive.
            let dy = difference(new[i][1], old[i][1]).div_exact(self.area[0]);
            let dz = difference(new[i][2], old[i][2]).div_exact(self.area[1]);
            let y = Pair::sum_slice(&[dy, action(1)]);
            let z = Pair::sum_slice(&[dz, action(0).neg()]);
            sum = sum
                .add_abs_up(square(y.abs_up()))
                .add_abs_up(square(z.abs_up()));
        }
        Ok(self.mass(sum))
    }
}

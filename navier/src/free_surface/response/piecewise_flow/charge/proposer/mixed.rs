//! Untrusted proposal for the fixed mixed residual on the original trajectory.
use super::*;

impl<'o> PiecewiseDualPlan<'o> {
    /// Cached p8 correction for alpha-lambda. The separate exact mixed kernel
    /// derives lambda from original words and checks these rounded node values.
    pub fn propose_mixed(
        &self,
        receipt: &PiecewiseReceipt<'o>,
        limits: PiecewiseChargeLimits,
        budget: &mut Budget,
    ) -> Result<DualNodeWords, PiecewiseChargeError> {
        if !std::ptr::eq(self.operator, receipt.operator()) {
            return Err(super::super::super::PiecewiseFlowError::Owner.into());
        }
        admit_limits(limits)?;
        spend(budget, PIECEWISE_DUAL_PROPOSAL_WORK)?;
        let powers = curve(receipt)?;
        let mut words = DualNodeWords::ZERO;
        for m in 0..3 {
            for phase in 0..2 {
                spend(budget, 0)?;
                let (pol, trans) = self.mixed_right_sides(receipt, &powers, m, phase)?;
                let pol = self.modes[m][0].solve(&pol, budget)?;
                let trans = self.modes[m][1].solve(&trans, budget)?;
                for i in 0..DUAL_DOF {
                    for (node, values) in words.values.iter_mut().enumerate() {
                        values[m].poloidal[i][phase] = node_value(&pol, i, node)?.to_bits();
                        values[m].transverse[i][phase] = node_value(&trans, i, node)?.to_bits();
                    }
                }
            }
        }
        spend(budget, 0)?;
        Ok(words)
    }

    fn mixed_right_sides(
        &self,
        receipt: &PiecewiseReceipt<'_>,
        powers: &[PiecewiseCoefficients; 3],
        m: usize,
        phase: usize,
    ) -> Result<(RightSide, RightSide), PiecewiseChargeError> {
        let [h, rho, mu, ..] = self.operator.parameters.values();
        let mode = &self.operator.matrices[m];
        let q = mode.relative;
        let dt = receipt.duration();
        let normal = affine_load(receipt.start_load(), receipt.end_load(), m, phase, 0);
        let shear_x = affine_load(receipt.start_load(), receipt.end_load(), m, 1 - phase, 1);
        let shear_y = affine_load(receipt.start_load(), receipt.end_load(), m, 1 - phase, 2);
        let trans_x = affine_load(receipt.start_load(), receipt.end_load(), m, phase, 1);
        let trans_y = affine_load(receipt.start_load(), receipt.end_load(), m, phase, 2);
        let curvature = powers[2][m].height[phase];
        let effective_eta = [
            powers[0][m].height[phase] - curvature / 3.0,
            powers[1][m].height[phase] + 4.0 * curvature / 3.0,
            0.0,
        ];
        let mut pol = [[0.0; DUAL_DOF]; 3];
        let mut trans = [[0.0; DUAL_DOF]; 3];
        for (point, original) in self.points.iter().zip(&self.operator.geometry.points) {
            let r = DepthDescriptorV1::NODES_Q32[original.element] as f64 / 4_294_967_296.0
                + basis::width(original.element) * original.s;
            for t in 0..3 {
                let c = &powers[t][m];
                let v = dot(&original.v, &c.poloidal, phase);
                let dv = dot(&original.dv, &c.poloidal, phase);
                let w = dot(&original.w, &c.poloidal, phase);
                let b = dot(&original.v, &c.transverse, phase);
                let db = dot(&original.dv, &c.transverse, phase);
                let (vt, tail_wt, bt) = if t < 2 {
                    let next = &powers[t + 1][m];
                    let scale = (t + 1) as f64 / dt;
                    (
                        scale * dot(&original.v, &next.poloidal, phase),
                        scale * dot(&point.tail_w, &next.poloidal, phase),
                        scale * dot(&original.v, &next.transverse, phase),
                    )
                } else {
                    (0.0, 0.0, 0.0)
                };
                let sign = if phase == 0 { -1.0 } else { 1.0 };
                let s = sign * (mode.wave[0] * shear_x[t] + mode.wave[1] * shear_y[t])
                    / (mode.square * h);
                let g = -mode.wave[1] * trans_x[t] + mode.wave[0] * trans_y[t];
                // Remove the known restoring curvature before integration.
                // The original baseline RHS and its arithmetic order stay intact.
                let alpha = normal[t]
                    - mode.restoring * effective_eta[t]
                    - rho * h / q * vt
                    - 4.0 * mu / h * v
                    - rho * h * tail_wt
                    - q * s * (1.0 - r);
                let beta = s - mu / (h * q) * (dv + q * w);
                let a = g - mu / h * mode.square * db;
                let bflux = -mode.square * (rho * h * bt + mu / h * q * b);
                for i in 0..DUAL_DOF {
                    let p = point.dz[i] - q * point.tail[i];
                    pol[t][i] -= original.weight * (alpha * p / 4.0 + q * beta * point.z[i]);
                    trans[t][i] -= original.weight * (a * point.z[i] + bflux * point.dz[i] / q);
                }
            }
        }
        Ok((pol, trans))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::free_surface::response::Parameters;
    use crate::free_surface::response::piecewise_flow::charge::polynomial::{Flux, Raw};
    use crate::free_surface::response::piecewise_flow::{
        PIECEWISE_FLOW_WORKSPACE_VALUES, PiecewiseFlowLimits,
    };
    use std::mem::size_of;

    #[test]
    fn mixed_source_storage_and_work_bounds_fit_unchanged_allowances() {
        let mut budget = Budget::new(1 << 60);
        let op = PiecewiseOperator::new(
            Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]).unwrap(),
            PiecewiseFlowLimits::default(),
            &mut budget,
        )
        .unwrap();
        let plan =
            PiecewiseDualPlan::new(&op, PiecewiseChargeLimits::default(), &mut budget).unwrap();
        assert_eq!(plan.points.len(), 9 * 16);
        // Cached LU buffers have dimensions72²+2*72; Sector includes its
        // diagonal and Vec descriptors. Include the entire separate flow
        // allowance, not just its currently observed heap usage.
        let cached = size_of::<PiecewiseDualPlan<'_>>()
            + plan.points.capacity() * size_of::<Point>()
            + plan.modes.capacity() * size_of::<[Sector; 2]>()
            + 6 * (DUAL_DOF * DUAL_DOF + 2 * DUAL_DOF) * size_of::<f64>();
        // A source call path has fewer than these live owned arrays, including
        // reconstruction/return values and full-width arithmetic temporaries.
        let scratch = 64 * size_of::<Raw>()
            + 16 * size_of::<Flux>()
            + 64 * size_of::<Register<CHARGE_LIMBS>>()
            + 64 * size_of::<super::super::super::arithmetic::Small>();
        assert!(scratch <= 1 << 20);
        // Overcount caller+boxed duals, packets/history snapshots, both
        // charge objects and both sides of the assessed/checked move.
        let retained = 4 * size_of::<DualNodeWords>()
            + 5 * size_of::<PiecewiseCellWordsV1>()
            + size_of::<ExactCellCharge>()
            + size_of::<ExactMixedCellCharge>()
            + size_of::<ComparedHistory<'_>>()
            + size_of::<AssessedComparedPiecewisePrepared<'_, '_, '_>>()
            + size_of::<CheckedComparedPiecewiseReceipt<'_>>();
        assert!(retained <= 1 << 18);
        let source_bytes =
            PIECEWISE_FLOW_WORKSPACE_VALUES * size_of::<f64>() + cached + (1 << 20) + (1 << 18);
        assert!(source_bytes <= PIECEWISE_CHARGE_WORKSPACE_BYTES);
        // Worst branches:19 flux additions and7 nonzero square evaluations
        // per element, with160-limb products. Remaining element helpers fit
        // 2^19 credits. Chart/folds/scalars/final ratios fit1024 full products,
        // 2^18 cheap Context calls, and2^20 admission/word-inspection batches.
        let full_product = 160 * 160 * 3 + 640 + 160;
        let flux = 30 * (16 * 160 * 3 + 640 + 160 + 160);
        let square = (330 + 120 + 60) * 160 + 30 * full_product;
        let element = 19 * flux + 7 * square + 7 * full_product + (1 << 19);
        assert!(element < 1 << 25);
        let outside = 1024 * full_product + (1 << 18) * 160 + (1 << 20);
        assert!(outside < 1 << 27);
        let work = 54 * element + outside;
        assert!(work < 1 << 31);
        assert!(work <= PIECEWISE_CELL_CHARGE_WORK);
        eprintln!(
            "mixed source bound cached={cached} scratch_arrays={scratch} retained_objects={retained} total_allowance_bytes={source_bytes} worst_element_work={element} worst_outside_work={outside} complete_mixed_work={work}; allocator metadata, process RSS and caller IO are separate"
        );
    }
}

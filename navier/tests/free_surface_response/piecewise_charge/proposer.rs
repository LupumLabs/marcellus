use super::*;
use navier::free_surface::response::piecewise_flow::{
    PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
};
use navier::free_surface::response::{Budget, Traction};

#[test]
fn cached_dual_proposal_reduces_actual_water_and_all_wave_shear_charges() {
    for water in [true, false] {
        let mut budget = Budget::new(1 << 60);
        let limits = PiecewiseFlowLimits::default();
        let charge_limits = PiecewiseChargeLimits::default();
        let parameters = if water {
            [1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]
        } else {
            [2.0, 3.0, 5.0, 7.0, 11.0, 0.5]
        };
        let duration = if water { 1.0 / 256.0 } else { 1.0 / 64.0 };
        let operator =
            PiecewiseOperator::new(Parameters::new(parameters).unwrap(), limits, &mut budget)
                .unwrap();
        let plan = PiecewiseRadauPlan::new(&operator, duration, limits, &mut budget).unwrap();
        let dual_plan = PiecewiseDualPlan::new(&operator, charge_limits, &mut budget).unwrap();
        let start = [Traction::ZERO; 3];
        let mut end = start;
        if water {
            end[0].normal[0] = 20.0 * duration;
        } else {
            for (m, load) in end.iter_mut().enumerate() {
                for p in 0..2 {
                    load.normal[p] = (m + p + 1) as f64 / 4.0;
                    load.shear[0][p] = (2 * m + p + 1) as f64 / 3.0;
                    load.shear[1][p] = (m + 2 * p + 2) as f64 / 5.0;
                }
            }
        }
        let cell = operator.traction_cell(0.0, duration, start, end).unwrap();
        let mut state = operator.rest(0.0).unwrap();
        let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
        let packet = pending.receipt().capture();
        let dual = dual_plan
            .propose(pending.receipt(), charge_limits, &mut budget)
            .unwrap();
        let zero = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
        let corrected = evaluate_cell(&packet, &dual).unwrap();
        let reduction = ratio(corrected.momentum()) / ratio(zero.momentum());
        assert!(reduction < q(1), "actual I reduction={reduction}");
        assert_eq!(ratio(corrected.kinematic()), ratio(zero.kinematic()));
        assert_eq!(packet, pending.receipt().capture());
        if !water {
            for m in 0..3 {
                for p in 0..2 {
                    assert!(
                        dual.values
                            .iter()
                            .any(|node| node[m].poloidal.iter().any(|c| c[p] & !(1 << 63) != 0))
                    );
                    assert!(
                        dual.values
                            .iter()
                            .any(|node| node[m].transverse.iter().any(|c| c[p] & !(1 << 63) != 0))
                    );
                }
            }
        }
        let candidates = navier::free_surface::response::piecewise_flow::charge::radius::propose_radius(
            &navier::free_surface::response::piecewise_flow::charge::radius::DimensionalRadius::ZERO,
            packet.duration,
            &corrected,
        ).unwrap();
        let radius = navier::free_surface::response::piecewise_flow::charge::radius::kernel::evaluate_radius(
            &navier::free_surface::response::piecewise_flow::charge::radius::DimensionalRadius::ZERO,
            packet.duration,
            &corrected,
            &candidates,
        ).unwrap();
        eprintln!(
            "useful dual water={water}: actual I={}, I/zeroI={reduction}, K={}, radius={:?}, charge_stats={:?}, radius_stats={:?}",
            ratio(corrected.momentum()),
            ratio(corrected.kinematic()),
            radius.radius().words(),
            corrected.statistics(),
            radius.statistics()
        );
        pending.cancel();
        assert_eq!(state.steps(), 0);
    }
}

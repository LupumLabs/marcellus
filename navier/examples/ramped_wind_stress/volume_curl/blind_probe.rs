use super::*;
use crate::cell_curl::CellCurlRow;
use crate::comparison::{phase_box, point_interval, receipt_curl_difference};
use crate::test_trials::two_cell_refinement;
use crate::{Budget, Loads, MODES, Operator, PRESSURE_POINT, Parameters, Traction, WAVES, WORK};
use navier::free_surface::phase::TurnCoordinate;

fn transverse_sine_load(magnitude: f64) -> Loads {
    let mut load = [Traction::ZERO; MODES];
    assert_eq!(WAVES[1], [0, 2]);
    load[1].shear[0][1] = magnitude;
    load
}

#[test]
fn a_horizontal_node_hides_the_vertical_curl_from_the_point_probe() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let [mut candidate_budget, mut hold_budget] = [Budget::new(WORK), Budget::new(WORK)];
    let loads = [0.0, 1.0 / 32.0, 1.0 / 16.0].map(transverse_sine_load);
    let [candidate, hold] = two_cell_refinement(
        &coarse,
        &fine,
        loads,
        [&mut candidate_budget, &mut hold_budget],
    );
    let (volume, samples) = VolumeCurlRule::new()
        .measure(1, |depth, time| {
            let reading = receipt_curl_difference(
                (&candidate, &mut candidate_budget),
                (&hold, &mut hold_budget),
                depth,
                time,
            )?;
            // The x shear is transverse for (0,2). Its sine induces only a
            // cosine in the vertical curl, which vanishes at y = 3/8 turn.
            assert!(
                reading[2]
                    .iter()
                    .enumerate()
                    .all(|(phase, value)| phase == 2 || value == &BigRational::ZERO)
            );
            Ok(reading)
        })
        .unwrap();

    let at_probe = CellCurlRow::compare(1, samples.each_ref(), &phase_box(PRESSURE_POINT));
    let peak = at_probe.peak(2);
    assert_eq!(peak.lower(), &BigRational::ZERO);
    // The Q48 phase enclosure includes the cosine node with a small radius.
    assert!(peak.upper() < &BigRational::new(1.into(), (1_u64 << 40).into()));
    let offsite = [PRESSURE_POINT[0], TurnCoordinate::from_word(0)];
    let visible = point_interval(&samples[2][2], &phase_box(offsite));
    let limit = tolerance(CURL_TOLERANCE_DENOMINATOR);
    assert_eq!(peak.decision(&limit), ToleranceDecision::Within);
    assert!(visible.lower() > &limit);
    assert_eq!(
        rms_decision(&volume.components[2], &limit.pow(2)),
        ToleranceDecision::Exceeds
    );
}

use std::f64::consts::TAU;

use navier::flow::initial::taylor_green;
use proptest::prelude::*;

use super::*;

/// How a run ends relative to its first step: well inside a step, or within
/// rounding and the slack of a whole number of steps.
fn remainders() -> impl Strategy<Value = f64> {
    prop_oneof![
        0.0..1.0,
        Just(0.0),
        (-1.0..1.0, 0_i32..60).prop_map(|(share, halvings)| share * 0.5_f64.powi(halvings)),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// The clock starts anywhere from far below one step to far beyond what it
    /// can resolve, and the force lowers the limit while the run goes on.
    #[test]
    fn a_run_keeps_its_clock_its_limit_and_its_end(
        start in prop_oneof![Just(0.0), (-20_i32..70).prop_map(|e| 2.0_f64.powi(e))],
        scale in (-30_i32..40, 1.0_f64..2.0).prop_map(|(e, m)| m * 2.0_f64.powi(e)),
        share in prop_oneof![Just(1.0), 0.05_f64..1.0],
        fixed: bool,
        steps in 0_u32..5,
        remainder in remainders(),
    ) {
        let domain = Domain::periodic([4.0; 2]).unwrap();
        let mut flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
        if start > 0.0 {
            // Nothing moves yet, so one step of any length gets there.
            flow.step(TimeStep::Fixed(start)).unwrap();
        }
        // The first limit is `scale`, on cells of side one.
        let mut flow = flow.with_force([3.0_f64.sqrt() / scale / scale, 0.0]).unwrap();
        let first = share * flow.step_limit();
        let size = if fixed { TimeStep::Fixed(first) } else { TimeStep::Cfl(share) };
        let end = start + first * (f64::from(steps) + remainder).max(0.0);

        let mut commits = vec![(flow.clone(), None)];
        let ran = flow.run_until(end, size, |flow, report| {
            commits.push((flow.clone(), Some(*report)));
        });
        // The run spans at most six first steps, and the limit falls with the speed.
        prop_assert!(commits.len() < 200, "{} commits", commits.len());
        for pair in commits.windows(2) {
            let ((before, _), (after, report)) = (&pair[0], &pair[1]);
            let dt = report.unwrap().dt;
            prop_assert!(dt > 0.0 && dt <= before.step_limit());
            let advance = after.time() - before.time();
            prop_assert!((advance - dt).abs() <= 1.001e-6 * dt, "{advance} for {dt}");
        }
        prop_assert_eq!(bits(&commits.last().unwrap().0), bits(&flow));
        match ran {
            Ok(()) => prop_assert_eq!(flow.time(), end),
            Err(StepError::Unresolved { time, dt }) => {
                prop_assert_eq!(time, flow.time());
                prop_assert!(end - time > dt);
                prop_assert!(((time + dt) - time - dt).abs() > 1e-6 * dt);
            }
            Err(StepError::Unstable { dt, limit }) => {
                prop_assert!(fixed && dt == first && limit == flow.step_limit() && dt > limit);
            }
            Err(other) => prop_assert!(false, "{other}"),
        }
        // The rest of the run repeats from every step.
        for (mut again, _) in commits {
            prop_assert_eq!(again.advance_to(end, size), ran);
            prop_assert_eq!(bits(&again), bits(&flow));
        }
    }
}

/// What an observer that can fail needs: it may leave the run between any two steps.
#[test]
fn a_run_taken_step_by_step_can_stop_and_go_on() {
    let domain = Domain::periodic([TAU; 2]).unwrap();
    let start = taylor_green([0.0; 2], viscosity(0.01), 0.0);
    let mut whole = Flow::new(domain, [16; 2], viscosity(0.01), start).unwrap();
    let mut parts = whole.clone();
    let (end, size) = (1.0, TimeStep::Cfl(0.7));
    whole.run_until(end, size, |_, _| {}).unwrap();

    let first = parts.step_until(end, size).unwrap().unwrap();
    assert_eq!((first.step, first.time), (1, parts.time()));
    let mut taken = 1;
    while let Some(report) = parts.step_until(end, size).unwrap() {
        taken += 1;
        assert_eq!(report.step, taken);
    }
    assert_eq!((parts.time(), parts.steps()), (end, taken));
    assert_eq!(bits(&parts), bits(&whole));

    // At the end there is nothing to do, and before it no way back.
    assert_eq!(parts.step_until(end, size), Ok(None));
    let back = Err(StepError::End {
        time: end,
        end: 0.5,
    });
    assert_eq!(parts.step_until(0.5, size), back);
    assert_eq!(
        parts.step_until(end, TimeStep::Cfl(0.0)),
        Err(StepError::Cfl(0.0))
    );
    assert_eq!(bits(&parts), bits(&whole));
}

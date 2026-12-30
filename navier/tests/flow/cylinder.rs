//! A cylinder at a Reynolds number of 100 against published drag, lift and shedding.
use navier::flow::{diagnostics::Oscillation, drag::fringe};

use super::*;

/// The coefficients of drag and lift, and the Strouhal number as the frequency of the
/// lift, for a cylinder one metre wide in a stream of 1 m/s.
fn shedding(across: usize, [length, height]: [usize; 2]) -> [Oscillation; 2] {
    let sides = [length, height].map(|side| side as f64);
    // On a face of the grid, or the mean lift would show where it lies in a cell.
    let [x0, y0] = [0.25 * sides[0], 0.5 * sides[1]];
    let gust = |axis: usize, [x, y]: [f64; 2]| {
        let swirl = 0.5 * (-(x - x0 - 1.5).powi(2) - (y - y0).powi(2)).exp();
        [1.0, swirl][axis]
    };
    let cells = [length, height].map(|side| side * across);
    let mut flow = Flow::new(
        Domain::periodic(sides).unwrap(),
        cells,
        viscosity(0.01),
        gust,
    )
    .unwrap()
    .with_body(8.0 * across as f64, |[x, y]| (x - x0).hypot(y - y0) - 0.5)
    .unwrap()
    .with_drag(fringe(0, sides[0] - 4.0..sides[0], 4.0), |axis, _| {
        [1.0, 0.0][axis]
    })
    .unwrap();
    // The wake takes this long to shed steadily.
    let size = TimeStep::Cfl(0.8);
    flow.run_until(60.0, size, |_, _| {}).unwrap();
    let mut forces = [Vec::new(), Vec::new()];
    flow.run_until(100.0, size, |flow, report| {
        let force = flow.drag_force(0).unwrap();
        for (samples, force) in forces.iter_mut().zip(force) {
            samples.push((report.time, 2.0 * force));
        }
    })
    .unwrap();
    forces.map(|samples| Oscillation::of(&samples).unwrap())
}

/// Fast non-ignored wake check: symmetric inflow produces positive drag and zero lift,
/// while an asymmetric wake perturbation produces a measurable lift response.
#[test]
fn cylinder_drag_is_positive_and_lift_respects_symmetry() {
    let run = |swirl_amp: f64| {
        let sides = [12.0, 6.0];
        let [x0, y0] = [3.0, 3.0];
        let start = |axis: usize, [x, y]: [f64; 2]| {
            let swirl = swirl_amp * (-(x - x0 - 1.5).powi(2) - (y - y0).powi(2)).exp();
            [1.0, swirl][axis]
        };
        let mut flow = Flow::new(
            Domain::periodic(sides).unwrap(),
            [72, 36],
            viscosity(0.025),
            start,
        )
        .unwrap()
        .with_body(48.0, |[x, y]| (x - x0).hypot(y - y0) - 0.5)
        .unwrap()
        .with_drag(fringe(0, 10.0..12.0, 4.0), |axis, _| [1.0, 0.0][axis])
        .unwrap();
        let mut last_energy = None;
        flow.run_until(1.5, TimeStep::Cfl(0.7), |_, report| {
            last_energy = Some(report.energy);
        })
        .unwrap();
        let [drag, lift] = flow.drag_force(0).unwrap();
        let energy = last_energy.unwrap();
        assert!(energy.dissipated > 0.0 && energy.after.is_finite());
        [drag, lift]
    };

    let [sym_drag, sym_lift] = run(0.0);
    assert!(sym_drag > 0.5 && sym_drag < 2.5, "sym_drag={sym_drag}");
    assert!(sym_lift.abs() < 1e-10, "sym_lift={sym_lift:e}");

    let [pert_drag, pert_lift] = run(0.5);
    assert!(pert_drag > 0.5 && pert_drag < 2.5, "pert_drag={pert_drag}");
    assert!(pert_lift.abs() > 1e-3, "pert_lift={pert_lift:e}");
}

/// In a box of 32 by 16 diameters others found a drag of 1.38 to 1.43, a lift of 0.212 to
/// 0.254, as a root mean square, and a Strouhal number of 0.168 to 0.172: Russell and
/// Wang, J. Comput. Phys. 191, 177 (2003), and arXiv 2303.09262, table 1. Twenty cells
/// across leave the Strouhal number 2 % too low, and it still rises with their number.
///
/// Table 2 of Qu et al., J. Fluids Struct. 39, 347 (2013), has the effect of the width of
/// the box. From 16 to 32 diameters its slope takes 0.042 off the drag and 0.0035 off
/// the Strouhal number.
#[test]
#[ignore = "three minutes; cargo test --release --test flow cylinder -- --ignored --nocapture"]
fn cylinder_sheds_as_published_at_reynolds_100() {
    let runs = [
        (20, [32, 16]),
        (10, [32, 16]),
        (10, [48, 16]),
        (10, [48, 32]),
    ];
    let found = std::thread::scope(|scope| {
        let run = |(across, sides)| scope.spawn(move || shedding(across, sides));
        runs.map(run).map(|run| run.join().unwrap())
    });
    for (run, [drag, lift]) in runs.iter().zip(&found) {
        println!(
            "{run:?}: drag {:.4}, lift {:.4} about {:.4}, Strouhal {:.4}",
            drag.mean, lift.deviation, lift.mean, lift.frequency
        );
        assert!(lift.periods >= 5 && lift.mean.abs() < 1e-3);
        // Each half of a period pushes the same way along the stream.
        assert!((drag.frequency / lift.frequency - 2.0).abs() < 0.01);
    }
    let [fine, coarse, long, wide] = found.map(|[drag, lift]| (drag.mean, lift));
    assert!((1.38..1.44).contains(&fine.0));
    assert!((0.212..0.254).contains(&fine.1.deviation));
    assert!((0.163..0.172).contains(&fine.1.frequency));
    assert!(coarse.0 > fine.0 + 0.1 && coarse.1.frequency < fine.1.frequency - 0.003);
    // The fringe hides the end of the box: half as much again changes little.
    assert!((long.0 / coarse.0 - 1.0).abs() < 0.01);
    assert!((long.1.frequency / coarse.1.frequency - 1.0).abs() < 0.01);
    assert!((0.02..0.06).contains(&(long.0 - wide.0)));
    assert!((0.001..0.005).contains(&(long.1.frequency - wide.1.frequency)));
}

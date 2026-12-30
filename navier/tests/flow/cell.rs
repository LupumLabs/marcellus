use super::*;

use navier::flow::{Case, CellVelocityError};
use proptest::prelude::*;

fn alternating(a: f64, b: f64) -> Flow<2> {
    // Each jump along x cancels the jump along y in the same cell.
    Flow::new(
        Domain::periodic([8.0, 8.0]).unwrap(),
        [8, 8],
        viscosity(0.0),
        |axis, [x, y]| {
            if (axis + x as usize + y as usize).is_multiple_of(2) {
                a
            } else {
                b
            }
        },
    )
    .unwrap()
}

#[test]
fn a_rounded_midpoint_can_raise_the_cell_plot_energy() {
    let a = 1.0_f64.next_up();
    let b = a.next_up();
    let flow = alternating(a, b);
    for axis in 0..2 {
        assert!(
            flow.cell_velocity(axis)
                .unwrap()
                .values()
                .iter()
                .all(|&v| v == b)
        );
    }
    // All ties round to b. Each cell had one face of each speed.
    let plotted = 64.0 * b * b;
    assert_eq!(plotted, flow.kinetic_energy().next_up());
}

#[test]
fn a_cell_plot_can_erase_all_of_a_divergence_free_mode() {
    let flow = alternating(1.0, -1.0);
    assert_eq!(flow.max_divergence().unwrap(), 0.0);
    assert_eq!(flow.kinetic_energy(), 64.0);
    for axis in 0..2 {
        assert!(
            flow.cell_velocity(axis)
                .unwrap()
                .values()
                .iter()
                .all(|&v| v == 0.0)
        );
    }
}

#[test]
fn a_cavity_snapshot_agrees_with_probes_at_all_cell_centres() {
    let mut flow = Case::LidDrivenCavity { reynolds: 100.0 }
        .build([8, 16])
        .unwrap();
    flow.advance_to(0.5, TimeStep::Cfl(0.8)).unwrap();
    let mut out = Cells::zeros(flow.layout()).unwrap();
    for axis in 0..2 {
        flow.cell_velocity_into(axis, &mut out).unwrap();
        assert_eq!(out.values(), flow.cell_velocity(axis).unwrap().values());
        for i in 0..8 {
            for j in 0..16 {
                let at = flow.layout().cell_position([i, j]);
                let measured = flow.probe(at).unwrap().sample_flow(&flow).unwrap();
                assert_eq!(out.get([i, j]).unwrap(), measured.velocity[axis]);
            }
        }
    }
    let before = out.values().to_vec();
    assert!(matches!(
        flow.cell_velocity(2),
        Err(CellVelocityError::Axis { axis: 2, axes: 2 })
    ));
    assert!(matches!(
        flow.cell_velocity_into(usize::MAX, &mut out),
        Err(CellVelocityError::Axis { .. })
    ));
    flow.set_wall_velocity(1, navier::flow::Wall::Upper, [2.0, 0.0])
        .unwrap();
    assert!(matches!(
        flow.cell_velocity_into(1, &mut out),
        Err(CellVelocityError::Layout(_))
    ));
    assert_eq!(out.values(), before);
}

proptest! {
    #[test]
    fn snapshots_pair_each_component_across_the_correct_axis(
        shape in prop::array::uniform3(3usize..9),
        channel in any::<bool>(),
        coeff in prop::array::uniform3(-30i16..=30),
    ) {
        let lengths = shape.map(|n| n as f64);
        let domain = if channel {
            Domain::channel(lengths)
        } else {
            Domain::periodic(lengths)
        }.unwrap();
        let flow = Flow::new(domain, shape, viscosity(0.0), |axis, [x, y, z]| {
            f64::from(coeff[axis]) * (x * y - z) + x * x * z - y * y
        }).unwrap();
        let mut out = Cells::zeros(flow.layout()).unwrap();
        let mut energy = 0.0;
        for axis in 0..3 {
            flow.cell_velocity_into(axis, &mut out).unwrap();
            let faces = flow.velocity().faces();
            for (at, &u) in out.values().iter().enumerate() {
                let [_, ny, nz] = shape;
                let index = [at / (ny * nz), at / nz % ny, at % nz];
                let mut high = index;
                high[axis] += 1;
                if !channel || axis != 1 {
                    high[axis] %= shape[axis];
                }
                let a = faces.get(axis, index).unwrap();
                let b = faces.get(axis, high).unwrap_or(0.0);
                prop_assert_eq!(u, 0.5 * (a + b));
                energy += 0.5 * u * u + 0.125 * (a - b) * (a - b);
            }
        }
        let reference = flow.kinetic_energy();
        prop_assert!((energy - reference).abs() <= 1e-13 * reference);
    }
}

//! Simultaneous prefix admission for native circuit current and power channels.

use max::{Axis, Circuit, Error, Face, Inputs, Limits, Node, Stage};

const SCALE: f64 = f64::from_bits(0x7fe0_0000_0000_0000); // 2^1023
const UNIT: f64 = SCALE / 32.0;
const ELECTRODE_POTENTIALS: [f64; 3] = [-7.0 / 4.0, 1.0 / 4.0, 1.0];
const INDUCTION: [[f64; 3]; 3] = [[1.0; 3]; 3];

// Cell inflow, electrical power, mechanical power, and heat, in units of 2^1018.
const FACE_TERMS: [[i32; 4]; 3] = [[-36, 63, 36, 27], [16, 4, -4, 8], [-36, -36, -63, 27]];
const TOTALS: [i32; 4] = [-56, 31, -31, 62];

fn star<const N: usize>(order: [usize; N], conductance_scale: f64) -> (Circuit, [[f64; 3]; N]) {
    let axes = [Axis::X, Axis::Y, Axis::Z];
    let conductivities = [1.5 * SCALE, SCALE, 1.5 * SCALE];
    let velocities = [
        [0.0, 0.0, 1.0],
        [1.0 / 4.0, 0.0, 0.0],
        [0.0, -7.0 / 4.0, 0.0],
    ];
    let faces = order.map(|i| Face {
        tail: Node::Cell(0),
        head: Node::Electrode(i),
        axis: axes[i],
        distance: 1.0,
        area: 1.0,
        conductivity: conductivities[i] * conductance_scale,
    });
    let circuit = Circuit::new(
        vec![1.0],
        3,
        faces.into(),
        Limits {
            cells: 1,
            electrodes: 3,
            faces: N,
        },
    )
    .unwrap();
    (circuit, order.map(|i| velocities[i]))
}

fn inputs(velocity: &[[f64; 3]]) -> Inputs<'_> {
    Inputs {
        cell_potential: &[0.0],
        electrode_potential: &ELECTRODE_POTENTIALS,
        velocity,
        magnetic_induction: &INDUCTION[..velocity.len()],
    }
}

#[test]
fn isolated_faces_and_completed_channel_totals_are_representable() {
    for (i, terms) in FACE_TERMS.into_iter().enumerate() {
        let [_, electrical, mechanical, heat] = terms;
        assert!(heat > 0);
        assert_eq!(electrical - mechanical, heat);
        let [inflow, electrical, mechanical, heat] = terms.map(|n| f64::from(n) * UNIT);
        let (circuit, velocity) = star([i], 1.0);
        let state = circuit.evaluate(inputs(&velocity)).unwrap();
        let face = state.faces()[0];
        assert_eq!(face.current(), -inflow);
        assert_eq!(face.current_density(), -inflow);
        assert_eq!(face.electrical_power(), electrical);
        assert_eq!(face.mechanical_power(), mechanical);
        assert_eq!(face.ohmic_heat(), heat);
        assert_eq!(state.charge_rates(), &[inflow]);
        assert_eq!(state.charge_density_rates(), &[inflow]);
        let mut expected_supply = [0.0; 3];
        expected_supply[i] = inflow;
        assert_eq!(state.electrode_supply(), &expected_supply);
        assert_eq!(state.power().balance_residual(), 0.0);
    }

    let exact_totals: [i32; 4] =
        std::array::from_fn(|channel| FACE_TERMS.iter().map(|terms| terms[channel]).sum());
    assert_eq!(exact_totals, TOTALS);
    assert_eq!(exact_totals[1] - exact_totals[2], exact_totals[3]);
    // At this unit, |n| <= 63 is exactly representable and |n| >= 64
    // exceeds the nearest-even overflow midpoint.
    assert!(exact_totals.into_iter().all(|n| n.abs() < 64));
}

#[test]
fn every_common_order_refuses_one_subtotal_before_cancellation() {
    for ([a, b, c], oversized_channels, stage, index) in [
        ([0, 1, 2], [false, true, false, false], Stage::PowerSum, 1),
        ([1, 2, 0], [false, false, true, false], Stage::PowerSum, 1),
        ([0, 2, 1], [true, false, false, false], Stage::Continuity, 0),
    ] {
        let subtotal: [i32; 4] =
            std::array::from_fn(|channel| FACE_TERMS[a][channel] + FACE_TERMS[b][channel]);
        assert_eq!(subtotal.map(|n| n.abs() >= 64), oversized_channels);
        for order in [[a, b, c], [b, a, c]] {
            let (circuit, velocity) = star(order, 1.0);
            assert_eq!(
                circuit.evaluate(inputs(&velocity)).unwrap_err(),
                Error::Arithmetic { stage, index },
                "order {order:?}"
            );

            // Halving conductance preserves voltages and restores headroom.
            let (circuit, velocity) = star(order, 0.5);
            let state = circuit.evaluate(inputs(&velocity)).unwrap();
            let [inflow, electrical, mechanical, heat] =
                TOTALS.map(|n| f64::from(n) * (UNIT / 2.0));
            assert_eq!(state.charge_rates(), &[inflow]);
            assert_eq!(state.charge_density_rates(), &[inflow]);
            assert_eq!(
                state.electrode_supply(),
                &FACE_TERMS.map(|terms| f64::from(terms[0]) * (UNIT / 2.0))
            );
            assert_eq!(state.power().electrical_power(), electrical);
            assert_eq!(state.power().mechanical_power(), mechanical);
            assert_eq!(state.power().ohmic_heat(), heat);
            assert_eq!(state.power().balance_residual(), 0.0);
        }
    }
}

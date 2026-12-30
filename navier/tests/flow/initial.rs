use std::f64::consts::{E, PI, TAU};

use navier::flow::initial::{
    ShearLayers, Vortex, lamb_oseen_pair, poiseuille, shear_layers, taylor_green, taylor_green_3d,
};

use super::*;

/// The largest speed along one axis.
fn fastest<const D: usize>(flow: &Flow<D>, axis: usize) -> f64 {
    let rows = flow.velocity().faces().rows();
    let rows = rows.filter(|&(along, _)| along == axis);
    largest(rows.flat_map(|(_, row)| row.iter().copied()))
}

fn vortex(x: f64, circulation: f64) -> Vortex {
    Vortex {
        centre: [x, 0.0],
        circulation,
        core: length(0.1),
    }
}

#[test]
fn a_lamb_oseen_vortex_turns_as_its_profile_says() {
    let field = lamb_oseen_pair([vortex(0.0, 2.0), vortex(5.0, 0.0)]);
    assert_eq!([field(0, [0.0; 2]), field(1, [0.0; 2])], [0.0; 2]);
    // At the core radius the speed is `circulation / (2 pi core) (1 - 1/e)`.
    let speed = 2.0 / (TAU * 0.1) * (1.0 - 1.0 / E);
    for angle in [0.0, 0.8, 2.5, 4.0_f64] {
        let (sin, cos) = angle.sin_cos();
        let at = [0.1 * cos, 0.1 * sin];
        let (u, v) = (field(0, at), field(1, at));
        assert!((u + speed * sin).abs() < 1e-14 && (v - speed * cos).abs() < 1e-14);
    }
    // Close to the centre it turns as a solid body, with half the peak
    // vorticity `circulation / (pi core²)`.
    let turn = field(1, [1e-9, 0.0]) / 1e-9;
    assert!((turn * TAU * 0.01 / 2.0 - 1.0).abs() < 1e-12, "{turn}");
}

/// The squared distance in units of this core overflows.
#[test]
fn a_vortex_with_a_vanishing_core_is_a_point_vortex() {
    let thin = Vortex {
        core: length(1e-155),
        ..vortex(0.0, 5.0)
    };
    let field = lamb_oseen_pair([thin, vortex(9.0, 0.0)]);
    for r in [0.5, 1.0, 4.0] {
        assert!((field(1, [r, 0.0]) * TAU * r / 5.0 - 1.0).abs() < 1e-15);
    }
}

#[test]
fn opposite_vortices_carry_each_other_along() {
    let field = lamb_oseen_pair([vortex(0.0, 3.0), vortex(1.0, -3.0)]);
    for x in [0.0, 1.0] {
        assert_eq!(field(0, [x, 0.0]), 0.0);
        assert!((field(1, [x, 0.0]) - 3.0 / TAU).abs() < 1e-15);
    }
}

#[test]
fn shear_layers_grow_from_their_seed() {
    let layers = ShearLayers {
        speed: 1.0,
        thickness: length(0.05),
        seed: 1e-3,
        waves: 1,
    };
    let field = shear_layers([1.0, 1.0].map(length), layers);
    // Opposite streams, with a layer at each quarter.
    assert!((field(0, [0.3, 0.5]) - 1.0).abs() < 1e-3);
    assert!((field(0, [0.3, 0.0]) + 1.0).abs() < 1e-3);
    assert_eq!([field(0, [0.0, 0.25]), field(0, [0.0, 0.75])], [0.0; 2]);
    assert_eq!(field(1, [0.25, 0.1]), 1e-3);

    // They keep their place in a box of another shape, and the seed its waves.
    let wide = shear_layers([2.0, 0.5].map(length), ShearLayers { waves: 3, ..layers });
    assert_eq!([wide(0, [0.3, 0.125]), wide(0, [0.3, 0.375])], [0.0; 2]);
    assert!((wide(1, [1.0 / 6.0, 0.1]) / 1e-3 - 1.0).abs() < 1e-14);

    let domain = Domain::periodic([1.0, 1.0]).unwrap();
    let mut flow = Flow::new(domain, [48; 2], viscosity(1e-5), field).unwrap();
    let seeded = fastest(&flow, 1);
    flow.run_until(1.0, TimeStep::Cfl(0.8), |_, _| {}).unwrap();
    let grown = fastest(&flow, 1);
    assert!(grown > 10.0 * seeded, "{grown} {seeded}");
}

/// Energy `pi³`, and none along the last axis until pressure moves some there.
#[test]
fn taylor_green_in_three_dimensions_starts_in_a_plane() {
    let domain = Domain::periodic([TAU; 3]).unwrap();
    let mut flow = Flow::new(domain, [12; 3], viscosity(0.01), taylor_green_3d()).unwrap();
    assert!((flow.kinetic_energy() / PI.powi(3) - 1.0).abs() < 1e-14);
    assert!(fastest(&flow, 2) < 1e-14);
    flow.step(TimeStep::Cfl(1.0)).unwrap();
    assert!(fastest(&flow, 2) > 1e-3);
}

/// The force over the viscosity leaves the range of f64, but the speed is one.
#[test]
fn poiseuille_flow_outlives_force_over_viscosity() {
    for height in [1e-160, 1e160] {
        let field = poiseuille(length(height), 8.0 / height, viscosity(height));
        let speed: f64 = field(0, [0.0, 0.5 * height]);
        assert!((speed - 1.0).abs() < 4.0 * f64::EPSILON, "{speed}");
    }
}

#[test]
fn viscosity_has_no_say_at_time_zero() {
    let [thin, thick] = [0.0, 1e308].map(|nu| taylor_green([0.0; 2], viscosity(nu), 0.0));
    assert_eq!(thin(0, [1.0; 2]), thick(0, [1.0; 2]));
}

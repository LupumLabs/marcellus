use navier_tunnel::{
    Domain, Error, Face, Flow, Grid, MAX_CELLS, Probe, ProbeConfig, SolverOptions, solve,
};

const FACES: [Face; 6] = [
    Face::XMin,
    Face::XMax,
    Face::YMin,
    Face::YMax,
    Face::ZMin,
    Face::ZMax,
];

fn close(actual: f64, expected: f64, tolerance: f64) {
    assert!(
        (actual - expected).abs() <= tolerance,
        "expected {expected:.11e}, got {actual:.11e} (tolerance {tolerance:.2e})"
    );
}

fn blocked_lane() -> Domain {
    let grid = Grid::new([0.0; 3], [3, 2, 1], 0.25).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    solid[grid.index([1, 1, 0]).unwrap()] = true;
    Domain::new(grid, solid).unwrap()
}

#[test]
fn empty_tunnel_is_uniform_in_si() {
    let grid = Grid::new([-0.125, 0.25, -0.5], [18, 8, 6], 0.03125).unwrap();
    let domain = Domain::new(grid, vec![false; grid.cell_count()]).unwrap();
    let speed = 4.5;
    let flow = solve(domain, speed, SolverOptions::default()).unwrap();
    let diagnostics = flow.diagnostics();
    assert_eq!(diagnostics.iterations, 0);
    assert_eq!(diagnostics.active_fluid_cells, grid.cell_count());
    assert_eq!(diagnostics.max_abs_divergence_s_inv, 0.0);
    assert_eq!(diagnostics.relative_flux_imbalance, 0.0);
    let area_m2 = (8.0 * 0.03125) * (6.0 * 0.03125);
    assert_eq!(diagnostics.inlet_flux_m3_s, area_m2 * speed);
    assert_eq!(diagnostics.outlet_flux_m3_s, area_m2 * speed);
    assert_eq!(flow.cell_velocity_m_s([5, 3, 0]), Some([speed, 0.0, 0.0]));
    assert_eq!(
        flow.sample_velocity_m_s([0.01, 0.33, -0.37]),
        Some([speed, 0.0, 0.0])
    );
    for (cell, face, expected) in [
        ([0, 1, 3], Face::XMin, -speed),
        ([17, 5, 4], Face::XMax, speed),
        ([6, 0, 2], Face::YMin, 0.0),
        ([7, 7, 1], Face::YMax, 0.0),
        ([5, 2, 0], Face::ZMin, 0.0),
        ([9, 3, 5], Face::ZMax, 0.0),
    ] {
        assert_eq!(flow.face_normal_velocity_m_s(cell, face), Some(expected));
    }
}

#[test]
fn blocked_lane_matches_the_exact_face_solution() {
    let speed = 3.0;
    let flow = solve(blocked_lane(), speed, SolverOptions::default()).unwrap();
    // All inlet flow must pass through [1, 0, 0]. Downstream it splits 3:1
    // through the two outlet half-cell conductances and their connecting face.
    for (cell, face, factor) in [
        ([1, 0, 0], Face::XMin, -2.0),
        ([1, 0, 0], Face::XMax, 2.0),
        ([1, 0, 0], Face::YMax, 0.0),
        ([0, 1, 0], Face::XMax, 0.0),
        ([0, 1, 0], Face::YMin, 1.0),
        ([2, 0, 0], Face::YMax, 0.5),
        ([2, 1, 0], Face::YMin, -0.5),
        ([2, 0, 0], Face::XMax, 1.5),
        ([2, 1, 0], Face::XMax, 0.5),
    ] {
        close(
            flow.face_normal_velocity_m_s(cell, face).unwrap(),
            speed * factor,
            1.0e-12,
        );
    }
    let sampled = flow.sample_velocity_m_s([0.625, 0.1875, 0.125]).unwrap();
    close(sampled[0], 1.75 * speed, 1.0e-12);
    close(sampled[1], 0.375 * speed, 1.0e-12);
    assert_eq!(sampled[2], 0.0);
    assert_eq!(flow.sample_velocity_m_s([0.375, 0.375, 0.125]), None);
    let speed_near_blocked_face = flow
        .sample_velocity_m_s([0.25 - 1.0e-5, 0.375, 0.125])
        .unwrap();
    close(speed_near_blocked_face[0], speed * 4.0e-5, 1.0e-12);
    assert!(
        !flow
            .domain()
            .segment_is_fluid([0.125, 0.375, 0.125], [0.625, 0.375, 0.125])
    );
    assert!(
        flow.domain()
            .segment_is_fluid([0.125, 0.125, 0.125], [0.625, 0.125, 0.125])
    );
    check_fluxes(&flow, speed, 1.0e-10);
}

#[test]
fn a_subnormal_sample_at_a_shared_face_matches_its_normal_rate() {
    let grid = Grid::new([0.0; 3], [3, 2, 1], 1.0).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    solid[grid.index([1, 1, 0]).unwrap()] = true;
    let domain = Domain::new(grid, solid).unwrap();
    let inlet = f64::from_bits((1 << 50) + 1);
    let flow = solve(domain, inlet, SolverOptions::default()).unwrap();
    let cell = [1, 0, 0];
    let point_m = [1.0, 0.5, 0.5];
    assert_eq!(grid.cell_at_m(point_m), Some(cell));
    let incoming = -flow.face_normal_velocity_m_s(cell, Face::XMin).unwrap();
    assert_eq!(incoming.to_bits(), (1 << 51) + 3);
    assert_eq!(
        flow.face_normal_velocity_m_s([0, 0, 0], Face::XMax),
        Some(incoming)
    );
    assert_eq!(
        flow.face_normal_velocity_m_s(cell, Face::XMax),
        Some(incoming)
    );
    assert_eq!(flow.cell_velocity_m_s(cell).unwrap()[0], incoming);
    for x_m in [1.0, 1.0_f64.next_up(), 1.5, 2.0_f64.next_down()] {
        assert_eq!(
            flow.sample_velocity_m_s([x_m, 0.5, 0.5]).unwrap()[0],
            incoming
        );
    }
    let probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [1.5, 0.5, 0.5],
            finish_x_m: 2.5,
            target_y_m: 0.5,
            gate_half_width_m: 0.125,
            max_lateral_velocity_m_s: 0.25,
            tick_s: 0.25,
            horizon_s: 1.0,
        },
    )
    .unwrap();
    assert_eq!(probe.observe().ambient_velocity_m_s[0], incoming);
}

#[test]
fn voxel_sphere_approaches_the_analytic_flow_away_from_its_surface() {
    let h = 0.01;
    let radius = 0.045_f64;
    let speed = 4.0;
    let center = [25, 17, 17];
    let grid = Grid::new([-0.255, -0.175, -0.175], [51, 35, 35], h).unwrap();
    let center_m = grid.cell_center_m(center).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    for z in 0..35 {
        for y in 0..35 {
            for x in 0..51 {
                let cell = [x, y, z];
                let point = grid.cell_center_m(cell).unwrap();
                solid[grid.index(cell).unwrap()] = (0..3)
                    .map(|axis| (point[axis] - center_m[axis]).powi(2))
                    .sum::<f64>()
                    <= radius.powi(2);
            }
        }
    }
    let flow = solve(
        Domain::new(grid, solid).unwrap(),
        speed,
        SolverOptions::default(),
    )
    .unwrap();
    assert!(flow.diagnostics().iterations > 0);
    assert!(flow.diagnostics().solid_cells > 350);
    assert!(!flow.is_fluid(center));
    for offset in [[-10, 0, 0], [10, 0, 0], [0, 10, 0], [0, 0, -10], [-7, 7, 5]] {
        let cell =
            core::array::from_fn(|axis| center[axis].checked_add_signed(offset[axis]).unwrap());
        let point = grid.cell_center_m(cell).unwrap();
        let r: [f64; 3] = core::array::from_fn(|axis| point[axis] - center_m[axis]);
        let distance_sq = r.iter().map(|coord| coord.powi(2)).sum::<f64>();
        // Gradient of U * (x + R^3 x / (2 |r|^3)) for an unbounded sphere.
        let dipole = 0.5 * (radius / distance_sq.sqrt()).powi(3);
        let actual = flow.cell_velocity_m_s(cell).unwrap();
        for axis in 0..3 {
            let base = f64::from(axis == 0);
            let expected = base + dipole * (base - 3.0 * r[0] * r[axis] / distance_sq);
            // Probe at least two radii away. Allow for voxelization and finite
            // walls, below the 4.6–9.1 percent equatorial and axial disturbances.
            close(actual[axis] / speed, expected, 0.025);
        }
    }
    check_fluxes(&flow, speed, SolverOptions::default().tolerance);
}

fn check_fluxes(flow: &Flow, speed: f64, tolerance: f64) {
    let grid = flow.grid();
    let [nx, ny, nz] = grid.dimensions();
    let mut inlet_speed_sum = 0.0;
    let mut outlet_speed_sum = 0.0;
    let mut max_divergence = 0.0_f64;
    for z in 0..nz {
        for y in 0..ny {
            inlet_speed_sum -= flow
                .face_normal_velocity_m_s([0, y, z], Face::XMin)
                .unwrap();
            outlet_speed_sum += flow
                .face_normal_velocity_m_s([nx - 1, y, z], Face::XMax)
                .unwrap();
            for x in 0..nx {
                let cell = [x, y, z];
                if !flow.is_fluid(cell) {
                    continue;
                }
                let sum: f64 = FACES
                    .iter()
                    .map(|&f| flow.face_normal_velocity_m_s(cell, f).unwrap())
                    .sum();
                max_divergence = max_divergence.max(sum.abs() / grid.cell_size_m());
                for (neighbor, neighbor_exists, from_face, to_face) in [
                    ([x + 1, y, z], x + 1 < nx, Face::XMax, Face::XMin),
                    ([x, y + 1, z], true, Face::YMax, Face::YMin),
                    ([x, y, z + 1], true, Face::ZMax, Face::ZMin),
                ] {
                    if neighbor_exists {
                        // A solid neighbor or a transverse wall gives zero normal flow.
                        let into_neighbor = flow.face_normal_velocity_m_s(cell, from_face).unwrap();
                        let from_neighbor = flow
                            .face_normal_velocity_m_s(neighbor, to_face)
                            .unwrap_or(0.0);
                        assert_eq!(into_neighbor, -from_neighbor);
                    }
                }
            }
        }
    }
    let diagnostics = flow.diagnostics();
    let area = grid.cell_size_m().powi(2);
    let inlet_flux = inlet_speed_sum * area;
    let outlet_flux = outlet_speed_sum * area;
    close(
        diagnostics.inlet_flux_m3_s,
        inlet_flux,
        inlet_flux * 1.0e-12,
    );
    close(
        diagnostics.outlet_flux_m3_s,
        outlet_flux,
        inlet_flux * 1.0e-12,
    );
    close(outlet_flux / inlet_flux, 1.0, tolerance + 1.0e-12);
    close(
        diagnostics.max_abs_divergence_s_inv,
        max_divergence,
        speed / grid.cell_size_m() * 1.0e-13,
    );
    assert!(max_divergence <= speed / grid.cell_size_m() * (tolerance + 1.0e-13));
}

#[test]
fn sealed_cavity_and_outside_positions_are_unsampled() {
    let grid = Grid::new([0.0; 3], [7, 5, 5], 0.125).unwrap();
    let mut solid = vec![false; grid.cell_count()];
    for z in 1..4 {
        for y in 1..4 {
            for x in 2..5 {
                solid[grid.index([x, y, z]).unwrap()] = [x, y, z] != [3, 2, 2];
            }
        }
    }
    let flow = solve(
        Domain::new(grid, solid).unwrap(),
        1.0,
        SolverOptions::default(),
    )
    .unwrap();
    assert_eq!(flow.diagnostics().enclosed_fluid_cells, 1);
    assert_eq!(flow.diagnostics().solid_cells, 26);
    assert_eq!(
        flow.diagnostics().active_fluid_cells + 27,
        grid.cell_count()
    );
    assert_eq!(
        flow.sample_velocity_m_s(grid.cell_center_m([3, 2, 2]).unwrap()),
        None
    );
    assert_eq!(flow.sample_velocity_m_s(grid.upper_m()), None);
    assert_eq!(flow.sample_velocity_m_s([f64::NAN, 0.0, 0.0]), None);
    assert!(
        !flow
            .domain()
            .segment_is_fluid(grid.origin_m(), grid.upper_m())
    );
}

#[test]
fn invalid_setup_and_iteration_exhaustion_are_reported() {
    assert_eq!(Grid::new([0.0; 3], [1, 2, 1], 1.0), Err(Error::InvalidGrid));
    assert_eq!(
        Grid::new([0.0; 3], [2, MAX_CELLS, 1], 1.0),
        Err(Error::TooManyCells)
    );
    let grid = Grid::new([0.0; 3], [3, 1, 1], 1.0).unwrap();
    assert_eq!(
        Domain::new(grid, vec![true, false, false]).unwrap_err(),
        Error::BlockedOpening
    );
    assert_eq!(
        Domain::new(grid, vec![false, true, false]).unwrap_err(),
        Error::DisconnectedInlet
    );
    assert_eq!(
        solve(blocked_lane(), f64::NAN, SolverOptions::default()).unwrap_err(),
        Error::InvalidInletSpeed
    );
    let options = SolverOptions {
        max_iterations: 1,
        tolerance: 1.0e-10,
    };
    let error = solve(blocked_lane(), 1.0, options).unwrap_err();
    assert!(matches!(
        error,
        Error::IterationLimit {
            iterations: 1,
            max_normalized_cell_flux_imbalance,
            ..
        } if max_normalized_cell_flux_imbalance > 0.1
    ));
}

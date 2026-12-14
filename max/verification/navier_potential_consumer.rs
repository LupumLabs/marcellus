//! Solve static current and check modal damping and an explicit impulse on Navier Grid2.
use max::{Axis, Circuit, Face, FaceState, Inputs, Limits, Node, PotentialInputs, SolveOptions};
use navier::cartesian::{
    Axis as NavierAxis, Boundary, Grid2, GridLimits, Projection2, ProjectionBudget,
    ProjectionLimits,
};

fn near(a: f64, b: f64, tolerance: f64) {
    assert!((a - b).abs() <= tolerance, "{a:.17e} != {b:.17e}");
}
fn axis(a: NavierAxis) -> usize {
    match a {
        NavierAxis::X => 0,
        NavierAxis::Y => 1,
    }
}

fn periodic_grid_and_circuit(
    shape: [usize; 2],
    lengths: [f64; 2],
    depth: f64,
    conductivity: impl Fn(usize) -> f64,
) -> Result<(Grid2, Circuit), Box<dyn std::error::Error>> {
    let cells = shape.into_iter().product();
    let face_count = 2 * cells;
    let grid = Grid2::new(
        shape,
        lengths,
        [Boundary::Periodic; 2],
        GridLimits {
            cells,
            faces: face_count,
        },
    )?;
    let [dx, dy] = grid.spacing();
    let volume = grid.cell_area() * depth;
    let faces = grid.faces().enumerate().map(|(i, f)| {
        let (axis, distance, area) = match f.axis() {
            NavierAxis::X => (Axis::X, dx, dy * depth),
            NavierAxis::Y => (Axis::Y, dy, dx * depth),
        };
        near(area * distance, volume, 1e-15);
        Face {
            tail: Node::Cell(f.tail()),
            head: Node::Cell(f.head()),
            axis,
            distance,
            area,
            conductivity: conductivity(i),
        }
    });
    let circuit = Circuit::new(
        vec![volume; grid.cells()],
        0,
        faces.collect(),
        Limits {
            cells,
            electrodes: 0,
            faces: face_count,
        },
    )?;
    Ok((grid, circuit))
}

// R: average the two incident normal velocities into each cell component,
// then average the endpoint cell vectors onto each electromagnetic face.
fn reconstruct(grid: &Grid2, v: &[f64]) -> Vec<[f64; 3]> {
    let mut cell = vec![[0.0; 3]; grid.cells()];
    for (f, &v) in grid.faces().zip(v) {
        let k = axis(f.axis());
        cell[f.tail()][k] += 0.5 * v;
        cell[f.head()][k] += 0.5 * v;
    }
    grid.faces()
        .map(|f| {
            let a = cell[f.tail()];
            let b = cell[f.head()];
            [0.5 * (a[0] + b[0]), 0.5 * (a[1] + b[1]), 0.0]
        })
        .collect()
}
// R^T transfers integrated face forces back to native scalar velocity DOFs.
// The geometry is uniform; division by the face dual mass follows this map.
fn scatter(grid: &Grid2, faces: &[FaceState]) -> Vec<f64> {
    let mut cell = vec![[0.0; 3]; grid.cells()];
    for (f, state) in grid.faces().zip(faces) {
        let force = state.lorentz_force();
        for k in 0..3 {
            cell[f.tail()][k] += 0.5 * force[k];
            cell[f.head()][k] += 0.5 * force[k];
        }
    }
    grid.faces()
        .map(|f| {
            let k = axis(f.axis());
            0.5 * (cell[f.tail()][k] + cell[f.head()][k])
        })
        .collect()
}
fn scatter_heat(grid: &Grid2, faces: &[FaceState]) -> Vec<f64> {
    let mut cell_heat = vec![0.0; grid.cells()];
    for (face, state) in grid.faces().zip(faces) {
        let half = 0.5 * state.ohmic_heat();
        cell_heat[face.tail()] += half;
        cell_heat[face.head()] += half;
    }
    cell_heat
}
fn kinetic(v: &[f64], mass: f64) -> f64 {
    0.5 * mass * v.iter().map(|x| x * x).sum::<f64>()
}

fn check_local_seam_transfers() -> Result<(), Box<dyn std::error::Error>> {
    let (grid, circuit) = periodic_grid_and_circuit([3, 3], [6.0, 3.0], 1.0, |_| 1.0)?;
    assert_eq!(circuit.volumes(), &[2.0; 9]);
    let [x_seam, y_seam] = [4, 13];
    let face_key = |index| {
        grid.faces()
            .nth(index)
            .map(|f| (f.tail(), f.head(), f.axis()))
    };
    assert_eq!(face_key(x_seam), Some((2, 0, NavierAxis::X)));
    assert_eq!(face_key(y_seam), Some((6, 0, NavierAxis::Y)));

    let mut native_velocity = [0.0; 18];
    native_velocity[x_seam] = 8.0;
    native_velocity[y_seam] = 4.0;
    let velocity = reconstruct(&grid, &native_velocity);
    // Only cells 0, 2 and 6 get nonzero cell averages: (4,2), (4,0) and (0,2).
    let z = [0.0; 3];
    assert_eq!(
        velocity,
        [
            [2.0, 1.0, 0.0],
            [2.0, 1.0, 0.0], // cell 0, then x and y for each cell
            [2.0, 0.0, 0.0],
            z,
            [4.0, 1.0, 0.0],
            [2.0, 0.0, 0.0],
            z,
            [0.0, 1.0, 0.0],
            z,
            z,
            z,
            z,
            [0.0, 1.0, 0.0],
            [2.0, 2.0, 0.0],
            z,
            z,
            [0.0, 1.0, 0.0],
            [2.0, 0.0, 0.0],
        ]
    );

    // With zero potentials and induction only at the seams, the currents are
    // 2 A and -2 A respectively, with driving voltages 4 V and -1 V.
    let mut induction = [[0.0; 3]; 18];
    induction[x_seam][2] = 2.0;
    induction[y_seam][2] = 0.5;
    let inputs = Inputs {
        cell_potential: &[0.0; 9],
        electrode_potential: &[],
        velocity: &velocity,
        magnetic_induction: &induction,
    };
    let state = circuit.evaluate(inputs)?;
    assert_eq!(
        state.charge_rates(),
        &[0.0, 0.0, -2.0, 0.0, 0.0, 0.0, 2.0, 0.0, 0.0]
    );
    assert_eq!(state.faces()[x_seam].current(), 2.0);
    assert_eq!(state.faces()[y_seam].current(), -2.0);
    assert_eq!(state.faces()[x_seam].lorentz_force(), [0.0, -8.0, 0.0]);
    assert_eq!(state.faces()[y_seam].lorentz_force(), [-1.0, 0.0, 0.0]);
    // Each seam force reaches four native faces of its component at one quarter.
    assert_eq!(
        scatter(&grid, state.faces()),
        [
            -0.25, -2.0, 0.0, 0.0, -0.25, -2.0, // cells 0, 1 and 2
            0.0, 0.0, 0.0, 0.0, 0.0, 0.0, // cells 3, 4 and 5
            -0.25, -2.0, 0.0, 0.0, -0.25, -2.0, // cells 6, 7 and 8
        ]
    );
    // Split 8 W between cells 2 and 0, and 2 W between cells 6 and 0.
    assert_eq!(
        scatter_heat(&grid, state.faces()),
        [5.0, 0.0, 4.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0]
    );

    let neighboring_x_face = 0;
    assert_eq!(face_key(neighboring_x_face), Some((0, 1, NavierAxis::X)));
    let mut overlapping_induction = induction;
    overlapping_induction[neighboring_x_face][2] = 1.0;
    let overlap = circuit.evaluate(Inputs {
        magnetic_induction: &overlapping_induction,
        ..inputs
    })?;
    assert_eq!(
        overlap.faces()[neighboring_x_face].lorentz_force(),
        [0.0, -2.0, 0.0]
    );
    // Cell 0 transfers a quarter of both x-face forces to the native y seam.
    assert_eq!(scatter(&grid, overlap.faces())[y_seam], -2.5);
    Ok(())
}

struct SliceMode {
    name: &'static str,
    width: usize,
    wave_cycles: [usize; 2],
    cell_velocity: fn(usize, usize) -> f64,
    expected_current: fn(usize, usize, NavierAxis) -> f64,
    weights: [f64; 2],
    expected_rate: f64,
    expected_continuum_rate: f64,
    continuity_tolerance_amperes: f64,
    face_current_tolerance_amperes: f64,
    accounting_roundoff_watts: f64,
    rate_tolerance_per_second: f64,
}

fn check_z_invariant_mode(mode: SliceMode) -> Result<(), Box<dyn std::error::Error>> {
    let width = mode.width;
    let length = width as f64;
    let depth = 1.0;
    let density = 1.0;
    let conductivity = 1.0;
    let magnetic_field = [0.0, 1.0, 0.0];
    let (grid, circuit) =
        periodic_grid_and_circuit([width; 2], [length; 2], depth, |_| conductivity)?;
    let [nx, ny] = grid.shape();
    let [dx, dy] = grid.spacing();
    assert_eq!([nx, ny], [width; 2], "{} lattice shape", mode.name);
    assert_eq!([dx, dy], [1.0; 2], "{} unit lattice spacing", mode.name);

    // The prescribed positive Fourier harmonics are within the Nyquist limits.
    let [mx, my] = mode.wave_cycles;
    assert!((1..=nx / 2).contains(&mx) && (1..=ny / 2).contains(&my));
    let kx = std::f64::consts::TAU * mx as f64 / (nx as f64 * dx);
    let ky = std::f64::consts::TAU * my as f64 / (ny as f64 * dy);
    let k_dot_b = kx * magnetic_field[0] + ky * magnetic_field[1];
    let continuum_rate = conductivity * k_dot_b.powi(2) / (density * (kx.powi(2) + ky.powi(2)));
    let expected_continuum_rate = mode.expected_continuum_rate;
    let continuum_tolerance_per_second = 1e-15;
    assert!(
        (continuum_rate - expected_continuum_rate).abs() <= continuum_tolerance_per_second,
        "{} continuum Fourier rate {continuum_rate:.17e} s^-1 != physical reference {expected_continuum_rate:.17e} s^-1 for k=({kx:.17e}, {ky:.17e}) m^-1",
        mode.name,
    );

    // The sampled cosine has exact quarter-turn phases on these lattices.
    let native: Vec<_> = (0..grid.cells())
        .map(|cell| {
            let x = cell % width;
            let y = cell / width;
            let quarter_numerator = 4 * (mx * x + my * y);
            assert_eq!(quarter_numerator % width, 0);
            let quarter = (quarter_numerator / width) % 4;
            let u = (mode.cell_velocity)(x, y);
            assert_eq!(
                u,
                [1.0, 0.0, -1.0, 0.0][quarter],
                "{} sampled Fourier phase at ({x}, {y})",
                mode.name,
            );
            u
        })
        .collect();
    // In a z-invariant lift, each z-face velocity equals its cell's out-of-plane
    // velocity. The z current and z pressure gradient vanish. Sample this
    // component at the Grid2 x and y faces using the fixture's endpoint weights.
    let [tail_weight, head_weight] = mode.weights;
    let velocity: Vec<_> = grid
        .faces()
        .map(|f| {
            let z = tail_weight * native[f.tail()] + head_weight * native[f.head()];
            [0.0, 0.0, z]
        })
        .collect();
    let induction = vec![magnetic_field; grid.face_count()];
    let inflow = vec![0.0; grid.cells()];
    let solved = circuit.solve_potential(
        PotentialInputs {
            electrode_potential: &[],
            velocity: &velocity,
            magnetic_induction: &induction,
            boundary_inflow: &inflow,
        },
        SolveOptions {
            tolerance_amperes: mode.continuity_tolerance_amperes,
            max_iterations: 1000,
        },
    )?;
    let currents = solved.currents();
    currents.check_steady(mode.continuity_tolerance_amperes)?;
    assert_eq!(solved.gauge_cells(), &[0]);

    // x and y faces share geometry because the lattice spacing is uniform.
    let face_area_m2 = dx * depth;
    let conductance_siemens = conductivity * face_area_m2 / dx;
    let force_newtons_per_ampere = dx * magnetic_field[1];
    let current_tolerance_amperes = mode.face_current_tolerance_amperes;
    let density_tolerance_amperes_per_m2 = current_tolerance_amperes / face_area_m2;
    let force_tolerance_newtons = current_tolerance_amperes * force_newtons_per_ampere.abs();
    let expected_faces = 2 * grid.cells();
    assert_eq!(grid.faces().count(), expected_faces);
    assert_eq!(currents.faces().len(), expected_faces);
    let mut native_force = vec![0.0; grid.cells()];
    for (i, (face, state)) in grid.faces().zip(currents.faces()).enumerate() {
        let tail = i / 2;
        let x = tail % width;
        let y = tail / width;
        let (head, axis) = if i % 2 == 0 {
            (y * width + (x + 1) % width, NavierAxis::X)
        } else {
            (((y + 1) % width) * width + x, NavierAxis::Y)
        };
        assert_eq!((face.tail(), face.head(), face.axis()), (tail, head, axis));
        let expected = (mode.expected_current)(x, y, axis);
        let current = state.current();
        assert!(
            (current - expected).abs() <= current_tolerance_amperes,
            "{} {axis:?} face ({x}, {y}): signed current {current:.17e} A != {expected:.17e} A",
            mode.name
        );
        near(
            state.current_density(),
            expected / face_area_m2,
            density_tolerance_amperes_per_m2,
        );
        let expected_heat_watts = expected * expected / conductance_siemens;
        let heat_change_watts = current_tolerance_amperes
            * (2.0 * expected.abs() + current_tolerance_amperes)
            / conductance_siemens;
        let heat_tolerance_watts =
            heat_change_watts + 2.0 * f64::EPSILON * (expected_heat_watts + heat_change_watts);
        near(
            state.ohmic_heat(),
            expected_heat_watts,
            heat_tolerance_watts,
        );
        let [fx, fy, fz] = state.lorentz_force();
        assert_eq!([fx, fy], [0.0; 2]);
        match axis {
            NavierAxis::X => near(
                fz,
                expected * force_newtons_per_ampere,
                force_tolerance_newtons,
            ),
            NavierAxis::Y => assert_eq!(fz, 0.0),
        }
        // Apply the transpose of the face sampling to the out-of-plane DOF.
        native_force[face.tail()] += tail_weight * fz;
        native_force[face.head()] += head_weight * fz;
    }

    let mass = density * (grid.cell_area() * depth);
    for (&u, &force) in native.iter().zip(&native_force) {
        let expected_acceleration = -mode.expected_rate * u;
        let acceleration_tolerance_m_per_s2 =
            force_tolerance_newtons / mass + 2.0 * f64::EPSILON * expected_acceleration.abs();
        near(
            force / mass,
            expected_acceleration,
            acceleration_tolerance_m_per_s2,
        );
    }
    let work: f64 = native.iter().zip(&native_force).map(|(u, f)| u * f).sum();
    let power = currents.power();
    let heat = power.ohmic_heat();
    // Without external input, residual work is bounded by the per-cell ampere
    // limit times the sum of absolute potentials. Bound that sum by N max |phi|.
    assert_eq!(solved.electrode_power(), 0.0);
    assert_eq!(solved.boundary_current_power(), 0.0);
    let max_potential_volts = solved
        .cell_potential()
        .iter()
        .map(|p| p.abs())
        .fold(0.0, f64::max);
    let residual_work_bound_watts =
        mode.continuity_tolerance_amperes * (grid.cells() as f64 * max_potential_volts);
    let roundoff_watts = mode.accounting_roundoff_watts;
    let electrical_power_limit_watts = residual_work_bound_watts + roundoff_watts;
    // The remaining allowances cover the face balance, transpose work and
    // the final rounding of the reported totals.
    let net_work_limit_watts = electrical_power_limit_watts + 3.0 * roundoff_watts;
    assert!(
        net_work_limit_watts <= 1e-12,
        "{} continuity tolerance and roundoff permit {net_work_limit_watts:.17e} W of net work plus heat, above the 1e-12 W fixture limit",
        mode.name,
    );
    near(
        solved.continuity_residual_power(),
        0.0,
        electrical_power_limit_watts,
    );
    near(solved.electrical_balance_residual(), 0.0, roundoff_watts);
    near(work, power.mechanical_power(), roundoff_watts);
    near(work, -heat, net_work_limit_watts);
    near(power.electrical_power(), 0.0, electrical_power_limit_watts);
    near(power.balance_residual(), 0.0, roundoff_watts);
    let cell_heat = scatter_heat(&grid, currents.faces());
    near(cell_heat.iter().sum(), heat, roundoff_watts);

    let rate = -work / (2.0 * kinetic(&native, mass));
    near(rate, mode.expected_rate, mode.rate_tolerance_per_second);
    let minimum_rate_gap_per_second = 1e-12;
    assert!((rate - continuum_rate).abs() > minimum_rate_gap_per_second);
    println!(
        "Navier Grid2 z-invariant slice mode={} cells={} origin_currents_A=[{:.17e}, {:.17e}] current_residual_A={:.17e} residual_work_bound_W={residual_work_bound_watts:.17e} net_work_limit_W={net_work_limit_watts:.17e} work_W={work:.17e} heat_W={heat:.17e} power_balance_W={:.17e} damping_rate_per_s={rate:.17e} wave_numbers_per_m=[{kx:.17e}, {ky:.17e}] continuum_rate_per_s={continuum_rate:.17e}",
        mode.name,
        grid.cells(),
        currents.faces()[0].current(),
        currents.faces()[1].current(),
        solved.max_residual_amperes(),
        power.balance_residual(),
    );
    Ok(())
}

fn check_modal_damping() -> Result<(), Box<dyn std::error::Error>> {
    const CELL_PHASE: [f64; 4] = [1.0, 0.0, -1.0, 0.0];
    // On the unit n-by-n torus, the first positive Laplacian eigenvalue is
    // 4 sin²(pi/n). The accepted residual contributes at most n τ / sqrt(λ₁)
    // to the error in one face current. This is below 4.2e-14 A for both
    // nonzero fixtures, leaving room for roundoff in the 1e-13 A face check.
    const FACE_CURRENT_TOLERANCE_AMPERES: f64 = 1e-13;
    // Transferred work and heat each have absolute sums under 11 W and fewer
    // than 128 additions along any contribution path, giving 1.6e-13 W as a
    // summation bound. Max sums rounded face terms exactly. The accounting
    // checks also allow for roundoff when forming those terms.
    const ACCOUNTING_ROUNDOFF_WATTS: f64 = 2e-13;
    const RATE_TOLERANCE_PER_SECOND: f64 = 2e-13;
    let partial_nyquist = |x: usize, y: usize| [1.0, -1.0][x % 2] * CELL_PHASE[y % 4];
    for mode in [
        SliceMode {
            name: "oblique",
            width: 4,
            wave_cycles: [1, 1],
            cell_velocity: |x, y| CELL_PHASE[(x + y) % 4],
            // The positive y face carries this phase table, while the positive
            // x face at the same tail carries its negative.
            expected_current: |x, y, axis| {
                let phase = [0.25, -0.25, -0.25, 0.25][(x + y) % 4];
                match axis {
                    NavierAxis::X => -phase,
                    NavierAxis::Y => phase,
                }
            },
            weights: [0.5, 0.5],
            expected_rate: 0.25,
            expected_continuum_rate: 1.0 / 2.0,
            continuity_tolerance_amperes: 2e-15,
            face_current_tolerance_amperes: FACE_CURRENT_TOLERANCE_AMPERES,
            accounting_roundoff_watts: ACCOUNTING_ROUNDOFF_WATTS,
            rate_tolerance_per_second: RATE_TOLERANCE_PER_SECOND,
        },
        SliceMode {
            name: "partial_nyquist",
            width: 8,
            wave_cycles: [4, 2],
            cell_velocity: partial_nyquist,
            expected_current: |_, _, _| 0.0,
            weights: [0.5, 0.5],
            expected_rate: 0.0,
            expected_continuum_rate: 1.0 / 5.0,
            continuity_tolerance_amperes: 0.0,
            face_current_tolerance_amperes: 0.0,
            accounting_roundoff_watts: 0.0,
            rate_tolerance_per_second: 0.0,
        },
        SliceMode {
            name: "partial_nyquist_direct_tail",
            width: 8,
            wave_cycles: [4, 2],
            cell_velocity: partial_nyquist,
            // A direct x-face excitation from the tail gives a potential of
            // s/3 up to its gauge, which yields these oriented currents.
            expected_current: |x, y, axis| {
                let phase = match axis {
                    NavierAxis::X => -CELL_PHASE[y % 4],
                    NavierAxis::Y => [1.0, 1.0, -1.0, -1.0][y % 4],
                };
                [1.0, -1.0][x % 2] * phase / 3.0
            },
            weights: [1.0, 0.0],
            expected_rate: 1.0 / 3.0,
            expected_continuum_rate: 1.0 / 5.0,
            continuity_tolerance_amperes: 4e-15,
            face_current_tolerance_amperes: FACE_CURRENT_TOLERANCE_AMPERES,
            accounting_roundoff_watts: ACCOUNTING_ROUNDOFF_WATTS,
            rate_tolerance_per_second: RATE_TOLERANCE_PER_SECOND,
        },
    ] {
        check_z_invariant_mode(mode)?;
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    check_local_seam_transfers()?;
    check_modal_damping()?;
    let [nx, ny] = [8, 6];
    let depth = 0.4;
    let (grid, circuit) =
        periodic_grid_and_circuit([nx, ny], [1.0, 1.0], depth, |i| 1.0 + 0.1 * (i % 11) as f64)?;
    let projection = Projection2::new(grid.clone())?;
    let values: Vec<_> = grid
        .faces()
        .map(|f| {
            let x = (f.tail() % nx) as f64 / nx as f64;
            let y = (f.tail() / nx) as f64 / ny as f64;
            let tx = std::f64::consts::TAU * x;
            let ty = std::f64::consts::TAU * y;
            match f.axis() {
                NavierAxis::X => 0.2 + ty.sin() + 0.1 * tx.cos(),
                NavierAxis::Y => 0.7 + 0.2 * tx.cos() + 0.1 * ty.sin(),
            }
        })
        .collect();
    let mut native = projection.velocity(values)?;
    let projection_limits = ProjectionLimits::new(1e-10, 1e-12, 1000)?;
    let mut budget = ProjectionBudget::new(10000);
    let first = native.prepare(projection_limits, &mut budget)?.commit();
    let velocity = reconstruct(&grid, native.as_slice());
    let induction: Vec<_> = grid
        .faces()
        .map(|f| {
            let y = (f.tail() / nx) as f64 / ny as f64;
            [0.0, 0.0, 2.0 + 0.2 * (std::f64::consts::TAU * y).sin()]
        })
        .collect();
    let inflow = vec![0.0; grid.cells()];
    let current_tolerance = 1e-10;
    let prescribed = circuit.evaluate(Inputs {
        cell_potential: &inflow,
        electrode_potential: &[],
        velocity: &velocity,
        magnetic_induction: &induction,
    })?;
    assert!(
        prescribed
            .charge_rates()
            .iter()
            .any(|rate| rate.abs() > current_tolerance),
        "zero potential should violate current continuity in this fixture"
    );
    let solved = circuit.solve_potential(
        PotentialInputs {
            electrode_potential: &[],
            velocity: &velocity,
            magnetic_induction: &induction,
            boundary_inflow: &inflow,
        },
        SolveOptions {
            tolerance_amperes: current_tolerance,
            max_iterations: 1000,
        },
    )?;
    solved.currents().check_steady(current_tolerance)?;
    assert_eq!(solved.gauge_cells(), &[0]);
    assert!(solved.cell_potential().iter().any(|x| x.abs() > 0.1));
    let native_force = scatter(&grid, solved.currents().faces());
    let work: f64 = native
        .as_slice()
        .iter()
        .zip(&native_force)
        .map(|(u, f)| u * f)
        .sum();
    let power = solved.currents().power();
    near(work, power.mechanical_power(), 1e-12);
    near(power.balance_residual(), 0.0, 1e-12);
    near(power.electrical_power(), 0.0, 1e-9);
    near(work, -power.ohmic_heat(), 1e-9);
    let cell_heat = scatter_heat(&grid, solved.currents().faces());
    near(cell_heat.iter().sum(), power.ohmic_heat(), 1e-12);
    // One explicit electromagnetic impulse, followed by Navier projection.
    // The dt^2 kinetic term is measured, rather than claiming exact time balance.
    let dt = 1e-4;
    let density = 1.0;
    let mass = density * (grid.cell_area() * depth);
    let old_kinetic = kinetic(native.as_slice(), mass);
    let impulse: Vec<_> = native
        .as_slice()
        .iter()
        .zip(&native_force)
        .map(|(u, f)| u + dt * f / mass)
        .collect();
    let impulse_kinetic = kinetic(&impulse, mass);
    let quadratic = 0.5 * dt * dt * native_force.iter().map(|f| f * f / mass).sum::<f64>();
    near(impulse_kinetic - old_kinetic, dt * work + quadratic, 1e-14);
    assert!(impulse_kinetic < old_kinetic);
    let mut next = projection.velocity(impulse)?;
    let mut next_budget = ProjectionBudget::new(10000);
    let second = next.prepare(projection_limits, &mut next_budget)?.commit();
    let next_kinetic = kinetic(next.as_slice(), mass);
    assert!(next_kinetic <= impulse_kinetic + 1e-12);
    let divergence = next.divergence()?.maximum();
    assert!(divergence <= 1e-10);
    println!(
        "Navier plain-data impulse: cells={} faces={} Max_iterations={} current_residual_A={:.17e} work_W={work:.17e} heat_W={:.17e} power_balance_W={:.17e} transpose_work_error_W={:.17e} kinetic_before_J={old_kinetic:.17e} impulse_kinetic_J={impulse_kinetic:.17e} projected_kinetic_J={next_kinetic:.17e} explicit_quadratic_J={quadratic:.17e} next_divergence_per_s={divergence:.17e} initial_projection_iterations={} next_projection_iterations={}",
        grid.cells(),
        grid.face_count(),
        solved.iterations(),
        solved.max_residual_amperes(),
        power.ohmic_heat(),
        power.balance_residual(),
        work - power.mechanical_power(),
        first.receipt.iterations(),
        second.receipt.iterations()
    );
    Ok(())
}

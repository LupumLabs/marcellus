//! The fast staggered kernels give the same terms as the certified operators,
//! up to rounding, on small rough fields.
//!
//! Both place velocities on the same faces. A certified face is named by the
//! cells it joins, and the kernels store it at the head cell.

use navier::cartesian::{
    Axis, Boundary, Channel2, ChannelBudget3, ChannelStokes3, ChannelWall, Grid2, Grid3,
    GridLimits, PeriodicStokes3, Projection2, Stokes3Budget,
};
use navier_core::staggered::{
    Cells, Ends, Faces, Layout, add_convection, add_viscosity, divergence, energy_rates,
    subtract_gradient,
};

const SHAPE: [usize; 3] = [5, 4, 3];
const LENGTHS: [f64; 3] = [1.0, 0.7, 1.9];
const LIMITS: GridLimits = GridLimits {
    cells: 60,
    faces: 180,
};
const NU: f64 = 0.03;
/// Small enough for viscosity to vanish beside a rounding error of convection.
const INVISCID: f64 = 1e-40;
const WORK: u64 = 1 << 20;
const WORKSPACE: usize = 1 << 16;

fn walls<const D: usize>() -> Ends<D> {
    Ends::Walls {
        lower: [0.0; D],
        upper: [0.0; D],
    }
}

/// A rough field and what the kernels make of it, in certified order and with
/// the signs of a momentum residual.
struct Fast {
    velocity: Vec<f64>,
    pressure: Vec<f64>,
    divergence: Vec<f64>,
    gradient: Vec<f64>,
    convection: Vec<f64>,
    viscosity: Vec<f64>,
    dissipation: f64,
    volume: f64,
    /// Bounds on the terms summed in one row, with and without viscosity.
    viscous: f64,
    inviscid: f64,
}

/// `faces` and `cells` say where the layout keeps each certified value.
fn fast<const D: usize>(
    layout: Layout<D>,
    faces: impl Iterator<Item = (usize, [usize; D])>,
    cells: impl Iterator<Item = [usize; D]>,
) -> Fast {
    let (faces, cells): (Vec<_>, Vec<_>) = (faces.collect(), cells.collect());
    let on_faces = |field: &Faces<D>, sign: f64| -> Vec<f64> {
        let values = faces.iter().map(|&(a, at)| field.get(a, at).unwrap());
        values.map(|value| sign * value).collect()
    };
    let on_cells = |field: &Cells<D>| cells.iter().map(|&at| field.get(at).unwrap()).collect();
    let term = |add: &dyn Fn(&mut Faces<D>)| {
        let mut out = Faces::zeros(&layout).unwrap();
        add(&mut out);
        on_faces(&out, -1.0)
    };

    // Weyl's sequence: no two values agree, and none exceeds one.
    let mut turn = 0.0_f64;
    let mut noise = || {
        turn = (turn + 0.618_033_988_749_894_9).fract();
        2.0 * turn - 1.0
    };
    let velocity = Faces::sample(&layout, |_, _| noise()).unwrap().close();
    let mut pressure = Cells::zeros(&layout).unwrap();
    // The certified pressures are zero at their first cell.
    pressure.values_mut()[1..].fill_with(noise);
    let mut flow = Cells::zeros(&layout).unwrap();
    divergence(&velocity, &mut flow).unwrap();
    let inverse = |power| -> f64 { layout.spacing().iter().map(|h| h.powi(power)).sum() };
    Fast {
        velocity: on_faces(velocity.faces(), 1.0),
        pressure: on_cells(&pressure),
        divergence: on_cells(&flow),
        gradient: term(&|out| subtract_gradient(&pressure, out).unwrap()),
        convection: term(&|out| add_convection(&velocity, out).unwrap()),
        viscosity: term(&|out| add_viscosity(&velocity, NU, out).unwrap()),
        dissipation: energy_rates(&velocity, NU).dissipation,
        volume: layout.cell_volume(),
        viscous: 4.0 * NU * inverse(-2),
        inviscid: 2.0 * inverse(-1),
    }
}

/// Equal up to sixteen epsilons of `size`, a bound on the terms summed. Neither
/// side takes more than sixteen roundings of half an epsilon.
#[track_caller]
fn agree(fast: &[f64], certified: &[f64], size: f64) {
    assert_eq!(fast.len(), certified.len());
    assert!(fast.iter().any(|value| value.abs() > 1e-3 * size));
    for (i, (fast, certified)) in fast.iter().zip(certified).enumerate() {
        let error = (fast - certified).abs();
        assert!(
            error <= 16.0 * f64::EPSILON * size,
            "{i}: {fast}, {certified}"
        );
    }
}

/// Equal sums of at most a thousand terms, all of one sign.
#[track_caller]
fn agree_in_sum(fast: f64, certified: f64) {
    let error = (fast - certified).abs();
    assert!(
        error <= 1e3 * f64::EPSILON * certified,
        "{fast}, {certified}"
    );
}

fn negated(values: &[f64]) -> Vec<f64> {
    values.iter().map(|value| -value).collect()
}

// A momentum residual from a field to itself has no time term. Each other term
// is what is left when the rest are zero.

#[test]
fn periodic_terms_agree() {
    let grid = || Grid3::new(SHAPE, LENGTHS, LIMITS).unwrap();
    let place = |cell| grid().coordinates(cell).unwrap();
    let fast = fast(
        Layout::new(SHAPE, LENGTHS, [Ends::Periodic; 3]).unwrap(),
        grid().faces().map(|f| (f.axis().index(), place(f.head()))),
        (0..grid().cells()).map(place),
    );
    let [viscous, inviscid] = [NU, INVISCID].map(|nu| PeriodicStokes3::new(grid(), nu).unwrap());
    let mut budget = Stokes3Budget::new(WORK);
    let (still, level) = (vec![0.0; grid().face_count()], vec![0.0; grid().cells()]);

    let velocity = viscous.velocity(fast.velocity.clone()).unwrap();
    let pressure = viscous.pressure(fast.pressure).unwrap();
    let divergence = viscous.divergence(&velocity).unwrap();
    agree(&fast.divergence, &divergence, fast.inviscid);
    let gradient = viscous.gradient(&pressure).unwrap();
    agree(&fast.gradient, &gradient, fast.inviscid);
    let viscosity = viscous.viscous(&velocity).unwrap();
    agree(&fast.viscosity, &negated(&viscosity), fast.viscous);
    let force = viscous.force(still.clone()).unwrap();
    let measured = viscous.measure(&velocity, &velocity, &pressure, &force, 1.0, &mut budget);
    let work = measured.unwrap().work();
    agree_in_sum(fast.dissipation, work.viscous_dissipation);

    let velocity = inviscid.velocity(fast.velocity).unwrap();
    let pressure = inviscid.pressure(level).unwrap();
    let force = inviscid.force(still).unwrap();
    let measured = inviscid
        .measure_centered_transport(&velocity, &velocity, &pressure, &force, 1.0, &mut budget)
        .unwrap();
    agree(
        &fast.convection,
        measured.momentum_residual(),
        fast.inviscid,
    );
}

#[test]
fn channel_terms_agree() {
    let [viscous, inviscid] =
        [NU, INVISCID].map(|nu| ChannelStokes3::new(SHAPE, LENGTHS, nu, LIMITS).unwrap());
    let place = |cell| viscous.coordinates(cell).unwrap();
    let faces = (0..viscous.face_count()).map(|i| viscous.face(i).unwrap());
    let fast = fast(
        Layout::new(SHAPE, LENGTHS, [Ends::Periodic, walls(), Ends::Periodic]).unwrap(),
        faces.map(|f| (f.axis.index(), place(f.head))),
        (0..viscous.cells()).map(place),
    );
    let mut budget = ChannelBudget3::new(WORK);
    let (still, level) = (vec![0.0; viscous.face_count()], vec![0.0; viscous.cells()]);

    let mut stokes = |velocity: &[f64], pressure: &[f64]| {
        let u = viscous.velocity(velocity.to_vec()).unwrap();
        let p = viscous.pressure(pressure.to_vec()).unwrap();
        let f = viscous.acceleration(still.clone()).unwrap();
        viscous
            .measure_backward_euler(&u, &u, &p, &f, 1.0, WORKSPACE, &mut budget)
            .unwrap()
    };
    let measured = stokes(&fast.velocity, &level);
    let stage = &measured.stages()[0];
    agree(&fast.divergence, stage.divergence(), fast.inviscid);
    agree(&fast.viscosity, stage.momentum_residual(), fast.viscous);
    let work = stage.work;
    agree_in_sum(
        fast.dissipation,
        work.interior_dissipation + work.wall_dissipation,
    );
    let measured = stokes(&still, &fast.pressure);
    let gradient = measured.stages()[0].momentum_residual();
    agree(&fast.gradient, gradient, fast.inviscid);

    let u = inviscid.velocity(fast.velocity).unwrap();
    let p = inviscid.pressure(level).unwrap();
    let f = inviscid.acceleration(still).unwrap();
    let measured = inviscid
        .measure_centered_backward_euler(&u, &u, &p, &f, 1.0, WORKSPACE, &mut budget)
        .unwrap();
    let convection = measured.stages()[0].momentum_residual();
    agree(&fast.convection, convection, fast.inviscid);
}

fn plane(grid: &Grid2) -> Fast {
    let [nx, _] = grid.shape();
    let ends = grid.boundaries().map(|boundary| match boundary {
        Boundary::Periodic => Ends::Periodic,
        Boundary::Insulated => walls(),
    });
    let place = |cell| [cell % nx, cell / nx];
    fast(
        Layout::new(grid.shape(), [LENGTHS[0], LENGTHS[1]], ends).unwrap(),
        grid.faces().map(|f| (f.axis().index(), place(f.head()))),
        (0..grid.cells()).map(place),
    )
}

#[test]
fn plane_channel_terms_agree() {
    let channel = Channel2::new([5, 4], [LENGTHS[0], LENGTHS[1]], NU, LIMITS).unwrap();
    let fast = plane(channel.grid());
    let velocity = channel.velocity(fast.velocity.clone()).unwrap();
    let viscous = velocity.viscous().unwrap();
    agree(&fast.viscosity, &negated(viscous.as_slice()), fast.viscous);
    let receipt = viscous.receipt();
    agree_in_sum(fast.dissipation, receipt.dissipation());

    // Inside the fluid viscosity only passes momentum on: the walls take the rest.
    for axis in [Axis::X, Axis::Y] {
        let terms = channel.grid().faces().zip(&fast.viscosity);
        let terms = terms.filter(|(face, _)| face.axis() == axis);
        let loss = fast.volume * terms.map(|(_, value)| value).sum::<f64>();
        let walls = [ChannelWall::Lower, ChannelWall::Upper];
        let force = walls.map(|wall| receipt.wall_momentum_rate(wall, axis));
        let size = 20.0 * fast.volume * fast.viscous;
        agree(&[loss], &[-force[0] - force[1]], size);
    }
}

#[test]
fn projection_terms_agree_on_every_mix_of_ends() {
    use Boundary::{Insulated, Periodic};
    for x in [Periodic, Insulated] {
        for y in [Periodic, Insulated] {
            let lengths = [LENGTHS[0], LENGTHS[1]];
            let grid = Grid2::new([5, 4], lengths, [x, y], LIMITS).unwrap();
            let fast = plane(&grid);
            let certified = Projection2::new(grid).unwrap();
            let velocity = certified.velocity(fast.velocity).unwrap();
            let divergence = velocity.divergence().unwrap();
            agree(&fast.divergence, divergence.as_slice(), fast.inviscid);
            let potential = certified.potential(fast.pressure).unwrap();
            let gradient = potential.gradient().unwrap();
            agree(&fast.gradient, gradient.as_slice(), fast.inviscid);
        }
    }
}

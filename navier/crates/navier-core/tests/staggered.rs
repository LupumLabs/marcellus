//! The staggered kernels against plain loops, exact solutions and the discrete
//! identities they promise, on every mix of walls and periodic ends.

use std::array::from_fn;
use std::f64::consts::TAU;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::slice::from_ref;

use navier_core::staggered::{
    Boundary, Cells, Drag, DragError, Ends, Faces, Layout, LayoutError, LayoutMismatch, Velocity,
    Wall, add_convection, add_drag, add_viscosity, advective_rate, divergence, divergence_of_sum,
    drag_force, drag_power_in, drag_work, energy_rates, enstrophy, highest_drag, kinetic_energy,
    subtract_gradient, wall_shear_rate, work,
};
use proptest::collection::vec;
use proptest::prelude::*;

#[path = "staggered/balances.rs"]
mod balances;
#[path = "staggered/drag.rs"]
mod drag;
#[path = "staggered/exact_sum.rs"]
mod exact_sum;
#[path = "staggered/gradients.rs"]
mod gradients;
#[path = "staggered/momentum.rs"]
mod momentum;
#[path = "staggered/parts.rs"]
mod parts;
#[path = "staggered/reference.rs"]
mod reference;
#[path = "staggered/scalar.rs"]
mod scalar;
#[path = "staggered/sum.rs"]
mod sum;
use reference::{Sum, friction, indices, places, solenoidal, step, walled};

const NU: f64 = 0.37;

/// Numbers in `[-1, 1)` that depend on nothing but the seed (splitmix64).
fn noise(mut state: u64) -> impl FnMut() -> f64 {
    move || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) as i64 as f64 / 2.0_f64.powi(63)
    }
}

fn walls<const D: usize>(lower: [f64; D], upper: [f64; D]) -> Ends<D> {
    Ends::Walls { lower, upper }
}

/// Unequal lengths, any mix of ends, and walls that all move.
fn case<const D: usize>(cells: [Range<usize>; D]) -> impl Strategy<Value = (Layout<D>, u64)> {
    let axes = vec((0.3_f64..3.0, any::<bool>()), D);
    (cells, axes, any::<u64>()).prop_map(|(cells, axes, seed)| {
        let mut speed = noise(!seed);
        let ends = from_fn(|b| {
            let mut wall = || from_fn(|a| if a == b { 0.0 } else { 2.0 * speed() });
            let moving = walls(wall(), wall());
            if axes[b].1 { moving } else { Ends::Periodic }
        });
        let layout = Layout::new(cells, from_fn(|b| axes[b].0), ends);
        (layout.unwrap(), seed)
    })
}

fn rough<const D: usize>(layout: &Layout<D>, noise: &mut impl FnMut() -> f64) -> Velocity<D> {
    reference::faces(layout, |_, _| noise()).close()
}

fn cells<const D: usize>(layout: &Layout<D>, mut value: impl FnMut() -> f64) -> Cells<D> {
    let mut cells = Cells::zeros(layout).unwrap();
    cells.values_mut().fill_with(&mut value);
    cells
}

fn zeros<const D: usize>(layout: &Layout<D>) -> Faces<D> {
    Faces::zeros(layout).unwrap()
}

/// Writes every stored face, those in a wall too.
fn scribble<const D: usize>(faces: &mut Faces<D>, noise: &mut impl FnMut() -> f64) {
    for (_, row) in faces.rows_mut() {
        row.fill_with(&mut *noise);
    }
}

fn matches_plain_loops<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let velocity = rough(&layout, &mut noise);
    let u = velocity.faces();
    let pressure = cells(&layout, &mut noise);

    let mut flow = cells(&layout, || f64::NAN);
    divergence(&velocity, &mut flow).unwrap();
    for (cell, value) in indices(&layout).zip(flow.values()) {
        assert!(reference::divergence(u, cell).agrees(*value), "at {cell:?}");
    }

    // Two that are far stronger and cancel take no digit of it. A power of two is exact.
    let mut strong = u.clone();
    let mut push = |sign: f64| {
        let rows = strong.rows_mut().flat_map(|(_, row)| row);
        rows.for_each(|u| *u *= sign);
        strong.clone().close()
    };
    let parts = [push(2.0_f64.powi(40)), velocity.clone(), push(-1.0)];
    let mut alone = cells(&layout, || f64::NAN);
    divergence_of_sum(&parts[1..2], &mut alone).unwrap();
    for (cell, value) in indices(&layout).zip(alone.values()) {
        assert!(reference::divergence(u, cell).agrees(*value), "at {cell:?}");
    }
    divergence_of_sum(&parts, &mut flow).unwrap();
    for (cell, (value, alone)) in indices(&layout).zip(flow.values().iter().zip(alone.values())) {
        let size = reference::divergence(u, cell).rounding();
        assert!(
            (value - alone).abs() <= size,
            "at {cell:?}: {value:e} {alone:e}"
        );
    }

    // Each kernel adds to what is there, and leaves the faces in a wall alone.
    let mut before = zeros(&layout);
    scribble(&mut before, &mut noise);
    let check = |kernel: &dyn Fn(&mut Faces<D>), plain: &dyn Fn(usize, [usize; D]) -> Sum| {
        let mut after = before.clone();
        kernel(&mut after);
        for (a, index) in (0..D).flat_map(|a| indices(&layout).map(move |index| (a, index))) {
            let [old, new] = [&before, &after].map(|faces| faces.get(a, index).unwrap());
            if walled(&layout, a) && index[a] == 0 {
                assert_eq!(new, old, "component {a} in the wall at {index:?}");
                continue;
            }
            let mut sum = plain(a, index);
            sum.add(old, old.abs());
            assert!(sum.agrees(new), "{a} at {index:?}: {new} is not {sum:?}");
        }
    };
    check(
        &|out| add_convection(&velocity, out).unwrap(),
        &|a, index| reference::convection(u, u, a, index),
    );
    check(
        &|out| add_viscosity(&velocity, NU, out).unwrap(),
        &|a, index| reference::viscosity(u, NU, a, index),
    );
    check(
        &|out| subtract_gradient(&pressure, out).unwrap(),
        &|a, index| reference::gradient(&pressure, a, index).times(-1.0),
    );

    // To the last bit: whole rows first, then the row sums in order.
    let volume = layout.cell_volume();
    let mut power = 0.0;
    for ((_, u), (_, f)) in u.rows().zip(before.rows()) {
        power += u.iter().zip(f).fold(0.0, |push, (u, f)| push + f * u);
    }
    assert_eq!(work(&before, &velocity, 1.0), Ok(volume * power));
    // Insert each half square through the general triple-product path.
    let mut energy = navier_core::staggered::ExactSum::ZERO;
    for a in 0..D {
        for i in indices(&layout) {
            let v = u.get(a, i).unwrap();
            energy.add_scaled_product(0.5, v, v);
        }
    }
    assert_eq!(kinetic_energy(&velocity), energy.scaled_total(volume, 1.0));

    let (mut rate, mut decay) = (Sum::default(), Sum::default());
    for (a, h) in layout.spacing().into_iter().enumerate() {
        let faces = indices(&layout).map(|index| u.get(a, index).unwrap());
        let walls = layout.ends().into_iter().flat_map(|ends| match ends {
            Ends::Periodic => [0.0; 2],
            Ends::Walls { lower, upper } => [lower[a], upper[a]],
            Ends::Mixed { lower, upper } => [lower, upper].map(|b| match b {
                Boundary::NoSlip(wall) => wall[a],
                Boundary::FreeSlip => 0.0,
            }),
        });
        let fastest = faces
            .chain(walls)
            .fold(0.0, |most: f64, u| most.max(u.abs()));
        rate.add(fastest / h, fastest / h);
        decay.add(4.0 * NU / h / h, 4.0 * NU / h / h);
    }
    assert!(rate.agrees(advective_rate(&velocity)));
    assert!(decay.agrees(layout.viscous_rate(NU)));
}

fn pressure_works_through_divergence<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let velocity = rough(&layout, &mut noise);
    let pressure = cells(&layout, &mut noise);
    let mut push = zeros(&layout);
    subtract_gradient(&pressure, &mut push).unwrap();
    let mut expected = Sum::default();
    for cell in indices(&layout) {
        let weight = layout.cell_volume() * pressure.get(cell).unwrap();
        expected.absorb(reference::divergence(velocity.faces(), cell).times(weight));
    }
    assert!(expected.agrees(work(&push, &velocity, 1.0).unwrap()));
}

fn convection_works_only_on_divergence<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let rough = rough(&layout, &mut noise);
    let solenoidal = solenoidal(&layout, &mut noise);
    for (velocity, conserves) in [(rough, false), (solenoidal, true)] {
        let u = velocity.faces();
        let mut force = zeros(&layout);
        add_convection(&velocity, &mut force).unwrap();
        let work = work(&force, &velocity, 1.0).unwrap();
        let terms = reference::work(u, |a, index| reference::convection(u, u, a, index));
        if conserves {
            assert!(work.abs() <= terms.rounding(), "{work}, {terms:?}");
        }
        // For any velocity: minus half of `u^2` times the divergence around it.
        let expected = reference::work(u, |a, index| {
            let mut around = reference::divergence(u, index);
            let behind = step(&layout, index, a, false).unwrap();
            around.absorb(reference::divergence(u, behind));
            around.times(-0.25 * u.get(a, index).unwrap())
        });
        let expected = expected.through(terms);
        assert!(expected.agrees(work), "{work} is not {expected:?}");
    }
}

fn viscosity_balances_the_walls<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let velocity = rough(&layout, &mut noise(seed));
    let u = velocity.faces();
    let mut force = zeros(&layout);
    add_viscosity(&velocity, NU, &mut force).unwrap();
    let rates = energy_rates(&velocity, NU);
    let expected = friction(u, NU);
    assert!(expected.dissipation.agrees(rates.dissipation), "{rates:?}");
    assert!(expected.wall_power.agrees(rates.wall_power), "{rates:?}");
    assert!(rates.dissipation >= 0.0);

    let mut balance = expected.wall_power;
    balance.absorb(expected.dissipation.times(-1.0));
    assert!(balance.agrees(work(&force, &velocity, 1.0).unwrap()));

    // Inside the fluid every stress acts twice, with opposite signs.
    for (a, walls) in expected.force.into_iter().enumerate() {
        let terms = reference::total(&layout, a, |index| reference::viscosity(u, NU, a, index));
        assert!(walls.through(terms).agrees(momentum(&force, a)));
    }
}

/// The sum of `V f` over the faces of one component.
fn momentum<const D: usize>(force: &Faces<D>, a: usize) -> f64 {
    let rows = force.rows().filter(|(axis, _)| *axis == a);
    let sum: f64 = rows.flat_map(|(_, row)| row).sum();
    force.layout().cell_volume() * sum
}

/// Convection takes momentum only from the walls that a component faces: there
/// the first cell passes `u^2`, averaged over the wall and the first face, to a
/// half cell that never moves.
fn convection_keeps_momentum<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let velocity = rough(&layout, &mut noise(seed));
    let u = velocity.faces();
    let mut force = zeros(&layout);
    add_convection(&velocity, &mut force).unwrap();
    for a in 0..D {
        let mut expected = Sum::default();
        let area = layout.cell_volume() / layout.spacing()[a];
        let ends = [(1, 1.0), (layout.cells()[a] - 1, -1.0)];
        for (first, sign) in ends.into_iter().filter(|_| walled(&layout, a)) {
            for index in indices(&layout).filter(|index| index[a] == first) {
                let mean = u.get(a, index).unwrap() / 2.0;
                expected.add(sign * area * mean * mean, area * mean * mean);
            }
        }
        let terms = reference::total(&layout, a, |index| reference::convection(u, u, a, index));
        assert!(expected.through(terms).agrees(momentum(&force, a)));
    }
}

/// Convection of `carried` by a frozen `carrier`.
fn frozen<const D: usize>(carrier: &Velocity<D>, carried: &Velocity<D>) -> Velocity<D> {
    let (carrier, carried) = (carrier.faces(), carried.faces());
    reference::faces(carrier.layout(), |a, index| {
        reference::convection(carrier, carried, a, index).value
    })
    .close()
}

/// The matrix of frozen convection is antisymmetric, and no row exceeds the rate
/// in absolute sum. By Gershgorin's theorem no eigenvalue does either.
///
/// The largest defect seen in 2,000 layouts was `2.1e-16` of the rate.
fn rate_bounds_frozen_convection<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let carrier = solenoidal(&layout, &mut noise(seed));
    let rate = advective_rate(&carrier);
    let at: Vec<_> = indices(&layout).collect();
    // No component moves another, so each column holds one face of every one.
    let column = |at| {
        let unit = reference::faces(&layout, |_, index| f64::from(index == at));
        frozen(&carrier, &unit.close())
    };
    let columns: Vec<_> = at.iter().map(|&at| column(at)).collect();
    for a in 0..D {
        let entry = |i: usize, j: usize| columns[j].faces().get(a, at[i]).unwrap();
        for i in 0..at.len() {
            let row: f64 = (0..at.len()).map(|j| entry(i, j).abs()).sum();
            assert!(row <= rate * (1.0 + 1e-14), "{row} above {rate}");
            for j in 0..=i {
                let defect = entry(i, j) + entry(j, i);
                assert!(defect.abs() <= 1e-14 * rate, "{defect}, rate {rate}");
            }
        }
    }
}

fn update_closes_again<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let scribble = |faces: &mut Faces<D>| scribble(faces, &mut noise(seed));
    let mut fresh = zeros(&layout);
    scribble(&mut fresh);
    let fresh = fresh.close();
    let mut updated = rough(&layout, &mut noise(!seed));
    let mut abandoned = updated.clone();
    assert_eq!(updated.update(|faces| (scribble(faces), 7).1), 7);
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        abandoned.update(|faces| {
            scribble(faces);
            // Unwinds without a message.
            resume_unwind(Box::new(()))
        })
    }));
    assert!(unwound.is_err());
    // The debug form shows every stored number, ghosts included.
    for velocity in [updated, abandoned] {
        assert_eq!(format!("{velocity:?}"), format!("{fresh:?}"));
    }
    for a in (0..D).filter(|&a| walled(&layout, a)) {
        let mut held = indices(&layout).filter(|index| index[a] == 0);
        assert!(held.all(|index| fresh.faces().get(a, index) == Some(0.0)));
    }
}

fn fields_agree_on_places<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let (n, h) = (layout.cells(), layout.spacing());
    let mut visited = Vec::new();
    let mut faces = Faces::sample(&layout, |a, position| {
        visited.push((a, position));
        visited.len() as f64
    })
    .unwrap();
    for (count, (a, index)) in places(&layout).enumerate() {
        let middle = |b| if a == b { 0.0 } else { 0.5 };
        let position = from_fn(|b| (index[b] as f64 + middle(b)) * h[b]);
        assert_eq!(visited[count], (a, position));
        assert_eq!(faces.get(a, index), Some(count as f64 + 1.0));
    }

    let samples = faces
        .moving_rows()
        .flat_map(|(a, row)| row.iter().map(move |&v| (a, v)));
    let expected = visited
        .iter()
        .enumerate()
        .map(|(i, &(a, _))| (a, (i + 1) as f64));
    assert!(samples.eq(expected));

    let mut noise = noise(seed);
    scribble(&mut faces, &mut noise);
    let mut rows = faces.rows();
    for a in 0..D {
        for first in indices(&layout).filter(|index| index[D - 1] == 0) {
            let (axis, row) = rows.next().unwrap();
            assert_eq!((axis, row.len()), (a, n[D - 1]));
            for (last, value) in row.iter().enumerate() {
                let index = from_fn(|b| if b == D - 1 { last } else { first[b] });
                assert_eq!(faces.get(a, index), Some(*value));
            }
        }
    }
    assert!(rows.next().is_none());

    let mut sampled_positions = Vec::new();
    let sampled_cells = Cells::sample(&layout, |position| {
        sampled_positions.push(position);
        sampled_positions.len() as f64
    })
    .unwrap();
    for (count, index) in indices(&layout).enumerate() {
        let position = from_fn(|b| (index[b] as f64 + 0.5) * h[b]);
        assert_eq!(sampled_positions[count], position);
        assert_eq!(sampled_cells.get(index), Some(count as f64 + 1.0));
    }
    assert_eq!(sampled_positions.len(), sampled_cells.values().len());

    let cells = cells(&layout, noise);
    let in_order: Vec<_> = indices(&layout)
        .map(|cell| cells.get(cell).unwrap())
        .collect();
    assert_eq!(cells.values(), in_order);
    assert_eq!(layout.cell_position([1; D]), h.map(|h| 1.5 * h));
    for b in 0..D {
        let outside = from_fn(|c| if c == b { n[c] } else { 0 });
        assert_eq!((faces.get(0, outside), cells.get(outside)), (None, None));
    }
    assert_eq!(faces.get(D, [0; D]), None);
}

// Rows run well past eight cells, so that a loop in chunks cannot lose its tail
// unseen.
macro_rules! hold_on_random_layouts {
    ($($law:ident: $check:path,)*) => {
        proptest! {$(
            #[test]
            fn $law(plane in case([3..7, 3..20]), space in case([3..7, 3..7, 3..20])) {
                $check(plane);
                $check(space);
            }
        )*}
    };
}

hold_on_random_layouts! {
    kernels_match_plain_loops: matches_plain_loops,
    gradient_is_minus_the_adjoint_of_divergence: pressure_works_through_divergence,
    convection_works_only_against_divergence: convection_works_only_on_divergence,
    viscous_work_is_wall_power_less_dissipation: viscosity_balances_the_walls,
    convection_takes_momentum_only_from_walls: convection_keeps_momentum,
    update_equals_a_fresh_close: update_closes_again,
    rows_samples_and_indices_agree: fields_agree_on_places,
    drag_matches_plain_loops: drag::matches_plain_loops,
    rates_of_drags_add_up: drag::rates_add_up,
    drag_is_sampled_where_faces_move: drag::sampling_asks_every_moving_face,
    parts_match_the_whole: parts::match_the_whole,
    layers_sum_to_the_whole: parts::sum_to_the_whole,
    scalar_matches_plain_loops: scalar::matches_plain_loops,
    scalar_keeps_its_sums: scalar::keeps_its_sums,
}

proptest! {
    // Small layouts: the test builds the whole matrix.
    #[test]
    fn advective_rate_bounds_the_spectrum(
        plane in case([3..7, 3..7]),
        space in case([3..5, 3..5, 3..5]),
    ) {
        rate_bounds_frozen_convection(plane);
        rate_bounds_frozen_convection(space);
    }
}

/// Neighbours a quarter wave apart drive each other at the full rate, so the
/// bound cannot be lowered.
#[test]
fn a_quarter_wave_in_a_uniform_stream_reaches_the_advective_rate() {
    fn check<const D: usize>(cells: [usize; D], stream: [f64; D]) {
        let lengths = from_fn(|b| 1.0 + b as f64);
        let layout = Layout::new(cells, lengths, [Ends::Periodic; D]).unwrap();
        let carrier = Faces::sample(&layout, |a, _| stream[a]).unwrap().close();
        let wave = reference::faces(&layout, |_, index| {
            let quarters: usize = (0..D)
                .map(|b| index[b] * if stream[b] < 0.0 { 3 } else { 1 })
                .sum();
            [1.0, 0.0, -1.0, 0.0][quarters % 4]
        })
        .close();
        let growth = kinetic_energy(&frozen(&carrier, &wave)) / kinetic_energy(&wave);
        let ratio = growth.sqrt() / advective_rate(&carrier);
        assert!((ratio - 1.0).abs() < 1e-14, "{ratio}");
    }
    check([4, 8], [0.7, -1.1]);
    check([4, 4, 8], [-0.7, 1.1, 0.3]);
}

/// The viscous decay rate is the largest quotient of dissipation and `u^2 V`.
#[test]
fn a_checkerboard_decays_at_the_viscous_rate() {
    let layout = Layout::new([4, 6, 4], [1.0, 2.0, 3.0], [Ends::Periodic; 3]).unwrap();
    let board = |_, index: [usize; 3]| [1.0, -1.0][index.iter().sum::<usize>() % 2];
    let velocity = reference::faces(&layout, board).close();
    let rate = energy_rates(&velocity, NU).dissipation / (2.0 * kinetic_energy(&velocity));
    assert!((rate / layout.viscous_rate(NU) - 1.0).abs() < 1e-14);
}

/// Viscosity times volume, over the squared spacing, is too small for an `f64`.
#[test]
fn dissipation_survives_a_tiny_volume_and_viscosity() {
    let layout = Layout::new([4; 3], [4e-100; 3], [Ends::Periodic; 3]).unwrap();
    let sheet = |a, index: [usize; 3]| if a == 1 && index[0] == 0 { 1e150 } else { 0.0 };
    let velocity = reference::faces(&layout, sheet).close();
    let mut force = zeros(&layout);
    add_viscosity(&velocity, 1e-230, &mut force).unwrap();
    let loss = -work(&force, &velocity, 1.0).unwrap();
    let rates = energy_rates(&velocity, 1e-230);
    for value in [loss, rates.dissipation] {
        assert!((value / 3.2e-29 - 1.0).abs() < 1e-14, "{value}");
    }
}

/// Every number here is a short binary fraction, so nothing rounds.
#[test]
fn couette_flow_is_exact() {
    fn check<const D: usize>() {
        let pairs = (0..D).flat_map(|a| (0..D).map(move |b| (a, b)));
        for (a, b) in pairs.filter(|(a, b)| a != b) {
            let along = |speed| from_fn(|c| if c == a { speed } else { 0.0 });
            let mut ends = [Ends::Periodic; D];
            ends[b] = walls(along(-1.0), along(3.0));
            let layout = Layout::new([4; D], [2.0; D], ends).unwrap();
            let profile = |c, x: [f64; D]| if c == a { 2.0 * x[b] - 1.0 } else { 0.0 };
            let velocity = Faces::sample(&layout, profile).unwrap().close();
            let mut force = zeros(&layout);
            add_viscosity(&velocity, 0.5, &mut force).unwrap();
            assert!(force.rows().flat_map(|(_, row)| row).all(|f| *f == 0.0));
            // A shear of two through the whole box.
            let power = 0.5 * 2.0 * 2.0 * 2.0_f64.powi(D as i32);
            let rates = energy_rates(&velocity, 0.5);
            assert_eq!((rates.dissipation, rates.wall_power), (power, power));
        }
    }
    check::<2>();
    check::<3>();
}

/// The faces of the side walls touch the lid at the corners, but do not move.
#[test]
fn a_lid_over_fluid_at_rest_spends_the_same_power_on_either_axis() {
    for lid in 0..2 {
        let mut ends = [walls([0.0; 2], [0.0; 2]); 2];
        ends[lid] = walls([0.0; 2], from_fn(|a| if a == lid { 0.0 } else { 1.0 }));
        let layout = Layout::new([4; 2], [4.0; 2], ends).unwrap();
        let rates = energy_rates(&zeros(&layout).close(), 1.0);
        // Three faces move under the lid, each half a cell away from it.
        assert_eq!(
            (rates.dissipation, rates.wall_power),
            (6.0, 6.0),
            "lid across axis {lid}"
        );
    }
}

/// Bits recorded from the kernel. Another order of the sums rounds differently
/// here, and the layers have to add up to the same on any number of threads.
#[test]
fn energy_rates_add_whole_rows_and_layers_in_order() {
    let ends = [
        Ends::Periodic,
        walls([0.3, 0.0, -0.7], [1.1, 0.0, 0.2]),
        walls([-0.4, 0.9, 0.0], [0.0; 3]),
    ];
    let layout = Layout::new([4, 5, 6], [1.0, 0.7, 1.9], ends).unwrap();
    let rates = energy_rates(&rough(&layout, &mut noise(7)), NU);
    let bits = [rates.dissipation, rates.wall_power].map(f64::to_bits);
    assert_eq!(bits, [0x4055_9bf6_b396_df1a, 0x402f_f6f2_70d6_1ce0]);
}

#[test]
fn the_energy_keeps_nan_and_the_advective_rate_does_not() {
    let layout = Layout::new([4, 5], [1.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut velocity = zeros(&layout).close();
    velocity.update(|faces| faces.rows_mut().nth(3).unwrap().1[2] = f64::NAN);
    assert!(kinetic_energy(&velocity).is_nan());
    assert_eq!(advective_rate(&velocity), 0.0);
}

#[test]
#[should_panic(expected = "index out of bounds")]
fn a_component_past_the_last_has_no_position() {
    let layout = Layout::new([3; 2], [1.0; 2], [Ends::Periodic; 2]).unwrap();
    layout.face_position(2, [0; 2]);
}

#[test]
fn quadratic_fields_are_exact_inside() {
    fn check<const D: usize>(cells: [usize; D], ends: Ends<D>) {
        let lengths = from_fn(|b| 1.0 + 0.3 * b as f64);
        let layout = Layout::new(cells, lengths, [ends; D]).unwrap();
        for b in 0..D {
            let bowl = Faces::sample(&layout, |_, x| 3.0 * x[b] * x[b]).unwrap();
            let bowl = bowl.close();
            let mut force = zeros(&layout);
            add_viscosity(&bowl, NU, &mut force).unwrap();
            for (a, index) in places(&layout) {
                // Neither the seam nor a wall is next to the face.
                let first = |c: usize| usize::from(c == a && walled(&layout, c));
                if (0..D).all(|c| index[c] > first(c) && index[c] + 1 < cells[c]) {
                    let error = force.get(a, index).unwrap() - 6.0 * NU;
                    let size = 3.0 * NU * (cells[b] * cells[b]) as f64;
                    assert!(error.abs() <= 16.0 * f64::EPSILON * size, "{error}");
                }
            }
        }
        let spread = Faces::sample(&layout, |a, x| x[a] * x[a]).unwrap().close();
        let mut flow = Cells::zeros(&layout).unwrap();
        divergence(&spread, &mut flow).unwrap();
        // No face holds more than the square of the length of its axis.
        let size: f64 = (0..D).map(|b| 2.0 * lengths[b] * cells[b] as f64).sum();
        for cell in indices(&layout).filter(|cell| (0..D).all(|b| cell[b] + 1 < cells[b])) {
            let expected: f64 = layout.cell_position(cell).iter().map(|x| 2.0 * x).sum();
            let error = flow.get(cell).unwrap() - expected;
            assert!(error.abs() <= 16.0 * f64::EPSILON * size, "{error}");
        }
    }
    check([7, 5], Ends::Periodic);
    check([5, 4, 7], Ends::Periodic);
    check([7, 5], walls([0.0; 2], [0.0; 2]));
    check([5, 4, 7], walls([0.0; 3], [0.0; 3]));
}

/// A smooth velocity without divergence in the unit box. With walls across the
/// second axis it meets them, and its shear is even there.
fn smooth<const D: usize>(bounded: bool, a: usize, x: [f64; D]) -> f64 {
    let wave = |b: usize| x.get(b).map_or(0.0, |x| TAU * x);
    match a {
        0 => {
            let mean = if bounded { 2.0 * x[1] - 1.0 } else { 0.4 };
            wave(0).sin() * wave(1).sin() * wave(2).cos() + mean
        }
        1 => wave(0).cos() * (wave(1).cos() - 1.0) * wave(2).cos(),
        _ => (wave(0) + 1.0).cos() * wave(1).sin() + 0.3,
    }
}

/// First and second derivatives at zero, of order eight.
fn derivatives(f: impl Fn(f64) -> f64) -> [f64; 2] {
    const D: f64 = 0.02;
    let first = [4.0 / 5.0, -1.0 / 5.0, 4.0 / 105.0, -1.0 / 280.0];
    let second = [8.0 / 5.0, -1.0 / 5.0, 8.0 / 315.0, -1.0 / 560.0];
    let mut sums = [0.0, -205.0 / 72.0 * f(0.0)];
    for k in 0..4 {
        let (up, down) = (f((k + 1) as f64 * D), f(-((k + 1) as f64) * D));
        sums[0] += first[k] * (up - down);
        sums[1] += second[k] * (up + down);
    }
    [sums[0] / D, sums[1] / (D * D)]
}

/// The largest errors of convection and viscosity on the smooth velocity.
fn errors<const D: usize>(bounded: bool, cells: [usize; D]) -> [f64; 2] {
    let mut ends = [Ends::Periodic; D];
    if bounded {
        let speeds = |along: f64| from_fn(|a| [along, 0.0, 0.3][a]);
        ends[1] = walls(speeds(-1.0), speeds(1.0));
    }
    let layout = Layout::new(cells, [1.0; D], ends).unwrap();
    let velocity = Faces::sample(&layout, |a, x| smooth(bounded, a, x)).unwrap();
    let velocity = velocity.close();
    let mut forces = [zeros(&layout), zeros(&layout)];
    add_convection(&velocity, &mut forces[0]).unwrap();
    add_viscosity(&velocity, 1.0, &mut forces[1]).unwrap();
    let mut worst = [0.0_f64; 2];
    for (a, index) in places(&layout) {
        let x = layout.face_position(a, index);
        let mut exact = [0.0; 2];
        for b in 0..D {
            let near = |d: f64| -> [f64; D] { from_fn(|c| if c == b { x[c] + d } else { x[c] }) };
            let u = |c: usize, d: f64| smooth(bounded, c, near(d));
            exact[0] -= derivatives(|d| u(a, d) * u(b, d))[0];
            exact[1] += derivatives(|d| u(a, d))[1];
        }
        for k in 0..2 {
            let error = forces[k].get(a, index).unwrap() - exact[k];
            worst[k] = worst[k].max(error.abs());
        }
    }
    worst
}

#[test]
fn convection_and_viscosity_converge_at_second_order() {
    fn check<const D: usize>(bounded: bool, coarse: [usize; D]) {
        // Errors in the largest norm; seen orders lie between 1.93 and 1.99.
        let [coarse, fine] = [1, 2].map(|k| errors(bounded, coarse.map(|n| k * n)));
        for k in 0..2 {
            let order = (coarse[k] / fine[k]).log2();
            assert!(
                (order - 2.0).abs() < 0.1,
                "{D}D, bounded {bounded}: {order}"
            );
        }
    }
    for bounded in [false, true] {
        check(bounded, [32, 40]);
        check(bounded, [16, 20, 12]);
    }
}

#[test]
fn every_layout_error_is_reachable() {
    const UNIT: [f64; 3] = [1.0; 3];
    const PERIODIC: [Ends<3>; 3] = [Ends::Periodic; 3];
    let refusal = |cells, lengths, ends| Layout::new(cells, lengths, ends).unwrap_err();

    for axis in 0..3 {
        let mut cells = [3; 3];
        cells[axis] = 2;
        let refused = refusal(cells, UNIT, PERIODIC);
        assert_eq!(refused, LayoutError::Cells { axis, cells: 2 });

        let along = |axis, length| from_fn(|b| if b == axis { length } else { 1.0 });
        for length in [0.0, -1.0, f64::NAN, f64::INFINITY] {
            let refused = refusal([3; 3], along(axis, length), PERIODIC);
            assert_eq!(refused, LayoutError::Length { axis });
        }
        // Subnormal, then too small and too large to square.
        for length in [1e-310, 1e-160, 1e160] {
            let refused = refusal([3; 3], along(axis, length), PERIODIC);
            assert_eq!(refused, LayoutError::Spacing { axis });
        }

        let still = [0.0; 3];
        let speed = |axis, speed| from_fn(|b| if b == axis { speed } else { 0.0 });
        let beside = (axis + 1) % 3;
        for bad in [
            walls(speed(axis, 1.0), still),
            walls(still, speed(axis, 1.0)),
            walls(speed(beside, f64::NAN), still),
            walls(still, speed(beside, f64::INFINITY)),
        ] {
            let mut ends = PERIODIC;
            ends[axis] = bad;
            assert_eq!(refusal([3; 3], UNIT, ends), LayoutError::Wall { axis });
        }
    }
    // Subnormal, zero and infinite.
    for length in [1e-103, 1e-120, 1e120] {
        assert_eq!(refusal([3; 3], [length; 3], PERIODIC), LayoutError::Volume);
    }
    // With its ghosts, one component of `[edge, 6, 6]` cells has `isize::MAX + 1` bytes.
    let edge = (1 << (usize::BITS - 10)) - 2;
    let wraps = 1 << (usize::BITS - 2);
    for cells in [[edge, 6, 6], [wraps; 3], [usize::MAX, 3, 3]] {
        assert_eq!(refusal(cells, UNIT, PERIODIC), LayoutError::Size);
    }

    // The largest layout passes, and only its memory is refused.
    let large = Layout::new([edge - 1, 6, 6], UNIT, PERIODIC).unwrap();
    if cfg!(target_pointer_width = "64") {
        assert!(Faces::zeros(&large).is_err() && Cells::zeros(&large).is_err());
    }
}

/// The inverse squares of the spacing add up to more than `f64::MAX` here.
#[test]
fn viscous_rate_overflows_only_if_the_rate_does() {
    let lengths = [4e-154, 4e-154, 16.0];
    let layout = Layout::new([4; 3], lengths, [Ends::Periodic; 3]).unwrap();
    let rate = layout.viscous_rate(1e-306);
    assert!((rate - 800.0).abs() < 1e-12 * 800.0, "{rate}");
    assert_eq!(layout.viscous_rate(0.0), 0.0);
}

/// A swirl on a uniform stream, along sides whose inverse `f64` rounds.
#[test]
fn a_swirl_has_no_divergence_in_a_sum() {
    let layout = Layout::new([4, 4], [40.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut noise = noise(7);
    let corners: [[f64; 4]; 4] = from_fn(|_| from_fn(|_| (4.0 * noise()).round()));
    let corner = |x: usize, y: usize| corners[x % 4][y % 4];
    let swirl = |a, [x, y]: [usize; 2]| {
        if a == 0 {
            1.0 + 0.25 * (corner(x, y + 1) - corner(x, y))
        } else {
            0.25 * (corner(x, y) - corner(x + 1, y))
        }
    };
    let swirl = reference::faces(&layout, swirl).close();
    assert!(kinetic_energy(&swirl) > 0.5 * 1600.0);
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(&[swirl.clone(), swirl], &mut out).unwrap();
    assert_eq!(out.values(), [0.0; 16]);
}

/// Three changes in each cell whose quotients by the spacing cancel, but not once `f64` has
/// rounded those, or the inverse of the spacing.
#[test]
fn strong_changes_that_cancel_leave_a_weak_divergence() {
    let huge = 2.0_f64.powi(140);
    for (spacing, changes) in [
        ([10.0; 3], [1.0, 2.0, -3.0]),
        ([49.0, 10.0, 10.0], [49.0, 20.0, -30.0]),
    ] {
        let layout = Layout::new([4; 3], spacing.map(|h| 4.0 * h), [Ends::Periodic; 3]).unwrap();
        let strong = |a: usize, index: [usize; 3]| {
            let sign = [1.0, -1.0][index.iter().sum::<usize>() % 2];
            changes[a] * huge * sign
        };
        let strong = reference::faces(&layout, strong).close();
        let weak = rough(&layout, &mut noise(3));
        let [mut alone, mut both] = [(); 2].map(|()| cells(&layout, || f64::NAN));
        divergence(&weak, &mut alone).unwrap();
        divergence_of_sum(&[strong, weak], &mut both).unwrap();
        for (both, alone) in both.values().iter().zip(alone.values()) {
            assert!((both - alone).abs() < 1e-10, "{both:e} {alone:e}");
        }
    }
}

/// The sides of a cell differ by a factor whose square `f64` does not hold.
#[test]
fn a_sum_has_a_divergence_in_cells_of_any_shape() {
    for powers in [[-300, -300, 300], [300, 300, -300], [-500, 0, 500]] {
        let spacing = powers.map(|power| 1.7 * 2.0_f64.powi(power));
        let layout = Layout::new([4; 3], spacing.map(|h| 4.0 * h), [Ends::Periodic; 3]).unwrap();
        let mut out = cells(&layout, || f64::NAN);
        divergence_of_sum(&[zeros(&layout).close()], &mut out).unwrap();
        assert_eq!(out.values(), [0.0; 64]);
        let velocity = rough(&layout, &mut noise(9));
        divergence_of_sum(from_ref(&velocity), &mut out).unwrap();
        for (cell, value) in indices(&layout).zip(out.values()) {
            assert!(reference::divergence(velocity.faces(), cell).agrees(*value));
        }
        // Along the longest side alone, where the change is least.
        let along = (0..3).max_by_key(|&a| powers[a]).unwrap();
        let one = |a, index| {
            if a == along && index == [0; 3] {
                1.0
            } else {
                0.0
            }
        };
        divergence_of_sum(&[reference::faces(&layout, one).close()], &mut out).unwrap();
        let most = out.values().iter().fold(0.0, |most: f64, d| most.max(*d));
        assert!((most * spacing[along] - 1.0).abs() < 1e-15, "{most:e}");
    }
}

/// A uniform velocity added last cannot push a unit divergence out of the accumulator.
#[test]
fn a_uniform_part_does_not_hide_a_weak_divergence() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let (a, b, c) = (2.0_f64.powi(180), 2.0_f64.powi(120), 2.0_f64.powi(60));
    let first = reference::faces(&layout, |axis, index| match (axis, index) {
        (0, [1, 0]) => a,
        (0, [0, 0]) => -b,
        (1, [0, 1]) => -a,
        (1, [0, 0]) => b,
        _ => 0.0,
    })
    .close();
    let second = reference::faces(&layout, |axis, index| match (axis, index) {
        (0, [1, 0]) => c,
        (0, [0, 0]) => -1.0,
        (1, [0, 1]) => -c,
        _ => 0.0,
    })
    .close();
    let uniform = reference::faces(&layout, |axis, _| match axis {
        0 => 2.0_f64.powi(240),
        _ => 0.0,
    })
    .close();
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(&[first, second, uniform], &mut out).unwrap();
    assert_eq!(out.get([0, 0]), Some(1.0));
}

/// Cancelled leading parts in `divergence_of_sum` do not crowd out a later unit divergence.
#[test]
fn cancelled_leading_parts_do_not_hide_a_weak_divergence() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let terms = [
        2.0_f64.powi(211),
        2.0_f64.powi(158),
        2.0_f64.powi(158),
        2.0_f64.powi(158),
        -2.0_f64.powi(211),
        -3.0 * 2.0_f64.powi(158),
        2.0_f64.powi(106),
        2.0_f64.powi(53),
        1.0,
        -2.0_f64.powi(106),
        -2.0_f64.powi(53),
    ];
    let parts: Vec<_> = terms
        .into_iter()
        .map(|term| {
            reference::faces(&layout, |axis, index| match (axis, index) {
                (0, [1, 0]) => term,
                _ => 0.0,
            })
            .close()
        })
        .collect();
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(&parts, &mut out).unwrap();
    assert_eq!(out.get([0, 0]), Some(1.0));
}

/// A two-term face difference that cancels an existing large component preserves a unit
/// divergence instead of truncating between the two terms.
#[test]
fn two_term_face_difference_cancels_before_truncating() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let one_x = |val: f64| {
        reference::faces(&layout, |axis, index| match (axis, index) {
            (0, [1, 0]) => val,
            _ => 0.0,
        })
        .close()
    };
    let cancelling = reference::faces(&layout, |axis, index| match (axis, index) {
        (0, [1, 0]) => 2.0_f64.powi(240),
        (0, [0, 0]) => 2.0_f64.powi(180),
        _ => 0.0,
    })
    .close();
    let parts = [
        one_x(2.0_f64.powi(180)),
        one_x(2.0_f64.powi(120)),
        one_x(2.0_f64.powi(60)),
        one_x(1.0),
        cancelling,
        one_x(-2.0_f64.powi(240)),
        one_x(-2.0_f64.powi(120)),
        one_x(-2.0_f64.powi(60)),
    ];
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(&parts, &mut out).unwrap();
    assert_eq!(out.get([0, 0]), Some(1.0));
}

/// Opposing multi-term changes on two axes cancel completely without truncating a fifth
/// intermediate area-weighted component, leaving a weak third-axis divergence intact.
#[test]
fn opposing_multi_term_axes_cancel_leaving_weak_third_axis_divergence() {
    let h = 1.7;
    let layout = Layout::new([4; 3], [4.0 * h; 3], [Ends::Periodic; 3]).unwrap();
    let big = h * 2.0_f64.powi(211);
    let mid = h * 2.0_f64.powi(111);
    let balanced = reference::faces(&layout, |axis, index| match (axis, index) {
        (0, [1, 0, 0]) => big,
        (0, [0, 0, 0]) => -mid,
        (1, [0, 1, 0]) => -big,
        (1, [0, 0, 0]) => mid,
        _ => 0.0,
    })
    .close();
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(from_ref(&balanced), &mut out).unwrap();
    assert_eq!(out.get([0, 0, 0]), Some(0.0));

    let weak_z = reference::faces(&layout, |axis, index| match (axis, index) {
        (2, [0, 0, 1]) => h,
        _ => 0.0,
    })
    .close();
    divergence_of_sum(&[balanced, weak_z], &mut out).unwrap();
    assert_eq!(out.get([0, 0, 0]), Some(1.0));
}

/// Alternating checkerboard divergence-free fields across multiple scales cancel cleanly
/// without truncating a weak unit divergence on the same axis.
#[test]
fn checkerboard_zero_divergence_parts_leave_weak_divergence_intact() {
    let layout = Layout::new([4, 4], [4.0; 2], [Ends::Periodic; 2]).unwrap();
    let checker = |even: f64, odd: f64| {
        reference::faces(&layout, |axis, [x, y]| {
            let val = if (x + y) % 2 == 0 { even } else { odd };
            if axis == 0 { val } else { -val }
        })
        .close()
    };
    let first = checker(-2.0_f64.powi(180), 2.0_f64.powi(240));
    let second = checker(-2.0_f64.powi(60), 2.0_f64.powi(120));
    let weak = reference::faces(&layout, |axis, [x, y]| {
        if axis == 0 && (x + y) % 2 == 1 {
            1.0
        } else {
            0.0
        }
    })
    .close();
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(&[first, second, weak], &mut out).unwrap();
    for (cell, value) in indices(&layout).zip(out.values()) {
        let expected = if (cell[0] + cell[1]) % 2 == 0 {
            1.0
        } else {
            -1.0
        };
        assert_eq!(*value, expected, "at {cell:?}");
    }
}

/// A non-power-of-two 3D spacing (h = 1.3) keeps its exact quotient 1.0 through the
/// compensated two-part volume division.
#[test]
fn divergence_of_sum_retains_exact_quotient_for_decimal_spacing() {
    let h = 1.3;
    let layout = Layout::new([4; 3], [4.0 * h; 3], [Ends::Periodic; 3]).unwrap();
    let single = reference::faces(&layout, |axis, index| match (axis, index) {
        (0, [1, 0, 0]) => h,
        _ => 0.0,
    })
    .close();
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(from_ref(&single), &mut out).unwrap();
    assert_eq!(out.get([0, 0, 0]), Some(1.0));
}

/// A 2D non-power-of-two spacing `[1.01, 1.09]` stays within one ulp of `0.99 / 1.01`
/// for a single x-face jump, verifying compensated two-part volume division in 2D.
#[test]
fn divergence_of_sum_retains_2d_decimal_spacing_within_one_ulp() {
    let spacing = [1.01, 1.09];
    let layout = Layout::new([4, 4], spacing.map(|h| 4.0 * h), [Ends::Periodic; 2]).unwrap();
    let single = reference::faces(&layout, |axis, index| match (axis, index) {
        (0, [1, 0]) => 0.99,
        _ => 0.0,
    })
    .close();
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(from_ref(&single), &mut out).unwrap();
    let got = out.get([0, 0]).unwrap();
    let exact = 0.99_f64 / 1.01_f64;
    let ulps = (got.to_bits() as i64 - exact.to_bits() as i64).abs();
    assert!(ulps <= 1, "got {got:.17e}, exact {exact:.17e}, ulps {ulps}");
}

/// An empty parts slice writes exact zeros, and a layout mismatch after a valid first part
/// fails closed without touching the output buffer.
#[test]
fn divergence_of_sum_handles_empty_parts_and_late_layout_mismatch() {
    let layout = Layout::new([4, 4], [4.0; 2], [Ends::Periodic; 2]).unwrap();
    let other = Layout::new([4, 5], [4.0, 5.0], [Ends::Periodic; 2]).unwrap();
    let mut out = cells(&layout, || f64::NAN);
    divergence_of_sum(&[], &mut out).unwrap();
    assert_eq!(out.values(), [0.0; 16]);

    let first = rough(&layout, &mut noise(13));
    let second = rough(&other, &mut noise(17));
    let mut sentinel = cells(&layout, || 42.5);
    assert_eq!(
        divergence_of_sum(&[first, second], &mut sentinel),
        Err(LayoutMismatch)
    );
    assert_eq!(sentinel.values(), [42.5; 16]);
}

/// Scaling by a span keeps work representable even when the instantaneous power underflows.
#[test]
fn work_scales_by_span_before_power_can_underflow() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let force = Faces::sample(&layout, |axis, _| if axis == 0 { 1e-200 } else { 0.0 }).unwrap();
    let velocity = Faces::sample(&layout, |axis, _| if axis == 0 { 1e-200 } else { 0.0 })
        .unwrap()
        .close();
    let span = 1e200;
    let total = work(&force, &velocity, span).unwrap();
    assert!((total - 9e-200).abs() <= 1e-214, "{total:e}");
    let double = work(&force, &velocity, 2.0 * span).unwrap();
    assert!((double - 18e-200).abs() <= 1e-214, "{double:e}");
}

#[test]
fn mismatched_fields_are_refused_and_left_alone() {
    let ends = [Ends::Periodic, walls([1.0, 0.0], [0.0; 2])];
    let layout = Layout::new([4, 5], [1.0, 2.0], ends).unwrap();
    let mut noise = noise(1);
    let velocity = rough(&layout, &mut noise);
    let pressure = cells(&layout, &mut noise);
    let drag = Drag::sample(&layout, |_, _| 1.0, |_, _| 0.0).unwrap();
    let faster = [Ends::Periodic, walls([2.0, 0.0], [0.0; 2])];
    for (n, lengths, ends) in [
        ([5, 4], [1.0, 2.0], ends),
        ([4, 5], [1.0, 2.5], ends),
        ([4, 5], [1.0, 2.0], [Ends::Periodic; 2]),
        ([4, 5], [1.0, 2.0], faster),
    ] {
        let other = Layout::new(n, lengths, ends).unwrap();
        let mut scalar = cells(&other, &mut noise);
        let mut faces = rough(&other, &mut noise).faces().clone();
        let before = format!("{scalar:?} {faces:?}");
        for result in [
            divergence(&velocity, &mut scalar),
            divergence_of_sum(from_ref(&velocity), &mut scalar),
            subtract_gradient(&pressure, &mut faces),
            add_convection(&velocity, &mut faces),
            add_viscosity(&velocity, NU, &mut faces),
            work(&faces, &velocity, 1.0).map(|_| ()),
            add_drag(&velocity, &drag, &mut faces),
        ] {
            assert_eq!(result, Err(LayoutMismatch));
        }
        let foreign = Drag::sample(&other, |_, _| 1.0, |_, _| 0.0).unwrap();
        let mut own = velocity.faces().clone();
        assert_eq!(add_drag(&velocity, &foreign, &mut own), Err(LayoutMismatch));
        assert_eq!(drag_force(&velocity, &foreign), Err(LayoutMismatch));
        assert_eq!(drag_work(&velocity, &foreign, 1.0), Err(LayoutMismatch));
        assert_eq!(
            drag_power_in(&velocity, &foreign, 0..0).unwrap_err(),
            LayoutMismatch
        );
        assert_eq!(highest_drag(&velocity, &foreign), Err(LayoutMismatch));
        let mixed = Drag::highest_rate(&[drag.clone(), foreign]);
        assert_eq!(mixed, Err(DragError::Layout(LayoutMismatch)));
        assert_eq!(format!("{scalar:?} {faces:?}"), before);
    }
}

#[test]
fn free_slip_and_mixed_walls_obey_energy_enstrophy_and_zero_shear_identities() {
    fn check<const D: usize>(cells: [usize; D], lengths: [f64; D], ends: [Ends<D>; D], seed: u64) {
        let layout = Layout::new(cells, lengths, ends).unwrap();
        let mut rng = noise(seed);
        let velocity = rough(&layout, &mut rng);

        // Discrete viscous energy identity: work(viscosity, u, 1) == wall_power - dissipation.
        let mut visc = zeros(&layout);
        add_viscosity(&velocity, NU, &mut visc).unwrap();
        let power = work(&visc, &velocity, 1.0).unwrap();
        let rates = energy_rates(&velocity, NU);
        let scale = rates.dissipation.abs() + rates.wall_power.abs() + 1.0;
        assert!(
            ((rates.wall_power - rates.dissipation) - power).abs() < 1e-12 * scale,
            "energy mismatch: rates={rates:?} power={power}"
        );

        // Discrete enstrophy identity: dissipation == nu * (2 * enstrophy + sum V div^2).
        let mut div = Cells::zeros(&layout).unwrap();
        divergence(&velocity, &mut div).unwrap();
        let div_sq: f64 = div.values().iter().map(|d| d * d).sum::<f64>() * layout.cell_volume();
        let from_enstrophy = NU * (2.0 * enstrophy(&velocity) + div_sq);
        assert!(
            (rates.dissipation - from_enstrophy).abs() < 1e-11 * scale,
            "enstrophy mismatch: diss={} from_enstrophy={from_enstrophy}",
            rates.dissipation
        );

        // Free-slip walls have zero shear stress; no-slip walls have exact wall power.
        let mut shear_power = 0.0;
        for (axis, end) in ends.into_iter().enumerate() {
            let Some([lower, upper]) = end.boundaries() else {
                assert_eq!(wall_shear_rate(&velocity, axis, Wall::Lower), None);
                continue;
            };
            let area: f64 = (0..D).filter(|&b| b != axis).map(|b| lengths[b]).product();
            for (wall, bound) in [(Wall::Lower, lower), (Wall::Upper, upper)] {
                let shear = wall_shear_rate(&velocity, axis, wall).unwrap();
                match bound {
                    Boundary::FreeSlip => assert_eq!(shear, [0.0; D]),
                    Boundary::NoSlip(w) => {
                        let dot: f64 = shear.iter().zip(w).map(|(s, w)| s * w).sum();
                        shear_power += NU * area * dot;
                    }
                }
            }
        }
        assert!(
            (rates.wall_power - shear_power).abs() < 1e-11 * scale,
            "wall power mismatch: {} vs {shear_power}",
            rates.wall_power
        );
    }

    let free2 = Ends::Mixed {
        lower: Boundary::FreeSlip,
        upper: Boundary::FreeSlip,
    };
    let half2 = Ends::Mixed {
        lower: Boundary::NoSlip([1.5, 0.0]),
        upper: Boundary::FreeSlip,
    };
    check([6, 5], [2.0, 1.0], [Ends::Periodic, free2], 101);
    check([6, 5], [2.0, 1.0], [Ends::Periodic, half2], 102);
    check([5, 6], [1.5, 1.0], [free2, half2], 103);

    let free3 = Ends::Mixed {
        lower: Boundary::FreeSlip,
        upper: Boundary::FreeSlip,
    };
    let half3 = Ends::Mixed {
        lower: Boundary::NoSlip([1.2, 0.0, -0.7]),
        upper: Boundary::FreeSlip,
    };
    check(
        [4, 5, 6],
        [1.0, 1.5, 2.0],
        [Ends::Periodic, half3, Ends::Periodic],
        201,
    );
    check([4, 5, 4], [1.0, 1.2, 1.4], [free3, half3, free3], 202);

    // Layout validation still refuses leaking or non-finite NoSlip inside Ends::Mixed.
    let bad_normal = Ends::Mixed {
        lower: Boundary::NoSlip([0.0, 0.5]),
        upper: Boundary::FreeSlip,
    };
    assert_eq!(
        Layout::new([4, 4], [1.0, 1.0], [Ends::Periodic, bad_normal]),
        Err(LayoutError::Wall { axis: 1 })
    );
    let bad_nan = Ends::Mixed {
        lower: Boundary::FreeSlip,
        upper: Boundary::NoSlip([f64::NAN, 0.0]),
    };
    assert_eq!(
        Layout::new([4, 4], [1.0, 1.0], [Ends::Periodic, bad_nan]),
        Err(LayoutError::Wall { axis: 1 })
    );
}

#[test]
fn energy_rates_sum_weighted_total_handles_subnormal_and_max_boundaries() {
    use core::num::NonZeroU32;
    let six = NonZeroU32::new(6).unwrap();

    let layout = Layout::new([4, 4], [4.0, 4.0], [Ends::Periodic; 2]).unwrap();
    let velocity = Faces::sample(&layout, |axis, [_, y]| {
        if axis != 0 {
            0.0
        } else if (y.floor() as usize).is_multiple_of(2) {
            1.0
        } else {
            -1.0
        }
    })
    .unwrap()
    .close();
    let base = navier_core::staggered::energy_rates_in(&velocity, 0.001_116_071_428_571_428_7, 0);
    let mut stage = navier_core::staggered::EnergyRatesSum::ZERO;
    for _ in 0..4 {
        stage += base;
    }
    let rates = navier_core::staggered::EnergyRatesSum::weighted_total(
        [stage, stage, stage],
        [1, 1, 4],
        f64::from_bits(7),
        six,
    );
    assert_eq!(rates.dissipation.to_bits(), 1);
}

#[test]
fn add_buoyancy_work_in_handles_empty_ranges_zero_and_negative_work_with_infinite_weight() {
    use navier_core::staggered::{ExactSum, Scalar, Side, add_buoyancy_work_in};

    let layout = Layout::new([4, 4], [4.0, 4.0], [Ends::Periodic; 2]).unwrap();
    let mut scalar = Scalar::zeros(&layout, |_, _| Side::Insulated).unwrap();
    scalar
        .set(&Cells::sample(&layout, |_| 1.0).unwrap())
        .unwrap();
    let neg_vel = Faces::sample(&layout, |axis, _| if axis == 0 { -1.0 } else { 0.0 })
        .unwrap()
        .close();
    let zero_vel = Faces::zeros(&layout).unwrap().close();

    // Empty layer range leaves an existing finite accumulator completely untouched.
    let mut dst = ExactSum::ZERO;
    dst.add(42.0);
    add_buoyancy_work_in(
        &scalar,
        &neg_vel,
        [1.0, 0.0],
        0.0,
        f64::INFINITY,
        0..0,
        &mut dst,
    )
    .unwrap();
    assert_eq!(dst.total(), 42.0);

    // Positive scalar + negative velocity + positive buoyancy + +inf weight -> -inf.
    let mut neg_dst = ExactSum::ZERO;
    add_buoyancy_work_in(
        &scalar,
        &neg_vel,
        [1.0, 0.0],
        0.0,
        f64::INFINITY,
        0..4,
        &mut neg_dst,
    )
    .unwrap();
    assert_eq!(neg_dst.total(), f64::NEG_INFINITY);

    // Zero work with +inf weight -> NaN (0 * inf).
    let mut zero_dst = ExactSum::ZERO;
    add_buoyancy_work_in(
        &scalar,
        &zero_vel,
        [1.0, 0.0],
        0.0,
        f64::INFINITY,
        0..4,
        &mut zero_dst,
    )
    .unwrap();
    assert!(zero_dst.total().is_nan());

    // Walled axis with c < neutral and positive velocity -> negative work * +inf -> -inf.
    let walled = Layout::new(
        [4, 4],
        [4.0, 4.0],
        [
            Ends::Periodic,
            Ends::Walls {
                lower: [0.0; 2],
                upper: [0.0; 2],
            },
        ],
    )
    .unwrap();
    let mut w_scalar = Scalar::zeros(&walled, |_, _| Side::Insulated).unwrap();
    w_scalar
        .set(&Cells::sample(&walled, |_| 9.0).unwrap())
        .unwrap();
    let w_vel = Faces::sample(&walled, |axis, _| if axis == 1 { 1.0 } else { 0.0 })
        .unwrap()
        .close();
    let mut w_dst = ExactSum::ZERO;
    add_buoyancy_work_in(
        &w_scalar,
        &w_vel,
        [0.0, 1.0],
        10.0,
        f64::INFINITY,
        0..4,
        &mut w_dst,
    )
    .unwrap();
    assert_eq!(w_dst.total(), f64::NEG_INFINITY);
}

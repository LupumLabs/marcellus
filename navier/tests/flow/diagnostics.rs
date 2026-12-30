use std::f64::consts::{PI, TAU};

use navier::flow::{
    Cells, Ends, Layout, Velocity, Wall,
    diagnostics::{SpectrumError, enstrophy, q_criterion, shells, spectrum, vorticity, vorticity3},
    initial::{abc, couette, poiseuille, taylor_green},
};
use proptest::{array::uniform, prelude::*};

use super::*;

/// How many units of rounding two evaluations of one integral may lie apart.
/// Over 100,000 random flows they reached 16.
const SUMMED: f64 = 64.0;

/// Equal up to a number of units of rounding. The allowances below are at least
/// twice what these cases reach, unless a comment derives them.
#[track_caller]
fn near(value: f64, wanted: f64, roundings: f64) {
    let error = (value / wanted - 1.0).abs();
    assert!(error <= roundings * f64::EPSILON, "{value} is not {wanted}");
}

/// The cell in place `at` of a field.
fn index<const D: usize>(cells: [usize; D], mut at: usize) -> [usize; D] {
    let mut index = [0; D];
    for b in (0..D).rev() {
        index[b] = at % cells[b];
        at /= cells[b];
    }
    index
}

/// The differences from `exact(position)` at the cell centres.
fn off<const D: usize>(field: &Cells<D>, exact: impl Fn([f64; D]) -> f64) -> Vec<f64> {
    let (layout, cells) = (field.layout(), field.layout().cells());
    let values = field.values().iter().enumerate();
    let position = |at| layout.cell_position(index(cells, at));
    values.map(|(at, u)| u - exact(position(at))).collect()
}

/// What a difference over `h` makes of the derivative of a wave of length `2 pi`,
/// and an average over `h` of the wave.
fn factors(n: usize) -> [f64; 2] {
    let half = PI / n as f64;
    [half.sin() / half, half.cos()]
}

fn vortex(n: usize, nu: Viscosity) -> Flow<2> {
    let domain = Domain::periodic([TAU; 2]).unwrap();
    Flow::new(domain, [n; 2], nu, taylor_green([0.0; 2], nu, 0.0)).unwrap()
}

#[test]
fn taylor_green_vortices_have_their_exact_discrete_values() {
    let nu = viscosity(0.3);
    for n in [3, 8, 9, 32] {
        let flow = vortex(n, nu);
        let [slope, mean] = factors(n);
        near(flow.kinetic_energy(), PI * PI, 16.0);
        let squares = 2.0 * (PI * slope).powi(2);
        near(enstrophy(flow.velocity()), squares, 32.0);
        near(flow.dissipation(), 0.6 * squares, 32.0);
        assert_eq!(flow.wall_power(), 0.0);

        let peak = 2.0 * slope * mean * mean;
        let field = vorticity(flow.velocity()).unwrap();
        let off = largest(off(&field, |[x, y]| peak * x.sin() * y.sin()));
        // A difference turns rounding in the velocity into `1 / h` as much.
        assert!(off < 4.0 * n as f64 * f64::EPSILON, "{n}: {off:e}");
    }
}

#[test]
fn vorticity_converges_at_second_order() {
    let errors = [16, 32, 64].map(|n| {
        let field = vorticity(vortex(n, Viscosity::ZERO).velocity()).unwrap();
        let off = off(&field, |[x, y]| 2.0 * x.sin() * y.sin());
        root_mean_square(off.into_iter())
    });
    for pair in errors.windows(2) {
        let order = (pair[0] / pair[1]).log2();
        assert!((1.95..2.05).contains(&order), "{errors:?}");
    }
}

/// The vortices of the plane, stacked along each axis in turn.
#[test]
fn q_of_a_vortex_array_has_its_exact_discrete_value() {
    for n in [3, 8, 9] {
        let [slope, _] = factors(n);
        let doubled = (TAU / n as f64).cos();
        for up in 0..3 {
            let plane = taylor_green([0.0; 2], Viscosity::ZERO, 0.0);
            let [a, b] = [(up + 1) % 3, (up + 2) % 3];
            let stacked = |axis: usize, x: [f64; 3]| match (axis + 3 - a) % 3 {
                2 => 0.0,
                along => plane(along, [x[a], x[b]]),
            };
            let domain = Domain::periodic([TAU; 3]).unwrap();
            let mut cells = [n; 3];
            cells[up] = 4;
            let flow = Flow::new(domain, cells, Viscosity::ZERO, stacked).unwrap();
            let field = q_criterion(flow.velocity()).unwrap();
            // Strain at the centre, and `sin²` averaged over the edges around it.
            let off = largest(off(&field, |x| {
                let [strain, turn] = [
                    [a, b].map(|c| x[c].cos().powi(2)),
                    [a, b].map(|c| 0.5 * (1.0 - doubled * (2.0 * x[c]).cos())),
                ];
                slope * slope * (turn[0] * turn[1] - strain[0] * strain[1])
            }));
            assert!(off < 4.0 * n as f64 * f64::EPSILON, "{n}: {off:e}");
        }
    }
}

/// `curl u = u`, which differences and averages shorten by `sin h / h`.
#[test]
fn vorticity_of_the_abc_flow_is_parallel_to_its_velocity() {
    let amplitudes = [1.0, 0.7, 0.4];
    let domain = Domain::periodic([TAU; 3]).unwrap();
    for n in [3, 8, 9, 16] {
        let flow = Flow::new(domain, [n; 3], Viscosity::ZERO, abc(amplitudes)).unwrap();
        let [slope, mean] = factors(n);
        for (a, field) in vorticity3(flow.velocity()).unwrap().iter().enumerate() {
            let off = largest(off(field, |x| slope * mean * abc(amplitudes)(a, x)));
            assert!(off < 4.0 * n as f64 * f64::EPSILON, "{n}: {off:e}");
        }
        let energy = 0.5 * TAU.powi(3) * amplitudes.map(|a| a * a).iter().sum::<f64>();
        // The sum has three rows for each of n² lines, and may round at each.
        let rows = 32.0 + (3 * n * n) as f64;
        near(enstrophy(flow.velocity()), slope * slope * energy, rows);
        let shells = spectrum(flow.velocity()).unwrap().energy;
        near(shells[1], energy, 32.0);
        let others = shells.iter().enumerate().filter(|(k, _)| *k != 1);
        let rest: f64 = others.map(|(_, energy)| energy).sum();
        assert!(rest < f64::EPSILON * energy, "{rest:e}");
    }
}

#[test]
fn couette_flow_has_the_same_shear_at_both_walls() {
    let (height, wall, nu) = (0.7, speed(-1.3), viscosity(0.02));
    let domain = Domain::couette([3.0, height, 1.1], wall).unwrap();
    let flow = Flow::new(domain, [4, 11, 3], nu, couette(length(height), wall)).unwrap();
    let rate = wall.get() / height;
    for (side, sign) in [(Wall::Lower, -1.0), (Wall::Upper, 1.0)] {
        let [along, across, aside] = flow.wall_shear(1, side).unwrap();
        near(along, sign * nu.get() * rate, 32.0);
        assert_eq!([across, aside], [0.0; 2]);
        let reynolds = (rate.abs() / nu.get()).sqrt() * 0.5 * height;
        near(flow.friction_reynolds(1, side).unwrap(), reynolds, 32.0);
    }
    let volume = 3.0 * height * 1.1;
    near(flow.dissipation(), nu.get() * rate * rate * volume, 32.0);
    near(flow.wall_power(), nu.get() * rate * rate * volume, 32.0);
    near(enstrophy(flow.velocity()), 0.5 * rate * rate * volume, 32.0);
    // A shear turns as fast as it strains.
    let q = q_criterion(flow.velocity()).unwrap();
    assert!(largest(q.values().iter().copied()) < 32.0 * f64::EPSILON * rate * rate);

    for axis in [0, 2, 3] {
        assert_eq!(flow.wall_shear(axis, Wall::Upper), None);
        assert_eq!(flow.friction_reynolds(axis, Wall::Upper), None);
    }
    let ideal = Flow::new(
        domain,
        [4; 3],
        Viscosity::ZERO,
        couette(length(height), wall),
    )
    .unwrap();
    assert_eq!(ideal.wall_shear(1, Wall::Upper), Some([0.0; 3]));
    assert_eq!(ideal.friction_reynolds(1, Wall::Upper), None);
}

/// The profile that `poiseuille` documents as steady on the grid.
#[test]
fn a_steady_channel_balances_its_force_with_the_stress_at_its_walls() {
    let (height, force, nu) = (2.0, 0.3, viscosity(0.05));
    for n in [6, 13] {
        let shift = force * (height / n as f64).powi(2) / (8.0 * nu.get());
        let steady = |axis, x: [f64; 2]| {
            poiseuille(length(height), force, nu)(axis, x) + if axis == 0 { shift } else { 0.0 }
        };
        let domain = Domain::channel([1.5, height]).unwrap();
        let flow = Flow::new(domain, [4, n], nu, steady).unwrap();
        for wall in [Wall::Lower, Wall::Upper] {
            let [along, _] = flow.wall_shear(1, wall).unwrap();
            // Each wall holds half the fluid back.
            near(along, -0.5 * force * height, 32.0);
            let reynolds = (0.5 * force * height).sqrt() / nu.get();
            near(flow.friction_reynolds(1, wall).unwrap(), reynolds, 32.0);
        }
        assert_eq!(flow.wall_power(), 0.0);
    }
}

#[test]
fn a_wall_that_brakes_a_stream_takes_power_from_it() {
    let domain = Domain::couette([3.0, 1.0], speed(0.5)).unwrap();
    let stream = |axis: usize, _: [f64; 2]| if axis == 0 { 1.0 } else { 0.0 };
    let flow = Flow::new(domain, [4, 8], viscosity(0.1), stream).unwrap();
    // Jumps of 1 and 1/2 over half a cell of 1/16, along 3 m of wall.
    near(flow.wall_shear(1, Wall::Lower).unwrap()[0], -1.6, 8.0);
    near(flow.wall_shear(1, Wall::Upper).unwrap()[0], -0.8, 8.0);
    near(flow.wall_power(), -0.8 * 0.5 * 3.0, 8.0);
    near(flow.dissipation(), 0.1 * 16.0 * 3.0 * 1.25, 8.0);
}

/// Across the last axis, and along both of the others.
#[test]
fn friction_takes_the_length_of_an_oblique_stress() {
    let walls = Ends::Walls {
        lower: [0.0; 3],
        upper: [3.0, -4.0, 0.0],
    };
    let ends = [Ends::Periodic, Ends::Periodic, walls];
    let domain = Domain::new([1.0, 2.0, 0.5], ends).unwrap();
    let flow = Flow::at_rest(domain, [3, 3, 4], viscosity(0.2)).unwrap();
    let [x, y, z] = flow.wall_shear(2, Wall::Upper).unwrap();
    near(x, 0.2 * 3.0 * 16.0, 8.0);
    near(y, 0.2 * -4.0 * 16.0, 8.0);
    assert_eq!(z, 0.0);
    // `sqrt(16) 0.25 / 0.2`.
    near(flow.friction_reynolds(2, Wall::Upper).unwrap(), 5.0, 8.0);
    assert_eq!(flow.friction_reynolds(2, Wall::Lower), Some(0.0));
}

/// The stress underflows in the first flow. In the second, viscosity over the
/// spacing does, but neither the stress nor its power does.
#[test]
fn friction_survives_a_tiny_viscosity() {
    let friction = |height: f64, slide: f64| {
        let wall = speed(slide);
        let domain = Domain::couette([height; 2], wall).unwrap();
        let nu = viscosity(1e-306);
        let flow = Flow::new(domain, [4; 2], nu, couette(length(height), wall)).unwrap();
        let reynolds = flow.friction_reynolds(1, Wall::Upper).unwrap();
        (flow, reynolds)
    };
    let (_, reynolds) = friction(1.0, 1e-20);
    near(reynolds, 0.5 * 1e143, 32.0);
    let (flow, reynolds) = friction(1e20, 1e100);
    near(reynolds, 0.5e20 * 1e193, 32.0);
    near(flow.wall_shear(1, Wall::Upper).unwrap()[0], 1e-226, 32.0);
    near(flow.wall_power(), 1e-106, 32.0);
    near(flow.dissipation(), 1e-106, 32.0);
}

fn periodic<const D: usize>(cells: [usize; D], lengths: [f64; D]) -> Layout<D> {
    Layout::new(cells, lengths, [Ends::Periodic; D]).unwrap()
}

fn sampled<const D: usize>(
    layout: &Layout<D>,
    value: impl FnMut(usize, [f64; D]) -> f64,
) -> Velocity<D> {
    Faces::sample(layout, value).unwrap().close()
}

fn kinetic_energy<const D: usize>(velocity: &Velocity<D>) -> f64 {
    navier_core::staggered::kinetic_energy(velocity)
}

/// With sides of 6, 3 and 2 m, `m` periods along axis `b` make a wave of number
/// `(b + 1) m`, in units of the lowest.
#[test]
fn a_single_wave_lands_in_its_shell() {
    fn check<const D: usize>(cells: [usize; D]) {
        let lengths: [f64; D] = std::array::from_fn(|b| 6.0 / (b + 1) as f64);
        let layout = periodic(cells, lengths);
        for (b, n) in cells.into_iter().enumerate() {
            for (a, m) in (0..D).flat_map(|a| (0..=n / 2).map(move |m| (a, m))) {
                let wave = sampled(&layout, |axis, x| {
                    let phase = 0.3 + TAU * m as f64 * x[b] / lengths[b];
                    if axis == a { phase.cos() } else { 0.0 }
                });
                let found = spectrum(&wave).unwrap();
                assert_eq!(found.spacing, TAU / 6.0);
                let energy = kinetic_energy(&wave);
                for (shell, share) in found.energy.iter().enumerate() {
                    let wanted = if shell == (b + 1) * m { energy } else { 0.0 };
                    assert!((share - wanted).abs() < 16.0 * f64::EPSILON * energy);
                }
            }
        }
    }
    check([6, 7]);
    check([7, 6]);
    check([6, 7, 5]);
    check([5, 4, 6]);
}

/// Every wave by its defining sum, in shells found in whole numbers: a wave
/// number whose square is whole never lies half way between two shells.
#[test]
fn spectrum_matches_plain_fourier_sums() {
    fn check<const D: usize>(cells: [usize; D], parts: [usize; D]) {
        let layout = periodic(cells, parts.map(|part| 6.0 / part as f64));
        let velocity = sampled(&layout, noise(cells[0] as u64));
        let size: usize = cells.iter().product();
        let index = |at| index(cells, at);
        let found = spectrum(&velocity).unwrap().energy;
        assert_eq!(found.len(), shells(&layout));
        let mut wanted = Vec::new();
        for wave in (0..size).map(index) {
            let square: usize = (0..D)
                .map(|b| (parts[b] * wave[b].min(cells[b] - wave[b])).pow(2))
                .sum();
            let shells = (0..).find(|k| 4 * square < (2 * k + 1_usize).pow(2));
            let shell = shells.unwrap();
            wanted.resize(wanted.len().max(shell + 1), 0.0);
            for a in 0..D {
                let (mut re, mut im) = (0.0, 0.0);
                for at in (0..size).map(index) {
                    let turns: f64 = (0..D)
                        .map(|b| (wave[b] * at[b] % cells[b]) as f64 / cells[b] as f64)
                        .sum();
                    let (sin, cos) = (TAU * turns).sin_cos();
                    let u = velocity.faces().get(a, at).unwrap();
                    re += u * cos;
                    im += u * sin;
                }
                let power = (re * re + im * im) / size as f64;
                wanted[shell] += 0.5 * layout.cell_volume() * power;
            }
        }
        // Each sum has `size` terms, and each term about four roundings.
        let rounding = 4.0 * size as f64 * f64::EPSILON * kinetic_energy(&velocity);
        assert_eq!(found.len(), wanted.len());
        for (found, wanted) in found.iter().zip(&wanted) {
            assert!((found - wanted).abs() < rounding, "{found} {wanted}");
        }
    }
    check([4, 3], [1, 1]);
    check([5, 6], [1, 2]);
    check([9, 4], [3, 1]);
    check([3, 5, 4], [1, 1, 1]);
    check([4, 4, 3], [2, 1, 3]);
    check([3, 3, 8], [1, 3, 2]);
}

/// Integrals of a flow in a periodic box, in both dimensions.
fn identities<const D: usize>(cells: [usize; D], lengths: [f64; D], seed: u64) -> Flow<D> {
    let domain = Domain::periodic(lengths).unwrap();
    let flow = Flow::new(domain, cells, viscosity(0.3), noise(seed)).unwrap();
    let found = spectrum(flow.velocity()).unwrap();
    near(found.energy.iter().sum(), flow.kinetic_energy(), SUMMED);
    // Three quotients and a product, each off by at most half a unit.
    near(found.spacing, TAU / largest(lengths), 2.0);
    assert!(found.energy.iter().all(|energy| *energy >= 0.0));
    let squares = enstrophy(flow.velocity());
    // The divergence that rounding leaves enters squared, and does not show.
    near(flow.dissipation(), 0.6 * squares, SUMMED);
    flow
}

proptest! {
    #[test]
    fn integrals_of_periodic_flows_agree(
        cells in uniform(3_usize..14),
        lengths in uniform(0.2_f64..5.0),
        seed: u64,
    ) {
        let [x, y, _] = cells;
        identities([x, y], [lengths[0], lengths[1]], seed);
        let flow = identities(cells, lengths, seed);
        let q = q_criterion(flow.velocity()).unwrap();
        let sum: f64 = q.values().iter().sum();
        let size: f64 = q.values().iter().map(|q| q.abs()).sum();
        // Over 100,000 random flows it reached 1.6.
        prop_assert!(sum.abs() < 16.0 * f64::EPSILON * size, "{sum:e} {size:e}");
    }
}

#[test]
fn a_velocity_without_a_spectrum_is_refused() {
    let walls = Ends::Walls {
        lower: [0.0; 2],
        upper: [0.0; 2],
    };
    let still = |layout| spectrum(&sampled(&layout, |_, _| 0.0));
    for (axis, ends) in [[walls; 2], [Ends::Periodic, walls]]
        .into_iter()
        .enumerate()
    {
        let bounded = Layout::new([4; 2], [1.0; 2], ends).unwrap();
        assert_eq!(still(bounded), Err(SpectrumError::Walls { axis }));
    }
    // The solver refuses these grids too.
    for (cells, lengths) in [([3; 2], [4.5e-154; 2]), ([12, 9], [1e10, 1.0])] {
        let refused = still(periodic(cells, lengths));
        assert_eq!(refused, Err(SpectrumError::Spacing));
    }
}

#[test]
fn wall_shear_and_friction_survive_both_rate_range_limits() {
    let at_rest = |height, slide, nu| {
        let domain = Domain::couette([height; 2], speed(slide)).unwrap();
        Flow::at_rest(domain, [4; 2], viscosity(nu)).unwrap()
    };

    let fast = at_rest(4.0, f64::MAX, 0.25);
    assert_eq!(fast.wall_shear(1, Wall::Upper), Some([0.5 * f64::MAX, 0.0]));
    near(
        fast.friction_reynolds(1, Wall::Upper).unwrap(),
        4.0 * f64::MAX.sqrt() * 2.0_f64.sqrt(),
        8.0,
    );

    let ideal = at_rest(4.0, f64::MAX, 0.0);
    assert_eq!(ideal.wall_shear(1, Wall::Upper), Some([0.0; 2]));
    assert_eq!(ideal.friction_reynolds(1, Wall::Upper), None);

    let unit = f64::from_bits(1);
    let slow = at_rest(16.0, -unit, 2.0);
    assert_eq!(slow.wall_shear(1, Wall::Upper), Some([-unit, 0.0]));
    near(
        slow.friction_reynolds(1, Wall::Upper).unwrap(),
        2.0_f64.powi(-535),
        8.0,
    );
}

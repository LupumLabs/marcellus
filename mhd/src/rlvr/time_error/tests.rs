use num_bigint::BigInt;
use proptest::prelude::*;

use super::*;
use crate::{
    CouplingWorkspace, GridLimits, PeriodicMhd3, StepBudget, TransverseTransfer,
    binary64::units,
    rlvr::{Difficulty, TaskKind, TaskSpec},
};

/// `2^exponent` for a normal result.
fn p2(exponent: i32) -> f64 {
    f64::from_bits(((exponent + 1023) as u64) << 52)
}

fn grid(physics: &TaskPhysics) -> Grid3 {
    let &TaskPhysics::PeriodicStokes { shape, lengths, .. } = physics else {
        unreachable!()
    };
    let cells = shape.iter().product();
    let limits = GridLimits {
        cells,
        faces: 3 * cells,
    };
    Grid3::new(shape, lengths, limits).unwrap()
}

/// A task grid of four cells per side with unit spacing, density and conductivity.
fn unit_physics() -> TaskPhysics {
    let mut physics = TaskSpec::generate(TaskKind::StokesShearControl, Difficulty::Easy, 1)
        .unwrap()
        .physics;
    let TaskPhysics::PeriodicStokes {
        shape,
        density,
        conductivity,
        ..
    } = &mut physics
    else {
        unreachable!()
    };
    assert_eq!((*shape, *density), ([4; 3], 1.0));
    conductivity.fill(1.0);
    physics
}

#[test]
fn decay_rates_are_tight_at_ordinary_scales() {
    let [viscous, ohmic] = decay_rates([1.0; 3], (1.0, 0.125, 2.0), [0.0, -1.0, 0.0]);
    assert!((1.5..=1.5 * (1.0 + 1e-14)).contains(&viscous.get()));
    assert!((4.0..=4.0 * (1.0 + 1e-14)).contains(&ohmic.get()));
}

// The square of the field is below the smallest subnormal, but the decay rate is 1/s.
#[test]
fn decay_rates_survive_an_underflowing_square() {
    let field = [0.0, p2(-540), 0.0];
    let [_, ohmic] = decay_rates([1.0; 3], (p2(-580), p2(-20), p2(500)), field);
    assert!(ohmic.get() >= 1.0);
}

// With `r dt = 0.5`, a kinetic energy of 1.53125 units rounds to 2. The exact flow ends at 1.26746.
#[test]
fn a_kinetic_energy_of_two_units_keeps_its_rounding() {
    let [lower, upper] = kinetic_range(f64::from_bits(2), Upper::ZERO);
    assert!(lower <= f64::from_bits(1) && upper >= f64::from_bits(2));
}

#[test]
fn overflow_gives_an_infinite_bound() {
    let [lower, upper] = kinetic_range(f64::MAX, Upper::exact(f64::MAX));
    assert_eq!((lower, upper), (0.0, f64::INFINITY));
    let physics = unit_physics();
    let (still, huge) = ([0.0; 192], [f64::MAX; 192]);
    let bound = StepBound::measure(&InstalledStep {
        physics: &physics,
        grid: &grid(&physics),
        timestep: 0.25,
        induction: [0.0, 1.0, 0.0],
        before: &huge,
        after: &huge.map(|x| -x),
        pressure: &still[..64],
        potential: &still[..64],
    })
    .unwrap();
    assert_eq!(bound.velocity_error().get(), f64::INFINITY);
    assert_eq!(bound.cell_heat(Upper::ZERO).get(), f64::INFINITY);
}

// Every cell deposit is half of the smallest number and rounds to zero, so the ledger reports no
// allocated heat. The exact flow gives each cell 0.56 units of heat.
#[test]
fn heat_that_rounds_away_in_every_cell_still_counts() {
    let physics = unit_physics();
    let mut before = [0.0; 192];
    before[..64].fill(1.125 * p2(-536));
    let mut after = [0.0; 192];
    after[..64].fill(p2(-536));
    let bound = StepBound::measure(&InstalledStep {
        physics: &physics,
        grid: &grid(&physics),
        timestep: 0.125,
        induction: [0.0, 1.0, 0.0],
        before: &before,
        after: &after,
        pressure: &[0.0; 64],
        potential: &[0.0; 64],
    })
    .unwrap();
    // This is an exact backward Euler step.
    assert!(bound.solver.get() < 1e-12 * bound.loss.get());
    let heat = bound.cell_heat(Upper::ZERO);
    assert!((1..=3).contains(&heat.get().to_bits()), "{heat:?}");
}

// A loose step can stop a flow that keeps `1/e` of its velocity. The next step then installs zeros,
// but the exact flow still makes heat.
#[test]
fn a_stopped_flow_still_makes_heat() {
    let physics = unit_physics();
    let measure = |before: &[f64], after: &[f64], field: f64| {
        StepBound::measure(&InstalledStep {
            physics: &physics,
            grid: &grid(&physics),
            timestep: 0.25,
            induction: [0.0, field, 0.0],
            before,
            after,
            pressure: &[0.0; 64],
            potential: &[0.0; 64],
        })
        .unwrap()
    };
    let (mut moving, still) = ([0.0; 192], [0.0; 192]);
    moving[..64].fill(p2(-40));
    let start = 32.0 * p2(-80);
    let earlier = measure(&moving, &still, 2.0).velocity_error();
    assert!(earlier.get() >= (-1.0_f64).exp() * start.sqrt());

    let stopped = measure(&still, &still, 2.0);
    let heat = ((-2.0_f64).exp() - (-4.0_f64).exp()) * start;
    assert!(stopped.cell_heat(earlier).get() >= heat / 64.0);
    assert_eq!(stopped.cell_heat(Upper::ZERO), Upper::ZERO);
    assert_eq!(measure(&still, &still, 0.0).cell_heat(earlier), Upper::ZERO);
}

// A uniform flow with `r dt = 0.125`. Installed without moving, it reports more heat than either the
// exact step or the exact flow makes.
#[test]
fn heat_floor_holds_for_a_step_that_moved_nothing() {
    let physics = unit_physics();
    let mut before = [0.0; 192];
    before[..64].fill(1.0);
    let floor = |after: &[f64]| {
        let step = InstalledStep {
            physics: &physics,
            grid: &grid(&physics),
            timestep: 0.125,
            induction: [0.0, 1.0, 0.0],
            before: &before,
            after,
            pressure: &[0.0; 64],
            potential: &[0.0; 64],
        };
        let bound = StepBound::measure(&step).unwrap();
        (bound.ohmic_floor, bound.ohmic_heat_floor(Upper::ZERO))
    };
    let start = 32.0_f64;
    let implicit = (0.25 * start).sqrt() / 1.125;
    let (root, heat) = floor(&before);
    assert!((0.8 * implicit..=implicit).contains(&root), "{root}");
    assert!(heat <= -(-0.25_f64).exp_m1() * start);
    let (root, heat) = floor(&before.map(|u| u / 1.125));
    assert!((0.999_999 * implicit..=implicit).contains(&root), "{root}");
    assert!((0.9 * root * root..=root * root).contains(&heat), "{heat}");
}

/// One accurate step on a grid of uneven spacing and conductivity.
#[derive(Clone)]
struct Accurate {
    physics: TaskPhysics,
    grid: Grid3,
    induction: [f64; 3],
    before: Vec<f64>,
    after: Vec<f64>,
    pressure: Vec<f64>,
    potential: Vec<f64>,
    /// Square roots of the total Ohmic heat and of the heat in the hottest cell, from the ledger.
    heats: [f64; 2],
}

const TIMESTEP: f64 = 0.375;

impl Accurate {
    fn solve(rule: TransverseTransfer, induction: [f64; 3]) -> Self {
        Self::solve_within(1e-13, rule, induction)
    }

    fn solve_within(amperes: f64, rule: TransverseTransfer, induction: [f64; 3]) -> Self {
        let mut physics = unit_physics();
        let TaskPhysics::PeriodicStokes {
            shape,
            lengths,
            density,
            viscosity,
            conductivity,
            transfer,
            initial_velocity,
            limits,
            ..
        } = &mut physics
        else {
            unreachable!()
        };
        (*shape, *lengths, *transfer) = ([3, 4, 5], [2.0, 3.0, 7.0], rule);
        (*density, *viscosity) = (1.75, 0.0625);
        *conductivity = (0..180)
            .map(|i| 0.5 + (i * 37 % 11) as f64 * 0.25)
            .collect();
        let limits = {
            limits.fluid.momentum = 1e-12;
            limits.fluid.divergence = 1e-12;
            limits.electric.tolerance_amperes = amperes;
            limits.electric.max_iterations = 4096;
            limits.coupling_iterations = std::num::NonZeroU32::new(400).unwrap();
            *limits
        };
        let grid = Grid3::new(
            *shape,
            *lengths,
            GridLimits {
                cells: 60,
                faces: 180,
            },
        )
        .unwrap();
        // The curl of a face field has no divergence.
        let stream = |i: usize| (i * 29 % 17) as f64 * 0.125 - 1.0;
        let axes = [Axis3::X, Axis3::Y, Axis3::Z];
        let before: Vec<f64> = (0..180)
            .map(|slot| {
                let (axis, cell) = (slot / 60, slot % 60);
                let slope = |field: usize, along: usize| {
                    let back = grid.neighbor(cell, axes[along], false).unwrap();
                    (stream(60 * field + cell) - stream(60 * field + back)) / grid.spacing()[along]
                };
                let (b, c) = ((axis + 1) % 3, (axis + 2) % 3);
                slope(c, b) - slope(b, c)
            })
            .collect();
        *initial_velocity = before.clone();
        let model = PeriodicMhd3::new(grid.clone(), *density, *viscosity, conductivity, induction)
            .unwrap()
            .with_transverse_transfer(rule);
        let mut state = model.state(before.clone(), 0.0, 1e-12).unwrap();
        let mut workspace = CouplingWorkspace::for_model(&model, 8).unwrap();
        let receipt = state
            .advance_with_anderson(
                TIMESTEP,
                limits,
                &mut workspace,
                &mut StepBudget::new(u64::MAX),
            )
            .unwrap();
        Self {
            after: state.velocity().to_vec(),
            pressure: state.pressure().to_vec(),
            potential: receipt.electric().cell_potential().to_vec(),
            heats: [
                receipt.energy().ohmic_heat(),
                receipt
                    .cell_ohmic_heat()
                    .iter()
                    .copied()
                    .fold(0.0, f64::max),
            ]
            .map(f64::sqrt),
            physics,
            grid,
            induction,
            before,
        }
    }

    /// Distance to another endpoint, as the square root of a kinetic energy.
    fn distance(&self, after: &[f64]) -> f64 {
        let mass = 1.75 * self.grid.cell_volume();
        let squares = self.after.iter().zip(after).map(|(a, b)| (a - b).powi(2));
        (0.5 * mass * squares.sum::<f64>()).sqrt()
    }

    /// Exact `stray` of this step for a mode of the given decay.
    fn stray(&self, mode: f64) -> f64 {
        let mass = 1.75 * self.grid.cell_volume();
        let pairs = self.after.iter().zip(&self.before);
        let squares = pairs.map(|(new, old)| ((1.0 + mode) * new - old).powi(2));
        (0.5 * mass * squares.sum::<f64>()).sqrt()
    }

    fn bound(&self) -> StepBound {
        StepBound::measure(&InstalledStep {
            physics: &self.physics,
            grid: &self.grid,
            timestep: TIMESTEP,
            induction: self.induction,
            before: &self.before,
            after: &self.after,
            pressure: &self.pressure,
            potential: &self.potential,
        })
        .unwrap()
    }
}

// Damage each installed field on its own and all of them together, and last install a step that
// moved nothing. Every bound must still hold for the accurate step.
#[test]
fn solver_error_covers_any_damage_to_the_installed_fields() {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut noise = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) as f64 / p2(52) - 1.0
    };
    for rule in [
        TransverseTransfer::Midpoint,
        TransverseTransfer::OrientedQuadratic,
    ] {
        for induction in [[0.5, -1.0, 2.0], [0.0, 0.0, 3.0], [0.0; 3]] {
            let accurate = Accurate::solve(rule, induction);
            let sound = accurate.bound();
            let slack = sound.solver.get();
            let scale = sound.loss.get();
            assert!(slack < 1e-9 * scale, "{rule:?} {induction:?}: {slack}");
            let close = |a: f64, b: f64| (a - b).abs() <= 1e-8 * scale;
            assert!(close(sound.hottest.get(), accurate.heats[1]));
            assert!(close(sound.ohmic_floor, accurate.heats[0]));
            assert!(close(sound.stray.get(), accurate.stray(sound.mode_decay)));
            assert!(sound.stray < sound.loss);
            let mut tightest = 0.0_f64;
            for round in 0..=48 {
                let size = 10.0_f64.powi(-(round / 4 % 6));
                let mut damaged = accurate.clone();
                let [velocity, pressure, potential] =
                    [0, 1, 2].map(|i| [i, 3].contains(&(round % 4)));
                for (hit, field) in [
                    (velocity, &mut damaged.after),
                    (pressure, &mut damaged.pressure),
                    (potential, &mut damaged.potential),
                ] {
                    if hit {
                        let shift = noise();
                        let uniform = round % 8 == 0;
                        for x in field.iter_mut() {
                            *x += size * if uniform { shift } else { noise() };
                        }
                    }
                }
                if round == 48 {
                    damaged = accurate.clone();
                    damaged.after.clone_from(&accurate.before);
                }
                let distance = accurate.distance(&damaged.after);
                let bound = damaged.bound();
                let covered = bound.solver.get() + slack;
                assert!(
                    distance <= covered,
                    "{rule:?} {induction:?} {round}: {distance} > {covered}"
                );
                let [ohmic, hottest] = accurate.heats;
                let stray = accurate.stray(bound.mode_decay);
                for (name, small, large) in [
                    ("loss", sound.loss.get(), bound.loss.get()),
                    ("viscous", sound.viscous.get(), bound.viscous.get()),
                    ("hottest", hottest, bound.hottest.get()),
                    ("stray", stray, bound.stray.get()),
                    ("ohmic floor", bound.ohmic_floor, ohmic),
                ] {
                    assert!(
                        small <= large * (1.0 + 1e-8) + 1e-8 * scale,
                        "{rule:?} {induction:?} {round} {name}: {small} > {large}"
                    );
                }
                tightest = tightest.max(distance / covered);
            }
            // Without a field, a uniform shift is covered exactly.
            let expected = if induction == [0.0; 3] { 0.99 } else { 0.05 };
            assert!(
                tightest > expected,
                "{rule:?} {induction:?}: vacuous {tightest}"
            );
        }
    }
}

// Weaken the electric field, by a slower velocity or by a potential that is off in one cell. The
// bound must still cover the accurate heat of the hottest cell. Under a weak induction, the momentum
// residual says little about the potential.
#[test]
fn hottest_cell_covers_a_field_that_is_too_weak() {
    for scale in [1.0, 1.0 / 16.0] {
        let induction = [0.5, -1.0, 2.0].map(|tesla| scale * tesla);
        let accurate = Accurate::solve(TransverseTransfer::Midpoint, induction);
        let hottest = accurate.heats[1];
        let covers = |step: &Accurate| {
            let bound = step.bound().hottest.get();
            assert!(
                (hottest..2.0 * hottest).contains(&bound),
                "{scale}: {bound} {hottest}"
            );
        };
        let mut slow = accurate.clone();
        for x in slow.after.iter_mut().chain(&mut slow.potential) {
            *x *= 0.99;
        }
        covers(&slow);
        // To first order, one of the two signs lowers the heat of a cell next to the change.
        for cell in 0..60 {
            for volts in [-scale / 4096.0, scale / 4096.0] {
                let mut shifted = accurate.clone();
                shifted.potential[cell] += volts;
                covers(&shifted);
            }
        }
    }
}

// The endpoint gains a pure gradient, and the pressure hides it from the momentum equation.
#[test]
fn solver_error_covers_a_divergent_endpoint() {
    let mut step = Accurate::solve(TransverseTransfer::Midpoint, [0.0; 3]);
    let accurate = step.after.clone();
    let (grid, axes) = (step.grid.clone(), [Axis3::X, Axis3::Y, Axis3::Z]);
    let h = grid.spacing();
    let wave = |cell: usize| {
        let z = grid.coordinates(cell).unwrap()[2];
        (std::f64::consts::TAU * z as f64 / 5.0).cos()
    };
    let near = |cell, axis: usize, forward| grid.neighbor(cell, axes[axis], forward).unwrap();
    for (slot, u) in step.after.iter_mut().enumerate() {
        let (axis, cell) = (slot / 60, slot % 60);
        *u += (wave(near(cell, axis, true)) - wave(cell)) / h[axis];
    }
    for (cell, p) in step.pressure.iter_mut().enumerate() {
        let laplacian: f64 = (0..3)
            .map(|a| {
                let ends = wave(near(cell, a, true)) + wave(near(cell, a, false));
                (ends - 2.0 * wave(cell)) / (h[a] * h[a])
            })
            .sum();
        *p += 0.0625 * laplacian - wave(cell) / TIMESTEP;
    }
    let (distance, covered) = (step.distance(&accurate), step.bound().solver.get());
    assert!(distance <= covered, "{distance} > {covered}");
    assert!(distance > 0.6 * covered, "vacuous: {distance} {covered}");
}

// The momentum equation closes with currents that violate charge conservation.
#[test]
fn solver_error_covers_a_potential_that_was_never_solved() {
    let induction = [0.5, -1.0, 2.0];
    for rule in [
        TransverseTransfer::Midpoint,
        TransverseTransfer::OrientedQuadratic,
    ] {
        let accurate = Accurate::solve(rule, induction);
        let loose = Accurate::solve_within(1e9, rule, induction);
        assert!(loose.potential.iter().all(|&volts| volts == 0.0));
        let (distance, covered) = (accurate.distance(&loose.after), loose.bound().solver.get());
        assert!(distance <= covered, "{rule:?}: {distance} > {covered}");
        assert!(distance > 0.01 * covered, "{rule:?}: {distance} {covered}");

        // In a weak field nearly all of the excess heat comes from the potential itself.
        let weak = induction.map(|b| b / 64.0);
        let [ohmic, hottest] = Accurate::solve(rule, weak).heats;
        let loose = Accurate::solve_within(1e9, rule, weak).bound();
        assert!(loose.hottest.get() > 1.01 * hottest);
        assert!(loose.ohmic_floor <= ohmic);
    }
}

/// Two velocity modes that share one Ohmic channel. Their viscous and Ohmic decay do not commute.
struct TwoModes {
    /// Decay over the step.
    x: [f64; 2],
    /// Square roots of the initial kinetic energies, with signs.
    start: [f64; 2],
    /// Direction of the Ohmic channel in units of the square roots of the rates.
    angle: f64,
}

impl TwoModes {
    /// Heat of the weighted modes in one channel, `2 sum(w_i w_j g(x_i + x_j))`.
    fn heat(&self, angle: f64, scale: impl Fn(f64) -> f64, g: impl Fn(f64) -> f64) -> f64 {
        let channel = [angle.cos(), angle.sin()];
        let w: [f64; 2] = std::array::from_fn(|i| {
            self.start[i] * scale(self.x[i]) * self.x[i].sqrt() * channel[i]
        });
        let pair = |i: usize, j: usize| w[i] * w[j] * g(self.x[i] + self.x[j]);
        2.0 * (pair(0, 0) + 2.0 * pair(0, 1) + pair(1, 1))
    }

    /// Exact backward Euler step without solver error. One cell gets half of the Ohmic heat.
    fn bound(&self, mode: Option<f64>) -> StepBound {
        let implicit = |angle| self.heat(angle, |x| 1.0 / (1.0 + x), |_| 1.0);
        let after: [f64; 2] = std::array::from_fn(|i| self.start[i] / (1.0 + self.x[i]));
        let lost = |i: usize| after[i] * self.x[i];
        let mode_decay = mode.unwrap_or_else(|| nearest_mode(&self.start, &after));
        let stray = |i: usize| after[i] * (self.x[i] - mode_decay);
        let root = |square: f64| Upper::exact(square.max(0.0).sqrt() * (1.0 + 1e-9));
        // Each channel has rank one, so this is its fastest decay.
        let rate = |angle: f64| {
            let [a, b] = [angle.cos(), angle.sin()].map(|c| c * c);
            Upper::exact((self.x[0] * a + self.x[1] * b) * (1.0 + 1e-9))
        };
        StepBound {
            viscous_decay: rate(self.angle + std::f64::consts::FRAC_PI_2),
            ohmic_decay: rate(self.angle),
            mode_decay,
            start: root(self.start[0].powi(2) + self.start[1].powi(2)),
            solver: Upper::ZERO,
            loss: root(lost(0).powi(2) + lost(1).powi(2)),
            viscous: root(implicit(self.angle + std::f64::consts::FRAC_PI_2)),
            hottest: root(0.5 * implicit(self.angle)),
            stray: root(stray(0).powi(2) + stray(1).powi(2)),
            ohmic_floor: implicit(self.angle).max(0.0).sqrt() * (1.0 - 1e-9),
        }
    }

    fn exact_heat(&self) -> f64 {
        self.heat(self.angle, |_| 1.0, |s| -(-s).exp_m1() / s)
    }
}

// In a single mode, only `tanh(x) <= x` separates the bound from the exact heat.
#[test]
fn cell_heat_is_tight_for_a_single_mode() {
    for (x, excess) in [(0.01, 1.001), (0.1, 1.01), (0.5, 1.06), (2.0, 1.4)] {
        let modes = TwoModes {
            x: [x; 2],
            start: [0.6, 0.8],
            angle: 0.8_f64.atan2(0.6),
        };
        let heat = 0.5 * modes.exact_heat();
        let bound = modes.bound(None).cell_heat(Upper::ZERO).get();
        assert!(
            (1.0..excess).contains(&(bound / heat)),
            "{x}: {bound} {heat}"
        );
    }
}

// Each of the two modes alone makes less heat than the endpoint scaled by the other one.
#[test]
fn cell_heat_allows_for_modes_that_decay_apart() {
    let modes = TwoModes {
        x: [4.0, 0.25],
        start: [1.0, 1.0],
        angle: 0.0,
    };
    let (bound, heat) = (modes.bound(None), 0.5 * modes.exact_heat());
    let alone = StepBound {
        stray: Upper::ZERO,
        ..bound
    };
    assert!(alone.cell_heat(Upper::ZERO).get() < 0.5 * heat);
    assert!(bound.cell_heat(Upper::ZERO).get() >= heat);
}

// The two modes are far apart, so only the energy of the flow keeps the bound small.
#[test]
fn cell_heat_stays_within_the_energy_of_the_flow() {
    let modes = TwoModes {
        x: [1000.0, 0.001],
        start: [1.0, 1.0],
        angle: 0.0,
    };
    let heat = modes.bound(None).cell_heat(Upper::ZERO).get();
    let exact = 0.5 * modes.exact_heat();
    assert!((exact..1.000_1).contains(&heat), "{heat} {exact}");
}

// The exact flow makes less heat than backward Euler, because viscosity takes more of the energy.
#[test]
fn heat_floor_allows_for_more_viscous_loss() {
    let modes = TwoModes {
        x: [0.519_4, 1.915e-5],
        start: [0.003_4, 1.926_9],
        angle: 1.758_2,
    };
    let (bound, heat) = (modes.bound(None), modes.exact_heat());
    assert!(heat < bound.ohmic_floor.powi(2));
    assert!(bound.ohmic_heat_floor(Upper::ZERO) <= heat);
    let wrong_rate = StepBound {
        viscous_decay: bound.ohmic_decay,
        ..bound
    };
    assert!(wrong_rate.ohmic_heat_floor(Upper::ZERO) > 1.004 * heat);
}

proptest! {
    #[test]
    fn step_bounds_hold_for_two_coupled_modes(
        logs in prop::array::uniform2(-3.0..3.0_f64),
        start in prop::array::uniform2(-1.0..1.0_f64),
        drift in prop::array::uniform2(-1.0..1.0_f64),
        angle in 0.0..std::f64::consts::PI,
        mode in prop::option::of(-3.0..3.0_f64),
    ) {
        let modes = TwoModes { x: logs.map(|e| 10.0_f64.powf(e)), start, angle };
        let bound = modes.bound(mode.map(|e| 10.0_f64.powf(e)));
        let exact = modes.exact_heat();
        prop_assert!(0.5 * exact <= bound.cell_heat(Upper::ZERO).get() * (1.0 + 1e-9) + 1e-15);
        let [a, b] = [0, 1].map(|i| start[i] + drift[i]);
        let earlier = Upper::exact(drift[0].hypot(drift[1]) * (1.0 + 1e-9));
        let moved = TwoModes { start: [a, b], ..modes }.exact_heat();
        prop_assert!(0.5 * moved <= bound.cell_heat(earlier).get() * (1.0 + 1e-9) + 1e-15);
        prop_assert!(exact >= bound.ohmic_heat_floor(Upper::ZERO) * (1.0 - 1e-9) - 1e-15);
        prop_assert!(moved >= bound.ohmic_heat_floor(earlier) * (1.0 - 1e-9) - 1e-15);
        let gap = |i: usize| start[i] * ((-modes.x[i]).exp() - 1.0 / (1.0 + modes.x[i]));
        prop_assert!(gap(0).hypot(gap(1)) <= bound.velocity_error().get() * (1.0 + 1e-9) + 1e-15);
    }

    // Powers of two make the exact rates integer multiples of a tiny unit.
    #[test]
    fn decay_rates_bound_the_exact_rates(
        exponents in [-400..400_i32, -1000..1000_i32, -1000..1000_i32],
        viscosity in (1.0..2.0_f64, -1000..1000_i32),
        field in prop::array::uniform3((-2.0..2.0_f64, -1000..1000_i32)),
    ) {
        const BASE: i32 = 12_000;
        let [spacing, density, conductivity] = exponents;
        let viscosity = viscosity.0 * p2(viscosity.1);
        let field = field.map(|(m, e)| m * p2(e));
        let material = (p2(density), viscosity, p2(conductivity));
        let rates = decay_rates([p2(spacing); 3], material, field).map(Upper::get);

        let viscous = (units(viscosity) * 12) << (BASE - 1074 - 2 * spacing);
        let squares = field.map(|b| units(b).pow(2));
        let sum = squares.iter().sum::<BigInt>() + squares.iter().max().unwrap();
        let ohmic = sum << (BASE - 2148 + conductivity - density);
        for (rate, exact) in rates.into_iter().zip([viscous, ohmic]) {
            prop_assert!(rate == f64::INFINITY || units(rate) << (BASE - 1074) >= exact);
        }
    }

    // `(sqrt(k) +- e)^2` against the range, with the square root eliminated.
    #[test]
    fn kinetic_range_encloses_every_rounding_of_its_inputs(
        kinetic in (1.0..2.0_f64, -1022..1023_i32), ratio in (1.0..2.0_f64, -60..4_i32),
        subnormal in any::<Option<u16>>(),
    ) {
        let kinetic = subnormal.map_or(kinetic.0 * p2(kinetic.1), |n| f64::from_bits(n.into()));
        let error = kinetic.sqrt() * ratio.0 * p2(ratio.1);
        let range = kinetic_range(kinetic, Upper::exact(error));
        // Squares of `units` count multiples of 2^-2148.
        let square = units(error).pow(2);
        let wide = |x: f64| units(x) << 1074;
        for k in [kinetic.next_down().max(0.0), kinetic.next_up().min(f64::MAX)].map(wide) {
            let cross = 4 * &square * &k;
            if range[1].is_finite() {
                let room: BigInt = wide(range[1]) - &k - &square;
                prop_assert!(room >= BigInt::ZERO && room.pow(2) >= cross);
            }
            if square < k {
                prop_assert!((&k + &square - wide(range[0])).pow(2) >= cross);
            }
        }
        if square >= wide(kinetic.next_down().max(0.0)) {
            prop_assert_eq!(range[0], 0.0);
        }
    }
}

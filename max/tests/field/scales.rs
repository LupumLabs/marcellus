//! Random scales at the very edge of what a solver admits.
use std::array::from_fn;

use max::Axis;
use max::field::{
    Domain, Ends, FieldError, Initial, Limits, Maxwell, Medium, Setup, StepError, StepReport,
    TimeStep,
};

use crate::{fields, noise};

type Sample<'a, const D: usize> = &'a mut dyn FnMut(Axis, [f64; D]) -> f64;
type Samples<'a, const D: usize> = Initial<Sample<'a, D>, Sample<'a, D>>;
type Make<const D: usize> =
    fn(&Setup<D>, &dyn Fn([f64; D]) -> Medium, Samples<D>) -> Result<Maxwell<D>, FieldError>;

/// Three lengths, the bound on the induction, the time step relative to the largest,
/// and the permittivity, permeability and conductivity in either half of the box.
type Scales = [f64; 11];

/// What a solver is made of but its scales.
#[derive(Debug)]
struct Shape<const D: usize> {
    ends: [Ends; D],
    cells: [usize; D],
    /// Whether the first length and the first medium are the only ones.
    cube: bool,
    plain: bool,
}

impl<const D: usize> Shape<D> {
    fn new(random: &mut impl FnMut() -> f64) -> Self {
        let kinds = [Ends::Periodic, Ends::Conducting, Ends::Open];
        Self {
            ends: from_fn(|_| kinds[(1.5 * (random() + 1.0)) as usize]),
            cells: from_fn(|_| if random() < 0.0 { 1 } else { 2 }),
            cube: random() < 0.0,
            plain: random() < 0.0,
        }
    }

    fn solver(&self, make: Make<D>, scales: &Scales) -> Result<Maxwell<D>, FieldError> {
        let [x, y, z, max_induction, step, media @ ..] = scales;
        let lengths = if self.cube { [x; 3] } else { [x, y, z] };
        let domain = Domain::new(from_fn(|b| *lengths[b]), self.ends);
        let setup = Setup::new(
            domain,
            self.cells,
            TimeStep::Cfl(0.95 * step),
            *max_induction,
            Limits::new(1 << 16),
        )?;
        let medium = |of: &[f64]| Medium::new(of[0], of[1])?.with_conductivity(of[2]);
        let first = medium(&media[..3])?;
        let second = if self.plain {
            first
        } else {
            medium(&media[3..])?
        };
        let middle = 0.5 * setup.domain().lengths[0];
        let media = |x: [f64; D]| if x[0] < middle { first } else { second };
        let still: Samples<D> = Initial {
            electric: &mut |_, _| 0.0,
            potential: &mut |_, _| 0.0,
        };
        let dt = make(&setup, &media, still)?.dt();
        // Well within the bounds, for the thinnest cells.
        let spacing = |b: usize| setup.domain().lengths[b] / self.cells[b] as f64;
        let least = (0..D).map(spacing).fold(f64::INFINITY, f64::min);
        let (mut e, mut a) = (noise(0.2), noise(0.02));
        let initial: Samples<D> = Initial {
            electric: &mut |_, _| e() * max_induction * (least / dt),
            potential: &mut |_, _| a() * max_induction * least,
        };
        make(&setup, &media, initial)
    }

    /// Goes into a random direction up to where the solver is refused, and then with
    /// one scale to the last number that is admitted.
    ///
    /// The range of `f64` bounds sums of exponents, so there are no gaps on the way.
    fn walk(&self, make: Make<D>, scales: &mut Scales, random: &mut impl FnMut() -> f64) {
        let rates: Scales = from_fn(|_| random().max(0.0) * random().signum());
        let from = *scales;
        let at = |far: f64| -> Scales {
            // No conductivity stays none.
            from_fn(|i| {
                if from[i] == 0.0 {
                    0.0
                } else {
                    from[i] * (far * rates[i]).exp2()
                }
            })
        };
        let (mut admitted, mut refused) = (0.0, 4000.0);
        while refused - admitted > 1e-12 * refused {
            let far = 0.5 * (admitted + refused);
            match self.solver(make, &at(far)) {
                Ok(_) => admitted = far,
                Err(_) => refused = far,
            }
        }
        *scales = at(admitted);
        let one = (5.5 * (random() + 1.0)) as usize;
        let beyond = scales[one] * if random() < 0.0 { 0.5 } else { 2.0 };
        // Positive numbers are in the order of their bits.
        let [mut admitted, mut refused] = [scales[one], beyond].map(f64::to_bits);
        while admitted.abs_diff(refused) > 1 {
            let middle = admitted.midpoint(refused);
            scales[one] = f64::from_bits(middle);
            match self.solver(make, scales) {
                Ok(_) => admitted = middle,
                Err(_) => refused = middle,
            }
        }
        scales[one] = f64::from_bits(admitted);
    }
}

/// Drives a step with the largest amplitude that is taken.
fn drive<const D: usize>(
    solver: &mut Maxwell<D>,
    density: [f64; 3],
) -> Result<StepReport, StepError> {
    let antenna = solver.antenna(|axis, _| density[axis.index()]).unwrap();
    let mut amplitude = f64::MAX;
    loop {
        match solver.drive(&antenna, amplitude) {
            Err(StepError::Current { largest, limit, .. }) if amplitude > 0.0 => {
                // Slowly towards a limit of zero, past currents that round to zero.
                let near = limit > 0.0 && largest.is_finite();
                let less = if near { limit / largest } else { 1e-3 };
                amplitude = (amplitude * less).min(amplitude.next_down());
            }
            other => return other,
        }
    }
}

/// Counts the steps of random solvers.
fn explore<const D: usize>(make: Make<D>, seed: usize) -> usize {
    let mut random = noise(1.0);
    (0..seed).for_each(|_| _ = random());
    let mut steps = 0;
    for _ in 0..CASES {
        let shape = Shape::<D>::new(&mut random);
        let mut scales = [1.0; 11];
        for conductivity in [7, 10] {
            scales[conductivity] = if random() < 0.0 { 0.0 } else { 1.0 };
        }
        for _ in 0..4 {
            shape.walk(make, &mut scales, &mut random);
            let mut solver = shape.solver(make, &scales).unwrap();
            let mut most = 0.0;
            // Down to subnormal numbers.
            let density = from_fn(|_| (1048.0 * random() - 25.0).exp2());
            for driven in [false, true, true, false] {
                let report = if driven {
                    drive(&mut solver, density)
                } else {
                    solver.step()
                };
                // The fields may have grown too large for another step.
                let Ok(report) = report else {
                    break;
                };
                let energy = report.energy();
                let told = format!("{shape:?} {scales:?} {driven} {density:?} {energy:?}");
                let terms = [
                    energy.before(),
                    energy.after(),
                    energy.heat(),
                    energy.outflow(),
                    energy.work(),
                ];
                assert!(terms.iter().all(|term| term.is_finite()), "{told}");
                assert!(energy.heat() >= 0.0 && energy.outflow() >= 0.0, "{told}");
                // Fields that are small next to the unit of flux are as much less exact:
                // those that have mostly left, and those in a thin box, as the unit goes
                // by the largest face.
                most = terms.into_iter().map(f64::abs).fold(most, f64::max);
                let balances = energy.residual().abs() <= 1e-10 * most;
                assert!(balances || !shape.cube, "{told}");
                assert_eq!(solver.max_net_flux(), 0.0, "{told}");
                assert!(fields(&solver).iter().all(|f| f.is_finite()), "{told}");
                steps += 1;
            }
        }
    }
    steps
}

/// Of each kind of solver. Some faults take thousands to show, for which an optimized
/// build has the time.
const CASES: usize = 200;

#[test]
fn a_flat_solver_with_a_field_along_z_keeps_its_promises_at_any_scale() {
    assert!(explore::<2>(|s, m, i| Maxwell::tm(s, m, i), 0) > 5 * CASES);
}

#[test]
fn a_flat_solver_with_a_field_in_the_plane_keeps_its_promises_at_any_scale() {
    assert!(explore::<2>(|s, m, i| Maxwell::te(s, m, i), 1) > 5 * CASES);
}

#[test]
fn a_solid_solver_keeps_its_promises_at_any_scale() {
    assert!(explore::<3>(|s, m, i| Maxwell::new(s, m, i), 2) > 5 * CASES);
}

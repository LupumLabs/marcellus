//! Check the scalar and momentum balances against exact stage data.
//! A second application of each pressure to zero gives a divergence probe.

use navier_core::staggered::{Boundary, Cells, Faces, divergence, subtract_gradient};

use super::*;
use crate::flow::{Poisson, peak::magnitude};

mod momentum;
mod scalar;

struct Field<const D: usize> {
    u: Velocity<D>,
    div: Cells<D>,
}

struct Reading {
    word: f64,
    target: BigRational,
    cost: BigRational,
}

impl Reading {
    fn input(word: f64) -> Self {
        Self {
            word,
            target: exact(word),
            cost: exact(0.0),
        }
    }

    fn plus(&self, rhs: &Self) -> Self {
        Self {
            word: self.word + rhs.word,
            target: &self.target + &rhs.target,
            cost: &self.cost + &rhs.cost + add_cost(self.word, rhs.word),
        }
    }

    fn minus(&self, rhs: &Self) -> Self {
        Self {
            word: self.word - rhs.word,
            target: &self.target - &rhs.target,
            cost: &self.cost + &rhs.cost + add_cost(self.word, -rhs.word),
        }
    }

    fn times(&self, rhs: &Self) -> Self {
        let propagated =
            |x: &Self, y: &Self| exact(x.word.abs()) * &y.cost + abs(y.target.clone()) * &x.cost;
        Self {
            word: self.word * rhs.word,
            target: &self.target * &rhs.target,
            cost: cost(&(exact(self.word) * exact(rhs.word)))
                + propagated(self, rhs).min(propagated(rhs, self)),
        }
    }
}

impl<const D: usize> Field<D> {
    fn new(u: Velocity<D>) -> Self {
        let mut div = Cells::zeros(u.layout()).unwrap();
        divergence(&u, &mut div).unwrap();
        Self { u, div }
    }

    fn face(&self, a: usize, i: [usize; D]) -> f64 {
        self.u.faces().get(a, i).unwrap()
    }

    fn read(&self, i: [usize; D]) -> Reading {
        let mut word = 0.0;
        let mut target = exact(0.0);
        let mut allowance = exact(0.0);
        let grid = self.u.layout();
        for (a, h) in grid.spacing().into_iter().enumerate() {
            let lo = self.face(a, i);
            let hi = self.face(a, next(grid, a, i));
            let g = 1.0 / h;
            let term = g * (hi - lo);
            target += exact(g) * (exact(hi) - exact(lo));
            allowance += exact(g) * add_cost(hi, -lo)
                + cost(&(exact(g) * exact(hi - lo)))
                + add_cost(word, term);
            word += term;
        }
        assert_eq!(word.to_bits(), self.div.get(i).unwrap().to_bits());
        assert!(abs(exact(word) - &target) <= allowance);
        Reading {
            word,
            target,
            cost: allowance,
        }
    }
}

// On a closed axis the stored lower face and the upper ghost both hold zero.
fn next<const D: usize>(grid: &Layout<D>, a: usize, mut i: [usize; D]) -> [usize; D] {
    i[a] = (i[a] + 1) % grid.cells()[a];
    i
}

struct Projection<const D: usize> {
    predicted: Field<D>,
    negative: Field<D>,
    potential: Cells<D>,
    corrected: Field<D>,
}

impl<const D: usize> Projection<D> {
    fn solve(predicted: Velocity<D>, hands: usize) -> Self {
        Self::relaxed(predicted, hands, 1.0)
    }

    fn relaxed(predicted: Velocity<D>, hands: usize, fraction: f64) -> Self {
        let grid = predicted.layout();
        let plan = Poisson::new(grid).unwrap();
        let mut potential = Cells::zeros(grid).unwrap();
        plan.solve(
            |part| divergence(&predicted, part).unwrap(),
            &mut potential,
            &mut plan.scratch(hands).unwrap(),
        );
        if fraction != 1.0 {
            for word in potential.values_mut() {
                *word *= fraction;
            }
        }
        let project = |mut u: Velocity<D>| {
            u.update(|faces| {
                for part in faces.parts_mut(2) {
                    subtract_gradient(&potential, part).unwrap();
                }
            });
            Field::new(u)
        };
        let negative = project(Faces::zeros(grid).unwrap().close());
        let corrected = project(predicted.clone());
        Self {
            predicted: Field::new(predicted),
            negative,
            potential,
            corrected,
        }
    }

    fn check(&self, i: [usize; D], level: f64) -> Reading {
        let grid = self.predicted.u.layout();
        let rhs = self.predicted.read(i);
        let probe = self.negative.read(i);
        let after = self.corrected.read(i);
        let mut write = exact(0.0);
        for (a, h) in grid.spacing().into_iter().enumerate() {
            for j in [i, next(grid, a, i)] {
                let u = self.predicted.face(a, j);
                let z = self.negative.face(a, j);
                let correction = exact(self.corrected.face(a, j)) - (exact(u) + exact(z));
                assert!(abs(correction) <= add_cost(u, z));
                write += exact(1.0 / h) * add_cost(u, z);
            }
        }
        let residual = exact(rhs.word) + exact(probe.word);
        let stencil = write + rhs.cost + probe.cost;
        assert!(abs(&after.target - &residual) <= stencil);
        assert!(abs(exact(after.word) - residual) <= &stencil + after.cost);

        let centered = rhs.word - level;
        let word = probe.word + centered;
        let allowance = stencil + add_cost(rhs.word, -level) + add_cost(probe.word, centered);
        assert!(abs(&after.target - (exact(word) + exact(level))) <= allowance);
        Reading {
            word,
            target: after.target,
            cost: allowance,
        }
    }
}

fn predicted<const D: usize>(
    shape: [usize; D],
    walls: [bool; D],
    scale: f64,
    coefficients: &[i16],
) -> Velocity<D> {
    let lengths = from_fn(|a| shape[a] as f64 * [0.7, 1.5, 2.3][a]);
    let ends = walls.map(|wall| {
        if wall {
            Ends::Mixed {
                lower: Boundary::FreeSlip,
                upper: Boundary::NoSlip([0.0; D]),
            }
        } else {
            Ends::Periodic
        }
    });
    let grid = Layout::new(shape, lengths, ends).unwrap();
    let mut values = coefficients.iter().cycle();
    Faces::sample(&grid, |_, _| scale * f64::from(*values.next().unwrap()))
        .unwrap()
        .close()
}

#[test]
fn the_dropped_mode_cancels_even_with_an_inaccurate_level() {
    for scale in [f64::from_bits(1), 0.1, 2.0_f64.powi(950)] {
        let u = predicted([3, 4], [true, false], scale, &[6, -1, 2, 0, -3]);
        let solved = Projection::solve(u, 2);
        let readings: Vec<_> = (0..12)
            .map(|j| solved.check([j / 4, j % 4], scale))
            .collect();
        let mean = |total: BigRational| total / BigInt::from(readings.len());
        let offset = mean(readings.iter().map(|x| exact(x.word)).sum());
        let average = mean(readings.iter().map(|x| &x.cost).sum());
        assert_eq!(
            readings.iter().map(|x| &x.target).sum::<BigRational>(),
            exact(0.0)
        );
        let largest = peak(&readings);
        for x in &readings {
            assert!(abs(x.target.clone()) <= exact(2.0) * &largest + (&x.cost + &average));
            assert!(abs(&x.target - (exact(x.word) - &offset)) <= &x.cost + &average);
        }
    }
}

fn peak(readings: &[Reading]) -> BigRational {
    let words: Vec<_> = readings.iter().map(|x| x.word).collect();
    exact(f64::from_bits(magnitude(&words, f64::to_bits)))
}

fn cell_energy(field: &Field<2>, i: [usize; 2]) -> BigRational {
    let sum: BigRational = (0..2)
        .map(|a| {
            let j = next(field.u.layout(), a, i);
            exact(field.face(a, i)).pow(2) + exact(field.face(a, j)).pow(2)
        })
        .sum();
    sum / BigInt::from(4)
}

fn behind(grid: &Layout<2>, a: usize, mut i: [usize; 2]) -> [usize; 2] {
    let n = grid.cells()[a];
    i[a] = (i[a] + n - 1) % n;
    i
}

// Pair each momentum flux with the difference of its two test velocities.
// The pressure correction is measured after the convex blend. Undo the
// blend to get its rate, then apply the ledger quadrature to that rate.
fn face_power(velocity: &Field<2>, potential: &Cells<2>, stage: Stage, dt: f64) -> BigRational {
    let grid = velocity.u.layout();
    let inverse = grid.spacing().map(|h| exact(1.0 / h));
    let mut transport = exact(0.0);
    let mut correction = exact(0.0);
    for x in 0..grid.cells()[0] {
        for y in 0..grid.cells()[1] {
            let i = [x, y];
            for a in 0..2 {
                let j = behind(grid, a, i);
                let u = exact(velocity.face(a, i));
                let jump = exact(potential.get(i).unwrap()) - exact(potential.get(j).unwrap());
                correction += &u * jump * &inverse[a];
                for (b, g) in inverse.iter().enumerate() {
                    let down = exact(velocity.face(a, behind(grid, b, i)));
                    let carried = (&down + &u) / BigInt::from(2);
                    let carrier =
                        (exact(velocity.face(b, j)) + exact(velocity.face(b, i))) / BigInt::from(2);
                    transport += g * carrier * carried * (&u - down);
                }
            }
        }
    }
    let unblend = match stage {
        Stage::First => 1.0,
        Stage::Second => 4.0,
        Stage::Third => 1.5,
    };
    transport - correction * exact(unblend) / exact(dt)
}

#[test]
fn each_sample_pairs_with_the_next_potential_and_pays_for_one_peak() {
    const DT: f64 = 0.125;
    let cell = |j: usize| [j / 4, j % 4];
    let base = predicted([3, 4], [true, false], 0.1, &[6, -1, 2, 0, -3]);
    let mut sample = Field::new(base.clone());
    let mut rows: Vec<_> = (0..12).map(|j| sample.read(cell(j))).collect();
    let mut power = exact(0.0);
    let mut paired = exact(0.0);
    let mut other_work = exact(0.0);
    let mut momentum_error = exact(0.0);
    let mut momentum_allowance = exact(0.0);
    let mut signed = exact(0.0);
    let mut cost = exact(0.0);
    let mut worst = exact(0.0);
    let mut skipped_level = exact(0.0);
    for stage in Stage::ORDER {
        let (share, weight) = match stage {
            Stage::First => (exact(1.0), exact(1.0) / BigInt::from(6)),
            Stage::Second => (exact(0.25), exact(2.0) / BigInt::from(3)),
            Stage::Third => (exact(2.0) / BigInt::from(3), exact(1.0)),
        };
        let rates = momentum::evaluate(&sample);
        let stage_scale =
            exact(base.layout().cell_volume()) * exact(DT) * BigInt::from(stage.weight())
                / BigInt::from(Stage::DIVISOR);
        momentum_error += &stage_scale * rates.error;
        momentum_allowance += &stage_scale * rates.allowance;
        let mut prediction = sample.u.clone();
        prediction.update(|faces| {
            for (((_, dst), (_, src)), (_, rate)) in faces
                .rows_mut()
                .zip(base.faces().rows())
                .zip(rates.field.rows())
            {
                stage.update(DT, dst, src, rate);
            }
        });
        // Keep enough divergence at the later samples to detect a wrong pairing.
        let solved = Projection::relaxed(prediction, 2, 0.5);
        other_work +=
            &weight * momentum::other_work(&base, &sample, &rates.field, &solved, &share, DT);
        power += face_power(&sample, &solved.potential, stage, DT) * BigInt::from(stage.weight());
        let coefficients: Vec<_> = (0..12)
            .map(|j| {
                let i = cell(j);
                exact(solved.potential.get(i).unwrap())
                    - &share * exact(DT) * cell_energy(&sample, i)
            })
            .collect();
        let mean = coefficients.iter().sum::<BigRational>() / BigInt::from(rows.len());
        let largest = peak(&rows);
        for (p, row) in coefficients.iter().zip(&rows) {
            let centered = &weight * (p - &mean);
            paired += &weight * p * &row.target;
            signed += &centered * exact(row.word);
            cost += abs(centered.clone()) * &row.cost;
            worst += abs(centered) * (&largest + &row.cost);
            skipped_level += &weight * p * exact(row.word);
        }
        if !stage.completes_step() {
            // Only the first two projections supply another velocity sample.
            rows = (0..12).map(|j| solved.check(cell(j), 0.25)).collect();
        }
        sample = solved.corrected;
    }
    let [dx, dy] = base.layout().spacing();
    let change = momentum::energy(&sample.u) - momentum::energy(&base);
    assert_eq!(
        momentum_error,
        exact(dx * dy) * (change - &paired - other_work)
    );
    let work = exact(DT) * power / BigInt::from(Stage::DIVISOR);
    assert_ne!(momentum_error, exact(0.0));
    assert!(abs(momentum_error) <= momentum_allowance);
    assert_eq!(paired, work);
    assert!(abs(&work - signed) <= cost);
    assert!(abs(&work - skipped_level) > cost);
    assert!(abs(work) <= worst);
}

proptest! {
    #[test]
    fn the_measured_stencil_bounds_the_projected_divergence(
        walls: [bool; 3],
        coefficients: [i16; 16],
        i in [0_usize..3, 0..4, 0..5],
        power in 0_u64..=1960,
    ) {
        let scale = f64::from_bits((power << 52) | 1);
        let u = predicted([3, 4, 5], walls, scale, &coefficients);
        let solved = Projection::solve(u, 1);
        let rhs = solved.predicted.div.values();
        let level = rhs.iter().sum::<f64>() / rhs.len() as f64;
        solved.check(i, level);
    }
}

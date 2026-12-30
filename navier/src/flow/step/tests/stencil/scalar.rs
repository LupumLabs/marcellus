//! Cross-check both scalar intervals on the same three non-solenoidal stages.

use navier_core::staggered::{add_transport, sourced_transport, wall_gradient};

use super::*;
use crate::flow::{Domain, Side, Viscosity, Wall, WallSpeed};

const N: usize = 4;
const HELD: f64 = -0.35;
const FLUX: [f64; 2] = [0.14, -0.11];
const DT: f64 = 0.075;

fn cells() -> impl Iterator<Item = [usize; 2]> {
    (0..N).flat_map(|x| (0..N).map(move |y| [x, y]))
}

// Reconstruct the row allowance, including the two different roundings
// at the upper corner. The lower y wall is insulated.
fn lane(
    field: &Field<2>,
    c: &Cells<2>,
    i: [usize; 2],
    k: f64,
    source: Option<f64>,
    actual: f64,
) -> BigRational {
    let grid = c.layout();
    let at = |j| Reading::input(c.get(j).unwrap());
    let x = at(i);
    let mut advection = Reading::input(0.0);
    let mut diffusion = Reading::input(0.0);
    let mut injections = Vec::new();
    for (a, h) in grid.spacing().into_iter().enumerate() {
        let g = Reading::input(1.0 / h);
        let j = next(grid, a, i);
        let down = match (i[a], a) {
            (0, 0) => Reading::input(2.0 * HELD).minus(&x),
            (0, _) => at(i),
            _ => at(behind(grid, a, i)),
        };
        let up = if j[a] == 0 {
            injections.push(Reading::input(FLUX[a]).times(&g));
            at(i)
        } else {
            at(j)
        };
        let flux = |j, y: &Reading| {
            let u = Reading::input(field.face(a, j));
            u.plus(&u).times(&x.plus(y))
        };
        let change = flux(i, &down).minus(&flux(j, &up));
        advection = advection.plus(&Reading::input(0.25 * g.word).times(&change));
        let scale = Reading::input(k).times(&g.times(&g));
        diffusion = diffusion.plus(&scale.times(&up.minus(&x).plus(&down.minus(&x))));
    }
    let mut rate = advection.plus(&diffusion);
    if let Some(q) = source {
        let mut fused = exact(rate.word) + exact(q);
        rate.target += exact(q);
        for r in injections {
            fused += exact(r.word);
            rate.target += r.target;
            rate.cost += r.cost;
        }
        assert!(abs(exact(actual) - &fused) <= cost(&fused));
        rate.cost += cost(&fused);
    } else {
        for r in injections {
            rate = rate.plus(&r);
        }
        assert_eq!(actual.to_bits(), rate.word.to_bits());
    }
    assert!(abs(exact(actual) - rate.target) <= rate.cost);
    rate.cost
}

fn divide(x: Reading, d: f64) -> Reading {
    Reading {
        word: x.word / d,
        target: x.target / exact(d),
        cost: x.cost / exact(d) + cost(&(exact(x.word) / exact(d))),
    }
}

// Compute the physical wall rate before quadrature. For these small
// planes the count conversion and doubling the inverse are exact.
fn walls(carried: &Carried<2>, c: &Cells<2>) -> (BigRational, BigRational) {
    let grid = c.layout();
    let volume = grid.cell_volume();
    let n = N as f64;
    let k = exact(carried.diffusivity());
    let mut rate = exact(0.0);
    let mut allowance = exact(0.0);
    for (a, h) in grid.spacing().into_iter().enumerate() {
        let g = 1.0 / h;
        let area = Reading::input(n).times(&divide(Reading::input(volume), h));
        let area_cost = area.cost + exact(volume) * exact(n) * cost(&(exact(1.0) / exact(h)));
        let mut intensity = exact(FLUX[a]);
        if a == 0 && carried.diffusivity() > 0.0 {
            let gaps = (0..N).fold(Reading::input(-0.0), |row, y| {
                row.plus(&Reading::input(HELD).minus(&Reading::input(c.get([0, y]).unwrap())))
            });
            let gradient = Reading::input(2.0 * g).times(&divide(gaps, n));
            assert_eq!(
                wall_gradient(carried.walled(), a, Wall::Lower),
                Some(gradient.word)
            );
            intensity += &k * exact(gradient.word);
            allowance += exact(volume) * exact(g) * exact(n) * &k * gradient.cost;
        }
        rate += exact(area.word) * &intensity;
        allowance += area_cost * abs(intensity);
    }
    (rate, allowance)
}

#[derive(Default)]
struct Balance {
    supply: BigRational,
    loss: BigRational,
    divergence: BigRational,
    wall_rate: BigRational,
    mass_cost: BigRational,
    power_cost: BigRational,
}

// Sum each physical link once, independently of the directional stencils.
impl Balance {
    fn sample(
        &mut self,
        span: &BigRational,
        carried: &Carried<2>,
        source: Option<&Cells<2>>,
        c: &Cells<2>,
        field: &Field<2>,
        rows: &[Reading],
    ) -> Cells<2> {
        let grid = c.layout();
        let k = carried.diffusivity();
        let mut rates = Cells::zeros(grid).unwrap();
        if let Some(q) = source {
            sourced_transport(&field.u, carried.walled(), k, q, &mut rates).unwrap();
        } else {
            add_transport(&field.u, carried.walled(), k, &mut rates).unwrap();
        }
        let (rate, allowance) = walls(carried, c);
        self.wall_rate += span * rate;
        self.mass_cost += span * allowance;
        let volume = exact(grid.cell_volume());
        let scale = span * volume;
        let square_mean = c
            .values()
            .iter()
            .map(|&v| exact(v).pow(2))
            .sum::<BigRational>()
            / BigInt::from(N * N);
        assert_eq!(rows.len(), N * N);
        for (i, row) in cells().zip(rows) {
            let value = exact(c.get(i).unwrap());
            let q = source.map(|q| q.get(i).unwrap());
            let charge = lane(field, c, i, k, q, rates.get(i).unwrap());
            self.mass_cost += &scale * &charge;
            let centered = (value.pow(2) - &square_mean) / BigInt::from(2);
            self.divergence += &scale * &centered * exact(row.word);
            self.power_cost += &scale * (abs(centered) * &row.cost + abs(value.clone()) * charge);
            self.supply += &scale * &value * exact(q.unwrap_or(0.0));
            for (a, h) in grid.spacing().into_iter().enumerate() {
                let g = exact(1.0 / h);
                let factor = &scale * exact(k) * g.pow(2);
                if i[a] != 0 {
                    let down = exact(c.get(behind(grid, a, i)).unwrap());
                    self.loss += factor * (&value - down).pow(2);
                } else if a == 0 {
                    let gap = exact(HELD) - &value;
                    self.loss += exact(2.0) * &factor * gap.pow(2);
                    self.supply += exact(2.0) * factor * gap * exact(HELD);
                }
                if i[a] == N - 1 {
                    self.supply += &scale * g * &value * exact(FLUX[a]);
                }
            }
        }
        rates
    }
}

struct Sample {
    rate: Cells<2>,
    writes: Vec<BigRational>,
}

fn check(sourced: bool, k: f64) {
    let domain = Domain::cavity([2.8, 3.4], WallSpeed::new(0.0).unwrap()).unwrap();
    let sides = |a, wall| match wall {
        Wall::Lower if a == 0 => Side::Held(HELD),
        Wall::Lower => Side::Insulated,
        Wall::Upper => Side::Flux(FLUX[a]),
    };
    let mut flow = Flow::at_rest(domain, [N; 2], Viscosity::ZERO)
        .unwrap()
        .with_scalar(k, sides, |[x, y]| 0.31 * x - 0.53 * y)
        .unwrap();
    if sourced {
        flow.set_scalar_source(|[x, y]| 0.1 * x * y - 0.2).unwrap();
    }
    let source = flow.scalar_source().cloned();
    let mut carried = flow.carried.unwrap();
    let base = carried.cells().clone();
    let mut c = base.clone();
    let mut field = Field::new(
        Faces::sample(base.layout(), |a, [x, y]| [0.25 * x - y, 0.4 * y - x][a])
            .unwrap()
            .close(),
    );
    let mut rows: Vec<_> = cells().map(|i| field.read(i)).collect();
    let mut totals = Balance::default();
    let mut inflow = ExactSum::ZERO;
    let dt = exact(DT);
    let stages = Stage::ORDER.map(|stage| {
        let weight = if stage.completes_step() { 4 } else { 1 };
        let span = &dt * BigInt::from(weight) / BigInt::from(6);
        let rate = totals.sample(&span, &carried, source.as_ref(), &c, &field, &rows);
        let next = carried.advance(&field.u, DT, stage, &mut inflow, &mut [()]);
        let mut writes = Vec::new();
        for (j, &word) in next.iter().enumerate() {
            let (target, allowance) =
                stage_estimate(stage, base.values()[j], c.values()[j], DT, rate.values()[j])
                    .unwrap();
            assert!(abs(exact(word) - target) <= allowance);
            writes.push(allowance);
        }
        c.values_mut().copy_from_slice(next);
        if !stage.completes_step() {
            let solved = Projection::relaxed(field.u.clone(), 2, 0.5);
            rows = cells().map(|i| solved.check(i, 0.25)).collect();
            field = solved.corrected;
        }
        Sample { rate, writes }
    });
    totals.verify(&carried, &c, source.as_ref(), &stages, inflow);
}

impl Balance {
    fn verify(
        mut self,
        carried: &Carried<2>,
        c: &Cells<2>,
        source: Option<&Cells<2>>,
        stages: &[Sample; 3],
        inflow: ExactSum,
    ) {
        let base = carried.cells();
        let volume = exact(base.layout().cell_volume());
        let dt = exact(DT);
        let mut after = ExactSum::ZERO;
        let mut change = exact(0.0);
        let mut defect = exact(0.0);
        let mut square = exact(0.0);
        for (j, &word) in c.values().iter().enumerate() {
            after.add(word);
            let z = exact(word);
            change += &volume * (z.pow(2) - exact(base.values()[j]).pow(2)) / BigInt::from(2);
            let [a, b, r] = stages.each_ref().map(|s| exact(s.rate.values()[j]));
            let [first, second, third] = stages.each_ref().map(|s| &s.writes[j]);
            let blend = |a: BigRational, b: BigRational, c: BigRational| {
                (a + exact(4.0) * b) / BigInt::from(6) + c
            };
            let drift = blend(first.clone(), second.clone(), third.clone());
            self.mass_cost += &volume * &drift;
            square += &volume * drift.pow(2) / BigInt::from(2);
            self.power_cost += &volume
                * blend(
                    abs(&z - &dt * (&b + &r)) * first,
                    abs(&z - &dt * &r) * second,
                    abs(z) * third,
                );
            defect += &volume * dt.pow(2) / BigInt::from(72)
                * (exact(3.0) * (&a - &b).pow(2)
                    + exact(2.0) * (exact(2.0) * &r - &a - &b) * (exact(4.0) * &r + &a + &b));
        }
        let ledger = carried.ledger(
            inflow.scaled_total_div(DT, 1.0, STAGE_WEIGHT_DIVISOR),
            DT,
            &after,
        );
        let mass =
            |x: &Cells<2>| &volume * x.values().iter().map(|&v| exact(v)).sum::<BigRational>();
        for (word, target) in [
            (ledger.before, mass(base)),
            (ledger.after, mass(c)),
            (ledger.inflow, self.wall_rate),
            (ledger.source, dt * source.map_or_else(|| exact(0.0), mass)),
        ] {
            assert!(abs(exact(word) - &target) <= cost(&target));
            self.mass_cost += cost(&target);
        }
        let remainder = exact(ledger.after)
            - exact(ledger.before)
            - exact(ledger.inflow)
            - exact(ledger.source);
        assert!(abs(remainder.clone()) <= self.mass_cost);
        assert!(abs(exact(ledger.residual()) - &remainder) <= cost(&remainder));
        assert!(abs(exact(ledger.residual())) <= &self.mass_cost + cost(&self.mass_cost));
        let predicted = self.supply - &self.divergence + &defect - change;
        let lower = &self.power_cost + square;
        assert!(self.loss >= exact(0.0).max(&predicted - &lower));
        assert!(self.loss <= &predicted + &self.power_cost);
        // Both signed contributions are large enough to detect their omission.
        assert!(abs(&self.loss - (&predicted - defect)) > lower);
        assert!(abs(self.loss - (predicted + self.divergence)) > lower);
    }
}

#[test]
fn mass_and_dissipation_cover_both_injection_paths_and_the_held_wall_bypass() {
    for sourced in [false, true] {
        for k in [0.0, 0.19] {
            check(sourced, k);
        }
    }
}

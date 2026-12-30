use std::num::NonZeroU32;

use num_rational::BigRational as Q;
use proptest::prelude::*;

use super::*;
use crate::{
    hall_ct::{HallCtGridLimits, coupled::CoupledHallSpec},
    io::checkpoint::{CoupledBounds, Frame, Limits, read_coupled},
};

const DT: f64 = 1.0 / 64.0;
const NU: f64 = 0.125;
const ETA: f64 = 0.0625;
const LIMITS: CoupledHallLimits = CoupledHallLimits {
    max_iterations: NonZeroU32::new(32).unwrap(),
    velocity_residual: 1e-12,
    magnetic_residual: 1e-12,
    velocity_divergence: 1e-12,
    magnetic_divergence: 1e-12,
    energy_balance: 1e-12,
    relaxation: 1.0,
};

fn initial() -> CoupledHallState {
    let grid = HallCtGridLimits { max_sites: 8 };
    let model = CoupledHallSpec::uniform(
        [2; 3],
        [1.0; 3],
        [1.0, 0.5, 0.0],
        1.0,
        1.0,
        NU,
        0.25,
        ETA,
        grid,
    )
    .unwrap()
    .build(grid)
    .unwrap();
    let flux = (0..8)
        .map(|i| {
            let bit = |axis| f64::from((i >> axis) & 1_i32);
            [1.0 + bit(1) / 8.0, 0.5 - bit(2) / 16.0, bit(0) / 32.0]
        })
        .collect();
    CoupledHallState::new(model, vec![[0.0; 3]; 8], flux, 0.0, 0.0, 0.0).unwrap()
}

fn q(x: f64) -> Q {
    Q::from_float(x).unwrap()
}

fn check_bound(value: Q, limit: f64) {
    assert!(
        -q(limit) <= value && value <= q(limit),
        "{value} outside ±{limit}"
    );
}

fn check_ceiling(value: &Q, word: Option<f64>) {
    if let Some(x) = word {
        assert!(x.is_finite() && !x.is_sign_negative());
        assert!(&q(x) >= value && &q(x.next_down()) < value);
    } else {
        assert!(value > &q(f64::MAX));
    }
}

struct Fields {
    u: Vec<[Q; 3]>,
    b: Vec<[Q; 3]>,
}

impl Fields {
    fn read(s: &CoupledHallState) -> Self {
        let read = |v: &[[f64; 3]]| v.iter().map(|row| row.map(q)).collect();
        Self {
            u: read(s.velocity()),
            b: read(s.flux()),
        }
    }

    fn energy(&self) -> Q {
        self.b
            .iter()
            .chain(&self.u)
            .flatten()
            .map(|x| x * x)
            .sum::<Q>()
            * q(0.5)
    }

    // On a 2³ torus, flipping the axis bit gives either neighbor.
    fn losses(&self, next: &Self) -> Q {
        let diff = |a: &[[Q; 3]], b: &[[Q; 3]], i: usize, axis: usize, component: usize| {
            let j = i ^ (1 << axis);
            ((&a[j][component] + &b[j][component]) - (&a[i][component] + &b[i][component])) * q(0.5)
        };
        let mut loss = Q::default();
        for i in 0..8 {
            for a in 0..3 {
                for d in 0..3 {
                    let du = diff(&self.u, &next.u, i, a, d);
                    loss += q(NU) * &du * du;
                }
                let b = (a + 1) % 3;
                let c = (a + 2) % 3;
                let curl = diff(&self.b, &next.b, i, b, c) - diff(&self.b, &next.b, i, c, b);
                loss += q(ETA) * &curl * curl;
            }
        }
        loss * q(DT)
    }

    fn check_flux(&self, next: &Self, bounds: DriftBounds) {
        let delta = |i: usize, a: usize| &next.b[i][a] - &self.b[i][a];
        for a in 0..3 {
            for side in [0, 1] {
                let cut = (0..8).filter(|i| (i >> a) & 1 == side);
                let mean = cut.map(|i| delta(i, a)).sum::<Q>() * q(0.25);
                check_bound(mean, bounds.mean_flux());
            }
        }
        for i in 0..8 {
            let change = (0..3).map(|a| delta(i ^ (1 << a), a) - delta(i, a)).sum();
            check_bound(change, bounds.divergence());
        }
    }
}

#[test]
fn every_prefix_bounds_exact_cut_means_divergences_and_dissipative_energy_closure() {
    let mut state = initial();
    let mut workspace = CoupledHallWorkspace::for_model(state.model()).unwrap();
    let mut budget = HallCtBudget::new(10_000_000);
    let mut run = CoupledTrajectory::new(&mut state);
    let start = Fields::read(run.state());
    let mut last = Fields::read(run.state());
    let (mut residual, mut defect, mut losses) = (Q::default(), Q::default(), Q::default());
    for i in 1..=8 {
        let r = run
            .advance(DT, LIMITS, &mut workspace, &mut budget)
            .unwrap();
        let b = run.bounds().unwrap();
        assert_eq!((b.start_step(), b.end_step()), (0, i));
        residual += q(r.max_magnetic_residual());
        defect += q(r.energy().total_energy_defect());
        check_ceiling(&residual, Some(b.mean_flux()));
        check_ceiling(&(&residual * q(6.0)), Some(b.divergence()));
        check_ceiling(&defect, Some(b.energy_balance()));

        let current = Fields::read(run.state());
        start.check_flux(&current, b);
        losses += last.losses(&current);
        check_bound(
            current.energy() - start.energy() + &losses,
            b.energy_balance(),
        );
        last = current;
    }
    assert!(losses > q(0.0) && residual > q(0.0) && defect > q(0.0));
}

fn frame(s: &CoupledHallState) -> Vec<u8> {
    let mut out = Vec::new();
    Frame::coupled(s).write_to(&mut out).unwrap();
    out
}

#[test]
fn restart_opens_an_empty_segment_and_refused_steps_leave_it_contiguous() {
    let mut state = initial();
    let mut workspace = CoupledHallWorkspace::for_model(state.model()).unwrap();
    let mut budget = HallCtBudget::new(10_000_000);
    state
        .advance(DT, LIMITS, &mut workspace, &mut budget)
        .unwrap();
    let mut resumed = read_coupled(
        &frame(&state)[..],
        state.model().clone(),
        Limits {
            sites: 8,
            bytes: 1024,
        },
        CoupledBounds {
            velocity_divergence: 1e-12,
            magnetic_divergence: 1e-12,
            mean_pressure: 1e-12,
        },
    )
    .unwrap();
    let mut run = CoupledTrajectory::new(&mut resumed);
    assert_eq!(
        run.bounds(),
        Ok(DriftBounds {
            start_step: 1,
            end_step: 1,
            mean_flux: 0.0,
            divergence: 0.0,
            energy_balance: 0.0,
        })
    );
    for step in 2..=4 {
        let before = run.bounds();
        let bytes = frame(run.state());
        assert!(
            run.advance(DT, LIMITS, &mut workspace, &mut HallCtBudget::new(0))
                .is_err()
        );
        assert_eq!(run.bounds(), before);
        assert_eq!(frame(run.state()), bytes);
        let expected = state
            .advance(DT, LIMITS, &mut workspace, &mut budget)
            .unwrap();
        assert_eq!(
            run.advance(DT, LIMITS, &mut workspace, &mut budget)
                .unwrap(),
            expected
        );
        let b = run.bounds().unwrap();
        assert_eq!((b.start_step(), b.end_step()), (1, step));
    }
    assert_eq!(frame(&resumed), frame(&state));
}

#[test]
fn tiny_tail_carries_across_binades_and_six_times_is_rounded_only_once() {
    let mut state = initial();
    let mut run = CoupledTrajectory::new(&mut state);
    run.residual.add(1.0);
    run.residual.add(f64::from_bits(1));
    run.defect.add(2.0_f64.next_down());
    run.defect.add(f64::from_bits(1));
    let b = run.bounds().unwrap();
    assert_eq!(b.mean_flux(), 1.0_f64.next_up());
    assert_eq!(b.divergence(), 6.0_f64.next_up());
    assert_eq!(b.energy_balance(), 2.0);
}

#[test]
fn overflow_is_a_readout_error_and_cannot_return_a_finite_underestimate() {
    let mut state = initial();
    let mut run = CoupledTrajectory::new(&mut state);
    run.defect.add(f64::MAX);
    assert_eq!(run.bounds().unwrap().energy_balance(), f64::MAX);
    run.defect.add(f64::from_bits(1));
    assert_eq!(run.bounds(), Err(DriftOverflow::Energy));
    run.residual.add(f64::MAX);
    assert_eq!(run.bounds(), Err(DriftOverflow::Divergence));
    run.residual.add(f64::from_bits(1));
    assert_eq!(run.bounds(), Err(DriftOverflow::MeanFlux));
    assert_eq!(run.state().step(), 0);
}

proptest! {
    #[test]
    fn readout_is_the_least_covering_word_or_refuses_exact_overflow(
        words in prop::collection::vec(0..=f64::MAX.to_bits(), 0..16)
    ) {
        let mut sum = ExactWordSum::new();
        let mut exact = Q::default();
        for word in words {
            let x = f64::from_bits(word);
            sum.add(x);
            exact += q(x);
        }
        let units = sum.into_bigint();
        for scale in [1u8, 6] {
            check_ceiling(&(&exact * q(f64::from(scale))), ceiling(&(units.magnitude() * scale)));
        }
    }
}

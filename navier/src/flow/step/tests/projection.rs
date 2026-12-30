//! Follow one periodic face through a stage update and pressure correction.
//! The prescribed potentials need not come from an exact solve.

use navier_core::staggered::{Cells, Faces, subtract_gradient};
use proptest::array::uniform3;

use super::*;

struct Sample {
    increment: BigRational,
    work: BigRational,
    propagated: BigRational,
}

// The defect uses effective rates multiplied by dt. Evaluate the signed
// balance independently of its expansion in per-write errors.
fn energy_drift(base: f64, after: f64, stages: [Sample; 3]) -> BigRational {
    let change = (exact(after).pow(2) - exact(base).pow(2)) / BigInt::from(2);
    let work: BigRational = stages.iter().map(|s| &s.work).sum();
    let allowance: BigRational = stages.iter().map(|s| &s.propagated).sum();
    let [a, b, c] = stages.each_ref().map(|s| &s.increment);
    let defect = (exact(3.0) * (a - b).pow(2)
        + exact(2.0) * (exact(2.0) * c - a - b) * (exact(4.0) * c + a + b))
        / BigInt::from(72);
    let gap = change - work - defect;

    let linear = abs(exact(after) - b - c) * &stages[0].propagated
        + abs(exact(after) - c) * &stages[1].propagated
        + abs(exact(after)) * &stages[2].propagated;
    assert!(gap <= linear);
    assert!(gap >= -linear - allowance.pow(2) / BigInt::from(2));
    gap
}

fn projected(base: f64, dt: f64, h: f64, inputs: [[f64; 3]; 3]) -> (f64, BigRational) {
    let layout = Layout::new([3, 4], [1.0, 4.0 * h], [Ends::Periodic; 2]).unwrap();
    let g = 1.0 / layout.spacing()[1];
    let mut pressure = Cells::zeros(&layout).unwrap();
    let mut scratch = Faces::zeros(&layout).unwrap();
    for (_, row) in scratch.rows_mut() {
        row.fill(f64::NAN);
    }
    let mut state = scratch.close();
    let mut target = exact(base);
    let stages = from_fn(|j| {
        let stage = Stage::ORDER[j];
        let [rate, lo, hi] = inputs[j];
        let current = state.faces().get(1, [0, 0]).unwrap();
        let (ideal, update) = stage_estimate(stage, base, current, dt, rate).unwrap();
        state.update(|faces| {
            for (_, row) in faces.rows_mut() {
                stage.update(dt, row, &[base; 4], &[rate; 4]);
            }
        });
        let predicted = state.faces().get(1, [0, 0]).unwrap();
        pressure.values_mut()[0] = hi;
        pressure.values_mut()[3] = lo;
        state.update(|faces| {
            for part in faces.parts_mut(2) {
                subtract_gradient(&pressure, part).unwrap();
            }
        });
        let actual = state.faces().get(1, [0, 0]).unwrap();
        let correction = exact(g) * (exact(hi) - exact(lo));
        let product = g * (hi - lo);
        let gradient = cost(&(exact(g) * exact(hi - lo))) + exact(g) * add_cost(hi, -lo);
        let charge = update + gradient + add_cost(predicted, -product);
        assert!(abs(exact(actual) - (ideal - &correction)) <= charge);

        let write = match stage {
            Stage::First => BigRational::new(1.into(), 6.into()),
            Stage::Second => BigRational::new(2.into(), 3.into()),
            Stage::Third => exact(1.0),
        };
        let weight = BigRational::new(stage.weight().into(), Stage::DIVISOR.into());
        let sample = if j == 0 { base } else { current };
        let weighted = &weight * exact(dt) * exact(rate) - &write * correction;
        target += &weighted;
        Sample {
            increment: &weighted / weight,
            work: exact(sample) * weighted,
            propagated: write * charge,
        }
    });
    let after = state.faces().get(1, [0, 0]).unwrap();
    let allowance = stages.iter().map(|s| &s.propagated).sum();
    assert!(abs(exact(after) - target) <= allowance);
    (after, energy_drift(base, after, stages))
}

#[test]
fn a_subnormal_span_never_divides_the_pressure_potential() {
    let dt = f64::from_bits(1);
    let inputs = [[0.0, 0.0, 6.0], [0.0, 0.0, 3.0], [0.0, 0.0, 5.0]];
    assert!((6.0 / dt).is_infinite());
    assert_eq!(projected(0.0, dt, 1.0, inputs).0, -8.0);
}

#[test]
fn cancellation_leaves_only_the_negative_square_of_the_share_error() {
    let mut inputs = [[0.0; 3]; 3];
    inputs[2] = [1.0, 0.0, 2.0 / 3.0];
    let (after, gap) = projected(0.0, 1.0, 1.0, inputs);
    assert_eq!(after, 0.0);
    let shortfall = BigRational::new(1.into(), BigInt::from(3) << 53);
    assert_eq!(gap, -shortfall.pow(2) / BigInt::from(2));
}

// Leave room for the pressure difference, scaling and all three blends.
fn sample() -> impl Strategy<Value = f64> {
    (0..(2039_u64 << 52), any::<bool>())
        .prop_map(|(bits, neg)| f64::from_bits(bits | (u64::from(neg) << 63)))
}

proptest! {
    #[test]
    fn pressure_and_stage_rounding_bound_the_assembled_face(
        base in sample(),
        span in 1..=1.0_f64.to_bits(),
        h in 0.5..1.5_f64,
        inputs in uniform3(uniform3(sample())),
    ) {
        projected(base, f64::from_bits(span), h, inputs);
    }
}

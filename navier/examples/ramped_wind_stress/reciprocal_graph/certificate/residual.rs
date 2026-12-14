use super::super::{
    TraceInterval,
    decision::{
        RADAU_INVERSE_DENOMINATOR, RADAU_INVERSE_NUMERATORS, RADAU_WEIGHT_DENOMINATOR,
        RADAU_WEIGHT_NUMERATORS,
    },
};
use super::{Audit, Error, ExactState, arithmetic::Bounds, dot};
use crate::comparison::common_denominator;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;

/// Borrow the one common trace used for normal flux and reciprocal pressure.
pub(crate) struct Trace<'a> {
    rows: &'a [Vec<TraceInterval>],
    exponent: i32,
}

impl<'a> Trace<'a> {
    pub(super) fn new(
        rows: &'a [Vec<TraceInterval>],
        velocities: usize,
        heights: usize,
    ) -> Result<Self, Error> {
        if rows.len() != heights || rows.iter().any(|row| row.len() != velocities) {
            return Err(Error::IncompleteTrace);
        }
        let mut exponent = 0;
        for entry in rows.iter().flatten() {
            if !entry.lower.is_finite() || !entry.upper.is_finite() || entry.lower > entry.upper {
                return Err(Error::InvalidTraceInterval);
            }
            for word in [entry.lower, entry.upper] {
                exponent = exponent.min(dyadic_parts(word).1);
            }
        }
        Ok(Self { rows, exponent })
    }

    fn contributions(
        &self,
        velocity: IntegerWeights,
        pressure: IntegerWeights,
    ) -> (Vec<IntegerBounds>, Vec<IntegerBounds>) {
        let mut momentum = vec![IntegerBounds::default(); velocity.numerators.len()];
        let mut kinematics = vec![IntegerBounds::default(); pressure.numerators.len()];
        for ((row, pressure), normal) in self
            .rows
            .iter()
            .zip(pressure.numerators)
            .zip(&mut kinematics)
        {
            for ((entry, velocity), force) in
                row.iter().zip(&velocity.numerators).zip(&mut momentum)
            {
                if entry.lower == 0.0 && entry.upper == 0.0 {
                    continue;
                }
                let numerators = [entry.lower, entry.upper].map(|word| {
                    let (mantissa, exponent) = dyadic_parts(word);
                    BigInt::from(mantissa) << (exponent - self.exponent) as usize
                });
                normal.add_product(&numerators, velocity);
                force.add_product(&numerators, &pressure);
            }
        }
        (momentum, kinematics)
    }

    /// Enclose the paired actions B^T pressure and B velocity using the same trace.
    pub(crate) fn actions(&self, velocity: Vec<Q>, pressure: Vec<Q>) -> (Vec<Bounds>, Vec<Bounds>) {
        let velocity = IntegerWeights::new(velocity);
        let pressure = IntegerWeights::new(pressure);
        let momentum_denominator = &pressure.denominator << (-self.exponent) as usize;
        let height_denominator = &velocity.denominator << (-self.exponent) as usize;
        let (momentum, kinematics) = self.contributions(velocity, pressure);
        let convert = |values: Vec<IntegerBounds>, denominator| {
            values
                .into_iter()
                .map(|value| value.offset(Q::ZERO, denominator))
                .collect()
        };
        (
            convert(momentum, &momentum_denominator),
            convert(kinematics, &height_denominator),
        )
    }
}

/// Finite binary64 word as an integer mantissa times 2^exponent, including
/// signed zero and subnormal words. Remove trailing zeros before choosing a grid.
fn dyadic_parts(word: f64) -> (i64, i32) {
    let bits = word.to_bits();
    let biased = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, exponent) = if biased == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), biased - 1075)
    };
    if mantissa == 0 {
        return (0, 0);
    }
    let zeros = mantissa.trailing_zeros();
    let magnitude = (mantissa >> zeros) as i64;
    let signed = if bits >> 63 == 0 {
        magnitude
    } else {
        -magnitude
    };
    (signed, exponent + zeros as i32)
}

#[derive(Clone, Default)]
struct IntegerBounds([BigInt; 2]);

impl IntegerBounds {
    fn add_product(&mut self, other: &[BigInt; 2], scale: &BigInt) {
        let [mut lower, mut upper] = other.each_ref();
        match scale.sign() {
            Sign::NoSign => return,
            Sign::Minus => std::mem::swap(&mut lower, &mut upper),
            Sign::Plus => {}
        }
        self.0[0] += lower * scale;
        self.0[1] += upper * scale;
    }

    fn offset(self, base: Q, denominator: &BigInt) -> Bounds {
        Bounds(
            self.0
                .map(|entry| &base + Q::new(entry, denominator.clone())),
        )
    }
}

struct IntegerWeights {
    numerators: Vec<BigInt>,
    denominator: BigInt,
}

impl IntegerWeights {
    fn new(values: Vec<Q>) -> Self {
        let denominator = common_denominator(values.iter());
        let numerators = values
            .into_iter()
            .map(|value| value.numer() * (&denominator / value.denom()))
            .collect();
        Self {
            numerators,
            denominator,
        }
    }
}

fn difference_row(source: &[Q], stages: [&[Q]; 2], row: &[Q; 2]) -> Vec<Q> {
    let [a, b] = row.each_ref();
    source
        .iter()
        .zip(stages[0])
        .zip(stages[1])
        .map(|((source, first), second)| a * (first - source) + b * (second - source))
        .collect()
}

pub(super) fn square_upper(
    audit: &Audit<'_>,
    source: &ExactState,
    stages: &[ExactState; 2],
    wind: &[Vec<Q>; 2],
) -> Q {
    let Audit {
        problem,
        mass,
        trace,
    } = audit;
    RADAU_WEIGHT_NUMERATORS
        .into_iter()
        .enumerate()
        .map(|(at, weight)| {
            let inv = RADAU_INVERSE_NUMERATORS[at]
                .map(|numerator| Q::new(numerator.into(), RADAU_INVERSE_DENOMINATOR.into()));
            let dv = difference_row(
                &source.velocity,
                stages.each_ref().map(|s| s.velocity.as_slice()),
                &inv,
            );
            let dh = difference_row(
                &source.height,
                stages.each_ref().map(|s| s.height.as_slice()),
                &inv,
            );

            // Both trace actions sum signed integer bounds on a common denominator.
            // Only the final sums become rationals, so no dense rational product is stored.
            let stage = &stages[at];
            let velocity = IntegerWeights::new(
                stage
                    .velocity
                    .iter()
                    .map(|v| -&problem.duration * v)
                    .collect(),
            );
            let pressure = IntegerWeights::new(
                stage
                    .height
                    .iter()
                    .zip(&problem.restoring)
                    .map(|(h, c)| &problem.duration * h * c)
                    .collect(),
            );
            let momentum_denominator = &pressure.denominator << (-trace.exponent) as usize;
            let height_denominator = &velocity.denominator << (-trace.exponent) as usize;
            let (momentum, kinematics) = trace.contributions(velocity, pressure);

            // r_v = M R (v-v0) + D (K v + B^T C h - f), r_h = R (h-h0) - D B v.
            let weak_residual = problem
                .mass
                .iter()
                .zip(&problem.viscosity)
                .zip(&wind[at])
                .zip(momentum)
                .map(|(((m, k), f), graph)| {
                    let base = dot(m, &dv) + &problem.duration * (dot(k, &stage.velocity) - f);
                    graph.offset(base, &momentum_denominator)
                })
                .collect();
            let height_square: Q = kinematics
                .into_iter()
                .zip(dh)
                .zip(&problem.restoring)
                .map(|((graph, base), c)| {
                    graph.offset(base, &height_denominator).square_upper() * c
                })
                .sum();
            (mass.dual_square_upper(weak_residual) + height_square)
                * Q::new(weight.into(), RADAU_WEIGHT_DENOMINATOR.into())
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binary64_trace_endpoints_decode_exactly() {
        for value in [
            0.0,
            -0.0,
            f64::from_bits(1),
            -f64::from_bits(17),
            f64::MIN_POSITIVE,
            -1.25,
            0.1,
            8.0,
            f64::MAX,
        ] {
            let (mantissa, exponent) = dyadic_parts(value);
            let decoded = if exponent < 0 {
                Q::new(mantissa.into(), BigInt::from(1) << exponent.unsigned_abs())
            } else {
                Q::from_integer(BigInt::from(mantissa) << exponent as usize)
            };
            assert_eq!(decoded, Q::from_float(value).unwrap());
        }
    }

    #[test]
    fn graph_interval_multiplies_reciprocal_rows_with_correct_signs() {
        let rows = vec![vec![TraceInterval {
            lower: -1.0,
            upper: 3.0,
        }]];
        let trace = Trace::new(&rows, 1, 1).unwrap();
        let integer = |n: i32| Q::from_integer(n.into());
        let velocity = IntegerWeights::new(vec![integer(-2)]);
        let pressure = IntegerWeights::new(vec![integer(5)]);
        let (force, flux) = trace.contributions(velocity, pressure);
        assert_eq!(force[0].0, [-5, 15].map(BigInt::from));
        assert_eq!(flux[0].0, [-6, 2].map(BigInt::from));
    }
}

use super::comparison::{
    CURL_COMPONENTS, CURL_TOLERANCE_DENOMINATOR, DifferenceInterval, ModalCurlDifference, PHASES,
    ToleranceDecision, common_denominator, tolerance,
};
use super::{CELLS, VerticalOrder, boundary_time, order_words};
use navier::free_surface::response::{
    CellLocalTime, MAX_VERTICAL, PROBE_POINT_FRACTIONAL_BITS, VorticityDepth,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use std::array::from_fn;
use std::io::{self, Write};

// Eight first-column poloidal shapes have degree at most nine in r, and
// eight transverse shapes have degree at most eight. Curl differentiates
// these shapes or scales them by wave numbers. The Radau cell is quadratic.
const DEPTHS: usize = MAX_VERTICAL + 2;
const DEPTH_SIXTEENTHS: [u8; DEPTHS] = [0, 1, 2, 4, 6, 8, 10, 12, 14, 16];
const MIDDLE_DEPTH_INDEX: usize = 5;
pub(super) const MIDDLE_DEPTH: f64 = DEPTH_SIXTEENTHS[MIDDLE_DEPTH_INDEX] as f64 / 16.0;
const TIME_HALVES: [u8; 3] = [0, 1, 2];

pub(super) fn time_nodes() -> [CellLocalTime; 3] {
    TIME_HALVES.map(|node| CellLocalTime::new(f64::from(node) / 2.0).expect("exact curl time node"))
}

fn rational_nodes<const N: usize>(words: [u8; N], denominator: u8) -> [BigRational; N] {
    words.map(|word| BigRational::new(word.into(), denominator.into()))
}

fn lagrange_basis<const N: usize>(nodes: &[BigRational; N], i: usize) -> [BigRational; N] {
    let mut coefficients = from_fn(|_| BigRational::ZERO);
    let mut denominator = BigRational::from_integer(1.into());
    coefficients[0] = denominator.clone();
    for (degree, (_, node)) in nodes
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != i)
        .enumerate()
    {
        // Multiply by (X - node), updating the coefficients from high to low.
        for power in (1..=degree + 1).rev() {
            coefficients[power] = &coefficients[power - 1] - node * &coefficients[power];
        }
        coefficients[0] *= -node;
        denominator *= &nodes[i] - node;
    }
    coefficients.map(|coefficient| coefficient / &denominator)
}

/// Integral of each pair of Lagrange basis polynomials on [0, 1].
struct Gram<const N: usize> {
    numerators: [[BigInt; N]; N],
    denominator: BigInt,
}

impl<const N: usize> Gram<N> {
    fn new(nodes: &[BigRational; N]) -> Self {
        let basis: [[BigRational; N]; N] = from_fn(|i| lagrange_basis(nodes, i));
        let weights: [[BigRational; N]; N] = from_fn(|i| {
            from_fn(|j| {
                let mut integral = BigRational::ZERO;
                for (p, a) in basis[i].iter().enumerate() {
                    for (q, b) in basis[j].iter().enumerate() {
                        integral += a * b / BigInt::from(p + q + 1);
                    }
                }
                integral
            })
        });
        let denominator = common_denominator(weights.iter().flatten());
        let numerators =
            weights.map(|row| row.map(|weight| weight.numer() * (&denominator / weight.denom())));
        Self {
            numerators,
            denominator,
        }
    }
}

pub(super) struct VolumeCurlRule {
    depth: Gram<DEPTHS>,
    time: Gram<3>,
}

impl VolumeCurlRule {
    pub(super) fn new() -> Self {
        Self {
            depth: Gram::new(&rational_nodes(DEPTH_SIXTEENTHS, 16)),
            time: Gram::new(&rational_nodes(TIME_HALVES, 2)),
        }
    }

    fn square_integral(&self, values: [[&BigRational; 3]; DEPTHS]) -> BigRational {
        // Lift the samples and both Gram matrices to integers. The tensor
        // form is sum s[i,j] G_depth[i,k] G_time[j,l] s[k,l]. First apply
        // G_time within each row, then contract the depth pairs.
        let denominator = common_denominator(values.iter().flatten().copied());
        let values =
            values.map(|row| row.map(|sample| sample.numer() * (&denominator / sample.denom())));
        let time_weighted = values.each_ref().map(|row| {
            self.time.numerators.each_ref().map(|weights| {
                weights
                    .iter()
                    .zip(row)
                    .map(|(weight, sample)| weight * sample)
                    .sum::<BigInt>()
            })
        });
        let mut integral = BigInt::ZERO;
        for (row, weights) in values.iter().zip(&self.depth.numerators) {
            for (other, weight) in time_weighted.iter().zip(weights) {
                let dot: BigInt = row.iter().zip(other).map(|(a, b)| a * b).sum();
                integral += weight * dot;
            }
        }
        assert!(
            integral >= BigInt::ZERO,
            "negative integral of squared curl"
        );
        BigRational::new(
            integral,
            &denominator * &denominator * &self.depth.denominator * &self.time.denominator,
        )
    }

    /// Read 30 depth and time pairs from one matched successor pair. Return the
    /// depth-1/2 samples so the point reports can reuse the same readings.
    pub(super) fn measure(
        &self,
        boundary: usize,
        mut sample: impl FnMut(VorticityDepth, CellLocalTime) -> io::Result<ModalCurlDifference>,
    ) -> io::Result<(VolumeCurlRow, [ModalCurlDifference; 3])> {
        let [start, middle, end] = time_nodes();
        let mut grid = Vec::with_capacity(DEPTHS);
        for node in DEPTH_SIXTEENTHS {
            let depth = VorticityDepth::new(f64::from(node) / 16.0).expect("exact curl depth node");
            grid.push([
                sample(depth, start)?,
                sample(depth, middle)?,
                sample(depth, end)?,
            ]);
        }

        // Full-period Parseval uses the six orthonormal real phases directly.
        let components = from_fn(|axis| {
            (0..PHASES)
                .map(|phase| {
                    self.square_integral(from_fn(|i| {
                        grid[i].each_ref().map(|sample| &sample[axis][phase])
                    }))
                })
                .sum()
        });
        Ok((
            VolumeCurlRow {
                boundary,
                components,
            },
            grid.swap_remove(MIDDLE_DEPTH_INDEX),
        ))
    }
}

#[cfg(test)]
#[path = "volume_curl/blind_probe.rs"]
mod blind_probe;
#[cfg(test)]
#[path = "volume_curl/tests.rs"]
mod tests;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct VolumeCurlRow {
    boundary: usize,
    components: [BigRational; 3],
}

fn rms_decision(mean_square: &BigRational, squared_tolerance: &BigRational) -> ToleranceDecision {
    if mean_square <= squared_tolerance {
        ToleranceDecision::Within
    } else {
        ToleranceDecision::Exceeds
    }
}

impl VolumeCurlRow {
    fn total(&self) -> BigRational {
        self.components.iter().sum()
    }

    fn write(&self, writer: &mut impl Write, squared_tolerance: &BigRational) -> io::Result<()> {
        let start = boundary_time(self.boundary);
        let end = boundary_time(self.boundary + 1);
        let total = self.total();
        for (component, mean_square) in CURL_COMPONENTS
            .into_iter()
            .chain(["curl_total"])
            .zip(self.components.iter().chain([&total]))
        {
            let [lower, upper] = DifferenceInterval::new(mean_square.clone(), mean_square.clone())
                .outward_words(PROBE_POINT_FRACTIONAL_BITS);
            let decision = rms_decision(mean_square, squared_tolerance);
            writeln!(
                writer,
                "{},{start},{end},{component},{mean_square},{lower},{upper},{decision}",
                self.boundary
            )?;
        }
        Ok(())
    }
}

pub(super) struct VolumeCurlReport {
    orders: [VerticalOrder; 2],
    pub(super) rows: Vec<VolumeCurlRow>,
}

impl VolumeCurlReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [source, target] = self.orders.map(order_words);
        let [sp, st] = source;
        let [tp, tt] = target;
        let limit = tolerance(CURL_TOLERANCE_DENOMINATOR);
        let squared_tolerance = &limit * &limit;
        writeln!(writer)?;
        writeln!(writer, "Matched full-volume curl difference")?;
        writeln!(
            writer,
            "Each boundary compares two independent trials from rest in order {sp}/{st}, with a transfer to {tp}/{tt} in the candidate and a same-order handoff in the control."
        )?;
        writeln!(
            writer,
            "Each row averages the squared candidate-minus-control curl over one full horizontal period per axis, reference depth r from 0 to 1, and successor-cell time theta from 0 to 1."
        )?;
        writeln!(
            writer,
            "The full-period average uses Parseval over all six orthonormal real phases. The depth and time integrals use exact Lagrange Gram matrices with ten dyadic depths and three cell-time nodes."
        )?;
        writeln!(
            writer,
            "Mean squares are exact rationals in s^-2. Divide the outward Q64 endpoints by 2^64. Decisions compare the unrounded mean squares with (1/{CURL_TOLERANCE_DENOMINATOR} s^-1)^2 and include equality."
        )?;
        writeln!(
            writer,
            "The component decisions apply the RMS limit separately. The curl_total row sums all three component mean squares and applies the same limit to the vector RMS."
        )?;
        writeln!(
            writer,
            "boundary,cell_start_s,cell_end_s,component,mean_square_exact_s-2,mean_square_lower_q64_s-2,mean_square_upper_q64_s-2,rms_decision"
        )?;
        for row in &self.rows {
            row.write(writer, &squared_tolerance)?;
        }
        Ok(())
    }
}

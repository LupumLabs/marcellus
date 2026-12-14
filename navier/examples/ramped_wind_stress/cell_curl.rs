use super::comparison::{
    CURL_COMPONENTS, CURL_TOLERANCE_DENOMINATOR, DifferenceInterval, ModalCurlDifference, PHASES,
    PhaseBox, PhaseCoefficients, ToleranceDecision, first_exceedance, point_interval, tolerance,
};
use super::{CELLS, VerticalOrder, boundary_time, order_words};
use navier::free_surface::response::PROBE_POINT_FRACTIONAL_BITS;
use num_bigint::BigInt;
use num_rational::BigRational;
use std::{
    collections::BTreeSet,
    io::{self, Write},
};

#[derive(Default)]
struct Quadratic {
    constant: BigRational,
    linear: BigRational,
    quadratic: BigRational,
}

impl Quadratic {
    /// The readings at 0, 1/2 and 1 uniquely determine the degree-at-most-two curl.
    fn through_nodes([start, middle, end]: [&BigRational; 3]) -> Self {
        let two = BigInt::from(2);
        Self {
            constant: start.clone(),
            linear: middle * BigInt::from(4) - start * BigInt::from(3) - end,
            quadratic: (start + end - middle * &two) * &two,
        }
    }

    fn at(&self, theta: &BigRational) -> BigRational {
        &self.constant + theta * (&self.linear + theta * &self.quadratic)
    }

    fn stationary(&self) -> Option<BigRational> {
        if self.quadratic == BigRational::ZERO {
            return None;
        }
        Some(-&self.linear / (&self.quadratic * BigInt::from(2)))
    }
}

fn corner_polynomial(
    coefficients: &[Quadratic; PHASES],
    phases: &PhaseBox,
    corner: usize,
) -> Quadratic {
    let mut sum = Quadratic::default();
    for (index, (coefficient, phase)) in coefficients.iter().zip(phases).enumerate() {
        let weight = &phase[(corner >> index) & 1];
        sum.constant += &coefficient.constant * weight;
        sum.linear += &coefficient.linear * weight;
        sum.quadratic += &coefficient.quadratic * weight;
    }
    sum
}

#[derive(Debug, PartialEq, Eq)]
struct Exposure {
    peak: DifferenceInterval,
    start: DifferenceInterval,
    witness: BigRational,
}

impl Exposure {
    fn compare(nodes: [&PhaseCoefficients; 3], phases: &PhaseBox) -> Self {
        let coefficients =
            std::array::from_fn(|phase| Quadratic::through_nodes(nodes.map(|node| &node[phase])));
        let end = BigRational::from_integer(1.into());
        let mut times = BTreeSet::from([end.clone()]);
        let mut upper = BigRational::ZERO;

        // At every fixed theta, a linear form in the six shared phase values
        // reaches both extremes at corners. Each corner holds those values
        // fixed across the whole cell, so endpoints and its vertex suffice.
        for corner in 0..(1 << PHASES) {
            let polynomial = corner_polynomial(&coefficients, phases, corner);
            upper = upper
                .max(magnitude(polynomial.constant.clone()))
                .max(magnitude(polynomial.at(&end)));
            if let Some(theta) = polynomial
                .stationary()
                .filter(|theta| theta > &BigRational::ZERO && theta < &end)
            {
                upper = upper.max(magnitude(polynomial.at(&theta)));
                times.insert(theta);
            }
        }

        // Each time certifies a lower bound using the distance of its signed
        // interval from zero. Ascending times break ties in favor of the first.
        let start = point_interval(nodes[0], phases).absolute();
        let mut lower = start.lower().clone();
        let mut witness = BigRational::ZERO;
        for theta in times {
            let values = coefficients
                .each_ref()
                .map(|coefficient| coefficient.at(&theta));
            let interval = point_interval(&values, phases).absolute();
            if interval.lower() > &lower {
                lower = interval.lower().clone();
                witness = theta;
            }
        }

        Self {
            peak: DifferenceInterval::new(lower, upper),
            start,
            witness,
        }
    }

    fn concealed_at_start(&self, tolerance: &BigRational) -> bool {
        self.start.decision(tolerance) == ToleranceDecision::Within
            && self.peak.decision(tolerance) == ToleranceDecision::Exceeds
    }
}

fn magnitude(value: BigRational) -> BigRational {
    if value < BigRational::ZERO {
        -value
    } else {
        value
    }
}

pub(super) struct CellCurlRow {
    boundary: usize,
    components: [Exposure; 3],
}

impl CellCurlRow {
    pub(super) fn compare(
        boundary: usize,
        nodes: [&ModalCurlDifference; 3],
        phases: &PhaseBox,
    ) -> Self {
        Self {
            boundary,
            components: std::array::from_fn(|axis| {
                Exposure::compare(nodes.map(|node| &node[axis]), phases)
            }),
        }
    }

    #[cfg(test)]
    pub(super) fn peak(&self, component: usize) -> &DifferenceInterval {
        &self.components[component].peak
    }

    fn write(&self, writer: &mut impl Write, tolerance: &BigRational) -> io::Result<()> {
        let start = boundary_time(self.boundary);
        let end = boundary_time(self.boundary + 1);
        for (component, exposure) in CURL_COMPONENTS.into_iter().zip(&self.components) {
            let [peak_lo, peak_hi] = exposure.peak.outward_words(PROBE_POINT_FRACTIONAL_BITS);
            let [start_lo, start_hi] = exposure.start.outward_words(PROBE_POINT_FRACTIONAL_BITS);
            let decision = exposure.peak.decision(tolerance);
            let start_decision = exposure.start.decision(tolerance);
            let concealed = exposure.concealed_at_start(tolerance);
            let witness = &exposure.witness;
            writeln!(
                writer,
                "{},{start},{end},{component},{peak_lo},{peak_hi},{decision},{witness},{start_lo},{start_hi},{start_decision},{concealed}",
                self.boundary,
            )?;
        }
        Ok(())
    }
}

pub(super) struct CellCurlReport {
    orders: [VerticalOrder; 2],
    pub(super) rows: Vec<CellCurlRow>,
}

impl CellCurlReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [source, target] = self.orders;
        let [sp, st] = order_words(source);
        let [tp, tt] = order_words(target);
        let tolerance = tolerance(CURL_TOLERANCE_DENOMINATOR);
        writeln!(writer)?;
        writeln!(writer, "Whole-cell matched curl exposure")?;
        writeln!(
            writer,
            "Each boundary compares two independent trials from rest in order {sp}/{st}, with a transfer to {tp}/{tt} in the candidate and a same-order handoff in the control."
        )?;
        writeln!(
            writer,
            "Each exposure covers the closed successor cell. The peak is the maximum absolute candidate-minus-hold curl at (1/8, 3/8) turns and normalized depth 1/2, using all catalogue modes."
        )?;
        writeln!(
            writer,
            "Decisions use the exact bounds and the inclusive tolerance of 1/{CURL_TOLERANCE_DENOMINATOR} s^-1 per component. Divide the outward Q64 bounds by 2^64 to read s^-1."
        )?;
        writeln!(
            writer,
            "Witness theta is an exact fraction of the successor cell at which the peak lower bound is certified. The summary orders exposures by handoff boundary."
        )?;
        writeln!(
            writer,
            "boundary,cell_start_s,cell_end_s,component,peak_lower_q64_s-1,peak_upper_q64_s-1,decision,witness_theta,start_lower_q64_s-1,start_upper_q64_s-1,start_decision,concealed_at_start"
        )?;
        for row in &self.rows {
            row.write(writer, &tolerance)?;
        }

        writeln!(
            writer,
            "First proven whole-cell exceedance and first unresolved cell before it, or across the scan if there is no proven exceedance. A concealed exceedance starts within tolerance at theta=0."
        )?;
        writeln!(
            writer,
            "component,first_proven_boundary,first_unresolved_boundary,first_concealed_boundary"
        )?;
        for (axis, component) in CURL_COMPONENTS.into_iter().enumerate() {
            let samples = self
                .rows
                .iter()
                .map(|row| (row.boundary, row.components[axis].peak.decision(&tolerance)));
            let (proven, unresolved) = first_exceedance(samples);
            let concealed = self
                .rows
                .iter()
                .find(|row| row.components[axis].concealed_at_start(&tolerance))
                .map(|row| row.boundary);
            write!(writer, "{component}")?;
            for boundary in [proven, unresolved, concealed] {
                match boundary {
                    Some(boundary) => write!(writer, ",{boundary}")?,
                    None => write!(writer, ",none")?,
                }
            }
            writeln!(writer)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "cell_curl/signed_ramp.rs"]
mod signed_ramp;
#[cfg(test)]
#[path = "cell_curl/tests.rs"]
mod tests;

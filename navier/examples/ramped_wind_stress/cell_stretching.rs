use super::stretching::sign_name;
use super::{CELLS, boundary_time, order_words};
use navier::free_surface::response::{VerticalOrder, Vorticity};
use num_bigint::Sign;
use num_rational::BigRational as Q;
use std::io::{self, Write};

#[path = "cell_stretching/polynomial.rs"]
mod polynomial;
#[path = "cell_stretching/sign.rs"]
mod sign;

pub(super) use polynomial::column_at_vertex;
use polynomial::{StretchingPolynomial, time_mean};
use sign::{OppositeDuration, TIME_BINS};

#[derive(Debug, PartialEq, Eq)]
pub(super) struct CellStretchingRow {
    boundary: usize,
    coefficients: [Q; 3],
    end_mid_depth_sign: [Sign; 2],
    end_column: [Q; 2],
    mid_depth_opposite: OppositeDuration,
    column_opposite: OppositeDuration,
}

impl CellStretchingRow {
    pub(super) fn compare(boundary: usize, readings: [&Vorticity<'_, '_>; 2]) -> Self {
        let depth = Q::new(1.into(), 2.into());
        let [
            (candidate_plane, candidate_column),
            (control_plane, control_column),
        ] = readings.map(|reading| {
            let polynomial = StretchingPolynomial::from_capture(reading);
            (polynomial.at_depth(&depth), polynomial.column())
        });
        let [candidate, control] = [&candidate_column, &control_column].map(time_mean);
        let difference = &candidate - &control;
        Self {
            boundary,
            coefficients: [candidate, control, difference],
            end_mid_depth_sign: [&candidate_plane, &control_plane]
                .map(|plane| plane.iter().sum::<Q>().numer().sign()),
            end_column: [&candidate_column, &control_column].map(|column| column.iter().sum()),
            mid_depth_opposite: OppositeDuration::bound(&candidate_plane, &control_plane),
            column_opposite: OppositeDuration::bound(&candidate_column, &control_column),
        }
    }

    pub(super) fn end_column(&self) -> &[Q; 2] {
        &self.end_column
    }

    fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let start = boundary_time(self.boundary);
        let end = boundary_time(self.boundary + 1);
        let [candidate, control, difference] = &self.coefficients;
        let [candidate_mid_sign, control_mid_sign] = self.end_mid_depth_sign.map(sign_name);
        let [candidate_end, control_end] = &self.end_column;
        let [candidate_end_sign, control_end_sign] = self
            .end_column
            .each_ref()
            .map(|value| sign_name(value.numer().sign()));
        let OppositeDuration {
            lower: mid_lower,
            upper: mid_upper,
        } = self.mid_depth_opposite;
        let OppositeDuration {
            lower: col_lower,
            upper: col_upper,
        } = self.column_opposite;
        writeln!(
            writer,
            "{},{start},{end},{candidate},{control},{difference},{candidate_mid_sign},{control_mid_sign},\
             {candidate_end},{control_end},{candidate_end_sign},{control_end_sign},{mid_lower},{mid_upper},{col_lower},{col_upper}",
            self.boundary
        )
    }
}

pub(super) struct CellStretchingReport {
    orders: [VerticalOrder; 2],
    pub(super) rows: Vec<CellStretchingRow>,
}

impl CellStretchingReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Matched full-cell vortex stretching")?;
        writeln!(
            writer,
            "Each boundary compares two independent trials from rest in order {sp}/{st}, with a transfer to {tp}/{tt} in the candidate and a same-order handoff in the control."
        )?;
        writeln!(
            writer,
            "The signed means average omega^T (grad u) omega over one full horizontal period per axis, normalized depth r from 0 to 1 and local cell time theta from 0 to 1."
        )?;
        writeln!(
            writer,
            "Divide each exact rational coefficient by sqrt(2) to obtain the signed mean in s^-3. Difference is candidate minus control."
        )?;
        writeln!(
            writer,
            "Endpoint columns compare the mid-depth and depth-averaged area means at theta=1."
        )?;
        writeln!(
            writer,
            "The opposite-sign bounds give fractions of the successor duration in units of 1/{TIME_BINS}, using the two area-mean polynomials at mid-depth and the two depth-averaged polynomials. Zero is excluded."
        )?;
        writeln!(
            writer,
            "boundary,cell_start_s,cell_end_s,candidate_exact_coefficient_s-3,control_exact_coefficient_s-3,difference_exact_coefficient_s-3,\
             candidate_mid_depth_end_sign,control_mid_depth_end_sign,candidate_column_end_exact_coefficient_s-3,control_column_end_exact_coefficient_s-3,\
             candidate_column_end_sign,control_column_end_sign,mid_depth_opposite_lower_{TIME_BINS}ths,mid_depth_opposite_upper_{TIME_BINS}ths,\
             column_opposite_lower_{TIME_BINS}ths,column_opposite_upper_{TIME_BINS}ths"
        )?;
        for row in &self.rows {
            row.write(writer)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "cell_stretching/tests.rs"]
mod tests;

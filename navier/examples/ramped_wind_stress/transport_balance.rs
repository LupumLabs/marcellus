use super::cell_stretching::column_at_vertex;
use super::stretching::{
    Curl, curl_coefficients, for_each_triad_assignment, sign_name, triad_coefficient, word_ratio,
};
use super::{CELLS, boundary_time, order_words};
use navier::free_surface::response::{MODES, VerticalOrder, Vorticity};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    io::{self, Write},
};

pub(super) const TOP_DEPTH: f64 = 1.0;

fn flux_coefficient(vertical: &[[Q; 2]; MODES], curl: &[Curl; MODES]) -> Q {
    let mut sum = Q::ZERO;
    for axis in 0..3 {
        let curl_axis = curl.each_ref().map(|mode| &mode[axis]);
        for_each_triad_assignment([vertical.each_ref(), curl_axis, curl_axis], |[a, b, c]| {
            sum += triad_coefficient(a, b, c);
        });
    }
    sum / BigInt::from(2)
}

#[derive(Debug, PartialEq, Eq)]
struct EndpointBalance {
    stretch: Q,
    outward_flux: Q,
    flux_per_depth: Q,
    tendency: Q,
}

impl EndpointBalance {
    fn new(stretch: Q, outward_flux: Q, h: &Q) -> Self {
        let flux_per_depth = &outward_flux / h;
        let tendency = &stretch - &flux_per_depth;
        Self {
            stretch,
            outward_flux,
            flux_per_depth,
            tendency,
        }
    }

    fn from_endpoint(reading: &Vorticity<'_, '_>, reused_stretch: Option<&Q>) -> Self {
        let words = reading.words();
        debug_assert_eq!(words.depth.bits(), TOP_DEPTH.to_bits());
        debug_assert_eq!(words.time.bits(), 1.0_f64.to_bits());
        let endpoint = reading.receipt().method().stages();
        let h = word_ratio(words.rows[0][0].parameters[0]);
        let stretch = reused_stretch
            .cloned()
            .unwrap_or_else(|| column_at_vertex(&words.rows, endpoint));
        // At the top only beta0 is nonzero, with value 1. Bed w is zero.
        let vertical = words.rows.each_ref().map(|phases| {
            phases
                .each_ref()
                .map(|row| word_ratio(row.stage_poloidal[endpoint - 1][0]))
        });
        let outward_flux = flux_coefficient(&vertical, &curl_coefficients(reading));
        Self::new(stretch, outward_flux, &h)
    }

    fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let Self {
            stretch,
            outward_flux,
            flux_per_depth,
            tendency,
        } = self;
        writeln!(
            writer,
            "{stretch},{outward_flux},{flux_per_depth},{tendency},{}",
            sign_name(tendency.numer().sign()),
        )
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct TransportBalanceRow {
    boundary: usize,
    trials: [EndpointBalance; 2],
}

impl TransportBalanceRow {
    pub(super) fn compare(
        boundary: usize,
        readings: [&Vorticity<'_, '_>; 2],
        reused_stretch: Option<&[Q; 2]>,
    ) -> Self {
        Self {
            boundary,
            trials: from_fn(|i| {
                EndpointBalance::from_endpoint(readings[i], reused_stretch.map(|column| &column[i]))
            }),
        }
    }

    fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let start = boundary_time(self.boundary);
        let end = boundary_time(self.boundary + 1);
        for (trial, balance) in ["candidate", "control"].into_iter().zip(&self.trials) {
            write!(writer, "{},{start},{end},{trial},", self.boundary)?;
            balance.write(writer)?;
        }
        Ok(())
    }
}

pub(super) struct TransportBalanceReport {
    orders: [VerticalOrder; 2],
    pub(super) rows: Vec<TransportBalanceRow>,
}

impl TransportBalanceReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(
            writer,
            "Matched endpoint inviscid vorticity transport balance"
        )?;
        writeln!(
            writer,
            "Each boundary compares two independent trials from rest in order {sp}/{st}, with a transfer to {tp}/{tt} in the candidate and a same-order handoff in the control."
        )?;
        writeln!(
            writer,
            "Each value uses the stored velocity at local time theta=1, the end of the successor cell on the fixed Eulerian reference slab."
        )?;
        writeln!(
            writer,
            "Stretch is the full-period and depth mean of omega^T (grad u) omega for omega = curl u. Outward flux is the full-period mean of w|omega|^2/2 at the top minus that at the bed. At the bed, w=0."
        )?;
        writeln!(
            writer,
            "The instantaneous inviscid tendency of the column mean enstrophy is stretch minus outward flux/h. The actual enstrophy change between stored states follows the linear wind-driven evolution."
        )?;
        writeln!(
            writer,
            "Divide each exact rational coefficient by sqrt(2) to obtain the signed physical value. Outward flux is in m s^-3. Stretch, flux/h and tendency are in s^-3."
        )?;
        writeln!(
            writer,
            "boundary,cell_start_s,cell_end_s,trial,stretch_exact_coefficient_s-3,outward_flux_exact_coefficient_m_s-3,\
             flux_per_depth_exact_coefficient_s-3,tendency_exact_coefficient_s-3,tendency_sign"
        )?;
        for row in &self.rows {
            row.write(writer)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "transport_balance/tests.rs"]
mod tests;

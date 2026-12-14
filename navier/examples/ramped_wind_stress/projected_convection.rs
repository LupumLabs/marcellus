//! One fixed-slab convective split update from each committed linear endpoint.

use super::stretching::{sign_name, word_ratio};
use super::transport_balance::TOP_DEPTH;
use super::{CELLS, order_words};
use navier::free_surface::response::{Coefficients, Loads, Receipt, VerticalOrder, Vorticity};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{
    cmp::Ordering,
    io::{self, Write},
};

#[path = "projected_convection/continuation.rs"]
pub(super) mod continuation;
#[path = "projected_convection/galerkin.rs"]
pub(super) mod galerkin;
#[path = "projected_convection/polynomial.rs"]
mod polynomial;

use galerkin::{Galerkin, ModeVelocity, Velocity, mean_dot};

// The exact velocity is `rational + inverse_root_two / sqrt(2)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct SplitVelocity {
    pub(super) rational: Velocity,
    pub(super) inverse_root_two: Velocity,
}

pub(super) fn exact_velocity(values: &Coefficients, order: VerticalOrder) -> Velocity {
    values.each_ref().map(|mode| ModeVelocity {
        poloidal: mode.poloidal[..order.poloidal()]
            .iter()
            .map(|pair| pair.map(|value| word_ratio(value.to_bits())))
            .collect(),
        transverse: mode.transverse[..order.transverse()]
            .iter()
            .map(|pair| pair.map(|value| word_ratio(value.to_bits())))
            .collect(),
    })
}

pub(super) fn endpoint_time(receipt: &Receipt<'_>) -> u64 {
    receipt.stage_times()[receipt.method().stages() - 1].to_bits()
}

fn coefficient_words(values: &Coefficients) -> impl Iterator<Item = u64> + '_ {
    values.iter().flat_map(|mode| {
        mode.poloidal
            .iter()
            .chain(&mode.transverse)
            .chain([&mode.height])
            .flatten()
            .map(|value| value.to_bits())
    })
}

fn load_words(loads: &Loads) -> impl Iterator<Item = u64> + '_ {
    loads.iter().flat_map(|load| {
        [&load.normal, &load.shear[0], &load.shear[1]]
            .into_iter()
            .flatten()
            .map(|value| value.to_bits())
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ReceiptJoinError {
    Operator,
    Time,
    Source,
    Wind,
}

pub(super) fn validate_receipt_join(
    first: &Receipt<'_>,
    following: &Receipt<'_>,
) -> Result<(), ReceiptJoinError> {
    if !std::ptr::eq(first.operator(), following.operator()) {
        return Err(ReceiptJoinError::Operator);
    }
    if endpoint_time(first) != following.start().to_bits() {
        return Err(ReceiptJoinError::Time);
    }
    if !coefficient_words(first.endpoint()).eq(coefficient_words(following.source())) {
        return Err(ReceiptJoinError::Source);
    }
    if !load_words(first.end_load()).eq(load_words(following.start_load())) {
        return Err(ReceiptJoinError::Wind);
    }
    Ok(())
}

fn scale_velocity(velocity: Velocity, scale: &Q) -> Velocity {
    velocity.map(|mut mode| {
        for coefficient in mode
            .poloidal
            .iter_mut()
            .chain(&mut mode.transverse)
            .flatten()
        {
            *coefficient *= scale;
        }
        mode
    })
}

impl SplitVelocity {
    pub(super) fn from_words(values: &Coefficients, order: VerticalOrder) -> Self {
        let rational = exact_velocity(values, order);
        let inverse_root_two = scale_velocity(rational.clone(), &Q::ZERO);
        Self {
            rational,
            inverse_root_two,
        }
    }

    pub(super) fn add_scaled(&mut self, source: &Self, scale: &Q) {
        for (target, source) in self.rational.iter_mut().zip(&source.rational) {
            target.add_scaled(source, scale);
        }
        for (target, source) in self
            .inverse_root_two
            .iter_mut()
            .zip(&source.inverse_root_two)
        {
            target.add_scaled(source, scale);
        }
    }

    fn advance(galerkin: &Galerkin, rational: Velocity, duration: &Q) -> io::Result<Self> {
        let inverse_root_two = scale_velocity(galerkin.rate(&rational)?, duration);
        Ok(Self {
            rational,
            inverse_root_two,
        })
    }

    fn enstrophy(&self, galerkin: &Galerkin) -> (Q, EnstrophyChange) {
        let curl = galerkin.curl(&self.rational);
        let increment = galerkin.curl(&self.inverse_root_two);
        let before = mean_dot(&curl, &curl) / BigInt::from(2);
        let rational = mean_dot(&increment, &increment) / BigInt::from(4);
        let inverse_root_two = mean_dot(&curl, &increment);
        (
            before,
            EnstrophyChange {
                rational,
                inverse_root_two,
            },
        )
    }
}

// The linear endpoint supplies the graph/elevation and clock of the split
// state. The only updated part is the velocity in the same spatial basis.
struct SplitEndpoint<'r, 'o> {
    linear: &'r Receipt<'o>,
    galerkin: Galerkin,
    velocity: SplitVelocity,
}

impl<'r, 'o> SplitEndpoint<'r, 'o> {
    fn from_reading(reading: &Vorticity<'r, 'o>) -> io::Result<Self> {
        let words = reading.words();
        if words.depth.bits() != TOP_DEPTH.to_bits() || words.time.bits() != 1.0_f64.to_bits() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "projected convection requires the top endpoint capture",
            ));
        }
        Self::from_receipt(reading.receipt())
    }

    fn from_receipt(receipt: &'r Receipt<'o>) -> io::Result<Self> {
        let operator = receipt.operator();
        let order = operator.order();
        let velocity = exact_velocity(receipt.endpoint(), order);
        let duration = word_ratio(receipt.duration().to_bits());
        let galerkin = Galerkin::new(operator.parameters(), order);
        let velocity = SplitVelocity::advance(&galerkin, velocity, &duration)?;
        Ok(Self {
            linear: receipt,
            galerkin,
            velocity,
        })
    }

    fn measure(&self) -> EndpointBalance {
        let (before, change) = self.velocity.enstrophy(&self.galerkin);
        let duration = self.linear.duration().to_bits();
        EndpointBalance {
            start: self.linear.start().to_bits(),
            end: self.linear.stage_times()[self.linear.method().stages() - 1].to_bits(),
            duration,
            before,
            tendency: &change.inverse_root_two / word_ratio(duration),
            change,
        }
    }
}

/// A + B/√2 with an exact sign decision from 2A² and B² for opposing signs.
#[derive(Debug, PartialEq, Eq)]
struct EnstrophyChange {
    rational: Q,
    inverse_root_two: Q,
}

impl EnstrophyChange {
    fn sign(&self) -> Sign {
        let a = self.rational.numer().sign();
        let b = self.inverse_root_two.numer().sign();
        if a == Sign::NoSign {
            return b;
        }
        if b == Sign::NoSign || a == b {
            return a;
        }
        let twice_square = &self.rational * &self.rational * BigInt::from(2);
        match twice_square.cmp(&(&self.inverse_root_two * &self.inverse_root_two)) {
            Ordering::Greater => a,
            Ordering::Less => b,
            Ordering::Equal => Sign::NoSign,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct EndpointBalance {
    start: u64,
    end: u64,
    duration: u64,
    before: Q,
    tendency: Q,
    change: EnstrophyChange,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct ProjectedConvectionRow {
    boundary: usize,
    arms: [EndpointBalance; 2],
}

impl ProjectedConvectionRow {
    pub(super) fn compare(boundary: usize, readings: [&Vorticity<'_, '_>; 2]) -> io::Result<Self> {
        let measure = |reading, arm| {
            SplitEndpoint::from_reading(reading)
                .map(|endpoint| endpoint.measure())
                .map_err(|error| io::Error::other(format!("{arm} convection ({error})")))
        };
        Ok(Self {
            boundary,
            arms: [
                measure(readings[0], "candidate")?,
                measure(readings[1], "control")?,
            ],
        })
    }

    fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        for (arm, balance) in ["candidate", "control"].into_iter().zip(&self.arms) {
            let [start, end, duration] =
                [balance.start, balance.end, balance.duration].map(f64::from_bits);
            writeln!(
                writer,
                "{},{start},{end},{arm},{duration},{},{},{},{},{}",
                self.boundary,
                balance.before,
                balance.tendency,
                balance.change.rational,
                balance.change.inverse_root_two,
                sign_name(balance.change.sign()),
            )?;
        }
        Ok(())
    }
}

pub(super) struct ProjectedConvectionReport {
    orders: [VerticalOrder; 2],
    pub(super) rows: Vec<ProjectedConvectionRow>,
}

impl ProjectedConvectionReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Matched Galerkin convection updates")?;
        writeln!(
            writer,
            "Each boundary compares a transfer from order {sp}/{st} to {tp}/{tt} and a same-order control, starting from independent matched linear ramp trials."
        )?;
        writeln!(
            writer,
            "After the prescribed traction step, each arm projects -(u dot grad)u in the kinetic mass metric on its active velocity basis and takes one explicit convection step with the original dt. The split carries the committed endpoint clock and elevation."
        )?;
        writeln!(
            writer,
            "Enstrophy is the fixed-slab volume mean of |curl u|^2/2. The finite change from the frozen linear endpoint is A + B/sqrt(2), with A the quadratic increment and B the linear increment coefficient. Divide the projected tendency coefficient by sqrt(2) to obtain the instantaneous rate."
        )?;
        writeln!(
            writer,
            "boundary,cell_start_s,cell_end_s,trial,dt_s,linear_enstrophy_s-2,projected_tendency_exact_coefficient_s-3,\
             quadratic_increment_s-2,linear_increment_exact_coefficient_s-2,change_sign"
        )?;
        for row in &self.rows {
            row.write(writer)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "projected_convection/tests.rs"]
mod tests;

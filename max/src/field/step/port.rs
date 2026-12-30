//! One passive circuit current, solved at the midpoint of the electric update.

mod rl;
pub use rl::RlPort;

use std::fmt;
use std::ops::{Add, Div, Mul, Sub};

use super::{Antenna, Axis, FieldError, Maxwell, StepError, StepReport, balance};
use crate::field::kernel::Preview;
use crate::sum::{QuotientSum, StackSum};

/// A closed winding terminated by one resistor. No independent source
/// or lumped inductance. The magnetic field belongs to the grid.
///
/// The last accepted readings start at zero. They do not feed back into
/// the next step. The winding can be reused with any solver on the same
/// grid carrying the same electric components.
#[derive(Debug)]
pub struct ResistivePort<const D: usize> {
    connection: Connection<D>,
    last: Reading,
}

struct Connection<const D: usize> {
    winding: Antenna<D>,
    /// Signed quarter turns before division by the transverse area.
    turns: Vec<i32>,
    /// Scratch for regrouping a poorly resolved pickup.
    order: Vec<Tap>,
    resistance: f64,
}

impl<const D: usize> fmt::Debug for Connection<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Connection")
            .field("winding", &self.winding)
            .field("resistance", &self.resistance)
            .finish_non_exhaustive()
    }
}

#[derive(Debug, Default)]
struct Reading {
    current: f64,
    heat: f64,
}

impl<const D: usize> Maxwell<D> {
    /// Connect a winding with `resistance` in ohms.
    ///
    /// `turns` gives a signed turn count on each active electric edge,
    /// identified by its axis and lower vertex. Positive is along the axis.
    /// For one ampere each turn carries a density of one over the full
    /// transverse cell area. In an opening only half the area is present,
    /// or a quarter at two openings. The resulting currents must balance
    /// at every vertex, including across periodic seams. A collapsed z
    /// direction closes on itself over the one metre depth.
    ///
    /// # Errors
    ///
    /// [`FieldError::Resistance`] unless finite and strictly positive,
    /// [`FieldError::OpenWinding`] for an imbalance, [`FieldError::Range`]
    /// for an unrepresentable density, or [`FieldError::Memory`].
    pub fn resistive_port(
        &self,
        resistance: f64,
        turns: impl FnMut(Axis, [usize; D]) -> i16,
    ) -> Result<ResistivePort<D>, FieldError> {
        Ok(ResistivePort {
            connection: self.connection(resistance, turns)?,
            last: Reading::default(),
        })
    }

    fn connection(
        &self,
        resistance: f64,
        turns: impl FnMut(Axis, [usize; D]) -> i16,
    ) -> Result<Connection<D>, FieldError> {
        if !resistance.is_finite() || resistance <= 0.0 {
            return Err(FieldError::Resistance);
        }
        let (winding, turns) =
            Antenna::winding(&self.setup.grid, self.fields.carried_electric(), turns)?;
        let mut order = Vec::new();
        order
            .try_reserve_exact(turns.len())
            .map_err(FieldError::Memory)?;
        Ok(Connection {
            winding,
            turns,
            order,
            resistance,
        })
    }
}

impl<const D: usize> ResistivePort<D> {
    /// Midpoint current in A in the direction of the winding.
    pub const fn current(&self) -> f64 {
        self.last.current
    }

    /// Energy delivered to the resistor in J on the last step.
    pub const fn heat(&self) -> f64 {
        self.last.heat
    }

    /// Advance the field and the circuit together, without allocating.
    /// The report includes resistor heat once and has zero external work.
    ///
    /// # Errors
    ///
    /// As for [`Maxwell::drive`]. [`StepError::PortRange`] if the solve
    /// leaves the working range, the midpoint voltage from either the
    /// turns or the current densities disagrees with `R I`, or the work
    /// from the field changes, edge currents or ledger disagrees with `dt R I²`.
    /// Each check allows `2^-26` of the expected magnitude. On refusal
    /// both the solver and the readings stay unchanged.
    pub fn step(&mut self, field: &mut Maxwell<D>) -> Result<StepReport, StepError> {
        let plan = self.plan(field);
        let currents = self.connection.winding.currents();
        let (field, meter, current) = begin_step(field, &mut self.last, plan)?;
        let mut report = field.advance(Some((currents, current)));
        let energy = &mut report.energy;
        let (total, external, heat) = absorb(energy.heat, energy.work);
        energy.heat = total;
        energy.work = external;
        *meter = Reading { current, heat };
        Ok(report)
    }

    fn plan(&mut self, field: &Maxwell<D>) -> Result<f64, StepError> {
        let Response {
            emf,
            feedback,
            loss,
        } = self.connection.response(field)?;
        let (divisor, current, heat) = solve(emf, feedback, loss);
        if !divisor.is_normal() || (emf != 0.0 && (!current.is_normal() || !heat.is_normal())) {
            return Err(StepError::PortRange);
        }
        let transfer = self.connection.transfer(field, current)?;
        let target = self.connection.resistance * current;
        if (current != 0.0 && !target.is_normal())
            || !agrees(transfer.geometric, target)
            || !agrees(transfer.terminal, target)
            || !transfer.agrees(heat)
        {
            return Err(StepError::PortRange);
        }
        self.connection
            .check_pickup(field, current, transfer.uncertainty, |e| {
                within(e, loss * current)
            })
            .ok_or(StepError::PortRange)?;
        Ok(current)
    }
}

struct Response {
    emf: f64,
    feedback: f64,
    loss: f64,
}

struct Transfer {
    // Keep the unrounded sums when subtracting the inductive terms.
    path: StackSum,
    change: StackSum,
    edge_work: StackSum,
    geometric: f64,
    terminal: f64,
    /// Without an estimate the grouped check is mandatory.
    uncertainty: Option<f64>,
    withdrawn: f64,
    edges: f64,
    ledger: f64,
}

impl Transfer {
    fn agrees(&self, joules: f64) -> bool {
        agrees(self.withdrawn, joules) && agrees(self.edges, joules) && agrees(self.ledger, joules)
    }
}

impl<const D: usize> Connection<D> {
    fn response(&self, field: &Maxwell<D>) -> Result<Response, StepError> {
        field.check_antenna(&self.winding)?;
        field.check_step()?;
        let scheme = &field.scheme;
        let loss = self.resistance * scheme.dt;
        if !loss.is_normal() {
            return Err(StepError::PortRange);
        }
        // Large opposed pickups can otherwise hide a small net current
        // and make a zero work check pass vacuously.
        let (mut emf, mut feedback) = (StackSum::ZERO, StackSum::ZERO);
        for (axis, entry, weight) in Self::edges(&self.winding) {
            let Preview {
                twice: free, load, ..
            } = field.preview(axis, entry, 0.0);
            let (source, drop) = response(scheme.half_step_volume, weight, free, scheme.push, load);
            if !drop.is_normal() || (free != 0.0 && !source.is_normal()) {
                return Err(StepError::PortRange);
            }
            emf.add(source).ok_or(StepError::PortRange)?;
            feedback.add(drop).ok_or(StepError::PortRange)?;
        }
        let emf = emf.total().ok_or(StepError::PortRange)?;
        let feedback = feedback.total().ok_or(StepError::PortRange)?;
        Ok(Response {
            emf,
            feedback,
            loss,
        })
    }

    fn transfer(&self, field: &Maxwell<D>, current: f64) -> Result<Transfer, StepError> {
        field.check_current(&self.winding, current)?;
        let scheme = &field.scheme;
        // Replay the sweep order, but also sum the individual contributions
        // exactly. Cancellation in the sweep can even reverse the sign.
        let mut turns = self.turns.iter();
        let (mut path, mut voltage, mut work) = (StackSum::ZERO, StackSum::ZERO, StackSum::ZERO);
        let mut change = StackSum::ZERO;
        // Zero current leaves no relative tolerance. Go straight to
        // the signed check instead of projecting every edge twice.
        let mut errors = (current != 0.0).then_some(StackSum::ZERO);
        let mut sweep = [0.0; 3];
        for (axis, entry, weight) in Self::edges(&self.winding) {
            let density = current * weight;
            if current != 0.0 && !density.is_normal() {
                return Err(StepError::PortRange);
            }
            let edge = field.preview(axis, entry, density);
            let quarters = *turns.next().ok_or(StepError::PortRange)?;
            let count = 0.25 * f64::from(quarters);
            let length = field.setup.grid.spacing[axis];
            if let Some(total) = &mut errors {
                let mut projected = StackSum::ZERO;
                field
                    .project(&mut projected, &edge, axis, count, current)
                    .ok_or(StepError::PortRange)?;
                let area = field.divisor_area(axis, current);
                add_magnitude(total, &projected, area, edge.load).ok_or(StepError::PortRange)?;
            }
            // Keep dt out of the terminal check. Even rounding the
            // endpoint sum first can conceal a reversal of the voltage.
            for endpoint in [edge.old, edge.new] {
                // Check the line integral independently of density rounding.
                path.add_triple(count, length, endpoint)
                    .ok_or(StepError::PortRange)?;
                voltage
                    .add_product(weight, endpoint)
                    .ok_or(StepError::PortRange)?;
                // Recover the current from the actual change. Opposite
                // edges can round the same impulse in different directions.
                change
                    .add_change(edge.free, edge.new, edge.load, endpoint)
                    .ok_or(StepError::PortRange)?;
            }
            let input = balance::work(scheme.half_step_volume, density, edge.twice);
            work.add(-input).ok_or(StepError::PortRange)?;
            sweep[axis] += input;
        }
        let geometric = path.total().ok_or(StepError::PortRange)? * 0.5;
        let terminal = voltage.total().ok_or(StepError::PortRange)? * 0.5 * scheme.volume;
        let withdrawn =
            change.total().ok_or(StepError::PortRange)? * (scheme.half_step_volume / scheme.push);
        let edges = work.total().ok_or(StepError::PortRange)?;
        let ledger = -sweep.into_iter().sum::<f64>();
        if turns.next().is_some() {
            return Err(StepError::PortRange);
        }
        Ok(Transfer {
            path,
            change,
            edge_work: work,
            geometric,
            terminal,
            uncertainty: errors.and_then(|sum| integrated(&sum, scheme.dt)),
            withdrawn,
            edges,
            ledger,
        })
    }

    // If the absolute sum cannot establish agreement, replay in divisor
    // order so opposite errors can cancel.
    fn check_pickup(
        &mut self,
        field: &Maxwell<D>,
        current: f64,
        estimate: Option<f64>,
        accepts: impl Fn(f64) -> bool,
    ) -> Option<()> {
        if estimate.is_some_and(&accepts) {
            return Some(());
        }
        if !accepts(0.0) {
            return None;
        }

        // A port can be reused with different media. Only the addresses,
        // weights and signed turns are independent of the solver.
        if self.order.is_empty() {
            for ((axis, entry, weight), &quarters) in Self::edges(&self.winding).zip(&self.turns) {
                self.order.push(Tap {
                    axis: Axis::ALL[axis],
                    entry,
                    weight,
                    quarters,
                });
            }
        }
        let divisor = |tap: &Tap| {
            let axis = tap.axis.index();
            let area = field.divisor_area(axis, current);
            let load = field
                .media
                .as_ref()
                .map_or(1.0, |m| m.load[axis][tap.entry]);
            (area, load)
        };
        self.order.sort_unstable_by_key(|tap| {
            let (area, load) = divisor(tap);
            (area.to_bits(), load.to_bits())
        });
        let groups = || {
            self.order
                .chunk_by(|a, b| divisor(a) == divisor(b))
                .map(|group| {
                    let mut sum = StackSum::ZERO;
                    for tap in group {
                        let axis = tap.axis.index();
                        let edge = field.preview(axis, tap.entry, current * tap.weight);
                        let turns = 0.25 * f64::from(tap.quarters);
                        field.project(&mut sum, &edge, axis, turns, current)?;
                    }
                    let (area, load) = divisor(&group[0]);
                    Some((sum, area, load))
                })
        };
        if current != 0.0 {
            let magnitude = groups().try_fold(StackSum::ZERO, |mut total, group| {
                let (sum, area, load) = group?;
                add_magnitude(&mut total, &sum, area, load)?;
                Some(total)
            });
            if magnitude
                .and_then(|m| integrated(&m, field.scheme.dt))
                .is_some_and(accepts)
            {
                return Some(());
            }
        }

        // Even a live midpoint can leave zero tolerance at full discharge.
        // We already checked accepts(0.0). Prove exact signed cancellation.
        let signed = groups().try_fold(QuotientSum::zero(), |total, group| {
            let (sum, area, load) = group?;
            total.plus(sum, area, load)
        })?;
        signed.is_zero().then_some(())
    }

    fn edges(winding: &Antenna<D>) -> impl Iterator<Item = (usize, usize, f64)> {
        winding
            .currents()
            .iter()
            .enumerate()
            .flat_map(|(axis, current)| {
                current.rows().flat_map(move |(start, row)| {
                    row.iter().enumerate().filter_map(move |(k, &weight)| {
                        (weight != 0.0).then_some((axis, start + k, weight))
                    })
                })
            })
    }
}

struct Tap {
    axis: Axis,
    entry: usize,
    quarters: i32,
    weight: f64,
}

fn add_magnitude(sum: &mut StackSum, numerator: &StackSum, area: f64, load: f64) -> Option<()> {
    let error = numerator.total()?;
    if error != 0.0 {
        let term = error / area / load;
        term.is_normal().then_some(())?;
        sum.add(term.abs())?;
    }
    Some(())
}

fn integrated(magnitude: &StackSum, dt: f64) -> Option<f64> {
    let error = magnitude.total()?;
    let bound = 0.5 * dt * error;
    (error == 0.0 || bound.is_normal()).then_some(bound)
}

impl<const D: usize> Maxwell<D> {
    // Area only enters the winding's current density. Without injection
    // cancel it before accumulating errors, even on a rectangular grid.
    fn divisor_area(&self, axis: usize, current: f64) -> f64 {
        if current == 0.0 {
            1.0
        } else {
            self.setup.grid.area(axis)
        }
    }

    // Project the signed residual of Ampere's law before division. Two
    // different loads can round to the same quotient and hide induction.
    fn project(
        &self,
        sum: &mut StackSum,
        edge: &Preview,
        axis: usize,
        turns: f64,
        current: f64,
    ) -> Option<()> {
        let mut imbalance = StackSum::ZERO;
        imbalance.add_product(edge.load, edge.new)?;
        imbalance.add_product(edge.load, edge.old)?;
        imbalance.add_product(-edge.store, edge.old)?;
        imbalance.add(-edge.drive)?;
        let mut residual = StackSum::ZERO;
        residual.add_scaled(&imbalance, self.divisor_area(axis, current))?;
        if current != 0.0 {
            residual.add_triple(self.scheme.push, turns, current)?;
        }
        if residual.total()? == 0.0 {
            return Some(());
        }
        let mut weighted = StackSum::ZERO;
        weighted.add_scaled(&residual, turns)?;
        sum.add_scaled(&weighted, self.setup.grid.spacing[axis])
    }

    fn preview(&self, axis: usize, entry: usize, current: f64) -> Preview {
        self.fields.driven_edge(
            &self.setup.grid,
            &self.scheme,
            self.media.as_ref(),
            axis,
            entry,
            current,
        )
    }
}

fn agrees(measured: f64, expected: f64) -> bool {
    within(measured - expected, expected)
}

fn within(error: f64, scale: f64) -> bool {
    scale.is_finite() && error.abs() * f64::from(1_u32 << 26) <= scale.abs()
}

// The same reduced density multiplies the midpoint in pickup and
// the current in deposition. Both sides of the voltage law include dt.
fn response<T>(half_step_volume: T, weight: T, free: T, push: T, load: T) -> (T, T)
where
    T: Copy + Mul<Output = T> + Div<Output = T>,
{
    let pickup = half_step_volume * weight;
    (pickup * free, pickup * ((push * weight) / load))
}

fn solve<T>(emf: T, feedback: T, loss: T) -> (T, T, T)
where
    T: Copy + Add<Output = T> + Mul<Output = T> + Div<Output = T>,
{
    let divisor = loss + feedback;
    let current = emf / divisor;
    (divisor, current, loss * current * current)
}

// Transfer the measured work itself. A second computation of I²R
// would leave a rounding difference between the two accounts.
fn absorb<T: Copy + From<u8> + Add<Output = T> + Sub<Output = T>>(heat: T, work: T) -> (T, T, T) {
    let zero = T::from(0);
    let received = zero - work;
    (heat + received, zero, received)
}

// The commit path obtains both mutable borrows or the original refusal.
fn begin_step<'a, F, M, P, E>(
    field: &'a mut F,
    meter: &'a mut M,
    plan: Result<P, E>,
) -> Result<(&'a mut F, &'a mut M, P), E> {
    match plan {
        Ok(current) => Ok((field, meter, current)),
        Err(error) => Err(error),
    }
}

//! Wind impulse on the moving graph of a committed reference-slab cell.

use super::moving_graph_kinematics::Clearance;
use super::moving_graph_kinematics::spectrum::{ExactMean, FRACTIONAL_BITS, ModePhases, Spectrum};
use super::moving_graph_kinetic_energy::{ARMS, SITE_HEADER};
use super::projected_convection::galerkin::{Galerkin, ModeVelocity, Velocity};
use super::projected_convection::{SplitVelocity, endpoint_time};
use super::stretching::word_ratio;
use super::{CELLS, order_words};
use navier::free_surface::response::{MODES, Method, Receipt, VerticalOrder};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    collections::BTreeMap,
    io::{self, Write},
};

#[path = "moving_graph_wind_impulse/feedback.rs"]
pub(super) mod feedback;
#[path = "moving_graph_wind_impulse/moments.rs"]
pub(super) mod moments;
#[path = "moving_graph_wind_impulse/trajectory.rs"]
pub(super) mod trajectory;
#[path = "moving_graph_wind_impulse/true_area.rs"]
mod true_area;
#[path = "moving_graph_wind_impulse/wake.rs"]
mod wake;

#[cfg(test)]
#[path = "moving_graph_wind_impulse/tests.rs"]
mod tests;

use moments::{SurfaceProjection, TimeRule, add_covector, degrees};
use trajectory::Trajectory;
use true_area::AreaError;
use wake::WindImpulseWake;

const METRICS: [&str; 6] = [
    "graph_wind_work",
    "lid_wind_work",
    "geometry_work",
    "impulse_endpoint_work",
    "impulse_self_energy",
    "kinetic_energy_change",
];

pub(super) fn method_name(method: Method) -> &'static str {
    match method {
        Method::BackwardEuler => "backward-euler",
        Method::RadauIIA => "radau-iia",
    }
}

fn rows<T>(
    order: VerticalOrder,
    mut value: impl FnMut(usize, bool, usize, usize) -> T,
) -> Velocity<T> {
    from_fn(|mode| ModeVelocity {
        poloidal: (0..order.poloidal())
            .map(|row| from_fn(|phase| value(mode, false, row, phase)))
            .collect(),
        transverse: (0..order.transverse())
            .map(|row| from_fn(|phase| value(mode, true, row, phase)))
            .collect(),
    })
}

fn rows_iter<T>(rows: &Velocity<T>) -> impl Iterator<Item = &T> {
    rows.iter()
        .flat_map(|mode| mode.poloidal.iter().chain(&mode.transverse).flatten())
}

fn rows_iter_mut<T>(rows: &mut Velocity<T>) -> impl Iterator<Item = &mut T> {
    rows.iter_mut().flat_map(|mode| {
        mode.poloidal
            .iter_mut()
            .chain(&mut mode.transverse)
            .flatten()
    })
}

fn sum_phases<'a>(weights: &[Q], term: impl Fn(usize) -> &'a ModePhases) -> ModePhases {
    from_fn(|mode| {
        from_fn(|phase| {
            weights
                .iter()
                .enumerate()
                .map(|(j, a)| a * &term(j)[mode][phase])
                .sum()
        })
    })
}

fn spectrum_at<'a>(weights: &[Q], term: impl Fn(usize) -> &'a ModePhases) -> Spectrum {
    Spectrum::from_phases(&sum_phases(weights, term))
}

fn contract(moments: &[Velocity<ExactMean>], velocity: &[Velocity]) -> ExactMean {
    let mut result = ExactMean::default();
    for (moment, velocity) in moments.iter().zip(velocity) {
        for (row, coefficient) in rows_iter(moment).zip(rows_iter(velocity)) {
            result.add_scaled(row, coefficient);
        }
    }
    result
}

fn impulse_work(impulse: &Velocity<ExactMean>, velocity: &SplitVelocity) -> ExactMean {
    rows_iter(impulse)
        .zip(rows_iter(&velocity.rational).zip(rows_iter(&velocity.inverse_root_two)))
        .map(|(row, (u, v))| {
            let [a, b] = row.parts();
            // (a + b sqrt(2)) (u + v/sqrt(2)).
            ExactMean::from_parts([a * u + b * v, b * u + (a * v) / BigInt::from(2)])
        })
        .sum()
}

fn reference_kinetic(galerkin: &Galerkin, velocity: &SplitVelocity, mass_scale: &Q) -> ExactMean {
    let SplitVelocity {
        rational: a,
        inverse_root_two: b,
    } = velocity;
    let aa = galerkin.velocity_inner(a, a);
    let bb = galerkin.velocity_inner(b, b);
    let ab = galerkin.velocity_inner(a, b);
    ExactMean::from_parts([aa + bb / BigInt::from(2), ab]).scaled(&(mass_scale / BigInt::from(2)))
}

fn mass_kick(
    galerkin: &Galerkin,
    order: VerticalOrder,
    mass_scale: &Q,
    impulse: &Velocity<ExactMean>,
) -> io::Result<SplitVelocity> {
    let solve = |limb: usize, scale: Q| {
        let mut coefficients = rows(order, |_, _, _, _| Q::ZERO);
        for (target, row) in rows_iter_mut(&mut coefficients).zip(rows_iter(impulse)) {
            *target = &row.parts()[limb] * &scale;
        }
        galerkin.mass_response(&coefficients)
    };
    // Covectors store a + b sqrt(2), while the carried state stores u + v/sqrt(2).
    Ok(SplitVelocity {
        rational: solve(0, mass_scale.recip())?,
        inverse_root_two: solve(1, Q::from_integer(2.into()) / mass_scale)?,
    })
}

#[derive(Debug, PartialEq, Eq)]
struct CorrectedEndpoint {
    time: u64,
    // Preserve the words that a subsequent exact solve will use for its height.
    height: [[u64; 2]; MODES],
    velocity: SplitVelocity,
}

impl CorrectedEndpoint {
    fn apply(
        receipt: &Receipt<'_>,
        galerkin: &Galerkin,
        mass_scale: &Q,
        impulse: &Velocity<ExactMean>,
    ) -> io::Result<(Self, SplitVelocity, [ExactMean; 3])> {
        let order = receipt.operator().order();
        let delta = mass_kick(galerkin, order, mass_scale, impulse)?;
        let original = SplitVelocity::from_words(receipt.endpoint(), order);
        let mut velocity = delta.clone();
        velocity.add_scaled(&original, &Q::ONE);
        let endpoint = Self {
            time: endpoint_time(receipt),
            height: receipt
                .endpoint()
                .each_ref()
                .map(|mode| mode.height.map(f64::to_bits)),
            velocity,
        };
        let endpoint_work = impulse_work(impulse, &original);
        let self_energy = impulse_work(impulse, &delta).scaled(&Q::new(1.into(), 2.into()));
        let mut change = reference_kinetic(galerkin, &endpoint.velocity, mass_scale);
        change.add_scaled(
            &reference_kinetic(galerkin, &original, mass_scale),
            &-Q::ONE,
        );
        if self_energy != reference_kinetic(galerkin, &delta, mass_scale)
            || change
                != [endpoint_work.clone(), self_energy.clone()]
                    .into_iter()
                    .sum()
        {
            return Err(io::Error::other(
                "wind impulse work disagrees with reference-slab kinetic energy",
            ));
        }
        Ok((endpoint, delta, [endpoint_work, self_energy, change]))
    }
}

// The increment is tied to the committed cell from which it was integrated.
struct WindImpulseKick<'r, 'o> {
    receipt: &'r Receipt<'o>,
    increment: SplitVelocity,
    self_energy: ExactMean,
    area_error: Option<AreaError>,
}

#[derive(Debug, PartialEq, Eq)]
struct WindImpulseCell {
    start: u64,
    duration: u64,
    method: Method,
    clearance: Clearance,
    corrected: CorrectedEndpoint,
    words: [[BigInt; 2]; METRICS.len()],
}

impl WindImpulseCell {
    fn measure<'r, 'o>(
        receipt: &'r Receipt<'o>,
        rule: &TimeRule,
        include_true_area: bool,
    ) -> io::Result<(Self, WindImpulseKick<'r, 'o>)> {
        let operator = receipt.operator();
        let order = operator.order();
        let parameters = operator.parameters();
        let [h, rho, _, _, _, k0] = parameters.bits().map(word_ratio);
        let duration = word_ratio(receipt.duration().to_bits());
        let path = Trajectory::new(receipt, &h, &k0);
        let bounds = path.source_bounds(&h, &k0);
        let error = path.area_work_error(&bounds, &duration);
        let galerkin = Galerkin::new(parameters, order);
        let area_error = include_true_area
            .then(|| AreaError::measure(operator, &galerkin, &bounds, &duration))
            .transpose()?;
        let projection = SurfaceProjection::new(order, &galerkin);
        let moments = projection.measure(&path, &duration, &h, &k0, rule);
        let graph_work = contract(&moments.graph, &path.velocity);
        let lid_work = contract(&moments.lid, &path.velocity);
        if [graph_work.clone(), lid_work.clone()] != moments.direct_work {
            return Err(io::Error::other(
                "wind covector work disagrees with the direct Cartesian trace",
            ));
        }
        let mut geometry_work = graph_work.clone();
        geometry_work.add_scaled(&lid_work, &-Q::ONE);
        let mut impulse = moments
            .graph
            .into_iter()
            .next()
            .expect("zeroth graph moment");
        add_covector(&mut impulse, &moments.lid[0], &-Q::ONE);
        let (corrected, increment, [endpoint_work, self_energy, change]) =
            CorrectedEndpoint::apply(receipt, &galerkin, &(&rho * &h), &impulse)?;
        let original_surface = path.height.rational_at(&[Q::ONE, Q::ONE, Q::ONE]);
        if original_surface != corrected.height.map(|phase| phase.map(word_ratio)) {
            return Err(io::Error::other(
                "wind impulse endpoint does not inherit the trajectory's final height",
            ));
        }
        let widen = |value: ExactMean| value.shifted_words([&-&error, &error]);
        let row = Self {
            start: receipt.start().to_bits(),
            duration: receipt.duration().to_bits(),
            method: receipt.method(),
            clearance: bounds.clearance,
            corrected,
            words: [
                widen(graph_work),
                lid_work.outward_words(),
                widen(geometry_work),
                endpoint_work.outward_words(),
                self_energy.outward_words(),
                change.outward_words(),
            ],
        };
        let kick = WindImpulseKick {
            receipt,
            increment,
            self_energy,
            area_error,
        };
        Ok((row, kick))
    }
}

pub(super) struct MovingGraphWindImpulseReport {
    orders: [VerticalOrder; 2],
    time_rules: BTreeMap<usize, TimeRule>,
    rows: Vec<(usize, [WindImpulseCell; 2])>,
    include_impulse: bool,
    include_wake: bool,
    include_true_area: bool,
    wakes: Option<Vec<(usize, [WindImpulseWake; 2])>>,
}

impl MovingGraphWindImpulseReport {
    pub(super) fn new(
        orders: [VerticalOrder; 2],
        include_impulse: bool,
        include_wake: bool,
        include_true_area: bool,
    ) -> Self {
        Self {
            orders,
            time_rules: BTreeMap::new(),
            rows: if include_impulse {
                Vec::with_capacity(CELLS - 1)
            } else {
                Vec::new()
            },
            include_impulse,
            include_wake,
            include_true_area,
            wakes: (include_wake || include_true_area).then(|| Vec::with_capacity(CELLS - 1)),
        }
    }

    pub(super) fn compare<'o>(
        &mut self,
        boundary: usize,
        receipts: [&Receipt<'o>; 2],
        following: [&[Box<Receipt<'o>>]; 2],
    ) -> io::Result<()> {
        let mut measure = |arm: usize| {
            let receipt = receipts[arm];
            let (_, degree) = degrees(receipt.operator().order(), receipt.method().stages());
            let rule = self
                .time_rules
                .entry(degree)
                .or_insert_with(|| TimeRule::new(degree));
            WindImpulseCell::measure(receipt, rule, self.include_true_area).map_err(|error| {
                io::Error::other(format!("{} moving-graph wind impulse ({error})", ARMS[arm]))
            })
        };
        let [(candidate, candidate_kick), (hold, hold_kick)] = [measure(0)?, measure(1)?];
        if let Some(wakes) = &mut self.wakes {
            if !(1..CELLS).contains(&boundary)
                || following
                    .iter()
                    .any(|tail| tail.len() != CELLS - 1 - boundary)
            {
                return Err(io::Error::other(
                    "wind impulse wake needs the complete ramp suffix",
                ));
            }
            let measure = |arm: usize, kick| {
                WindImpulseWake::measure(kick, following[arm]).map_err(|error| {
                    io::Error::other(format!(
                        "{} moving-graph wind impulse wake ({error})",
                        ARMS[arm]
                    ))
                })
            };
            wakes.push((
                boundary,
                [measure(0, candidate_kick)?, measure(1, hold_kick)?],
            ));
        }
        if self.include_impulse {
            self.rows.push((boundary, [candidate, hold]));
        }
        Ok(())
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        if self.include_impulse {
            self.write_impulse(writer)?;
        }
        if let Some(wakes) = &self.wakes {
            if self.include_wake {
                wake::write(writer, wakes)?;
            }
            if self.include_true_area {
                wake::write_true_area(writer, wakes)?;
            }
        }
        Ok(())
    }

    fn write_impulse(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Matched moving-graph wind impulse")?;
        writeln!(
            writer,
            "The candidate transfers from order {sp}/{st} to {tp}/{tt}. The control keeps order {sp}/{st}. Each row uses the full trajectory and original duration of that arm's committed linear successor."
        )?;
        writeln!(
            writer,
            "The two wind works pair the prescribed Cartesian traction with the same trajectory on the moving graph and the reference lid. Geometry work is graph minus lid. Graph work and geometry work enclose the physical area factor."
        )?;
        writeln!(
            writer,
            "The endpoint update applies the integrated graph-minus-lid force for the cubic area model through the reference-slab mass matrix. The resulting kinetic energy change equals the impulse work against the original endpoint velocity plus the kinetic energy of the velocity increment."
        )?;
        writeln!(
            writer,
            "Bed clearance is checked throughout the cell. Divide signed outward Q{FRACTIONAL_BITS} words by 2^{FRACTIONAL_BITS} for joules per square metre of horizontal area."
        )?;
        write!(writer, "{SITE_HEADER}")?;
        for name in METRICS {
            write!(
                writer,
                ",{name}_lower_q{FRACTIONAL_BITS}_J_m-2,{name}_upper_q{FRACTIONAL_BITS}_J_m-2"
            )?;
        }
        writeln!(writer)?;
        for (boundary, arms) in &self.rows {
            for (name, result) in ARMS.into_iter().zip(arms) {
                let [start, end, dt] =
                    [result.start, result.corrected.time, result.duration].map(f64::from_bits);
                let method = method_name(result.method);
                let clearance = result.clearance.label();
                write!(
                    writer,
                    "{boundary},{start},{end},{dt},{method},{name},{clearance}"
                )?;
                for [lower, upper] in &result.words {
                    write!(writer, ",{lower},{upper}")?;
                }
                writeln!(writer)?;
            }
        }
        Ok(())
    }
}

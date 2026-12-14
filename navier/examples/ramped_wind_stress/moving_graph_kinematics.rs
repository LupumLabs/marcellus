//! Instantaneous kinematics of the endpoint graph in the extended Cartesian field.

use super::stretching::word_ratio;
use super::{CELLS, boundary_time, order_words};
use navier::free_surface::response::{
    Coefficients, Method, Parameters, RationalCoefficient, Receipt, VerticalOrder, WAVES,
    poloidal_coefficient, transverse_coefficient,
};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::array::from_fn;
use std::io::{self, Write};

#[path = "moving_graph_kinematics/spectrum.rs"]
pub(super) mod spectrum;

use spectrum::{MeanSquare, ModePhases, Spectrum, Wave};

fn profile(
    amplitude: impl Fn(usize, usize, usize) -> Q,
    count: usize,
    degree: usize,
    basis: fn(usize, usize) -> Option<RationalCoefficient>,
) -> Vec<ModePhases> {
    let amplitudes: Vec<ModePhases> = (0..count)
        .map(|index| from_fn(|mode| from_fn(|phase| amplitude(mode, index, phase))))
        .collect();
    (0..=degree)
        .map(|power| {
            let mut modes: ModePhases = Default::default();
            for (index, column) in amplitudes.iter().enumerate() {
                let coefficient = basis(index, power).expect("active shape coefficient");
                if coefficient.numerator == 0 {
                    continue;
                }
                let weight = Q::new(coefficient.numerator.into(), coefficient.denominator.into());
                for (out, mode) in modes.iter_mut().zip(column) {
                    for (target, phase) in out.iter_mut().zip(mode) {
                        *target += phase * &weight;
                    }
                }
            }
            modes
        })
        .collect()
}

pub(super) fn poloidal_profile(
    order: VerticalOrder,
    amplitude: impl Fn(usize, usize, usize) -> Q,
) -> Vec<ModePhases> {
    let p = order.poloidal();
    profile(amplitude, p, p + 1, poloidal_coefficient)
}

pub(super) fn stored_poloidal(values: &Coefficients, order: VerticalOrder) -> Vec<ModePhases> {
    poloidal_profile(order, |mode, index, phase| {
        word_ratio(values[mode].poloidal[index][phase].to_bits())
    })
}

pub(super) struct EndLeftRate<'a> {
    vertices: [&'a Coefficients; 3],
    weights: [i32; 3],
    divisor: Q,
    order: VerticalOrder,
}

impl<'a> EndLeftRate<'a> {
    pub(super) fn new(receipt: &'a Receipt<'_>) -> Self {
        let dt = word_ratio(receipt.duration().to_bits());
        // Derivative of the receipt's time interpolant at its final stage.
        let (weights, divisor) = match receipt.method() {
            Method::BackwardEuler => ([-1, 0, 1], dt),
            Method::RadauIIA => ([4, -9, 5], dt * BigInt::from(2)),
        };
        Self {
            vertices: [receipt.source(), &receipt.stages()[0], receipt.endpoint()],
            weights,
            divisor,
            order: receipt.operator().order(),
        }
    }

    fn coefficient(&self, word: impl Fn(&Coefficients) -> f64) -> Q {
        self.vertices
            .into_iter()
            .zip(self.weights)
            .filter(|&(_, weight)| weight != 0)
            .map(|(vertex, weight)| word_ratio(word(vertex).to_bits()) * BigInt::from(weight))
            .sum::<Q>()
            / &self.divisor
    }

    pub(super) fn poloidal(&self) -> Vec<ModePhases> {
        poloidal_profile(self.order, |mode, index, phase| {
            self.coefficient(|values| values[mode].poloidal[index][phase])
        })
    }

    pub(super) fn cartesian(&self, poloidal: &[ModePhases], h: &Q, k0: &Q) -> CartesianProfiles {
        CartesianProfiles::with_transverse(self.order, poloidal, h, k0, |mode, index, phase| {
            self.coefficient(|values| values[mode].transverse[index][phase])
        })
    }

    pub(super) fn height(&self) -> ModePhases {
        from_fn(|mode| from_fn(|phase| self.coefficient(|values| values[mode].height[phase])))
    }
}

pub(super) struct CartesianProfiles {
    pub(super) vertical: Vec<Spectrum>,
    pub(super) horizontal: [Vec<Spectrum>; 2],
}

impl CartesianProfiles {
    pub(super) fn new(
        values: &Coefficients,
        order: VerticalOrder,
        vertical: &[ModePhases],
        h: &Q,
        k0: &Q,
    ) -> Self {
        Self::with_transverse(order, vertical, h, k0, |mode, index, phase| {
            word_ratio(values[mode].transverse[index][phase].to_bits())
        })
    }

    fn with_transverse(
        order: VerticalOrder,
        vertical: &[ModePhases],
        h: &Q,
        k0: &Q,
        transverse: impl Fn(usize, usize, usize) -> Q,
    ) -> Self {
        Self {
            vertical: vertical.iter().map(Spectrum::from_phases).collect(),
            horizontal: horizontal_profile_phases(order, vertical, h, k0, transverse)
                .map(|component| component.iter().map(Spectrum::from_phases).collect()),
        }
    }

    pub(super) fn components(&self) -> [&[Spectrum]; 3] {
        [&self.horizontal[0], &self.horizontal[1], &self.vertical]
    }
}

pub(super) fn horizontal_profile_phases(
    order: VerticalOrder,
    vertical: &[ModePhases],
    h: &Q,
    k0: &Q,
    transverse: impl Fn(usize, usize, usize) -> Q,
) -> [Vec<ModePhases>; 2] {
    let t = order.transverse();
    let potential = profile(transverse, t, t, transverse_coefficient);
    let k = WAVES.map(|n| n.map(|axis| k0 * BigInt::from(axis)));
    let perpendicular = k.each_ref().map(|[x, y]| [-y, x.clone()]);
    let longitudinal = k.each_ref().map(|wave| {
        let square: Q = wave.iter().map(|component| component * component).sum();
        wave.each_ref().map(|component| component / (h * &square))
    });
    from_fn(|axis| {
        (0..=order.poloidal().max(t))
            .map(|power| {
                from_fn(|mode| {
                    let mut phase = [Q::ZERO, Q::ZERO];
                    if let Some(slope) = vertical.get(power + 1) {
                        // i k/|k|² times w_z rotates (cos, sin) to (sin, -cos).
                        let factor = &longitudinal[mode][axis] * BigInt::from(power + 1);
                        let [cosine, sine] = &slope[mode];
                        phase = [sine * &factor, -cosine * factor];
                    }
                    if let Some(potential) = potential.get(power) {
                        for (out, value) in phase.iter_mut().zip(&potential[mode]) {
                            *out += value * &perpendicular[mode][axis];
                        }
                    }
                    phase
                })
            })
            .collect()
    })
}

/// Differentiate at fixed Cartesian depth before composing with the graph.
pub(super) fn spatial_derivative(
    profile: &[Spectrum],
    axis: usize,
    h: &Q,
    k0: &Q,
) -> Vec<Spectrum> {
    if axis == 2 {
        profile
            .iter()
            .enumerate()
            .skip(1)
            .map(|(degree, field)| field.clone().scaled(&(Q::from_integer(degree.into()) / h)))
            .collect()
    } else {
        profile
            .iter()
            .map(|field| field.clone().derivative(axis, k0))
            .collect()
    }
}

pub(super) fn velocity_gradient(
    velocity: [&[Spectrum]; 3],
    h: &Q,
    k0: &Q,
) -> [[Vec<Spectrum>; 3]; 3] {
    velocity.map(|component| from_fn(|axis| spatial_derivative(component, axis, h, k0)))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Clearance {
    Proved,
    Unresolved,
}

impl Clearance {
    pub(super) fn label(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Unresolved => "unresolved",
        }
    }
}

pub(super) fn height_phases(values: &Coefficients) -> ModePhases {
    values
        .each_ref()
        .map(|mode| mode.height.map(|value| word_ratio(value.to_bits())))
}

pub(super) fn clearance(h: &Q, height: &ModePhases) -> Clearance {
    // The six normalized phases are each bounded in magnitude by sqrt(2).
    let sum: Q = height
        .iter()
        .flatten()
        .map(|word| {
            if word.numer().sign() == Sign::Minus {
                -word
            } else {
                word.clone()
            }
        })
        .sum();
    if h * h > &sum * &sum * BigInt::from(2) {
        Clearance::Proved
    } else {
        Clearance::Unresolved
    }
}

pub(super) fn evaluate_profile(profile: &[Spectrum], powers: &[Spectrum]) -> Spectrum {
    profile
        .iter()
        .zip(&powers[..profile.len()])
        .map(|(coefficient, power)| coefficient.product(power))
        .sum()
}

pub(super) fn graph_depth_powers(relative_height: &Spectrum, degree: usize) -> Vec<Spectrum> {
    let mut depth = Spectrum::one();
    depth.add(relative_height.clone());
    let mut powers = Vec::with_capacity(degree + 1);
    powers.push(Spectrum::one());
    for power in 0..degree {
        powers.push(powers[power].product(&depth));
    }
    powers
}

struct GraphRates {
    vertical: Spectrum,
    advection: Spectrum,
    flat: Spectrum,
    first_variation: Spectrum,
    flux_rate: Spectrum,
    clearance: Clearance,
}

impl GraphRates {
    fn new(parameters: Parameters, order: VerticalOrder, values: &Coefficients) -> Self {
        let [h, _, _, _, _, k0] = parameters.bits();
        let [h, k0] = [h, k0].map(word_ratio);
        let height_words = height_phases(values);
        let clearance = clearance(&h, &height_words);
        let height = Spectrum::from_phases(&height_words);
        let gradient: [Spectrum; 2] = from_fn(|axis| height.clone().derivative(axis, &k0));
        let relative_height = height.scaled(&h.recip());

        let vertical = stored_poloidal(values, order);
        let profiles = CartesianProfiles::new(values, order, &vertical, &h, &k0);
        // Degree <= 9 in r, so the final rate has at most 10 wave factors.
        let degree = order.poloidal().max(order.transverse()) + 1;
        let powers = graph_depth_powers(&relative_height, degree);

        let vertical = evaluate_profile(&profiles.vertical, &powers);
        let advection = profiles
            .horizontal
            .iter()
            .zip(&gradient)
            .map(|(component, slope)| evaluate_profile(component, &powers).product(slope))
            .sum();
        let flat = profiles.vertical.iter().cloned().sum();
        let flat_derivative: Spectrum = profiles
            .vertical
            .iter()
            .enumerate()
            .skip(1)
            .map(|(power, coefficient)| coefficient.clone().scaled(&Q::from_integer(power.into())))
            .sum();
        let flat_advection = profiles
            .horizontal
            .iter()
            .zip(gradient)
            .map(|(component, slope)| {
                let at_lid: Spectrum = component.iter().cloned().sum();
                at_lid.product(&slope)
            })
            .sum();
        let first_variation = relative_height
            .product(&flat_derivative)
            .subtract(flat_advection);

        // Independently integrate each horizontal profile from r=0 to the
        // graph and differentiate the resulting horizontal flux in x and y.
        let divergence: Spectrum = profiles
            .horizontal
            .iter()
            .enumerate()
            .map(|(axis, component)| {
                let flux: Spectrum = component
                    .iter()
                    .zip(&powers[1..])
                    .enumerate()
                    .map(|(power, (coefficient, depth))| {
                        coefficient
                            .product(depth)
                            .scaled(&(&h / BigInt::from(power + 1)))
                    })
                    .sum();
                flux.derivative(axis, &k0)
            })
            .sum();
        let flux_rate = divergence.scaled(&Q::from_integer((-1).into()));
        Self {
            vertical,
            advection,
            flat,
            first_variation,
            flux_rate,
            clearance,
        }
    }

    fn full(&self) -> io::Result<Spectrum> {
        let full = self.vertical.clone().subtract(self.advection.clone());
        if full.has_dc() {
            return Err(io::Error::other("graph rate has nonzero mean"));
        }
        if let Some(wave) = full.first_non_hermitian() {
            return Err(io::Error::other(format!(
                "graph rate lacks conjugate symmetry at {wave:?}"
            )));
        }
        if let Some(wave) = full.clone().subtract(self.flux_rate.clone()).first_wave() {
            return Err(io::Error::other(format!(
                "graph rate disagrees with negative flux divergence at {wave:?}"
            )));
        }
        Ok(full)
    }

    fn mean_squares(&self) -> io::Result<[MeanSquare; 3]> {
        let full = self.full()?;
        let correction = full.clone().subtract(self.flat.clone());
        let remainder = correction.clone().subtract(self.first_variation.clone());
        Ok([
            correction.mean_square(|_| true),
            full.mean_square(outside_catalogue),
            remainder.mean_square(|_| true),
        ])
    }
}

fn outside_catalogue(wave: Wave) -> bool {
    !WAVES.iter().any(|&n| wave == n || wave == n.map(|k| -k))
}

#[derive(Debug, PartialEq, Eq)]
struct GraphEndpoint {
    time: u64,
    clearance: Clearance,
    powers: [[BigInt; 2]; 3],
}

impl GraphEndpoint {
    fn measure(receipt: &Receipt<'_>) -> io::Result<Self> {
        let operator = receipt.operator();
        let rates = GraphRates::new(operator.parameters(), operator.order(), receipt.endpoint());
        Ok(Self {
            time: receipt.stage_times()[receipt.method().stages() - 1].to_bits(),
            clearance: rates.clearance,
            powers: rates.mean_squares()?.map(|power| power.outward_words()),
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
struct GraphRow {
    boundary: usize,
    arms: [GraphEndpoint; 2],
}

const ARMS: [&str; 2] = ["candidate", "control"];

#[derive(Debug, PartialEq, Eq)]
pub(super) struct MovingGraphReport {
    orders: [VerticalOrder; 2],
    rows: Vec<GraphRow>,
}

impl MovingGraphReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn compare(
        &mut self,
        boundary: usize,
        receipts: [&Receipt<'_>; 2],
    ) -> io::Result<()> {
        let measure = |arm: usize| {
            GraphEndpoint::measure(receipts[arm])
                .map_err(|error| io::Error::other(format!("{} moving graph ({error})", ARMS[arm])))
        };
        self.rows.push(GraphRow {
            boundary,
            arms: [measure(0)?, measure(1)?],
        });
        Ok(())
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Matched moving-graph kinematics")?;
        writeln!(
            writer,
            "Each handoff compares a transfer from order {sp}/{st} to {tp}/{tt} with a same-order control. Each row uses the final stage of the corresponding committed linear successor."
        )?;
        writeln!(
            writer,
            "The graph rate F = w(x,y,eta) - u_h(x,y,eta) dot grad_h eta is in m/s. The fixed Cartesian velocity uses the original slab polynomials at r = 1 + eta/h, continued above the reference lid wherever eta > 0."
        )?;
        writeln!(
            writer,
            "Every Fourier coefficient agrees with the negative horizontal divergence of the depth-integrated horizontal flux from the bed to the graph. The mean is exactly zero and opposite waves are conjugates."
        )?;
        writeln!(
            writer,
            "The flat rate is w(x,y,0). The first shape variation is eta w_z(x,y,0) - u_h(x,y,0) dot grad_h eta. F minus the flat rate is the finite-amplitude kinematic correction. A temporal residual subtracts a kinematic rate from the stored eta_t."
        )?;
        writeln!(
            writer,
            "Each mean square is a full horizontal-period area average in m^2/s^2. The outside-catalogue mean square includes all waves outside the original three signed pairs. Divide outward Q96 words by 2^96."
        )?;
        writeln!(
            writer,
            "Bed clearance is proved when h strictly exceeds sqrt(2) times the sum of the absolute height coefficients, and unresolved otherwise."
        )?;
        write!(
            writer,
            "boundary,handoff_time_s,endpoint_time_s,arm,bed_clearance"
        )?;
        for metric in [
            "full_minus_flat",
            "outside_catalogue",
            "full_minus_flat_and_first_variation",
        ] {
            write!(
                writer,
                ",{metric}_mean_square_lower_q96_m2_s-2,{metric}_mean_square_upper_q96_m2_s-2"
            )?;
        }
        writeln!(writer)?;
        for row in &self.rows {
            for (arm, endpoint) in ARMS.into_iter().zip(&row.arms) {
                let time = f64::from_bits(endpoint.time);
                let clearance = endpoint.clearance.label();
                write!(
                    writer,
                    "{},{},{time},{arm},{clearance}",
                    row.boundary,
                    boundary_time(row.boundary)
                )?;
                for [lower, upper] in &endpoint.powers {
                    write!(writer, ",{lower},{upper}")?;
                }
                writeln!(writer)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "moving_graph_kinematics/tests.rs"]
mod tests;

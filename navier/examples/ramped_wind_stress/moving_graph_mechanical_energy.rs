//! End-left mechanical energy and power per unit projected area.

use super::moving_graph_kinematics::spectrum::{ExactMean, FRACTIONAL_BITS, Spectrum};
use super::moving_graph_kinetic_energy::{
    ARMS, EnergySite, KineticMeasurement, MeasuredKineticEndpoint, SITE_HEADER,
};
use super::moving_graph_stress::{dot, load_spectrum, slope_square_cap};
use super::stretching::word_ratio;
use super::{CELLS, order_words};
use navier::free_surface::response::{Loads, Parameters, VerticalOrder};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    io::{self, Write},
};

fn ratio(numerator: i64, denominator: i64) -> Q {
    Q::new(numerator.into(), denominator.into())
}

pub(super) struct AreaPotential {
    excess: Spectrum,
    slope_factor: Spectrum,
    hessian_factor: Spectrum,
}

impl AreaPotential {
    pub(super) fn new(squared_slope: &Spectrum) -> Self {
        let q = squared_slope;
        let q2 = q.product(q);
        let half_q = q.clone().scaled(&ratio(1, 2));
        // For A(q) = 1 + q/2 - q²/8 + q³/16, use T = 2A' and V = -2T'.
        let mut excess = half_q.clone().subtract(q2.clone().scaled(&ratio(1, 8)));
        excess.add(q2.product(q).scaled(&ratio(1, 16)));
        let mut slope_factor = Spectrum::one().subtract(half_q);
        slope_factor.add(q2.scaled(&ratio(3, 8)));
        let hessian_factor = Spectrum::one().subtract(q.clone().scaled(&ratio(3, 2)));
        Self {
            excess,
            slope_factor,
            hessian_factor,
        }
    }

    pub(super) fn area_factor(&self) -> Spectrum {
        let mut factor = Spectrum::one();
        factor.add(self.excess.clone());
        factor
    }
}

pub(super) fn area_factor_error(slope_square_cap: &Q) -> Q {
    ratio(5, 128) * slope_square_cap.pow(4)
}

struct SurfaceGeometry {
    potential: AreaPotential,
    laplacian: Spectrum,
    slope_hessian: Spectrum,
}

impl SurfaceGeometry {
    fn new(slopes: &[Spectrum; 2], k0: &Q) -> Self {
        let hessian: [[Spectrum; 2]; 2] = slopes
            .each_ref()
            .map(|s| from_fn(|axis| s.clone().derivative(axis, k0)));
        let laplacian = [hessian[0][0].clone(), hessian[1][1].clone()]
            .into_iter()
            .sum();
        let slope_hessian = dot(slopes, &hessian.each_ref().map(|row| dot(row, slopes)));
        Self {
            potential: AreaPotential::new(&dot(slopes, slopes)),
            laplacian,
            slope_hessian,
        }
    }

    fn curvature(&self) -> Spectrum {
        self.potential
            .slope_factor
            .product(&self.laplacian)
            .subtract(self.potential.hessian_factor.product(&self.slope_hessian))
    }
}

const METRICS: [(&str, &str); 13] = [
    ("gravity_energy", "J_m-2"),
    ("capillary_energy", "J_m-2"),
    ("total_energy", "J_m-2"),
    ("gravity_rate", "W_m-2"),
    ("capillary_rate", "W_m-2"),
    ("total_rate", "W_m-2"),
    ("wind_work", "W_m-2"),
    ("traction_defect_work", "W_m-2"),
    ("surface_kinematic_work", "W_m-2"),
    ("dissipation", "W_m-2"),
    ("linear_bulk_work", "W_m-2"),
    ("advective_bulk_work", "W_m-2"),
    ("kinetic_surface_slip", "W_m-2"),
];

type EnergyWords = [[BigInt; 2]; METRICS.len()];

fn measure(
    parameters: Parameters,
    end_load: &Loads,
    kinetic: &KineticMeasurement,
) -> io::Result<EnergyWords> {
    let [_, rho, _, g, gamma, k0] = parameters.bits().map(word_ratio);
    let rho_g = rho * g;
    let surface = &kinetic.surface;
    let kinetic = &kinetic.balance;
    let eta = &surface.height;
    let eta_t = &surface.height_rate;
    let s = &surface.slopes;
    let geometry = SurfaceGeometry::new(s, &k0);
    let one = Spectrum::one();
    let area_factor = geometry.potential.area_factor();
    let curvature = geometry.curvature();
    let restoring = eta
        .clone()
        .scaled(&rho_g)
        .subtract(curvature.clone().scaled(&gamma));
    let tau = load_spectrum(end_load);
    let u = &surface.velocity;
    let slope_rate = dot(s, &from_fn(|axis| eta_t.clone().derivative(axis, &k0)));
    let load_power = dot(&tau, u);
    let gravity_energy = eta.mean_product(eta).scaled(&(&rho_g / BigInt::from(2)));
    let capillary_energy = geometry.potential.excess.mean_product(&one).scaled(&gamma);
    let total_energy: ExactMean = [&kinetic.kinetic_energy, &gravity_energy, &capillary_energy]
        .into_iter()
        .cloned()
        .sum();
    let gravity_rate = eta.mean_product(eta_t).scaled(&rho_g);
    let capillary_rate = geometry
        .potential
        .slope_factor
        .mean_product(&slope_rate)
        .scaled(&gamma);
    if capillary_rate != curvature.mean_product(eta_t).scaled(&-&gamma) {
        return Err(io::Error::other(
            "capillary area rate disagrees with restoring curvature work",
        ));
    }
    let total_rate: ExactMean = [&kinetic.rate, &gravity_rate, &capillary_rate]
        .into_iter()
        .cloned()
        .sum();
    let wind_work = load_power.mean_product(&area_factor);
    let traction_defect_work: ExactMean = u
        .iter()
        .zip(&surface.normal)
        .zip(&surface.viscous_traction)
        .zip(&tau)
        .map(|(((u, n), viscous), tau)| {
            let mut traction = viscous.clone().subtract(surface.pressure.product(n));
            traction.add(restoring.product(n));
            let defect = traction.subtract(area_factor.product(tau));
            u.mean_product(&defect)
        })
        .sum();
    let traction_from_balance: ExactMean = [
        kinetic.pressure_work.clone(),
        kinetic.viscous_work.clone(),
        restoring.mean_product(&surface.flux),
        wind_work.clone().scaled(&-Q::ONE),
    ]
    .into_iter()
    .sum();
    if traction_defect_work != traction_from_balance {
        return Err(io::Error::other(
            "Cartesian traction work disagrees with the pressure, viscous, restoring and wind work",
        ));
    }
    if surface.flux.mean_product(&one) != ExactMean::default() {
        return Err(io::Error::other("projected graph flux has a nonzero mean"));
    }
    let surface_kinematic_work = restoring.mean_product(&surface.kinematic_defect);
    let rate_and_dissipation: ExactMean = [&total_rate, &kinetic.dissipation]
        .into_iter()
        .cloned()
        .sum();
    let total_work: ExactMean = [
        &wind_work,
        &traction_defect_work,
        &surface_kinematic_work,
        &kinetic.linear_bulk_work,
        &kinetic.advective_bulk_work,
        &kinetic.surface_slip,
    ]
    .into_iter()
    .cloned()
    .sum();
    if rate_and_dissipation != total_work {
        return Err(io::Error::other(
            "mechanical-energy proxy balance does not close",
        ));
    }

    // The Taylor bounds hold for all nonnegative q <= M, even when M exceeds one.
    let bound = slope_square_cap(&surface.height_phases, &k0);
    let area_error = area_factor_error(&bound);
    let slope_error = ratio(5, 16) * bound.pow(3);
    let hessian_error = ratio(15, 8) * bound.pow(2);
    let capillary_energy_error = &gamma * &area_error;
    let capillary_rate_error = &gamma * &slope_error * slope_rate.sup_upper();
    let wind_work_error = area_error * load_power.sup_upper();
    let restoring_error = |factor: &Spectrum| {
        &gamma
            * (&slope_error * geometry.laplacian.product(factor).sup_upper()
                + &hessian_error * geometry.slope_hessian.product(factor).sup_upper())
    };
    let traction_error = &wind_work_error + restoring_error(&surface.flux);
    let kinematic_error = restoring_error(&surface.kinematic_defect);
    let storage_words =
        |mean: &ExactMean| mean.shifted_words([&-&capillary_energy_error, &Q::ZERO]);
    let power_words = |mean: &ExactMean, error: &Q| mean.shifted_words([&-error, error]);
    Ok([
        gravity_energy.outward_words(),
        storage_words(&capillary_energy),
        storage_words(&total_energy),
        gravity_rate.outward_words(),
        power_words(&capillary_rate, &capillary_rate_error),
        power_words(&total_rate, &capillary_rate_error),
        power_words(&wind_work, &wind_work_error),
        power_words(&traction_defect_work, &traction_error),
        power_words(&surface_kinematic_work, &kinematic_error),
        kinetic.dissipation.outward_words(),
        kinetic.linear_bulk_work.outward_words(),
        kinetic.advective_bulk_work.outward_words(),
        kinetic.surface_slip.outward_words(),
    ])
}

struct EnergyRow {
    boundary: usize,
    arms: [(EnergySite, EnergyWords); 2],
}

pub(super) struct MovingGraphMechanicalEnergyReport {
    orders: [VerticalOrder; 2],
    rows: Vec<EnergyRow>,
}

impl MovingGraphMechanicalEnergyReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn compare(
        &mut self,
        boundary: usize,
        endpoints: &[MeasuredKineticEndpoint; 2],
    ) -> io::Result<()> {
        let read = |arm: usize| {
            let endpoint = &endpoints[arm];
            let (parameters, end_load) = endpoint.parameters_and_end_load();
            let words = measure(parameters, end_load, endpoint.kinetic()).map_err(|error| {
                io::Error::other(format!("{} mechanical energy ({error})", ARMS[arm]))
            })?;
            Ok::<_, io::Error>((endpoint.site(), words))
        };
        self.rows.push(EnergyRow {
            boundary,
            arms: [read(0)?, read(1)?],
        });
        Ok(())
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Matched moving-graph mechanical energy")?;
        writeln!(
            writer,
            "The candidate transfers from order {sp}/{st} to {tp}/{tt}. The control keeps order {sp}/{st}. Each row uses the end-left of that arm's committed linear successor and its original duration."
        )?;
        writeln!(
            writer,
            "All terms are means over one uniform projected horizontal period. The kinetic terms integrate Cartesian slab profiles up to z = eta. Total energy includes kinetic energy, gravity and excess capillary area. The rate uses the stored eta_t."
        )?;
        writeln!(
            writer,
            "Wind work converts the supplied Cartesian traction per actual surface area using the graph area factor. Traction defect work pairs surface velocity with water stress, restoring traction and the negative of the applied traction. Water stress uses hydrostatic-subtracted pressure and the projected normal N = (-eta_x, -eta_y, 1). Surface kinematic work pairs restoring pressure with eta_t minus the projected velocity flux."
        )?;
        writeln!(
            writer,
            "Total rate plus dissipation equals wind work plus traction defect work, surface kinematic work, linear bulk work, advective bulk work and kinetic surface slip. The cubic area potential and its variational curvature satisfy this balance in exact arithmetic. Taylor remainders enclose the physical graph terms."
        )?;
        writeln!(
            writer,
            "Bed clearance is proved when h strictly exceeds sqrt(2) times the sum of the absolute height coefficients. Divide signed outward Q{FRACTIONAL_BITS} words by 2^{FRACTIONAL_BITS} for J/m^2 or W/m^2."
        )?;
        write!(writer, "{SITE_HEADER}")?;
        for (metric, unit) in METRICS {
            write!(
                writer,
                ",{metric}_lower_q{FRACTIONAL_BITS}_{unit},{metric}_upper_q{FRACTIONAL_BITS}_{unit}"
            )?;
        }
        writeln!(writer)?;
        for row in &self.rows {
            for (arm, (site, words)) in ARMS.into_iter().zip(&row.arms) {
                site.write(writer, row.boundary, arm)?;
                for [lower, upper] in words {
                    write!(writer, ",{lower},{upper}")?;
                }
                writeln!(writer)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "moving_graph_mechanical_energy/tests.rs"]
mod tests;

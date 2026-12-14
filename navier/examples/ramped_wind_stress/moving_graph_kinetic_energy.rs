//! End-left kinetic energy and power over a Cartesian moving column.

use super::moving_graph_kinematics::spectrum::{ExactMean, FRACTIONAL_BITS, ModePhases, Spectrum};
use super::moving_graph_kinematics::{
    CartesianProfiles, Clearance, EndLeftRate, clearance, evaluate_profile, graph_depth_powers,
    height_phases, spatial_derivative, stored_poloidal, velocity_gradient,
};
use super::moving_graph_stress::pressure_profile;
use super::stretching::word_ratio;
use super::{CELLS, boundary_time, order_words};
use navier::free_surface::response::{Loads, Method, Parameters, Receipt, VerticalOrder};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    io::{self, Write},
};

// Monomial coefficients in r = 1 + z/h, with a finite horizontal Fourier
// field at each power. All derivatives act before changing the upper limit.
type Profile = Vec<Spectrum>;

fn sum_profiles(profiles: impl IntoIterator<Item = Profile>) -> Profile {
    let mut sum = Vec::<Spectrum>::new();
    for profile in profiles {
        sum.resize_with(sum.len().max(profile.len()), Spectrum::default);
        for (out, value) in sum.iter_mut().zip(profile) {
            out.add(value);
        }
    }
    sum
}

fn product_profiles(a: &[Spectrum], b: &[Spectrum]) -> Profile {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut product = vec![Spectrum::default(); a.len() + b.len() - 1];
    for (i, a) in a.iter().enumerate() {
        for (j, b) in b.iter().enumerate() {
            product[i + j].add(a.product(b));
        }
    }
    product
}

fn scale_profile(profile: Profile, scale: &Q) -> Profile {
    profile.into_iter().map(|c| c.scaled(scale)).collect()
}

fn dot_profiles(a: [&[Spectrum]; 3], b: [&[Spectrum]; 3]) -> Profile {
    sum_profiles(a.into_iter().zip(b).map(|(a, b)| product_profiles(a, b)))
}

fn integral_mean(profile: &[Spectrum], depth_powers: &[Spectrum], h: &Q) -> ExactMean {
    profile
        .iter()
        .zip(&depth_powers[1..][..profile.len()])
        .enumerate()
        .map(|(power, (coefficient, depth))| {
            coefficient
                .mean_product(depth)
                .scaled(&(h / BigInt::from(power + 1)))
        })
        .sum()
}

struct KineticSnapshot {
    h: Q,
    rho: Q,
    mu: Q,
    k0: Q,
    height: ModePhases,
    height_rate: ModePhases,
    velocity: CartesianProfiles,
    velocity_rate: CartesianProfiles,
    pressure: Profile,
}

impl KineticSnapshot {
    fn end_left(receipt: &Receipt<'_>) -> Self {
        let operator = receipt.operator();
        let values = receipt.endpoint();
        let order = operator.order();
        let [h, rho, mu, _, _, k0] = operator.parameters().bits().map(word_ratio);
        let rate = EndLeftRate::new(receipt);
        let w = stored_poloidal(values, order);
        let wt = rate.poloidal();
        let velocity = CartesianProfiles::new(values, order, &w, &h, &k0);
        let velocity_rate = rate.cartesian(&wt, &h, &k0);
        let pressure = pressure_profile(&w, &wt, &h, &rho, &mu, &k0);
        Self {
            h,
            rho,
            mu,
            k0,
            height: height_phases(values),
            height_rate: rate.height(),
            velocity,
            velocity_rate,
            pressure,
        }
    }

    fn measure(&self) -> io::Result<KineticMeasurement> {
        let (h, rho, mu, k0) = (&self.h, &self.rho, &self.mu, &self.k0);
        let velocity = self.velocity.components();
        let momentum_rate = self
            .velocity_rate
            .components()
            .map(|component| scale_profile(component.to_vec(), rho));
        let gradient = velocity_gradient(velocity, h, k0);
        let strain: [[Profile; 3]; 3] = from_fn(|i| {
            from_fn(|j| sum_profiles([gradient[i][j].clone(), gradient[j][i].clone()]))
        });
        let laplacian = gradient.each_ref().map(|row| {
            sum_profiles(
                row.iter()
                    .enumerate()
                    .map(|(axis, component)| spatial_derivative(component, axis, h, k0)),
            )
        });

        let kinetic_density =
            scale_profile(dot_profiles(velocity, velocity), &(rho / BigInt::from(2)));
        let bulk_rate = dot_profiles(velocity, momentum_rate.each_ref().map(Vec::as_slice));
        let dissipation_density = scale_profile(
            sum_profiles(strain.iter().flatten().map(|s| product_profiles(s, s))),
            &(mu / BigInt::from(2)),
        );
        let linear_force = from_fn(|i| {
            sum_profiles([
                momentum_rate[i].clone(),
                spatial_derivative(&self.pressure, i, h, k0),
                scale_profile(laplacian[i].clone(), &-mu),
            ])
        });
        let advective_force = gradient.each_ref().map(|row| {
            scale_profile(
                dot_profiles(velocity, row.each_ref().map(Vec::as_slice)),
                rho,
            )
        });
        let linear_work = dot_profiles(velocity, linear_force.each_ref().map(Vec::as_slice));
        let advective_work = dot_profiles(velocity, advective_force.each_ref().map(Vec::as_slice));

        let height = Spectrum::from_phases(&self.height);
        let slopes: [Spectrum; 2] = from_fn(|axis| height.clone().derivative(axis, k0));
        let normal = [
            slopes[0].clone().scaled(&-Q::ONE),
            slopes[1].clone().scaled(&-Q::ONE),
            Spectrum::one(),
        ];
        let depth_degree = [
            kinetic_density.len(),
            bulk_rate.len(),
            dissipation_density.len(),
            linear_work.len(),
            advective_work.len(),
        ]
        .into_iter()
        .max()
        .expect("nonempty set of integrands");
        let depth_powers = graph_depth_powers(&height.clone().scaled(&h.recip()), depth_degree);
        let at_graph = |profile: &[Spectrum]| evaluate_profile(profile, &depth_powers);
        let volume_mean = |profile: &[Spectrum]| integral_mean(profile, &depth_powers, h);
        let surface_velocity = velocity.map(at_graph);
        let surface_kinetic_density = at_graph(&kinetic_density);
        let surface_pressure = at_graph(&self.pressure);
        let flux: Spectrum = surface_velocity
            .iter()
            .zip(&normal)
            .map(|(u, n)| u.product(n))
            .sum();
        let strain_normal = strain.each_ref().map(|row| {
            row.iter()
                .zip(&normal)
                .map(|(component, n)| at_graph(component).product(n))
                .sum::<Spectrum>()
        });
        let viscous_work = surface_velocity
            .iter()
            .zip(&strain_normal)
            .map(|(u, strain)| u.mean_product(strain).scaled(mu))
            .sum();
        let viscous_traction = strain_normal.map(|strain| strain.scaled(mu));
        let height_rate = Spectrum::from_phases(&self.height_rate);
        let surface_advection = surface_kinetic_density.mean_product(&flux);
        let kinematic_defect = height_rate.clone().subtract(flux.clone());
        let terms = EnergyBalance {
            kinetic_energy: volume_mean(&kinetic_density),
            rate: [
                volume_mean(&bulk_rate),
                surface_kinetic_density.mean_product(&height_rate),
            ]
            .into_iter()
            .sum(),
            dissipation: volume_mean(&dissipation_density),
            pressure_work: surface_pressure.mean_product(&flux).scaled(&-Q::ONE),
            viscous_work,
            linear_bulk_work: volume_mean(&linear_work),
            advective_bulk_work: volume_mean(&advective_work),
            surface_slip: surface_kinetic_density.mean_product(&kinematic_defect),
        };
        if terms.advective_bulk_work != surface_advection {
            return Err(io::Error::other(
                "bulk advective work disagrees with surface kinetic-energy flux",
            ));
        }
        if terms.rate_and_dissipation() != terms.total_work() {
            return Err(io::Error::other("kinetic-energy balance does not close"));
        }
        Ok(KineticMeasurement {
            balance: terms,
            clearance: clearance(h, &self.height),
            surface: KineticSurface {
                height_phases: self.height.clone(),
                height,
                height_rate,
                slopes,
                normal,
                velocity: surface_velocity,
                flux,
                kinematic_defect,
                pressure: surface_pressure,
                viscous_traction,
            },
        })
    }
}

pub(super) struct KineticSurface {
    pub(super) height_phases: ModePhases,
    pub(super) height: Spectrum,
    pub(super) height_rate: Spectrum,
    pub(super) slopes: [Spectrum; 2],
    pub(super) normal: [Spectrum; 3],
    pub(super) velocity: [Spectrum; 3],
    pub(super) flux: Spectrum,
    pub(super) kinematic_defect: Spectrum,
    pub(super) pressure: Spectrum,
    pub(super) viscous_traction: [Spectrum; 3],
}

pub(super) struct KineticMeasurement {
    pub(super) balance: EnergyBalance,
    clearance: Clearance,
    pub(super) surface: KineticSurface,
}

pub(super) struct MeasuredKineticEndpoint {
    site: EnergySite,
    parameters: Parameters,
    end_load: Loads,
    kinetic: KineticMeasurement,
}

impl MeasuredKineticEndpoint {
    pub(super) fn measure(receipt: &Receipt<'_>) -> io::Result<Self> {
        let kinetic = KineticSnapshot::end_left(receipt).measure()?;
        Ok(Self {
            site: EnergySite::new(receipt, kinetic.clearance),
            parameters: receipt.operator().parameters(),
            end_load: *receipt.end_load(),
            kinetic,
        })
    }

    pub(super) fn compare(receipts: [&Receipt<'_>; 2]) -> io::Result<[Self; 2]> {
        let measure = |arm: usize| {
            Self::measure(receipts[arm]).map_err(|error| {
                io::Error::other(format!("{} kinetic energy ({error})", ARMS[arm]))
            })
        };
        Ok([measure(0)?, measure(1)?])
    }

    pub(super) fn site(&self) -> EnergySite {
        self.site
    }

    pub(super) fn parameters_and_end_load(&self) -> (Parameters, &Loads) {
        (self.parameters, &self.end_load)
    }

    pub(super) fn kinetic(&self) -> &KineticMeasurement {
        &self.kinetic
    }
}

pub(super) const ARMS: [&str; 2] = ["candidate", "control"];
pub(super) const SITE_HEADER: &str =
    "boundary,handoff_time_s,endpoint_time_s,duration_s,method,arm,bed_clearance";

const METRICS: [(&str, &str); 8] = [
    ("kinetic_energy", "J_m-2"),
    ("rate", "W_m-2"),
    ("dissipation", "W_m-2"),
    ("pressure_work", "W_m-2"),
    ("viscous_work", "W_m-2"),
    ("linear_bulk_work", "W_m-2"),
    ("advective_bulk_work", "W_m-2"),
    ("surface_slip", "W_m-2"),
];

#[derive(Debug, PartialEq, Eq)]
pub(super) struct EnergyBalance {
    pub(super) kinetic_energy: ExactMean,
    pub(super) rate: ExactMean,
    pub(super) dissipation: ExactMean,
    pub(super) pressure_work: ExactMean,
    pub(super) viscous_work: ExactMean,
    pub(super) linear_bulk_work: ExactMean,
    pub(super) advective_bulk_work: ExactMean,
    pub(super) surface_slip: ExactMean,
}

impl EnergyBalance {
    fn fields(&self) -> [&ExactMean; METRICS.len()] {
        [
            &self.kinetic_energy,
            &self.rate,
            &self.dissipation,
            &self.pressure_work,
            &self.viscous_work,
            &self.linear_bulk_work,
            &self.advective_bulk_work,
            &self.surface_slip,
        ]
    }

    fn rate_and_dissipation(&self) -> ExactMean {
        [&self.rate, &self.dissipation].into_iter().cloned().sum()
    }

    fn total_work(&self) -> ExactMean {
        [
            &self.pressure_work,
            &self.viscous_work,
            &self.linear_bulk_work,
            &self.advective_bulk_work,
            &self.surface_slip,
        ]
        .into_iter()
        .cloned()
        .sum()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct EnergySite {
    time: u64,
    duration: u64,
    method: Method,
    clearance: Clearance,
}

impl EnergySite {
    fn new(receipt: &Receipt<'_>, clearance: Clearance) -> Self {
        Self {
            time: receipt.stage_times()[receipt.method().stages() - 1].to_bits(),
            duration: receipt.duration().to_bits(),
            method: receipt.method(),
            clearance,
        }
    }

    pub(super) fn write(
        &self,
        writer: &mut impl Write,
        boundary: usize,
        arm: &str,
    ) -> io::Result<()> {
        let time = f64::from_bits(self.time);
        let duration = f64::from_bits(self.duration);
        let clearance = self.clearance.label();
        let method = match self.method {
            Method::BackwardEuler => "backward-euler",
            Method::RadauIIA => "radau-iia",
        };
        write!(
            writer,
            "{boundary},{},{time},{duration},{method},{arm},{clearance}",
            boundary_time(boundary)
        )
    }
}

#[derive(Debug, PartialEq, Eq)]
struct EnergyEndpoint {
    site: EnergySite,
    words: [[BigInt; 2]; METRICS.len()],
}

impl EnergyEndpoint {
    fn new(endpoint: &MeasuredKineticEndpoint) -> Self {
        Self {
            site: endpoint.site,
            words: endpoint
                .kinetic
                .balance
                .fields()
                .map(ExactMean::outward_words),
        }
    }
}

struct EnergyRow {
    boundary: usize,
    arms: [EnergyEndpoint; 2],
}

pub(super) struct MovingGraphKineticEnergyReport {
    orders: [VerticalOrder; 2],
    rows: Vec<EnergyRow>,
}

impl MovingGraphKineticEnergyReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn push(&mut self, boundary: usize, endpoints: &[MeasuredKineticEndpoint; 2]) {
        self.rows.push(EnergyRow {
            boundary,
            arms: endpoints.each_ref().map(EnergyEndpoint::new),
        });
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Matched moving-graph kinetic energy")?;
        writeln!(
            writer,
            "The candidate transfers from order {sp}/{st} to {tp}/{tt}. The control keeps order {sp}/{st}. Each row uses the end-left of that arm's committed linear successor and its original duration."
        )?;
        writeln!(
            writer,
            "The volume terms integrate the fixed Cartesian slab polynomials from the bed to z = eta, including their continuation above the reference lid. All means use one uniform projected horizontal period."
        )?;
        writeln!(
            writer,
            "The rate includes stored eta_t. Surface work uses hydrostatic-subtracted pressure and the viscous stress with projected normal N = (-eta_x, -eta_y, 1). Surface slip is the mean of top kinetic-energy density times (eta_t - u dot N)."
        )?;
        writeln!(
            writer,
            "Rate plus dissipation equals pressure work plus viscous work plus linear bulk work plus advective bulk work plus surface slip. Both this balance and the equality of advective bulk work with the surface kinetic-energy flux are checked in exact arithmetic."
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
            for (arm, endpoint) in ARMS.into_iter().zip(&row.arms) {
                endpoint.site.write(writer, row.boundary, arm)?;
                for [lower, upper] in &endpoint.words {
                    write!(writer, ",{lower},{upper}")?;
                }
                writeln!(writer)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "moving_graph_kinetic_energy/tests.rs"]
pub(super) mod tests;

#[cfg(test)]
#[path = "moving_graph_kinetic_energy/quadrature.rs"]
pub(super) mod quadrature;

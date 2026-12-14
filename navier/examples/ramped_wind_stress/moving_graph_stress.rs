//! End-left traction residuals on the endpoint graph and reference lid.

use super::moving_graph_kinematics::spectrum::{FRACTIONAL_BITS, MeanSquare, ModePhases, Spectrum};
use super::moving_graph_kinematics::{
    CartesianProfiles, Clearance, EndLeftRate, clearance, evaluate_profile, graph_depth_powers,
    height_phases, stored_poloidal, velocity_gradient,
};
use super::stretching::word_ratio;
use super::{CELLS, boundary_time, order_words};
use navier::free_surface::response::{
    Coefficients, Loads, Method, Parameters, Receipt, VerticalOrder, WAVES,
};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    io::{self, Write},
};

type Vector = [Spectrum; 3];
type Tensor = [Vector; 3];
type RmsWords = [BigInt; 2];

pub(super) fn pressure_profile(
    w: &[ModePhases],
    wt: &[ModePhases],
    h: &Q,
    rho: &Q,
    mu: &Q,
    k0: &Q,
) -> Vec<Spectrum> {
    let kh = (h * k0).pow(2);
    let inverse_relative_depth = WAVES.map(|[x, y]| (&kh * BigInt::from(x * x + y * y)).recip());
    let viscous_surface = mu / h;
    let mass_area = rho * h;
    (0..w.len() - 1)
        .map(|power| {
            let degree = BigInt::from(power + 1);
            let third_weight = &degree * BigInt::from((power + 2) * (power + 3));
            let phases = from_fn(|mode| {
                from_fn(|phase| {
                    let wr = &w[power + 1][mode][phase] * &degree;
                    let wtr = &wt[power + 1][mode][phase] * &degree;
                    let wrrr = w
                        .get(power + 3)
                        .map_or(Q::ZERO, |column| &column[mode][phase] * &third_weight);
                    let scale = &inverse_relative_depth[mode];
                    // Hydrostatic-subtracted pressure from longitudinal bulk momentum.
                    &viscous_surface * (wrrr * scale - wr) - &mass_area * wtr * scale
                })
            });
            Spectrum::from_phases(&phases)
        })
        .collect()
}

fn viscous_stress(
    velocity: [&[Spectrum]; 3],
    graph_powers: &[Spectrum],
    h: &Q,
    mu: &Q,
    k0: &Q,
) -> [Tensor; 2] {
    let derivatives = velocity_gradient(velocity, h, k0);
    let symmetrize = |gradient: Tensor| {
        from_fn(|i| {
            from_fn(|j| {
                let mut sum = gradient[i][j].clone();
                sum.add(gradient[j][i].clone());
                sum.scaled(mu)
            })
        })
    };
    let flat = derivatives
        .each_ref()
        .map(|row| row.each_ref().map(|profile| profile.iter().cloned().sum()));
    let full = derivatives.map(|row| row.map(|profile| evaluate_profile(&profile, graph_powers)));
    [symmetrize(flat), symmetrize(full)]
}

pub(super) fn dot<const N: usize>(a: &[Spectrum; N], b: &[Spectrum; N]) -> Spectrum {
    a.iter().zip(b).map(|(a, b)| a.product(b)).sum()
}

fn cross(a: &Vector, b: &Vector) -> Vector {
    [(1, 2), (2, 0), (0, 1)].map(|(j, k)| a[j].product(&b[k]).subtract(a[k].product(&b[j])))
}

pub(super) fn slope_square_cap(height: &ModePhases, k0: &Q) -> Q {
    let mode_l1 = height.each_ref().map(|phase| {
        phase
            .iter()
            .map(|word| match word.numer().sign() {
                Sign::Minus => -word,
                _ => word.clone(),
            })
            .sum::<Q>()
    });
    (0..2)
        .map(|axis| {
            let bound: Q = WAVES
                .iter()
                .zip(&mode_l1)
                .map(|(wave, amplitude)| amplitude * BigInt::from(wave[axis].abs()))
                .sum();
            (bound * k0).pow(2) * BigInt::from(2)
        })
        .sum()
}

pub(super) fn load_spectrum(end_load: &Loads) -> Vector {
    from_fn(|axis| {
        let amplitudes = end_load.each_ref().map(|load| {
            let phase = if axis == 2 {
                load.normal
            } else {
                load.shear[axis]
            };
            phase.map(|value| word_ratio(value.to_bits()))
        });
        Spectrum::from_phases(&amplitudes)
    })
}

fn inverse_power_proxy(q: &Spectrum, q_squared: &Spectrum, alpha: Q) -> Spectrum {
    let quadratic = &alpha * (&alpha + BigInt::from(1)) / BigInt::from(2);
    let mut proxy = Spectrum::one().subtract(q.clone().scaled(&alpha));
    proxy.add(q_squared.clone().scaled(&quadratic));
    proxy
}

fn rms_words<'a>(components: impl IntoIterator<Item = &'a Spectrum>) -> RmsWords {
    components
        .into_iter()
        .map(|field| field.mean_square(|_| true))
        .sum::<MeanSquare>()
        .rms_words()
}

fn rms_upper<'a>(components: impl IntoIterator<Item = &'a Spectrum>) -> BigInt {
    let [_, upper] = rms_words(components);
    upper
}

fn expand([lower, upper]: RmsWords, error: &BigInt) -> RmsWords {
    [(lower - error).max(BigInt::ZERO), upper + error]
}

struct StressTraces {
    normal: Spectrum,
    tangent: Vector,
}

struct StressFields {
    flat: StressTraces,
    proxy: StressTraces,
    remainder_upper: [BigInt; 2],
    clearance: Clearance,
}

impl StressFields {
    fn new(
        parameters: Parameters,
        order: VerticalOrder,
        values: &Coefficients,
        wt: &[ModePhases],
        end_load: &Loads,
    ) -> Self {
        let [h, rho, mu, g, gamma, k0] = parameters.bits().map(word_ratio);
        let height_words = height_phases(values);
        let clearance = clearance(&h, &height_words);
        let slope_cap_cubed = slope_square_cap(&height_words, &k0).pow(3);
        let height = Spectrum::from_phases(&height_words);
        let slopes: [Spectrum; 2] = from_fn(|axis| height.clone().derivative(axis, &k0));
        let hessian = slopes
            .each_ref()
            .map(|s: &Spectrum| from_fn(|axis| s.clone().derivative(axis, &k0)));
        let [sx, sy] = &slopes;
        let mut laplacian = hessian[0][0].clone();
        laplacian.add(hessian[1][1].clone());
        let q = dot(&slopes, &slopes);
        let mut d = Spectrum::one();
        d.add(q.clone());
        let q_squared = q.product(&q);
        let curvature = d.product(&laplacian).subtract(dot(
            &slopes,
            &hessian.each_ref().map(|row| dot(row, &slopes)),
        ));
        let normal = [
            sx.clone().scaled(&-Q::ONE),
            sy.clone().scaled(&-Q::ONE),
            Spectrum::one(),
        ];

        let poloidal = stored_poloidal(values, order);
        let profiles = CartesianProfiles::new(values, order, &poloidal, &h, &k0);
        let depth_powers = graph_depth_powers(
            &height.clone().scaled(&h.recip()),
            order.poloidal().max(order.transverse()) + 1,
        );
        let [flat_tensor, graph_tensor] =
            viscous_stress(profiles.components(), &depth_powers, &h, &mu, &k0);
        let pressure = pressure_profile(&poloidal, wt, &h, &rho, &mu, &k0);
        let pressure_at_graph = evaluate_profile(&pressure, &depth_powers);
        let pressure_at_lid = pressure.into_iter().sum();
        let tau = load_spectrum(end_load);
        let hydrostatic = height.scaled(&(rho * g));

        let [fx, fy, fz] = flat_tensor.map(|[_, _, z]| z);
        let [tx, ty, tz] = &tau;
        let mut flat_normal = hydrostatic.clone();
        flat_normal.add(fz);
        let flat = StressTraces {
            normal: flat_normal
                .subtract(pressure_at_lid)
                .subtract(laplacian.scaled(&gamma))
                .subtract(tz.clone()),
            tangent: [
                ty.clone().subtract(fy),
                fx.subtract(tx.clone()),
                Spectrum::default(),
            ],
        };

        let stress_on_normal = graph_tensor.each_ref().map(|row| dot(row, &normal));
        let normal_viscous = dot(&normal, &stress_on_normal);
        let tangent_viscous = cross(&normal, &stress_on_normal);
        let normal_load = dot(&normal, &tau);
        let tangent_load = cross(&normal, &tau);
        let [inv_sqrt, inv, inv_cubed_sqrt] = [
            Q::new(1.into(), 2.into()),
            Q::ONE,
            Q::new(3.into(), 2.into()),
        ]
        .map(|alpha| inverse_power_proxy(&q, &q_squared, alpha));

        // Third Taylor remainders are bounded by c q^3 everywhere q >= 0.
        // The numerator norms include every generated wave, including DC.
        let curvature_remainder = &gamma * Q::new(35.into(), 16.into());
        let load_remainder = Q::new(5.into(), 16.into());
        let normal_remainder = &slope_cap_cubed
            * (Q::from_integer(rms_upper([&normal_viscous]))
                + curvature_remainder * rms_upper([&curvature])
                + &load_remainder * rms_upper([&normal_load]));
        let tangent_remainder = slope_cap_cubed
            * (Q::from_integer(rms_upper(&tangent_viscous))
                + load_remainder * rms_upper(&tangent_load));

        let mut normal_proxy = hydrostatic.subtract(pressure_at_graph);
        normal_proxy.add(normal_viscous.product(&inv));
        let proxy = StressTraces {
            normal: normal_proxy
                .subtract(curvature.product(&inv_cubed_sqrt).scaled(&gamma))
                .subtract(normal_load.product(&inv_sqrt)),
            tangent: from_fn(|axis| {
                tangent_viscous[axis]
                    .product(&inv)
                    .subtract(tangent_load[axis].product(&inv_sqrt))
            }),
        };
        Self {
            flat,
            proxy,
            remainder_upper: [normal_remainder, tangent_remainder].map(|r| r.ceil().to_integer()),
            clearance,
        }
    }

    fn rms_bounds(&self) -> [RmsWords; 6] {
        let normal_difference = self.proxy.normal.clone().subtract(self.flat.normal.clone());
        let tangent_difference: Vector = from_fn(|axis| {
            self.proxy.tangent[axis]
                .clone()
                .subtract(self.flat.tangent[axis].clone())
        });
        let [normal_error, tangent_error] = &self.remainder_upper;
        [
            rms_words([&self.flat.normal]),
            expand(rms_words([&self.proxy.normal]), normal_error),
            expand(rms_words([&normal_difference]), normal_error),
            rms_words(&self.flat.tangent),
            expand(rms_words(&self.proxy.tangent), tangent_error),
            expand(rms_words(&tangent_difference), tangent_error),
        ]
    }
}

#[derive(Debug, PartialEq, Eq)]
struct StressEndpoint {
    time: u64,
    duration: u64,
    method: Method,
    clearance: Clearance,
    rms: [RmsWords; 6],
    remainder_upper: [BigInt; 2],
}

impl StressEndpoint {
    fn measure(receipt: &Receipt<'_>) -> Self {
        let operator = receipt.operator();
        let fields = StressFields::new(
            operator.parameters(),
            operator.order(),
            receipt.endpoint(),
            &EndLeftRate::new(receipt).poloidal(),
            receipt.end_load(),
        );
        Self {
            time: receipt.stage_times()[receipt.method().stages() - 1].to_bits(),
            duration: receipt.duration().to_bits(),
            method: receipt.method(),
            clearance: fields.clearance,
            rms: fields.rms_bounds(),
            remainder_upper: fields.remainder_upper,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct StressRow {
    boundary: usize,
    arms: [StressEndpoint; 2],
}

const ARMS: [&str; 2] = ["candidate", "control"];
const METRICS: [&str; 6] = [
    "flat_normal",
    "full_normal",
    "full_minus_flat_normal",
    "flat_tangent",
    "full_tangent",
    "full_minus_flat_tangent",
];

#[derive(Debug, PartialEq, Eq)]
pub(super) struct MovingGraphStressReport {
    orders: [VerticalOrder; 2],
    rows: Vec<StressRow>,
}

impl MovingGraphStressReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn compare(&mut self, boundary: usize, receipts: [&Receipt<'_>; 2]) {
        self.rows.push(StressRow {
            boundary,
            arms: receipts.map(StressEndpoint::measure),
        });
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Matched moving-graph stress")?;
        writeln!(
            writer,
            "The candidate transfers from order {sp}/{st} to {tp}/{tt}. The control keeps order {sp}/{st}. Each row uses end-left of that arm's committed linear successor and its original duration for the one-sided pressure rate."
        )?;
        writeln!(
            writer,
            "Stress and applied Cartesian traction are per unit actual surface area. RMS averages use one full horizontal period. Tangents are compared as vectors rotated by the respective unit normals. Full-minus-flat subtracts fields before squaring."
        )?;
        writeln!(
            writer,
            "The flat residual uses the reference-lid bulk stress and linear restoring load. The full residual uses fixed-depth Cartesian stress, hydrostatic-subtracted pressure with zero horizontal mean at each fixed depth, hydrostatic head, and graph curvature. Slab polynomials continue above the reference lid."
        )?;
        writeln!(
            writer,
            "Bed clearance is proved when h strictly exceeds sqrt(2) times the sum of the absolute height coefficients. Divide Q{FRACTIONAL_BITS} words by 2^{FRACTIONAL_BITS} for Pa. Remainder columns bound the RMS error of degree-two normalization in the squared slope."
        )?;
        write!(
            writer,
            "boundary,handoff_time_s,endpoint_time_s,duration_s,method,arm,bed_clearance"
        )?;
        for metric in METRICS {
            write!(
                writer,
                ",{metric}_rms_lower_q{FRACTIONAL_BITS}_Pa,{metric}_rms_upper_q{FRACTIONAL_BITS}_Pa"
            )?;
        }
        writeln!(
            writer,
            ",normal_remainder_upper_q{FRACTIONAL_BITS}_Pa,tangent_remainder_upper_q{FRACTIONAL_BITS}_Pa"
        )?;
        for row in &self.rows {
            for (arm, endpoint) in ARMS.into_iter().zip(&row.arms) {
                let time = f64::from_bits(endpoint.time);
                let duration = f64::from_bits(endpoint.duration);
                let clearance = endpoint.clearance.label();
                let method = match endpoint.method {
                    Method::BackwardEuler => "backward-euler",
                    Method::RadauIIA => "radau-iia",
                };
                write!(
                    writer,
                    "{},{},{time},{duration},{method},{arm},{clearance}",
                    row.boundary,
                    boundary_time(row.boundary)
                )?;
                for [lower, upper] in &endpoint.rms {
                    write!(writer, ",{lower},{upper}")?;
                }
                let [normal, tangent] = &endpoint.remainder_upper;
                writeln!(writer, ",{normal},{tangent}")?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "moving_graph_stress/tests.rs"]
mod tests;

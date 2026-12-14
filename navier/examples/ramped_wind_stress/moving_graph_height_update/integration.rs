//! Signed graph-minus-lid height increment on a stored dense cell.

use crate::moving_graph_kinematics::spectrum::{ExactMean, Spectrum};
use crate::moving_graph_kinematics::{evaluate_profile, graph_depth_powers};
use crate::moving_graph_wind_impulse::{moments::TimeRule, trajectory::Trajectory};
use crate::stretching::word_ratio;
use navier::free_surface::response::{Receipt, VerticalOrder};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::io;

type Profiles = [Vec<Spectrum>; 3];

pub(super) struct IntegratedHeight {
    pub(super) elevation: Spectrum,
    pub(super) wet_depth_lower: ExactMean,
    pub(super) dense_degree: usize,
    pub(super) rate_degree: usize,
    pub(super) axis_factors: usize,
}

struct Geometry {
    depth: Q,
    wavenumber: Q,
    duration: Q,
}

#[derive(Clone, Copy)]
struct Degrees {
    dense: usize,
    height_factors: usize,
}

impl Degrees {
    fn new(dense: usize, order: VerticalOrder) -> Self {
        // With r measured upward from the bed, w has degree <= p+1 and the
        // horizontal components degree <= max(p,t). An advection term has
        // one extra graph factor through its slope, as does a flux primitive
        // through its extra power of r.
        Self {
            dense,
            height_factors: order.poloidal().max(order.transverse()) + 1,
        }
    }

    fn factors(self) -> usize {
        // Every term uses at most this many catalogue factors, including the
        // single velocity factor. Its time degree is bounded by the same
        // count times the degree of each dense interpolant.
        self.height_factors + 1
    }

    fn rate_degree(self) -> usize {
        self.dense * self.factors()
    }
}

impl IntegratedHeight {
    pub(super) fn measure(receipt: &Receipt<'_>) -> io::Result<Self> {
        let [h, _, _, _, _, k0] = receipt.operator().parameters().bits();
        let geometry = Geometry {
            depth: word_ratio(h),
            wavenumber: word_ratio(k0),
            duration: word_ratio(receipt.duration().to_bits()),
        };
        let trajectory = Trajectory::new(receipt, &geometry.depth, &geometry.wavenumber);
        let wet_depth_lower = trajectory.height.wet_depth_lower(&geometry.depth);
        if wet_depth_lower.sign() != Sign::Plus {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "whole-cell wet depth could not be proved on the original dense graph",
            ));
        }
        let degrees = Degrees::new(trajectory.height.degree(), receipt.operator().order());
        let elevation = geometry.integrate(degrees, |powers| {
            (
                trajectory.height.spectrum_at(powers),
                trajectory.velocity_profiles_at(&powers[..=degrees.dense]),
            )
        })?;
        Ok(Self {
            elevation,
            wet_depth_lower,
            dense_degree: degrees.dense,
            rate_degree: degrees.rate_degree(),
            axis_factors: degrees.factors(),
        })
    }
}

impl Geometry {
    fn negative_divergence(&self, flux: [Spectrum; 2]) -> Spectrum {
        flux.into_iter()
            .enumerate()
            .map(|(axis, field)| field.derivative(axis, &self.wavenumber))
            .sum::<Spectrum>()
            .scaled(&-Q::ONE)
    }

    fn graph_minus_lid(
        &self,
        height: Spectrum,
        [x, y, w]: Profiles,
        height_factors: usize,
    ) -> io::Result<(Spectrum, [Spectrum; 2])> {
        if w[0].first_wave().is_some() {
            return Err(io::Error::other(
                "stored dense velocity is not impermeable at the bed",
            ));
        }

        // r=1+eta/h at the graph and r=1 at the reference lid.
        let powers =
            graph_depth_powers(&height.clone().scaled(&self.depth.recip()), height_factors);
        let horizontal = [x, y];
        let advection = horizontal
            .iter()
            .enumerate()
            .map(|(axis, component)| {
                let slope = height.clone().derivative(axis, &self.wavenumber);
                evaluate_profile(component, &powers).product(&slope)
            })
            .sum();
        let flat_rate = w.iter().cloned().sum();
        let direct = evaluate_profile(&w, &powers)
            .subtract(advection)
            .subtract(flat_rate);

        // Independently integrate u_h dz between the bed r=0 and each lid,
        // so the excess transports have units m^2/s. Their negative
        // divergence is w(eta) - u_h(eta)·grad(eta) - w(0).
        let excess_flux = horizontal.map(|component| {
            component
                .into_iter()
                .zip(&powers[1..])
                .enumerate()
                .map(|(power, (velocity, depth))| {
                    velocity
                        .product(&depth.clone().subtract(Spectrum::one()))
                        .scaled(&(&self.depth / BigInt::from(power + 1)))
                })
                .sum()
        });
        Ok((direct, excess_flux))
    }

    fn integrate(
        &self,
        degrees: Degrees,
        mut fields: impl FnMut(&[Q; 3]) -> (Spectrum, Profiles),
    ) -> io::Result<Spectrum> {
        let mut elevation = Spectrum::default();
        let mut excess_transport: [Spectrum; 2] = Default::default();
        let rule = TimeRule::new(degrees.rate_degree());
        for (powers, weight) in rule.integral_nodes() {
            let (height, velocity) = fields(powers);
            let (direct, excess_flux) =
                self.graph_minus_lid(height, velocity, degrees.height_factors)?;
            check_divergence(&direct, self.negative_divergence(excess_flux.clone()))?;
            let measure = &self.duration * weight;
            elevation.add(direct.scaled(&measure));
            for (transport, flux) in excess_transport.iter_mut().zip(excess_flux) {
                transport.add(flux.scaled(&measure));
            }
        }
        check_divergence(&elevation, self.negative_divergence(excess_transport))?;
        if elevation.has_dc() {
            return Err(io::Error::other("integrated height has nonzero mean"));
        }
        if let Some(wave) = elevation.first_non_hermitian() {
            return Err(io::Error::other(format!(
                "integrated height has no conjugate at {wave:?}"
            )));
        }
        let bound = degrees.factors() as u32;
        if let Some(wave) = elevation
            .waves()
            .find(|[x, y]| x.unsigned_abs() > bound || y.unsigned_abs() > 2 * bound)
        {
            return Err(io::Error::other(format!(
                "integrated height exceeds the Fourier support bound at {wave:?}"
            )));
        }
        Ok(elevation)
    }
}

fn check_divergence(direct: &Spectrum, column: Spectrum) -> io::Result<()> {
    if let Some(wave) = direct.clone().subtract(column).first_wave() {
        return Err(io::Error::other(format!(
            "graph-minus-lid rate disagrees with negative excess column divergence at {wave:?}"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rational_time_rule_integrates_every_required_power() {
        for degree in [4, 6, 8, 12, 20] {
            let rule = TimeRule::new(degree);
            assert_eq!(rule.integral_nodes().count(), degree + 1);
            for p in 0..=degree {
                let observed: Q = rule
                    .integral_nodes()
                    .map(|(powers, weight)| weight * powers[1].pow(p as i32))
                    .sum();
                assert_eq!(observed, Q::ONE / BigInt::from(p + 1));
            }
        }
    }

    #[test]
    fn opposite_signed_graph_advection_cancels_before_splitting() {
        let depth = Q::from_integer(2.into());
        let geometry = Geometry {
            depth,
            wavenumber: Q::new(3.into(), 2.into()),
            duration: Q::new(1.into(), 16.into()),
        };
        let eta = Spectrum::from_phases(&[
            [Q::new(1.into(), 8.into()), Q::ZERO],
            [Q::ZERO, Q::ZERO],
            [Q::ZERO, Q::ZERO],
        ]);
        // u_x is transverse to the wave (0,2) with a linear depth profile.
        let transverse =
            Spectrum::from_phases(&[[Q::ZERO, Q::ZERO], [Q::ONE, Q::ZERO], [Q::ZERO, Q::ZERO]]);
        let profiles = |factor: &Q| {
            [
                vec![Spectrum::default(), transverse.clone().scaled(factor)],
                vec![Spectrum::default()],
                vec![Spectrum::default()],
            ]
        };
        let degrees = Degrees {
            dense: 1,
            height_factors: 2,
        };
        let uncancelled = geometry
            .integrate(degrees, |_| (eta.clone(), profiles(&Q::ONE)))
            .unwrap();
        assert!(uncancelled.first_wave().is_some());
        let cancelled = geometry
            .integrate(degrees, |powers| {
                (
                    eta.clone(),
                    profiles(&(&powers[1] - Q::new(1.into(), 2.into()))),
                )
            })
            .unwrap();
        assert!(cancelled.first_wave().is_none());
        let flat = geometry
            .integrate(degrees, |_| (Spectrum::default(), profiles(&Q::ONE)))
            .unwrap();
        assert!(flat.first_wave().is_none());
    }
}

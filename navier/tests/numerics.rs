use std::f64::consts::{PI, TAU};

use num_bigint::BigUint;
use proptest::prelude::*;

use navier::{
    Complex64,
    periodic::PeriodicTransport,
    stokes::{self, StokesError},
};

fn max_error(a: &[f64], b: &[f64]) -> f64 {
    a.iter()
        .zip(b)
        .map(|(a, b)| (a - b).abs())
        .fold(0.0, f64::max)
}

#[test]
fn conservative_generator_matches_fourier_evolution_in_both_directions() {
    for cells in [8, 9] {
        for velocity in [-2.0, 0.0, 2.0] {
            let model = PeriodicTransport::new(cells, TAU, 0.1, velocity).unwrap();
            let source: Vec<_> = (0..cells)
                .map(|j| 2.0 + (TAU * j as f64 / cells as f64).sin())
                .collect();
            let derivative = model.rhs(&source).unwrap();
            assert!(derivative.iter().sum::<f64>().abs() < 1e-13);
            let dt = 1e-6;
            let next = model.evolve(&source, dt).unwrap();
            let slope: Vec<_> = next
                .iter()
                .zip(&source)
                .map(|(y, x)| (y - x) / dt)
                .collect();
            assert!(max_error(&slope, &derivative) < 5e-6);
        }
    }
}

#[test]
fn rounded_spacing_can_change_the_stored_generator() {
    let quantum = f64::from_bits(1);
    for (velocity, expected) in [(quantum, [-1.0, 1.0, 0.0]), (-quantum, [-1.0, 0.0, 1.0])] {
        let model = PeriodicTransport::new(3, 4.0 * quantum, 0.0, velocity).unwrap();
        // The physical rate is 3/4; rounding spacing to one quantum gives a stored rate of 1.
        assert_eq!(model.rhs(&[1.0, 0.0, 0.0]).unwrap(), expected);
    }
}

#[test]
fn positive_nodes_do_not_imply_a_positive_fourier_interpolant() {
    let model = PeriodicTransport::new(9, TAU, 1.0, 0.0).unwrap();
    let mut pulse = vec![0.0; 9];
    pulse[0] = 1.0;
    let fv = model.evolve(&pulse, 0.01).unwrap();
    let spectral = model.spectral_heat_diagnostic(&pulse, 0.01).unwrap();
    assert!(fv.iter().all(|x| *x >= 0.0));
    assert!(spectral.iter().copied().fold(f64::INFINITY, f64::min) < -0.007);
    for values in [&fv, &spectral] {
        assert!((values.iter().sum::<f64>() - 1.0).abs() < 1e-13);
    }
}

#[test]
fn exponential_flow_composes_to_roundoff_and_preserves_the_mean() {
    let model = PeriodicTransport::new(16, 1.0, 0.02, -0.3).unwrap();
    let source: Vec<_> = (0..16)
        .map(|j| 1.0 + 0.8 * (TAU * j as f64 / 16.0).cos())
        .collect();
    let full = model.evolve(&source, 0.7).unwrap();
    let split = model
        .evolve(&model.evolve(&source, 0.2).unwrap(), 0.5)
        .unwrap();
    assert!(max_error(&full, &split) < 1e-13);
    assert!((full.iter().sum::<f64>() - source.iter().sum::<f64>()).abs() < 1e-12);
    assert!(full.iter().all(|x| *x >= 0.0));
}

#[test]
fn smooth_diffusion_converges_to_the_pde_at_second_order_in_space() {
    let errors: Vec<_> = [16, 32, 64]
        .into_iter()
        .map(|n| {
            let model = PeriodicTransport::new(n, TAU, 0.4, 0.0).unwrap();
            let source: Vec<_> = (0..n)
                .map(|j| 2.0 + (TAU * j as f64 / n as f64).cos())
                .collect();
            let exact: Vec<_> = (0..n)
                .map(|j| 2.0 + (-0.4_f64 * 0.7).exp() * (TAU * j as f64 / n as f64).cos())
                .collect();
            max_error(&model.evolve(&source, 0.7).unwrap(), &exact)
        })
        .collect();
    for pair in errors.windows(2) {
        assert!(pair[0] / pair[1] > 3.9 && pair[0] / pair[1] < 4.1);
    }
}

#[test]
fn advection_has_the_correct_direction_and_converges_under_refinement() {
    let errors: Vec<_> = [32, 64, 128]
        .into_iter()
        .map(|n| {
            let model = PeriodicTransport::new(n, TAU, 0.0, 0.5).unwrap();
            let source: Vec<_> = (0..n)
                .map(|j| 2.0 + (TAU * j as f64 / n as f64).sin())
                .collect();
            let exact: Vec<_> = (0..n)
                .map(|j| 2.0 + (TAU * j as f64 / n as f64 - 0.35).sin())
                .collect();
            max_error(&model.evolve(&source, 0.7).unwrap(), &exact)
        })
        .collect();
    assert!(errors[0] > 1.8 * errors[1] && errors[1] > 1.8 * errors[2]);
}

#[test]
fn ambipolar_reduction_handles_unequal_ionic_diffusivities() {
    assert!((PeriodicTransport::ambipolar(1.0, 2.0).unwrap() - 4.0 / 3.0).abs() < 1e-15);
    assert_eq!(PeriodicTransport::ambipolar(2.0, 2.0).unwrap(), 2.0);
    assert!(PeriodicTransport::ambipolar(-1.0, 2.0).is_err());
    assert!(PeriodicTransport::new(2, 1.0, 1.0, 0.0).is_err());
    assert!(PeriodicTransport::new(8, f64::NAN, 1.0, 0.0).is_err());
}

#[test]
fn stokes_projection_satisfies_momentum_and_incompressibility() {
    let k = [1.0, -2.0, PI];
    let f = [
        Complex64::new(2.0, 1.0),
        Complex64::new(3.0, -4.0),
        Complex64::new(-1.0, 2.0),
    ];
    let eta = 0.7;
    let mode = stokes::solve_mode(k, f, eta, [0.0; 3]).unwrap();
    let k2: f64 = k.iter().map(|x| x * x).sum();
    let divergence: Complex64 = (0..3).map(|i| mode.velocity[i] * k[i]).sum();
    assert!(divergence.norm() < 1e-13);
    for i in 0..3 {
        let residual =
            -Complex64::new(0.0, k[i]) * mode.pressure - eta * k2 * mode.velocity[i] + f[i];
        assert!(residual.norm() < 1e-13);
    }
}

#[test]
fn mean_stokes_mode_requires_a_force_balance_and_gauge() {
    let zero = [Complex64::new(0.0, 0.0); 3];
    let mode = stokes::solve_mode([0.0; 3], zero, 1.0, [0.4, 0.0, 0.0]).unwrap();
    assert_eq!(mode.velocity[0].re, 0.4);
    assert_eq!(mode.pressure, Complex64::new(0.0, 0.0));
    let mut force = zero;
    force[0].re = 1.0;
    assert_eq!(
        stokes::solve_mode([0.0; 3], force, 1.0, [0.0; 3]).unwrap_err(),
        StokesError::MeanForce
    );
}

#[test]
fn field_validation_checks_shape_before_finiteness() {
    let model = PeriodicTransport::new(3, 3.0, 0.1, 0.2).unwrap();
    let wrong_shape = [f64::NAN; 2];
    for result in [
        model.rhs(&wrong_shape),
        model.evolve(&wrong_shape, 0.1),
        model.spectral_heat_diagnostic(&wrong_shape, 0.1),
    ] {
        assert!(matches!(
            result,
            Err(navier::NumericalError::Shape {
                expected: 3,
                actual: 2
            })
        ));
    }
    let nonfinite = [0.0, f64::INFINITY, 0.0];
    for result in [
        model.rhs(&nonfinite),
        model.evolve(&nonfinite, 0.1),
        model.spectral_heat_diagnostic(&nonfinite, 0.1),
    ] {
        assert!(matches!(result, Err(navier::NumericalError::Nonfinite)));
    }
}

#[test]
fn rhs_preserves_face_accumulation_rounding() {
    let source = [0.1, -1.7, 9.3, 0.0, -0.0, f64::from_bits(1), 1.0e-14];
    // Retained from the original face loop, including the periodic seam and subnormal terms.
    for (velocity, expected) in [
        (
            -0.81,
            [
                0xc0199b331a61b2a3,
                0x404494a64fe889f5,
                0xc04988d025089dbc,
                0x402fed0c02600ccc,
                3,
                0x3d237beba3674ff3,
                0x3fd6269bea2371ae,
            ],
        ),
        (
            0.81,
            [
                0xc00b7c58a8658086,
                0x40391c6193afadfc,
                0xc04b0470fdce7c06,
                0x4040180d481dc33e,
                2,
                0x3d1353545618496a,
                0x3fc5f8765f39cff9,
            ],
        ),
    ] {
        let model = PeriodicTransport::new(7, 3.25, 0.37, velocity).unwrap();
        let actual: Vec<_> = model
            .rhs(&source)
            .unwrap()
            .into_iter()
            .map(f64::to_bits)
            .collect();
        assert_eq!(actual, expected);
    }
}

proptest! {
    #[test]
    fn field_validation_matches_native_classification(words in prop::array::uniform3(prop_oneof![
            any::<u64>(),
            any::<u64>().prop_map(|word| word | 0x7ff0_0000_0000_0000),
        ])) {
        let model = PeriodicTransport::new(3, 1.0, 0.0, 0.0).unwrap();
        let values = words.map(f64::from_bits);
        let actual = model.rhs(&values);
        if values.iter().all(|value| value.is_finite()) {
            prop_assert_eq!(actual.unwrap(), vec![0.0; 3]);
        } else {
            prop_assert!(matches!(actual, Err(navier::NumericalError::Nonfinite)));
        }
    }
}

#[test]
fn sphere_radius_inverts_the_sphere_volume() {
    assert!((stokes::sphere_radius(4.0 * PI / 3.0).unwrap() - 1.0).abs() < 1e-15);
    assert_eq!(stokes::sphere_radius(0.0).unwrap(), 0.0);
    for volume in [-1.0, f64::NAN, f64::INFINITY] {
        assert!(stokes::sphere_radius(volume).is_err());
    }
    // One mole with M/ρ_s = 4π/3 m³/mol fills a unit sphere.
    assert!((stokes::grain_radius(1.0, 4.0 * PI / 3.0, 1.0).unwrap() - 1.0).abs() < 1e-15);
    assert_eq!(stokes::grain_radius(0.0, 0.05844, 2165.0).unwrap(), 0.0);
    assert_eq!(
        stokes::grain_radius(-1.0, 0.05844, 2165.0),
        Err(navier::NumericalError::Parameter("stock"))
    );
    assert_eq!(
        stokes::grain_radius(1.0, 0.05844, 0.0),
        Err(navier::NumericalError::Parameter("solid density"))
    );
    assert!(stokes::grain_radius(1.0, 0.0, 2165.0).is_err());
    // V = 4 MAX m³ overflows binary64; a = (3 MAX/π)^{1/3} ≈ 5.558e102 m does not.
    let radius = stokes::grain_radius(f64::MAX, 4.0, 1.0).unwrap();
    assert!((radius / 5.557_707e102 - 1.0).abs() < 1e-6);
    // a ≈ 1.2e313 m overflows and is refused.
    assert_eq!(
        stokes::grain_radius(f64::MAX, f64::MAX, f64::from_bits(1)),
        Err(navier::NumericalError::Nonfinite)
    );
}

#[test]
fn stokes_drag_and_mobility_are_reciprocal() {
    for (a, eta) in [(1e-6, 1e-3), (1e-4, 8.9e-4), (0.5, 1.0), (3.0, 1e2)] {
        let drag = stokes::stokes_drag_coefficient(a, eta).unwrap();
        let mobility = stokes::stokes_mobility(a, eta).unwrap();
        assert!((drag * mobility - 1.0).abs() < 1e-15);
        assert!((drag - 6.0 * PI * eta * a).abs() <= 1e-15 * drag);
    }
    assert_eq!(stokes::stokes_drag_coefficient(0.0, 1e-3).unwrap(), 0.0);
    assert_eq!(
        stokes::stokes_mobility(0.0, 1e-3),
        Err(navier::NumericalError::Parameter(
            "zero radius (infinite mobility)"
        ))
    );
    assert!(stokes::stokes_mobility(-1e-4, 1e-3).is_err());
    assert!(stokes::stokes_mobility(1e-4, 0.0).is_err());
    assert!(stokes::stokes_drag_coefficient(1e-4, f64::NAN).is_err());
    // The drag underflows to zero, so the mobility is not representable.
    assert_eq!(
        stokes::stokes_mobility(f64::MIN_POSITIVE, f64::MIN_POSITIVE),
        Err(navier::NumericalError::Nonfinite)
    );
}

#[test]
fn stokes_settling_velocity_balances_drag_and_buoyant_weight() {
    let (a, delta, g, eta) = (1e-4, 1000.0, 9.81, 1e-3);
    let v = stokes::settling_velocity(a, delta, g, eta).unwrap();
    // 2 · 1000 · 9.81 · 1e-8 / 9e-3 = 0.0218 m/s.
    assert!((v - 0.0218).abs() <= 1e-12 * 0.0218);
    assert_eq!(stokes::settling_velocity(a, -delta, g, eta).unwrap(), -v);
    assert_eq!(stokes::settling_velocity(a, delta, -g, eta).unwrap(), -v);
    assert_eq!(stokes::settling_velocity(0.0, delta, g, eta).unwrap(), 0.0);
    assert_eq!(stokes::settling_velocity(a, 0.0, g, eta).unwrap(), 0.0);
    let drag = stokes::stokes_drag_coefficient(a, eta).unwrap();
    let weight = 4.0 / 3.0 * PI * a * a * a * delta * g;
    assert!((drag * v - weight).abs() <= 1e-14 * weight);
    assert!(stokes::settling_velocity(a, f64::NAN, g, eta).is_err());
    assert!(stokes::settling_velocity(a, delta, f64::INFINITY, eta).is_err());
    assert!(stokes::settling_velocity(-a, delta, g, eta).is_err());
    assert!(stokes::settling_velocity(a, delta, g, 0.0).is_err());
}

#[test]
fn particle_reynolds_checks_the_creeping_flow_regime() {
    let (delta, g, rho, eta) = (1000.0, 9.81, 1000.0, 1e-3);
    let fast = stokes::settling_velocity(1e-4, delta, g, eta).unwrap();
    let re = stokes::particle_reynolds(1e-4, fast, rho, eta).unwrap();
    // 2 · 1e-4 · 0.0218 · 1000 / 1e-3 = 4.36: Stokes settling is out of regime.
    assert!((re - 4.36).abs() <= 1e-12 * 4.36);
    assert!(!stokes::creeping_flow(re, 1.0));
    let slow = stokes::settling_velocity(1e-5, delta, g, eta).unwrap();
    assert!((slow - 2.18e-4).abs() <= 1e-12 * 2.18e-4);
    let re = stokes::particle_reynolds(1e-5, slow, rho, eta).unwrap();
    assert!((re - 4.36e-3).abs() <= 1e-12 * 4.36e-3);
    assert!(stokes::creeping_flow(re, 1.0));
    assert_eq!(
        stokes::particle_reynolds(1e-5, -slow, rho, eta).unwrap(),
        re
    );
    assert!(!stokes::creeping_flow(f64::NAN, 1.0));
    assert!(!stokes::creeping_flow(f64::INFINITY, f64::INFINITY));
    assert!(!stokes::creeping_flow(0.5, f64::NAN));
    assert!(stokes::particle_reynolds(1e-5, slow, 0.0, eta).is_err());
    assert!(stokes::particle_reynolds(1e-5, f64::NAN, rho, eta).is_err());
}

#[test]
fn sherwood_closure_recovers_pure_diffusion() {
    for (d, a) in [(1.5e-9, 1e-4), (2e-9, 3e-6), (1.0, 1.0)] {
        assert_eq!(stokes::sherwood_mass_transfer(d, a, 2.0).unwrap(), d / a);
    }
    for sc in [0.0, 0.7, 1000.0] {
        assert_eq!(stokes::ranz_marshall(0.0, sc).unwrap(), 2.0);
    }
    // 2 + 0.6 · 10 · 10 = 62.
    assert!((stokes::ranz_marshall(100.0, 1000.0).unwrap() - 62.0).abs() < 1e-12);
    assert!(stokes::ranz_marshall(-1.0, 1.0).is_err());
    assert!(stokes::ranz_marshall(1.0, -1.0).is_err());
    assert!(stokes::ranz_marshall(f64::INFINITY, 1.0).is_err());
    assert!(stokes::sherwood_mass_transfer(1e-9, 0.0, 2.0).is_err());
    assert!(stokes::sherwood_mass_transfer(0.0, 1e-4, 2.0).is_err());
    assert!(stokes::sherwood_mass_transfer(1e-9, 1e-4, 0.0).is_err());
}

#[test]
fn dissolution_rate_is_a_one_sided_surface_flux() {
    let (k, a, c_sat) = (1.5e-5, 1e-4, 6150.0);
    assert_eq!(stokes::dissolution_rate(k, a, c_sat, c_sat).unwrap(), 0.0);
    assert_eq!(
        stokes::dissolution_rate(k, a, c_sat, 2.0 * c_sat).unwrap(),
        0.0
    );
    let rate = stokes::dissolution_rate(k, a, c_sat, 0.0).unwrap();
    let expected = k * 4.0 * PI * a * a * c_sat;
    assert!((rate - expected).abs() <= 1e-14 * expected);
    let half = stokes::dissolution_rate(k, a, c_sat, 0.5 * c_sat).unwrap();
    assert!((half - 0.5 * rate).abs() <= 1e-14 * rate);
    assert_eq!(stokes::dissolution_rate(k, 0.0, c_sat, 0.0).unwrap(), 0.0);
    // Quiescent sphere: Sh = 2 gives the diffusion-limited flux 4π D a c_sat.
    let d = 1.5e-9;
    let quiescent = stokes::sherwood_mass_transfer(d, a, 2.0).unwrap();
    let diffusive = stokes::dissolution_rate(quiescent, a, c_sat, 0.0).unwrap();
    assert!((diffusive - 4.0 * PI * d * a * c_sat).abs() <= 1e-14 * diffusive);
    for args in [
        [f64::NAN, a, c_sat, 0.0],
        [k, f64::NAN, c_sat, 0.0],
        [k, a, f64::NAN, 0.0],
        [k, a, c_sat, f64::NAN],
        [k, a, f64::INFINITY, 0.0],
    ] {
        assert!(matches!(
            stokes::dissolution_rate(args[0], args[1], args[2], args[3]),
            Err(navier::NumericalError::Parameter(_))
        ));
    }
    assert!(stokes::dissolution_rate(-k, a, c_sat, 0.0).is_err());
    assert!(stokes::dissolution_rate(k, a, c_sat, -1.0).is_err());
}

proptest! {
    #[test]
    fn settling_is_odd_in_density_difference_and_quadratic_in_radius(
        radius in (-7.0..-2.0f64).prop_map(|e| 10f64.powf(e)),
        density_difference in (-3.0..4.0f64).prop_map(|e| 10f64.powf(e)),
        gravity in 0.1..100.0f64,
        viscosity in (-4.0..2.0f64).prop_map(|e| 10f64.powf(e)),
    ) {
        let v = stokes::settling_velocity(radius, density_difference, gravity, viscosity)
            .unwrap();
        let reversed = stokes::settling_velocity(radius, -density_difference, gravity, viscosity)
            .unwrap();
        prop_assert_eq!(reversed, -v);
        let doubled =
            stokes::settling_velocity(2.0 * radius, density_difference, gravity, viscosity)
                .unwrap();
        prop_assert!((doubled / v - 4.0).abs() <= 1e-12 * 4.0);
        let drag = stokes::stokes_drag_coefficient(radius, viscosity).unwrap();
        let mobility = stokes::stokes_mobility(radius, viscosity).unwrap();
        prop_assert!((drag * mobility - 1.0).abs() < 1e-15);
    }
}

#[test]
fn sphere_radius_keeps_the_smallest_positive_volume() {
    let tiny = f64::from_bits(1);
    let radius = stokes::sphere_radius(tiny).unwrap();
    // (3 · 4.94e-324 / (4π))^{1/3} ≈ 1.056e-108.
    assert!(radius.is_finite() && radius > 0.0);
    assert!((radius / 1.056e-108 - 1.0).abs() < 1e-3);
    // M/ρ_s = 1 m³/mol, so the grain volume is the stock word itself.
    assert_eq!(stokes::grain_radius(tiny, 1.0, 1.0).unwrap(), radius);
}

#[test]
fn series_mass_transfer_keeps_small_and_symmetric_inputs() {
    let tiny = 1e-308;
    let series = stokes::series_mass_transfer(tiny, tiny).unwrap();
    assert!(series > 0.0 && (series - 5e-309).abs() <= 2.0 * f64::from_bits(1));
    let small = f64::from_bits(1);
    assert_eq!(stokes::series_mass_transfer(small, 1.0).unwrap(), small);
    assert_eq!(stokes::series_mass_transfer(1e308, 1e308).unwrap(), 5e307);
    for (a, b) in [(tiny, 1.0), (0.004, 0.02), (3.0, 7.0), (small, f64::MAX)] {
        let forward = stokes::series_mass_transfer(a, b).unwrap();
        assert_eq!(forward, stokes::series_mass_transfer(b, a).unwrap());
        assert!(forward > 0.0 && forward <= a.min(b));
    }
}

// ---------------------------------------------------------------------------
// Range contract of the sphere closures against an exact big-rational oracle.

/// Positive rational num/den·2^exp: the exact value of a closure formula
/// over its binary64 input words.
#[derive(Clone, Debug)]
struct Exact {
    num: BigUint,
    den: BigUint,
    exp: i64,
}

impl Exact {
    fn one() -> Self {
        Self {
            num: BigUint::from(1_u8),
            den: BigUint::from(1_u8),
            exp: 0,
        }
    }

    /// |x| of a finite nonzero word: significand·2^exp.
    fn word(x: f64) -> Self {
        let bits = x.abs().to_bits();
        let field = (bits >> 52) as i64;
        let fraction = bits & ((1 << 52) - 1);
        let (significand, exp) = if field == 0 {
            (fraction, -1074)
        } else {
            (fraction | 1 << 52, field - 1075)
        };
        assert_ne!(significand, 0);
        Self {
            num: BigUint::from(significand),
            den: BigUint::from(1_u8),
            exp,
        }
    }

    fn product(words: &[f64]) -> Self {
        words
            .iter()
            .fold(Self::one(), |acc, &word| acc.times(&Self::word(word)))
    }

    fn times(&self, other: &Self) -> Self {
        Self {
            num: &self.num * &other.num,
            den: &self.den * &other.den,
            exp: self.exp + other.exp,
        }
    }

    fn over(&self, other: &Self) -> Self {
        Self {
            num: &self.num * &other.den,
            den: &self.den * &other.num,
            exp: self.exp - other.exp,
        }
    }

    /// Numerators of self and other over the common denominator and exponent.
    fn aligned(&self, other: &Self) -> (BigUint, BigUint, BigUint, i64) {
        let exp = self.exp.min(other.exp);
        let left = (&self.num << (self.exp - exp) as usize) * &other.den;
        let right = (&other.num << (other.exp - exp) as usize) * &self.den;
        (left, right, &self.den * &other.den, exp)
    }

    fn plus(&self, other: &Self) -> Self {
        let (left, right, den, exp) = self.aligned(other);
        Self {
            num: left + right,
            den,
            exp,
        }
    }

    /// self − other for self > other.
    fn minus(&self, other: &Self) -> Self {
        let (left, right, den, exp) = self.aligned(other);
        assert!(left > right);
        Self {
            num: left - right,
            den,
            exp,
        }
    }

    /// ⌊log2(self)⌋.
    fn log2_floor(&self) -> i64 {
        let k = self.num.bits() as i64 - self.den.bits() as i64;
        let at_least = if k >= 0 {
            self.num >= &self.den << k as usize
        } else {
            &self.num << (-k) as usize >= self.den
        };
        self.exp + if at_least { k } else { k - 1 }
    }

    /// ⌊self/2^unit⌋.
    fn floor_at(&self, unit: i64) -> BigUint {
        let shift = self.exp - unit;
        if shift >= 0 {
            (&self.num << shift as usize) / &self.den
        } else {
            &self.num / (&self.den << (-shift) as usize)
        }
    }
}

/// The exact magnitude of a closure: a rational or the real cube root of one.
enum Target {
    Value(Exact),
    Cbrt(Exact),
}

impl Target {
    fn log2_floor(&self) -> i64 {
        match self {
            Target::Value(x) => x.log2_floor(),
            Target::Cbrt(x) => x.log2_floor().div_euclid(3),
        }
    }

    /// ⌊X/2^unit⌋; for a cube root, ⌊∛⌊x/2^(3 unit)⌋⌋ is the same integer.
    fn floor_at(&self, unit: i64) -> BigUint {
        match self {
            Target::Value(x) => x.floor_at(unit),
            Target::Cbrt(x) => x.floor_at(3 * unit).cbrt(),
        }
    }
}

/// Guard bits below the ulp of the exact value.
const GUARD: i64 = 16;

/// Checks one closure result against the exact value X = ±`target`.
///
/// If X rounds to a nonzero finite binary64, the result must be within one
/// ulp of X, with the sign of X. If X overflows or rounds to zero, the
/// result must be `Nonfinite`. Within 2^-(GUARD-1) ulp of either threshold
/// both outcomes pass.
fn check(
    result: Result<f64, navier::NumericalError>,
    target: &Target,
    negative: bool,
) -> Result<(), String> {
    check_within(result, target, negative, 1)
}

/// [`check`] with a bound of `ulps` ulps.
fn check_within(
    result: Result<f64, navier::NumericalError>,
    target: &Target,
    negative: bool,
    ulps: u32,
) -> Result<(), String> {
    let refused = result == Err(navier::NumericalError::Nonfinite);
    let log = target.log2_floor();
    if !(-1075..1024).contains(&log) {
        return if refused {
            Ok(())
        } else {
            Err(format!("2^{log}: expected a refusal, got {result:?}"))
        };
    }
    let quantum = log.max(-1022) - 52;
    let unit = quantum - GUARD;
    let floor = target.floor_at(unit);
    let one = BigUint::from(1_u8);
    let guard = BigUint::from(ulps) << GUARD as usize;
    let margin = BigUint::from(2_u8);
    let (may_refuse, must_refuse) = match log {
        // Overflow threshold MAX + ulp/2 = (2^53 − 1/2)·2^971, in units.
        1023 => {
            let threshold = (&one << (53 + GUARD) as usize) - (&one << (GUARD - 1) as usize);
            (&floor + &margin >= threshold, floor >= &threshold + &margin)
        }
        // 2^-1075 is the tie that rounds to zero.
        -1075 => (floor == &one << (GUARD - 1) as usize, false),
        _ => (false, false),
    };
    if must_refuse || (refused && may_refuse) {
        return if refused {
            Ok(())
        } else {
            Err(format!("above the overflow threshold, got {result:?}"))
        };
    }
    let value =
        result.map_err(|error| format!("2^{log}: refused a representable value: {error}"))?;
    if value == 0.0 || !value.is_finite() || (value < 0.0) != negative {
        return Err(format!("2^{log}: wrong value or sign {value:e}"));
    }
    let word = Exact::word(value);
    if word.exp < unit {
        return Err(format!("2^{log}: {value:e} is far below the exact value"));
    }
    // |value − X| ≤ 2^quantum ⟸ R + 2^G ≥ ⌊X⌋ + 1 and R ≤ ⌊X⌋ + 2^G, in units.
    let units = &word.num << (word.exp - unit) as usize;
    if &units + &guard >= &floor + &one && units <= &floor + &guard {
        Ok(())
    } else {
        Err(format!(
            "2^{log}: {value:e} is more than {ulps} ulp from the exact value ({floor} units of 2^{unit})"
        ))
    }
}

/// X rounded to nearest (ties up), for the literal checks.
fn nearest(target: &Target) -> f64 {
    let quantum = target.log2_floor().max(-1022) - 52;
    let floor = target.floor_at(quantum - GUARD);
    let units = (floor + (BigUint::from(1_u8) << (GUARD - 1) as usize)) >> GUARD as usize;
    let units = units.to_u64_digits().first().copied().unwrap_or(0) as f64;
    let half = (quantum / 2) as i32;
    units * 2f64.powi(half) * 2f64.powi(quantum as i32 - half)
}

fn value(numerator: &[f64], denominator: &[f64]) -> Target {
    Target::Value(Exact::product(numerator).over(&Exact::product(denominator)))
}

fn radius_target(numerator: &[f64], denominator: &[f64]) -> Target {
    Target::Cbrt(
        Exact::product(&[&[3.0], numerator].concat())
            .over(&Exact::product(&[&[4.0, PI], denominator].concat())),
    )
}

/// m·2^e for m in [1, 2), e in [-1074, 1023]; rounds once below 2^-1022.
fn word(mantissa: f64, exponent: i32) -> f64 {
    let exponent = exponent.clamp(-1074, 1023);
    let half = exponent / 2;
    mantissa * 2f64.powi(half) * 2f64.powi(exponent - half)
}

/// Every closure of the range contract, checked on one input tuple.
fn check_all(a: f64, b: f64, c: f64, d: f64) -> Result<(), String> {
    let tag = |name: &str, error: String| format!("{name}({a:e}, {b:e}, {c:e}, {d:e}): {error}");
    let (a, b) = (a.abs(), b.abs());
    // Radius closures: 4 ulps on the bit-stable binary64 path, else one.
    let ulps = |volume: f64| if volume.is_normal() { 4 } else { 1 };
    check_within(
        stokes::sphere_radius(a),
        &radius_target(&[a], &[]),
        false,
        ulps(a),
    )
    .map_err(|error| tag("sphere_radius", error))?;
    let mass = a * b;
    check_within(
        stokes::grain_radius(a, b, c.abs()),
        &radius_target(&[a, b], &[c.abs()]),
        false,
        if mass.is_normal() {
            ulps(mass / c.abs())
        } else {
            1
        },
    )
    .map_err(|error| tag("grain_radius", error))?;
    check(
        stokes::stokes_drag_coefficient(a, b),
        &value(&[6.0, PI, b, a], &[]),
        false,
    )
    .map_err(|error| tag("stokes_drag_coefficient", error))?;
    check(
        stokes::stokes_mobility(a, b),
        &value(&[1.0], &[6.0, PI, b, a]),
        false,
    )
    .map_err(|error| tag("stokes_mobility", error))?;
    check(
        stokes::settling_velocity(a, c, d, b),
        &value(&[2.0, c, d, a, a], &[9.0, b]),
        (c < 0.0) != (d < 0.0),
    )
    .map_err(|error| tag("settling_velocity", error))?;
    check(
        stokes::particle_reynolds(a, c, d.abs(), b),
        &value(&[2.0, a, c, d], &[b]),
        false,
    )
    .map_err(|error| tag("particle_reynolds", error))?;
    check(
        stokes::sherwood_mass_transfer(a, b, c.abs()),
        &value(&[c, a], &[2.0, b]),
        false,
    )
    .map_err(|error| tag("sherwood_mass_transfer", error))?;
    let (lo, hi) = (a.min(b), a.max(b));
    check(
        stokes::series_mass_transfer(a, b),
        &Target::Value(Exact::product(&[a, b]).over(&Exact::word(lo).plus(&Exact::word(hi)))),
        false,
    )
    .map_err(|error| tag("series_mass_transfer", error))?;
    let (saturation, local) = (c.abs().max(d.abs()), c.abs().min(d.abs()));
    if saturation > local {
        let deficit = Exact::word(saturation).minus(&Exact::word(local));
        check(
            stokes::dissolution_rate(a, b, saturation, local),
            &Target::Value(Exact::product(&[4.0, PI, a, b, b]).times(&deficit)),
            false,
        )
        .map_err(|error| tag("dissolution_rate", error))?;
    }
    Ok(())
}

#[test]
fn reviewer_cases_keep_representable_results() {
    // V = s M/ρ_s ≈ 2.7e-325 underflows binary64; a ≈ 4.009e-109 does not.
    let radius = stokes::grain_radius(1e-320, 0.05844, 2165.0).unwrap();
    let target = radius_target(&[1e-320, 0.05844], &[2165.0]);
    let expected = nearest(&target);
    assert!((radius / 4.009e-109 - 1.0).abs() < 1e-3, "{radius:e}");
    assert!((radius - expected).abs() <= 1e-12 * expected);
    check(Ok(radius), &target, false).unwrap();
    // 2 a |v| underflows to zero on its own; Re_p ≈ 2.
    let re = stokes::particle_reynolds(1e-200, 1e-200, 1e200, 1e-200).unwrap();
    let expected = nearest(&value(&[2.0, 1e-200, 1e-200, 1e200], &[1e-200]));
    assert!((re - expected).abs() <= 1e-12 * expected && (re - 2.0).abs() < 1e-12);
    // A zero Re_p would pass the regime check; Re_p ≈ 2 fails it.
    assert!(!stokes::creeping_flow(re, 0.1));
    // 2a overflows; k_m = Sh D/(2a) ≈ 1e-308 is subnormal and representable.
    let film = stokes::sherwood_mass_transfer(1.0, 1e308, 2.0).unwrap();
    let expected = nearest(&value(&[2.0, 1.0], &[2.0, 1e308]));
    assert!(film > 0.0 && (film - expected).abs() <= 1e-12 * expected);
    assert!((film / 1e-308 - 1.0).abs() < 1e-3);
    // (2/9) Δρ g a² underflows to zero before the division by η.
    let v = stokes::settling_velocity(1e-100, 1e-100, 1e-100, 1e-200).unwrap();
    let expected = nearest(&value(
        &[2.0, 1e-100, 1e-100, 1e-100, 1e-100],
        &[9.0, 1e-200],
    ));
    assert!((v - expected).abs() <= 1e-12 * expected && (v / 2.222e-201 - 1.0).abs() < 1e-3);
    assert_eq!(
        stokes::settling_velocity(1e-100, -1e-100, 1e-100, 1e-200).unwrap(),
        -v
    );
    // 6πηa ≈ 1.9e309 overflows; its reciprocal ≈ 5.3e-310 is subnormal.
    let mobility = stokes::stokes_mobility(1e154, 1e154).unwrap();
    let expected = nearest(&value(&[1.0], &[6.0, PI, 1e154, 1e154]));
    assert!(mobility > 0.0 && (mobility - expected).abs() <= f64::from_bits(1));
    check(
        Ok(mobility),
        &value(&[1.0], &[6.0, PI, 1e154, 1e154]),
        false,
    )
    .unwrap();
    assert_eq!(
        stokes::stokes_drag_coefficient(1e154, 1e154),
        Err(navier::NumericalError::Nonfinite)
    );
    // k 4π a² ≈ 1.3e-369 underflows to zero; the deficit restores the scale.
    let rate = stokes::dissolution_rate(1e-250, 1e-60, 1e300, 0.0).unwrap();
    let expected = nearest(&value(&[4.0, PI, 1e-250, 1e-60, 1e-60, 1e300], &[]));
    assert!((rate - expected).abs() <= 1e-12 * expected && (rate / 1.2566e-69 - 1.0).abs() < 1e-4);
    // lo + hi overflows; lo hi/(lo + hi) = MAX/2 does not.
    assert_eq!(
        stokes::series_mass_transfer(f64::MAX, f64::MAX).unwrap(),
        f64::MAX / 2.0
    );
    // The exact 2^-1075 is a tie that rounds to zero.
    let least = f64::from_bits(1);
    assert_eq!(
        stokes::series_mass_transfer(least, least),
        Err(navier::NumericalError::Nonfinite)
    );
}

#[test]
fn every_extreme_input_tuple_matches_the_exact_oracle() {
    let extremes = [
        f64::from_bits(1),
        1e-320,
        f64::MIN_POSITIVE,
        1e-308,
        1e-160,
        1e-3,
        1.0,
        3.7,
        1e160,
        1e308,
        f64::MAX,
    ];
    for &a in &extremes {
        for &b in &extremes {
            for &c in &extremes {
                for &d in &extremes {
                    check_all(a, b, c, -d).unwrap();
                    check_all(a, b, -c, d).unwrap();
                }
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn compensating_extremes_match_the_exact_oracle(
        m in prop::array::uniform4(1.0..2.0f64),
        e in prop::array::uniform3(-1000..1000i32),
        target in -1110..1060i32,
        signs in any::<(bool, bool)>(),
    ) {
        let (x, y, z) = (word(m[0], e[0]), word(m[1], e[1]), word(m[2], e[2]));
        let signed = |v: f64, negative: bool| if negative { -v } else { v };
        // The last factor brings the result near 2^target: the other factors
        // alone cross the range in either direction.
        let eta = word(m[3], e[0] + e[1] + e[2] + 1 - target);
        let re = value(&[2.0, x, y, z], &[eta]);
        check(stokes::particle_reynolds(x, signed(y, signs.0), z, eta), &re, false)
            .map_err(TestCaseError::fail)?;
        let eta = word(m[3], 2 * e[0] + e[1] + e[2] - 2 - target);
        let (delta, gravity) = (signed(y, signs.0), signed(z, signs.1));
        check(
            stokes::settling_velocity(x, delta, gravity, eta),
            &value(&[2.0, y, z, x, x], &[9.0, eta]),
            signs.0 != signs.1,
        )
        .map_err(TestCaseError::fail)?;
        let radius = word(m[3], e[0] + e[1] - 1 - target);
        check(
            stokes::sherwood_mass_transfer(x, radius, y),
            &value(&[y, x], &[2.0, radius]),
            false,
        )
        .map_err(TestCaseError::fail)?;
        let radius = word(m[3], target - e[0] - 4);
        check(
            stokes::stokes_drag_coefficient(radius, x),
            &value(&[6.0, PI, x, radius], &[]),
            false,
        )
        .map_err(TestCaseError::fail)?;
        let radius = word(m[3], -target - e[0] - 4);
        check(
            stokes::stokes_mobility(radius, x),
            &value(&[1.0], &[6.0, PI, x, radius]),
            false,
        )
        .map_err(TestCaseError::fail)?;
        let saturation = word(m[3], target - e[0] - 2 * e[1] - 4);
        let local = if signs.0 { 0.0 } else { saturation * (m[2] - 1.0) };
        if saturation > local {
            let deficit = Exact::word(saturation);
            let deficit = if local > 0.0 { deficit.minus(&Exact::word(local)) } else { deficit };
            check(
                stokes::dissolution_rate(x, y, saturation, local),
                &Target::Value(Exact::product(&[4.0, PI, x, y, y]).times(&deficit)),
                false,
            )
            .map_err(TestCaseError::fail)?;
        }
    }

    #[test]
    fn grain_radius_matches_the_exact_cube_root(
        m in prop::array::uniform3(1.0..2.0f64),
        e in prop::array::uniform2(-1074..1024i32),
        target in -400..1030i32,
    ) {
        let (stock, molar_mass) = (word(m[0], e[0]), word(m[1], e[1]));
        // ρ_s brings the radius near 2^target; V leaves the range when |3 target| > 1024.
        let density = word(m[2], e[0] + e[1] - 2 - 3 * target);
        // The bit-stable binary64 path (normal s M and V) is within 4 ulps;
        // the range-safe path is within one.
        let mass = stock * molar_mass;
        let ulps = if mass.is_normal() && (mass / density).is_normal() { 4 } else { 1 };
        check_within(
            stokes::grain_radius(stock, molar_mass, density),
            &radius_target(&[stock, molar_mass], &[density]),
            false,
            ulps,
        )
        .map_err(TestCaseError::fail)?;
        let volume = word(m[2], e[0]);
        let ulps = if volume.is_normal() { 4 } else { 1 };
        check_within(stokes::sphere_radius(volume), &radius_target(&[volume], &[]), false, ulps)
            .map_err(TestCaseError::fail)?;
        let (lo, hi) = (stock.min(molar_mass), stock.max(molar_mass));
        check(
            stokes::series_mass_transfer(stock, molar_mass),
            &Target::Value(Exact::product(&[lo, hi]).over(&Exact::word(lo).plus(&Exact::word(hi)))),
            false,
        )
        .map_err(TestCaseError::fail)?;
    }
}

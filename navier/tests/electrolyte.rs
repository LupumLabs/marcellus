//! Oracles for the binary electrolyte (design notes E.1–E.8).
//!
//! Lane (i) is production: `BinarySalt` on the unchanged `PeriodicTransport`.
//! Lane (ii) is test-only: the resolved centred closure, Scharfetter–Gummel
//! (SG) fluxes, a subtraction-free implicit step and a Poisson–Boltzmann ring.

use std::f64::consts::{PI, TAU};

use num_bigint::BigUint;
use proptest::prelude::*;

use navier::{
    electrolyte::{
        BinarySalt, ElectrolyteError, FARADAY, GAS_CONSTANT, bernoulli, scharfetter_gummel_flux,
    },
    periodic::PeriodicTransport,
};

/// Unit roundoff u = 2^−53.
const UNIT: f64 = f64::EPSILON / 2.0;
const ROOM: f64 = 298.15;

fn bits(values: &[f64]) -> Vec<u64> {
    values.iter().map(|x| x.to_bits()).collect()
}

fn max_abs(values: &[f64]) -> f64 {
    values.iter().fold(0.0, |m, x| m.max(x.abs()))
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// The asymmetric profile c = 2 + cos x + sin(2x)/2 on L = 2π.
fn profile(cells: usize) -> Vec<f64> {
    (0..cells)
        .map(|j| {
            let x = TAU * j as f64 / cells as f64;
            2.0 + x.cos() + 0.5 * (2.0 * x).sin()
        })
        .collect()
}

/// β = t+/z+ + t−/z−: the diffusion-potential coefficient.
fn junction(salt: &BinarySalt) -> f64 {
    let (z_plus, z_minus) = salt.valences();
    salt.transference_plus() / f64::from(z_plus) + salt.transference_minus() / f64::from(z_minus)
}

fn log_mean(a: f64, b: f64) -> f64 {
    if a == b { a } else { (b - a) / (b / a).ln() }
}

#[test]
fn zero_current_one_to_one_salt_is_the_ambipolar_ring_bit_for_bit() {
    let salt = BinarySalt::new(1, -1, 0.02, 0.04).unwrap();
    let ambipolar = PeriodicTransport::ambipolar(0.02, 0.04).unwrap();
    assert_eq!(salt.salt_diffusivity().to_bits(), ambipolar.to_bits());
    assert_eq!(ambipolar, 0.026_666_666_666_666_665);
    // The direct formula rounds one ulp higher; delegation keeps the stored word.
    let direct: f64 = 2.0 * 0.02 * 0.04 / (0.02 + 0.04);
    assert_eq!(direct.to_bits(), ambipolar.to_bits() + 1);
    assert_eq!(salt.stoichiometry(), (1, 1));
    for cells in [16, 32, 64] {
        let field = profile(cells);
        for velocity in [-0.3, 0.0, 0.5] {
            let lane = salt.transport(cells, TAU, velocity).unwrap();
            let reference = PeriodicTransport::new(cells, TAU, ambipolar, velocity).unwrap();
            assert_eq!(
                bits(&lane.rhs(&field).unwrap()),
                bits(&reference.rhs(&field).unwrap())
            );
            assert_eq!(
                bits(&lane.evolve(&field, 0.7).unwrap()),
                bits(&reference.evolve(&field, 0.7).unwrap())
            );
        }
        let (cations, anions) = salt.species_amounts(&field).unwrap();
        assert_eq!(bits(&cations), bits(&field));
        assert_eq!(bits(&anions), bits(&field));
    }
    // Mode-1 factor at L = 2π, τ = 0.7; the continuum factor is 0.981506476546.
    for (cells, expected) in [
        (16, 0.981_740_747_393),
        (32, 0.981_565_265_184),
        (64, 0.981_521_187_547),
    ] {
        let mode: Vec<f64> = (0..cells)
            .map(|j| (TAU * j as f64 / cells as f64).cos())
            .collect();
        let next = salt
            .transport(cells, TAU, 0.0)
            .unwrap()
            .evolve(&mode, 0.7)
            .unwrap();
        let factor = dot(&next, &mode) / dot(&mode, &mode);
        assert!((factor - expected).abs() < 1e-12, "{cells}: {factor}");
    }
}

/// Centred resolved closure on one face (design A.8, Lean `Binary.jump`).
///
/// The jump s (thermal units) carries the face current i through the face
/// mean m. Returns the ionic fluxes (J+, J−) [mol/(m² s)].
fn resolved_face(salt: &BinarySalt, spacing: f64, mean: f64, dc: f64, current: f64) -> (f64, f64) {
    let (z_plus, z_minus) = salt.valences();
    let (nu_plus, nu_minus) = salt.stoichiometry();
    let (d_plus, d_minus) = salt.diffusivities();
    let (zp, zm) = (f64::from(z_plus), f64::from(z_minus));
    let (np, nm) = (f64::from(nu_plus), f64::from(nu_minus));
    let charge = zp * np;
    let gap = zp * d_plus - zm * d_minus;
    let jump =
        -(current / FARADAY * spacing + charge * (d_plus - d_minus) * dc) / (charge * gap * mean);
    let cation = -d_plus * (np * dc + zp * np * mean * jump) / spacing;
    let anion = -d_minus * (nm * dc + zm * nm * mean * jump) / spacing;
    (cation, anion)
}

#[test]
fn loop_current_leaves_the_salt_generator_unchanged() {
    let cells = 32;
    let spacing = TAU / cells as f64;
    let field = profile(cells);
    let mut worst = 0.0f64;
    for salt in [
        BinarySalt::new(1, -1, 0.02, 0.04).unwrap(),
        BinarySalt::new(2, -1, 0.0079, 0.0203).unwrap(),
        BinarySalt::new(3, -2, 0.03, 0.01).unwrap(),
    ] {
        let (z_plus, z_minus) = salt.valences();
        let (nu_plus, nu_minus) = salt.stoichiometry();
        let (d_plus, d_minus) = salt.diffusivities();
        let reference = salt
            .transport(cells, TAU, 0.0)
            .unwrap()
            .rhs(&field)
            .unwrap();
        let scale = max_abs(&reference);
        let resistance = salt.loop_resistance(&field, spacing, ROOM).unwrap();
        // Ohmic jump i h/(F (D+ + D−) c̄) of 0, 0.3 and 3 thermal units per face.
        for ohmic in [0.0, 0.3, 3.0] {
            let current = ohmic * FARADAY * (d_plus + d_minus) * 2.0 / spacing;
            // The face mean cancels: arithmetic and logarithmic means agree.
            for arithmetic in [false, true] {
                let faces: Vec<(f64, f64)> = (0..cells)
                    .map(|j| {
                        let (a, b) = (field[j], field[(j + 1) % cells]);
                        let mean = if arithmetic {
                            0.5 * (a + b)
                        } else {
                            log_mean(a, b)
                        };
                        resolved_face(&salt, spacing, mean, b - a, current)
                    })
                    .collect();
                for (j, &(cation, anion)) in faces.iter().enumerate() {
                    let (cation_current, anion_current) = (
                        FARADAY * f64::from(z_plus) * cation,
                        FARADAY * f64::from(z_minus) * anion,
                    );
                    let carried = cation_current + anion_current;
                    let gross = current.abs() + cation_current.abs() + anion_current.abs();
                    assert!((carried - current).abs() <= 1e-14 * gross);
                    let linear =
                        -salt.salt_diffusivity() * (field[(j + 1) % cells] - field[j]) / spacing;
                    let offset = salt.transference_plus() * current / (f64::from(z_plus) * FARADAY);
                    let split = cation - (f64::from(nu_plus) * linear + offset);
                    assert!(split.abs() <= 1e-13 * (cation.abs() + offset.abs()));
                }
                for (j, expected) in reference.iter().enumerate() {
                    let (before, after) = (faces[(j + cells - 1) % cells], faces[j]);
                    let cation = -(after.0 - before.0) / spacing / f64::from(nu_plus);
                    let anion = -(after.1 - before.1) / spacing / f64::from(nu_minus);
                    for rate in [cation, anion] {
                        worst = worst.max((rate - expected).abs() / scale);
                    }
                }
            }
            // The EMF is a readout, linear in the current.
            let emf = salt.loop_emf(&field, current, spacing, ROOM).unwrap();
            assert_eq!(emf.to_bits(), (current * resistance).to_bits());
            assert_eq!(
                salt.loop_emf(&field, -current, spacing, ROOM).unwrap(),
                -emf
            );
            let tripled = salt.loop_emf(&field, 3.0 * current, spacing, ROOM).unwrap();
            assert!((tripled - 3.0 * emf).abs() <= 1e-15 * tripled.abs());
            let gradient = salt
                .potential_gradient_faces(&field, current, spacing, ROOM)
                .unwrap();
            let loop_sum: f64 = gradient.iter().map(|g| g * spacing).sum();
            let gross: f64 = gradient.iter().map(|g| (g * spacing).abs()).sum();
            assert!((loop_sum + emf).abs() <= 1e-14 * gross);
        }
    }
    // Measured: 3.4e-14 relative to the largest cell rate.
    assert!(worst <= 1e-12, "{worst:e}");
}

#[test]
fn log_mean_diffusion_potential_telescopes_and_the_arithmetic_mean_does_not() {
    let salt = BinarySalt::new(1, -1, 0.02, 0.04).unwrap();
    let beta = junction(&salt);
    assert!((beta + 1.0 / 3.0).abs() < 1e-15);
    let thermal = GAS_CONSTANT * ROOM / FARADAY;
    for (cells, arithmetic) in [(16, 3.590e-3), (32, 9.553e-4), (64, 2.424e-4)] {
        let spacing = TAU / cells as f64;
        let field = profile(cells);
        let gradient = salt
            .potential_gradient_faces(&field, 0.0, spacing, ROOM)
            .unwrap();
        let jumps: Vec<f64> = gradient.iter().map(|g| g * spacing).collect();
        let gross: f64 = jumps.iter().map(|x| x.abs()).sum();
        let loop_sum: f64 = jumps.iter().sum();
        // Measured: at most 4.6e-17 relative.
        assert!(
            loop_sum.abs() <= 1e-15 * gross,
            "{cells}: {:e}",
            loop_sum / gross
        );
        // Zero current: φ_j = −(RT/F) β ln c_j + C = (RT/F) ln(c_j)/3 + C.
        let mut potential = 0.0;
        for j in 1..cells {
            potential += jumps[j - 1];
            let expected = -thermal * beta * (field[j] / field[0]).ln();
            assert!((potential - expected).abs() <= 1e-14 * thermal);
        }
        // Negative control: arithmetic face means leave a spurious loop sum
        // (thermal units), so zero EMF would drive a circulating current.
        let spurious: f64 = (0..cells)
            .map(|j| {
                let (a, b) = (field[j], field[(j + 1) % cells]);
                -beta * (b - a) / (0.5 * (a + b))
            })
            .sum();
        assert!(
            (spurious / arithmetic - 1.0).abs() < 1e-3,
            "{cells}: {spurious:e}"
        );
    }
}

#[test]
fn log_mean_loop_resistance_converges_at_second_order() {
    let salt = BinarySalt::new(1, -1, 0.02, 0.04).unwrap();
    let molar = salt.conductivity(1.0, ROOM).unwrap();
    // c = 2 + cos x on L = 2π: R' = L/(K sqrt(c0² − a²)).
    let exact = TAU / (molar * 3.0f64.sqrt());
    let mut previous: Option<f64> = None;
    for (cells, expected) in [
        (16, -4.197e-3),
        (32, -1.065e-3),
        (64, -2.674e-4),
        (128, -6.691e-5),
    ] {
        let spacing = TAU / cells as f64;
        let field: Vec<f64> = (0..cells)
            .map(|j| 2.0 + (spacing * j as f64).cos())
            .collect();
        let error = salt.loop_resistance(&field, spacing, ROOM).unwrap() / exact - 1.0;
        assert!((error / expected - 1.0).abs() < 1e-3, "{cells}: {error:e}");
        if let Some(previous) = previous {
            assert!((previous / error - 4.0).abs() < 0.1);
        }
        previous = Some(error);
    }
    // EMF drive: I/𝓔 = K sqrt(c0² − a(t)²)/L rises as the mode decays.
    // Design values use K = 0.06 (F = RT/F = 1); rescale by 0.06/K.
    let cells = 128;
    let spacing = TAU / cells as f64;
    let start: Vec<f64> = (0..cells)
        .map(|j| 2.0 + (spacing * j as f64).cos())
        .collect();
    let transport = salt.transport(cells, TAU, 0.0).unwrap();
    for (time, expected) in [(10.0, 0.017_642_58), (50.0, 0.018_931_99)] {
        let field = transport.evolve(&start, time).unwrap();
        let ratio = salt.loop_current(&field, 1.0, spacing, ROOM).unwrap() * 0.06 / molar;
        assert!((ratio / expected - 1.0).abs() < 2e-4, "{time}: {ratio}");
    }
    let ratio = salt.loop_current(&start, 1.0, spacing, ROOM).unwrap() * 0.06 / molar;
    assert!((ratio / 0.016_539_87 - 1.0).abs() < 2e-4);
}

#[test]
fn electric_readouts_and_salts_refuse_invalid_input() {
    let salt = BinarySalt::new(1, -1, 0.02, 0.04).unwrap();
    let empty = ElectrolyteError::Parameter("electric readout needs positive salt in every cell");
    for field in [[1.0, 0.0, 1.0], [1.0, -1.0, 1.0]] {
        assert_eq!(salt.loop_resistance(&field, 0.1, ROOM), Err(empty.clone()));
        assert_eq!(
            salt.potential_gradient_faces(&field, 0.0, 0.1, ROOM),
            Err(empty.clone())
        );
    }
    let good = [1.0, 2.0, 3.0];
    assert_eq!(
        salt.loop_emf(&[1.0, f64::NAN, 1.0], 1.0, 0.1, ROOM),
        Err(ElectrolyteError::Nonfinite)
    );
    assert_eq!(
        salt.loop_resistance(&[1.0, 2.0], 0.1, ROOM),
        Err(ElectrolyteError::Parameter("at least three periodic cells"))
    );
    assert_eq!(
        salt.loop_resistance(&good, 0.0, ROOM),
        Err(ElectrolyteError::Parameter("cell spacing"))
    );
    assert_eq!(
        salt.loop_resistance(&good, 0.1, 0.0),
        Err(ElectrolyteError::Parameter("temperature"))
    );
    assert_eq!(
        salt.potential_gradient_faces(&good, f64::NAN, 0.1, ROOM),
        Err(ElectrolyteError::Parameter("loop current"))
    );
    assert_eq!(
        salt.loop_current(&good, f64::INFINITY, 0.1, ROOM),
        Err(ElectrolyteError::Parameter("loop EMF"))
    );
    // A face conductance that underflows is refused, not floored.
    let dilute = BinarySalt::new(1, -1, 1e-300, 1e-300).unwrap();
    assert_eq!(
        dilute.loop_resistance(&[1e-40; 3], 0.1, ROOM),
        Err(ElectrolyteError::Parameter("face conductivity"))
    );
    assert_eq!(
        salt.species_amounts(&[1.0, -1.0]),
        Err(ElectrolyteError::Negative {
            cell: 1,
            value: -1.0
        })
    );
    for (z_plus, z_minus) in [(0, -1), (5, -1), (1, 0), (1, -5)] {
        assert!(matches!(
            BinarySalt::new(z_plus, z_minus, 1.0, 1.0),
            Err(ElectrolyteError::Parameter(_))
        ));
    }
    for d in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert!(BinarySalt::new(1, -1, d, 1.0).is_err());
        assert!(BinarySalt::new(2, -1, 1.0, d).is_err());
    }
    assert_eq!(
        BinarySalt::new(4, -4, f64::MAX, f64::MAX),
        Err(ElectrolyteError::Nonfinite)
    );
}

#[test]
fn physical_anchors_at_room_temperature() {
    let thermal_mv = 1e3 * GAS_CONSTANT * ROOM / FARADAY;
    assert!((thermal_mv / 25.692_579 - 1.0).abs() < 1e-7);
    let nacl = BinarySalt::new(1, -1, 1.334e-9, 2.032e-9).unwrap();
    let cacl2 = BinarySalt::new(2, -1, 0.792e-9, 2.032e-9).unwrap();
    assert_eq!(cacl2.stoichiometry(), (1, 2));
    for (salt, diffusivity, transference, conductivity, junction_mv) in [
        (nacl, 1.6106e-9, 0.3963, 0.012_641, 5.328),
        (cacl2, 1.3352e-9, 0.4381, 0.027_159, 8.811),
    ] {
        let close = |x: f64, y: f64| (x / y - 1.0).abs() < 2e-4;
        assert!(close(salt.salt_diffusivity(), diffusivity));
        assert!(close(salt.transference_plus(), transference));
        assert!(close(salt.conductivity(1.0, ROOM).unwrap(), conductivity));
        assert!(close(-thermal_mv * junction(&salt), junction_mv));
    }
}

#[test]
fn sg_flux_at_zero_jump_is_the_centred_diffusion_flux() {
    assert_eq!(bernoulli(0.0), Ok(1.0));
    for (d, h, left, right) in [
        (0.02, 0.0625, 1.0, 0.25),
        (1.3, 0.1, 3.0, 7.0),
        (0.5, 3.0, 0.0, 1e-300),
    ] {
        let rate = d / h;
        let centred = rate * left - rate * right;
        let flux = scharfetter_gummel_flux(d, h, left, right, 0.0).unwrap();
        assert_eq!(flux.to_bits(), centred.to_bits());
    }
    // Zero jumps and u = 0: the SG generator is `PeriodicTransport::rhs`
    // bit for bit. Amount form: pass D/h, so the rate word is (D/h)/h.
    let (cells, length, diffusivity) = (16, 1.0, 0.02);
    let spacing = length / cells as f64;
    let transport = PeriodicTransport::new(cells, length, diffusivity, 0.0).unwrap();
    let amounts = profile(cells);
    let mut assembled = vec![0.0; cells];
    for j in 0..cells {
        let next = (j + 1) % cells;
        let flux = scharfetter_gummel_flux(
            diffusivity / spacing,
            spacing,
            amounts[j],
            amounts[next],
            0.0,
        )
        .unwrap();
        assembled[j] -= flux;
        assembled[next] += flux;
    }
    assert_eq!(bits(&assembled), bits(&transport.rhs(&amounts).unwrap()));
}

#[test]
fn sg_flux_vanishes_on_the_discrete_boltzmann_ratio() {
    let (d, h) = (0.02, 0.0625);
    let mut worst = 0.0f64;
    for s in [-30.0f64, -1.0, 1e-9, 0.5, 20.0, 36.9, 700.0] {
        let left = 1.3;
        let right = left * (-s).exp();
        let flux = scharfetter_gummel_flux(d, h, left, right, s).unwrap();
        let gross = d / h * (bernoulli(s).unwrap() * left + bernoulli(-s).unwrap() * right);
        worst = worst.max(flux.abs() / (UNIT * gross));
    }
    // Measured: 0.82u of the gross flux.
    assert!(worst <= 4.0, "{worst}");
}

/// (s, B(s)) with B(s) from 60-digit mpmath, rounded to binary64.
const BERNOULLI: [(f64, f64); 27] = [
    (1e-12, 0.999_999_999_999_5),
    (1e-9, 0.999_999_999_5),
    (9.99e-9, 0.999_999_995_005),
    (1e-8, 0.999_999_995),
    (-3e-8, 1.000_000_015_000_000_1),
    (1e-5, 0.999_995_000_008_333_3),
    (0.1, 0.950_833_194_477_504_9),
    (-0.1, 1.050_833_194_477_505),
    (0.5, 0.770_747_041_268_399_1),
    (1.0, 0.581_976_706_869_326_5),
    (-1.0, 1.581_976_706_869_326_5),
    (7.0, 0.006_388_999_772_552_135),
    (20.0, 4.122_307_253_373_824_5e-8),
    (-20.0, 20.000_000_041_223_07),
    (30.0, 2.807_286_890_652_315e-12),
    (36.8, 3.835_401_949_259_299e-15),
    (-36.8, 36.800_000_000_000_004),
    (36.9, 3.479_845_672_976_392_2e-15),
    (-36.9, 36.9),
    (40.0, 1.699_341_702_116_635_5e-16),
    (300.0, 1.544_460_066_723_604_2e-128),
    (700.0, 6.901_773_580_631_84e-302),
    (-700.0, 700.0),
    (708.0, 2.341_747_526_575_992_6e-305),
    (710.0, 3.178_163_220_229_342_4e-306),
    (1e-300, 1.0),
    (-1e300, 1e300),
];

#[test]
fn bernoulli_branches_are_accurate_finite_and_symmetric() {
    let mut worst = 0.0f64;
    for (s, reference) in BERNOULLI {
        let value = bernoulli(s).unwrap();
        worst = worst.max((value - reference).abs() / (UNIT * reference));
    }
    // Measured: 1.95u against the rounded reference (design bound 2.7u).
    assert!(worst <= 2.7, "{worst}");
    assert_eq!(bernoulli(5e-324), Ok(1.0));
    assert_eq!(bernoulli(-700.0), Ok(700.0));
    // B(800) ≈ 2.9e-345 rounds to zero: refused, not returned as 0.
    assert_eq!(bernoulli(800.0), Err(ElectrolyteError::Nonfinite));
    for s in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(bernoulli(s), Err(ElectrolyteError::Nonfinite));
    }
    // B(−s) = B(s) + s on a logarithmic sweep of both branches' ends.
    let mut identity = 0.0f64;
    for k in 0..=2000 {
        let s = 10f64.powf(-320.0 + 322.9 * f64::from(k) / 2000.0);
        let negative = bernoulli(-s).unwrap();
        // Past s ≈ 751.8, B(s) rounds to zero and is refused.
        let positive = match bernoulli(s) {
            Ok(positive) => positive,
            Err(error) => {
                assert!(error == ElectrolyteError::Nonfinite && s > 751.8, "{s}");
                continue;
            }
        };
        assert!(positive.is_finite() && positive > 0.0 && negative.is_finite() && negative > 0.0);
        assert!((positive < 1.0 && negative > 1.0) || s < 1e-15);
        identity = identity.max((negative - positive - s).abs() / (UNIT * negative));
    }
    // Measured: 2.1u of B(−s).
    assert!(identity <= 4.0, "{identity}");
}

/// splitmix64: a fixed, dependency-free random stream.
struct Stream(u64);

impl Stream {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn uniform(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
}

/// Rates (j → j+1, j+1 → j) of the SG generator: (D/h²) B(±s_j).
fn sg_rates(diffusivity: f64, spacing: f64, jumps: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let rate = diffusivity / spacing / spacing;
    let forward = jumps
        .iter()
        .map(|&s| rate * bernoulli(s).unwrap())
        .collect();
    let backward = jumps
        .iter()
        .map(|&s| rate * bernoulli(-s).unwrap())
        .collect();
    (forward, backward)
}

/// Solves (I − dt A) x = source for the cyclic SG generator by GTH
/// elimination (Grassmann–Taksar–Heyman). It keeps the off-diagonal
/// magnitudes and the column excess; each pivot is the excess plus the
/// column's magnitudes. Every operation adds, multiplies or divides
/// nonnegative numbers. Dense, O(N³): test scale only.
fn implicit_step(forward: &[f64], backward: &[f64], dt: f64, source: &[f64]) -> Vec<f64> {
    let n = source.len();
    let mut off = vec![vec![0.0; n]; n];
    for j in 0..n {
        let next = (j + 1) % n;
        off[next][j] += dt * forward[j];
        off[j][next] += dt * backward[j];
    }
    let mut excess = vec![1.0; n];
    let mut rhs = source.to_vec();
    let mut pivots = vec![0.0; n];
    for i in 0..n {
        let pivot = excess[i] + (i + 1..n).map(|r| off[r][i]).sum::<f64>();
        pivots[i] = pivot;
        let row = off[i].clone();
        for r in i + 1..n {
            if off[r][i] == 0.0 {
                continue;
            }
            let factor = off[r][i] / pivot;
            rhs[r] += factor * rhs[i];
            for c in i + 1..n {
                if c != r {
                    off[r][c] += factor * row[c];
                }
            }
        }
        for c in i + 1..n {
            excess[c] += excess[i] * row[c] / pivot;
        }
    }
    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let carried: f64 = (i + 1..n).map(|c| off[i][c] * x[c]).sum();
        x[i] = (rhs[i] + carried) / pivots[i];
    }
    x
}

#[test]
fn subtraction_free_implicit_step_keeps_a_sparse_pulse_nonnegative() {
    let (cells, spacing, diffusivity) = (16, 1.0 / 16.0, 0.02);
    let mut stream = Stream(3);
    let (mut solves, mut mass, mut residual) = (0, 0.0f64, 0.0f64);
    for _ in 0..188 {
        let jumps: Vec<f64> = (0..cells).map(|_| 60.0 * stream.uniform() - 30.0).collect();
        let (forward, backward) = sg_rates(diffusivity, spacing, &jumps);
        for exponent in [-6, -4, -2, 0, 2, 4, 6, 8] {
            let dt = 10f64.powi(exponent);
            let mut pulse = vec![0.0; cells];
            pulse[(stream.next() % 16) as usize] = 1.0;
            let x = implicit_step(&forward, &backward, dt, &pulse);
            assert!(x.iter().all(|v| *v >= 0.0));
            mass = mass.max((x.iter().sum::<f64>() - 1.0).abs());
            // Componentwise residual of (I − dt A) x = pulse.
            for i in 0..cells {
                let (before, after) = ((i + cells - 1) % cells, (i + 1) % cells);
                let terms = [
                    x[i],
                    dt * (forward[i] + backward[before]) * x[i],
                    -dt * forward[before] * x[before],
                    -dt * backward[i] * x[after],
                    -pulse[i],
                ];
                let scale: f64 = terms.iter().map(|t| t.abs()).sum();
                residual = residual.max(terms.iter().sum::<f64>().abs() / scale);
            }
            solves += 1;
        }
    }
    assert_eq!(solves, 1504);
    // Measured: mass 6.7e-16, residual 5.3e-16.
    assert!(mass <= 1e-12, "{mass:e}");
    assert!(residual <= 1e-12, "{residual:e}");
    // Contrast: the exact-lane FFT exponential leaves negative roundoff on
    // the same pulse (measured: four cells, min −6.1e-18); the
    // subtraction-free resolvent leaves none.
    let transport = PeriodicTransport::new(cells, 1.0, diffusivity, 0.0).unwrap();
    let mut pulse = vec![0.0; cells];
    pulse[0] = 1.0;
    let fft = transport.evolve(&pulse, 1e-4).unwrap();
    assert!(fft.iter().any(|v| *v < 0.0));
    let (forward, backward) = sg_rates(diffusivity, spacing, &[0.0; 16]);
    assert!(
        implicit_step(&forward, &backward, 1e-4, &pulse)
            .iter()
            .all(|v| *v >= 0.0)
    );
}

#[test]
fn sg_converges_at_second_order_on_a_tilted_washboard() {
    // U = 2 cos x − x/2, D = 1, L = 2π, mean c = 1. Quadrature flux:
    const EXACT: f64 = 0.117_982_100_460_802_72;
    let expected = [1.961e-3, 4.916e-4, 1.230e-4, 3.075e-5, 7.688e-6];
    let mut previous: Option<f64> = None;
    for (index, cells) in [16usize, 32, 64, 128, 256].into_iter().enumerate() {
        let spacing = TAU / cells as f64;
        let wells: Vec<f64> = (0..cells)
            .map(|j| 2.0 * (spacing * j as f64).cos())
            .collect();
        let jumps: Vec<f64> = (0..cells)
            .map(|j| wells[(j + 1) % cells] - wells[j] - 0.5 * spacing)
            .collect();
        // Steady state in closed form: w_j = c_j e^{ψ_j} drops by
        // Φ (h/D) e^{ψ_j}/B(s_j) across face j, and w_N = w_0 e^{ψ_N}.
        let mut potential = vec![0.0; cells + 1];
        for j in 0..cells {
            potential[j + 1] = potential[j] + jumps[j];
        }
        let drops: Vec<f64> = (0..cells)
            .map(|j| spacing * potential[j].exp() / bernoulli(jumps[j]).unwrap())
            .collect();
        let mut w = drops.iter().sum::<f64>() / (1.0 - potential[cells].exp());
        let mut field = Vec::with_capacity(cells);
        for j in 0..cells {
            field.push(w * (-potential[j]).exp());
            w -= drops[j];
        }
        let mean = field.iter().sum::<f64>() / cells as f64;
        field.iter_mut().for_each(|c| *c /= mean);
        let fluxes: Vec<f64> = (0..cells)
            .map(|j| {
                scharfetter_gummel_flux(1.0, spacing, field[j], field[(j + 1) % cells], jumps[j])
                    .unwrap()
            })
            .collect();
        let spread = fluxes.iter().fold(f64::NEG_INFINITY, |m, f| m.max(*f))
            - fluxes.iter().fold(f64::INFINITY, |m, f| m.min(*f));
        // Measured: spread at most 1.6e-13.
        assert!(spread <= 1e-12, "{cells}: {spread:e}");
        let error = (fluxes.iter().sum::<f64>() / cells as f64 - EXACT).abs();
        assert!(
            (error / expected[index] - 1.0).abs() < 1e-3,
            "{cells}: {error:e}"
        );
        if let Some(previous) = previous {
            assert!(
                (previous / error - 4.0).abs() < 0.1,
                "{cells}: {}",
                previous / error
            );
        }
        previous = Some(error);
    }
}

struct Equilibrium {
    psi: Vec<f64>,
    plus: Vec<f64>,
    minus: Vec<f64>,
    iterations: usize,
    multiplier: f64,
}

/// c± = e^{∓ψ}/mean(e^{∓ψ}): Boltzmann with unit mean inventory.
fn boltzmann(psi: &[f64], sign: f64) -> Vec<f64> {
    let weights: Vec<f64> = psi.iter().map(|p| (sign * p).exp()).collect();
    let mean = weights.iter().sum::<f64>() / psi.len() as f64;
    weights.iter().map(|w| w / mean).collect()
}

/// Gaussian elimination with partial pivoting.
fn solve(mut matrix: Vec<Vec<f64>>, mut rhs: Vec<f64>) -> Option<Vec<f64>> {
    let n = rhs.len();
    for k in 0..n {
        let pivot = (k..n).max_by(|&a, &b| matrix[a][k].abs().total_cmp(&matrix[b][k].abs()))?;
        if matrix[pivot][k] == 0.0 {
            return None;
        }
        matrix.swap(k, pivot);
        rhs.swap(k, pivot);
        let row = matrix[k].clone();
        for r in k + 1..n {
            let factor = matrix[r][k] / row[k];
            for c in k..n {
                matrix[r][c] -= factor * row[c];
            }
            rhs[r] -= factor * rhs[k];
        }
    }
    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let known: f64 = (i + 1..n).map(|c| matrix[i][c] * x[c]).sum();
        x[i] = (rhs[i] - known) / matrix[i][i];
    }
    Some(x)
}

/// Discrete Poisson–Boltzmann ring on [0, 1): −2λ² Δ_h ψ = c+ − c− + ρ.
///
/// Undamped Newton on the bordered system [J 1; 1ᵀ 0], gauge Σψ = 0. The
/// multiplier is the compatibility residual. The step tolerance is relative
/// to max|ψ|: an absolute 1e-14 is below the rounding floor at |ψ| ≈ 29.
fn poisson_boltzmann(debye: f64, charge: &[f64]) -> Option<Equilibrium> {
    let n = charge.len();
    let h = 1.0 / n as f64;
    let stiffness = 2.0 * debye * debye / (h * h);
    let mut psi = vec![0.0; n];
    for iterations in 1..=50 {
        let (plus, minus) = (boltzmann(&psi, -1.0), boltzmann(&psi, 1.0));
        let mut matrix = vec![vec![0.0; n + 1]; n + 1];
        let mut rhs = vec![0.0; n + 1];
        for j in 0..n {
            let (before, after) = ((j + n - 1) % n, (j + 1) % n);
            let laplacian = psi[after] - 2.0 * psi[j] + psi[before];
            rhs[j] = stiffness * laplacian + plus[j] - minus[j] + charge[j];
            for k in 0..n {
                matrix[j][k] = -(plus[j] * plus[k] + minus[j] * minus[k]) / n as f64;
            }
            matrix[j][j] += 2.0 * stiffness + plus[j] + minus[j];
            matrix[j][before] -= stiffness;
            matrix[j][after] -= stiffness;
            matrix[j][n] = 1.0;
            matrix[n][j] = 1.0;
        }
        rhs[n] = -psi.iter().sum::<f64>();
        let step = solve(matrix, rhs)?;
        psi.iter_mut().zip(&step).for_each(|(p, d)| *p += d);
        if !psi.iter().all(|p| p.is_finite()) {
            return None;
        }
        if max_abs(&step[..n]) <= 1e-14 * max_abs(&psi).max(1.0) {
            return Some(Equilibrium {
                plus: boltzmann(&psi, -1.0),
                minus: boltzmann(&psi, 1.0),
                psi,
                iterations,
                multiplier: step[n],
            });
        }
    }
    None
}

#[test]
fn poisson_boltzmann_ring_matches_debye_huckel_and_zeroes_sg_fluxes() {
    let (cells, debye) = (64usize, 0.05);
    let h = 1.0 / cells as f64;
    let wave = 4.0 * (cells * cells) as f64 * (PI / cells as f64).sin().powi(2);
    let factor = 1.0 / (2.0 * (1.0 + debye * debye * wave));
    assert!((factor - 0.455_117_745_352_577_9).abs() < 1e-15);
    for (amplitude, gap_range) in [
        (1e-3, (0.0204, 0.0206)),
        (1e-2, (0.0204, 0.0206)),
        (1e-1, (0.0204, 0.0206)),
        (1.0, (0.0213, 0.0214)),
        // Strong charge: min c ≈ 4.5e-25; undamped Newton still converges.
        (10.0, (0.0, f64::INFINITY)),
    ] {
        let charge: Vec<f64> = (0..cells)
            .map(|j| -amplitude * (TAU * j as f64 * h).cos())
            .collect();
        let state = poisson_boltzmann(debye, &charge).unwrap();
        // Measured: 3, 3, 4, 5, 7 iterations; multipliers below 2.4e-16.
        assert!(state.iterations <= 8, "{amplitude}: {}", state.iterations);
        assert!(state.multiplier.abs() <= 1e-12);
        // Debye–Hückel: ψ_DH = ρ/(2(1 + λ² k_h²)). The relative gap is
        // 0.0205 A² for A ≤ 0.1 and 0.0213 at A = 1.
        let linear: Vec<f64> = charge.iter().map(|rho| rho * factor).collect();
        let difference: Vec<f64> = state.psi.iter().zip(&linear).map(|(p, l)| p - l).collect();
        let gap = max_abs(&difference) / max_abs(&linear) / (amplitude * amplitude);
        assert!(
            gap_range.0 <= gap && gap <= gap_range.1,
            "{amplitude}: {gap}"
        );
        // Both SG fluxes vanish at the equilibrium, relative to the gross flux.
        let mut worst = 0.0f64;
        for j in 0..cells {
            let next = (j + 1) % cells;
            let s = state.psi[next] - state.psi[j];
            for (field, jump) in [(&state.plus, s), (&state.minus, -s)] {
                let flux = scharfetter_gummel_flux(1.0, h, field[j], field[next], jump).unwrap();
                let gross = (bernoulli(jump).unwrap() * field[j]
                    + bernoulli(-jump).unwrap() * field[next])
                    / h;
                worst = worst.max(flux.abs() / gross);
            }
        }
        // Measured: 2.3e-16.
        assert!(worst <= 1e-12, "{amplitude}: {worst:e}");
    }
}

proptest! {
    #[test]
    fn random_salts_are_neutral_and_split_the_current(
        z_plus in 1i32..=4,
        z_minus in -4i32..=-1,
        d_plus in -12.0f64..-6.0,
        d_minus in -12.0f64..-6.0,
        amounts in proptest::collection::vec(0.0f64..1e3, 1..32),
    ) {
        let (d_plus, d_minus) = (10f64.powf(d_plus), 10f64.powf(d_minus));
        let salt = BinarySalt::new(z_plus, z_minus, d_plus, d_minus).unwrap();
        let (nu_plus, nu_minus) = salt.stoichiometry();
        prop_assert_eq!(
            i64::from(z_plus) * i64::from(nu_plus) + i64::from(z_minus) * i64::from(nu_minus),
            0
        );
        prop_assert!((1..=4).all(|k| k == 1 || nu_plus % k != 0 || nu_minus % k != 0));
        let sum = salt.transference_plus() + salt.transference_minus();
        prop_assert!((sum - 1.0).abs() <= 1e-15);
        // D_s is a weighted harmonic mean of D+ and D−.
        let d_s = salt.salt_diffusivity();
        prop_assert!(d_plus.min(d_minus) * (1.0 - 1e-15) <= d_s);
        prop_assert!(d_s <= d_plus.max(d_minus) * (1.0 + 1e-15));
        let (cations, anions) = salt.species_amounts(&amounts).unwrap();
        let total = f64::from(nu_plus + nu_minus);
        for ((n, cation), anion) in amounts.iter().zip(&cations).zip(&anions) {
            prop_assert!((cation + anion - total * n).abs() <= 1e-15 * total * n);
        }
        let ions: f64 = cations.iter().chain(&anions).sum();
        let salt_total: f64 = amounts.iter().sum();
        prop_assert!((ions - total * salt_total).abs() <= 1e-14 * total * salt_total.max(1e-300));
    }
}

// ---------------------------------------------------------------------------
// Range contract against a num-bigint oracle.

/// Bits kept by the oracle; its relative error is below 2^-300.
const PRECISION: u64 = 320;

/// ±magnitude·2^exponent: an oracle value.
#[derive(Clone, Debug)]
struct Big {
    negative: bool,
    magnitude: BigUint,
    exponent: i64,
}

impl Big {
    /// 2^k.
    fn power(k: i64) -> Self {
        Self {
            negative: false,
            magnitude: BigUint::from(1_u8),
            exponent: k,
        }
    }

    /// The exact value of a finite word.
    fn word(x: f64) -> Self {
        assert!(x.is_finite());
        let bits = x.abs().to_bits();
        let field = (bits >> 52) as i64;
        let fraction = bits & ((1 << 52) - 1);
        let (significand, exponent) = if field == 0 {
            (fraction, -1074)
        } else {
            (fraction | 1 << 52, field - 1075)
        };
        Self {
            negative: x < 0.0 && significand != 0,
            magnitude: BigUint::from(significand),
            exponent,
        }
    }

    fn is_zero(&self) -> bool {
        self.magnitude == BigUint::ZERO
    }

    /// Position of the leading bit: |self| in [2^(top-1), 2^top).
    fn top(&self) -> i64 {
        self.magnitude.bits() as i64 + self.exponent
    }

    /// ⌊log2 |self|⌋ of a nonzero value.
    fn log2_floor(&self) -> i64 {
        self.top() - 1
    }

    fn trimmed(mut self) -> Self {
        let bits = self.magnitude.bits();
        if bits > PRECISION {
            let drop = bits - PRECISION;
            self.magnitude >>= drop as usize;
            self.exponent += drop as i64;
        }
        if self.is_zero() {
            self.negative = false;
        }
        self
    }

    fn neg(&self) -> Self {
        let mut value = self.clone();
        value.negative = !value.negative && !value.is_zero();
        value
    }

    fn abs(&self) -> Self {
        let mut value = self.clone();
        value.negative = false;
        value
    }

    fn mul(&self, other: &Self) -> Self {
        Self {
            negative: self.negative != other.negative,
            magnitude: &self.magnitude * &other.magnitude,
            exponent: self.exponent + other.exponent,
        }
        .trimmed()
    }

    fn div(&self, other: &Self) -> Self {
        assert!(!other.is_zero());
        let shift = (PRECISION + other.magnitude.bits() + 2).saturating_sub(self.magnitude.bits());
        Self {
            negative: self.negative != other.negative,
            magnitude: (&self.magnitude << shift as usize) / &other.magnitude,
            exponent: self.exponent - other.exponent - shift as i64,
        }
        .trimmed()
    }

    fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        // A term more than PRECISION + 64 bits below the other is dropped.
        if self.top() > other.top() + PRECISION as i64 + 64 {
            return self.clone();
        }
        if other.top() > self.top() + PRECISION as i64 + 64 {
            return other.clone();
        }
        let exponent = self.exponent.min(other.exponent);
        let a = &self.magnitude << (self.exponent - exponent) as usize;
        let b = &other.magnitude << (other.exponent - exponent) as usize;
        let (negative, magnitude) = match (self.negative == other.negative, a >= b) {
            (true, _) => (self.negative, a + b),
            (false, true) => (self.negative, a - b),
            (false, false) => (other.negative, b - a),
        };
        Self {
            negative,
            magnitude,
            exponent,
        }
        .trimmed()
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn product(words: &[f64]) -> Self {
        words
            .iter()
            .fold(Big::power(0), |acc, &word| acc.mul(&Big::word(word)))
    }

    /// ⌊|self|·2^bits⌋ as an integer.
    fn fixed(&self, bits: i64) -> BigUint {
        let shift = self.exponent + bits;
        if shift >= 0 {
            &self.magnitude << shift as usize
        } else {
            &self.magnitude >> (-shift) as usize
        }
    }

    fn less_than(&self, other: &Self) -> bool {
        let difference = other.sub(self);
        !difference.is_zero() && !difference.negative
    }
}

/// Fixed-point bits of the exponential oracle.
const FIXED: i64 = PRECISION as i64 + 64;

/// ⌊ln 2·2^FIXED⌋ − ε from ln 2 = Σ 1/(k 2^k); the error is below FIXED units.
fn ln2_fixed() -> BigUint {
    static LN2: std::sync::OnceLock<BigUint> = std::sync::OnceLock::new();
    LN2.get_or_init(|| {
        let one = BigUint::from(1_u8) << FIXED as usize;
        (1..=FIXED as u64 + 8).fold(BigUint::ZERO, |sum, k| {
            sum + (&one >> k as usize) / BigUint::from(k)
        })
    })
    .clone()
}

/// e^{-t} for t ≥ 0. Above 2^20 it is a stand-in far below every finite
/// product (2^-2^40), as in the library.
fn exp_neg(t: &Big) -> Big {
    assert!(!t.negative);
    if t.is_zero() {
        return Big::power(0);
    }
    if t.log2_floor() >= 20 {
        return Big::power(-(1 << 40));
    }
    if t.log2_floor() < -64 {
        // 1 − t + t²/2, relative error below 2^-190.
        return Big::power(0).sub(t).add(&t.mul(t).mul(&Big::power(-1)));
    }
    // t = n ln 2 + r with 0 ≤ r < ln 2; e^{-t} = 2^-n/e^r.
    let t_fixed = t.fixed(FIXED);
    let ln2 = ln2_fixed();
    let n = &t_fixed / &ln2;
    let r = &t_fixed - &n * &ln2;
    let one = BigUint::from(1_u8) << FIXED as usize;
    let (mut term, mut sum, mut k) = (one.clone(), one.clone(), 1_u32);
    while term != BigUint::ZERO {
        term = ((&term * &r) >> FIXED as usize) / BigUint::from(k);
        sum += &term;
        k += 1;
    }
    let n = i64::try_from(n.to_u64_digits().first().copied().unwrap_or(0)).unwrap();
    Big {
        negative: false,
        magnitude: (BigUint::from(1_u8) << (2 * FIXED) as usize) / sum,
        exponent: -FIXED - n,
    }
    .trimmed()
}

/// B(s) = s/(e^s − 1) to about 2^-300.
fn bernoulli_exact(s: f64) -> Big {
    if s == 0.0 {
        return Big::power(0);
    }
    let x = Big::word(s);
    if s.abs() < 2f64.powi(-40) {
        // 1 − s/2 + s²/12; the next term s⁴/720 is below 2^-169.
        return Big::power(0)
            .sub(&x.mul(&Big::power(-1)))
            .add(&x.mul(&x).div(&Big::word(12.0)));
    }
    let t = x.abs();
    let decay = exp_neg(&t);
    let denominator = Big::power(0).sub(&decay);
    if s > 0.0 {
        t.mul(&decay).div(&denominator)
    } else {
        t.div(&denominator)
    }
}

/// Overflow threshold MAX + ulp(MAX)/2 = 2^1024 − 2^970.
fn overflow_threshold() -> Big {
    Big::power(1024).sub(&Big::power(970))
}

/// One ulp of a nonzero value X: 2^(max(⌊log2|X|⌋, −1022) − 52).
fn ulp(x: &Big) -> Big {
    Big::power(x.log2_floor().max(-1022) - 52)
}

/// Checks `result` against the oracle value `exact`.
///
/// A value must be finite with |result − exact| ≤ `bound`. `band` is the
/// uncertainty of the computed value: zero passes only if |exact| ≤ band,
/// and a `Nonfinite` refusal passes only if |exact| ± band reaches the
/// overflow threshold or 2^-1075. The refusal is required when the whole
/// band is out of range. An exact zero must give a value.
fn verdict(
    result: Result<f64, ElectrolyteError>,
    exact: &Big,
    bound: &Big,
    band: &Big,
) -> Result<(), String> {
    let magnitude = exact.abs();
    let (low, high) = (magnitude.sub(band), magnitude.add(band));
    let limit = overflow_threshold();
    let tie = Big::power(-1075);
    let must_refuse = !exact.is_zero() && (limit.less_than(&low) || !tie.less_than(&high));
    let may_refuse = !exact.is_zero() && (!high.less_than(&limit) || !tie.less_than(&low));
    match result {
        Err(ElectrolyteError::Nonfinite) if may_refuse => Ok(()),
        _ if must_refuse => Err(format!("expected a refusal, got {result:?}")),
        Ok(value) if value.is_finite() => {
            let error = Big::word(value).sub(exact).abs();
            if bound.less_than(&error) {
                return Err(format!("{value:e} is off by {error:?} (bound {bound:?})"));
            }
            if value == 0.0 && band.less_than(&magnitude) {
                return Err("a representable nonzero value read as zero".into());
            }
            Ok(())
        }
        other => Err(format!("refused a representable value: {other:?}")),
    }
}

/// [`verdict`] for a value exact up to the oracle: within `ulps` ulps, and
/// refused exactly when the exact value overflows or rounds to zero.
fn within_ulps(
    result: Result<f64, ElectrolyteError>,
    exact: &Big,
    ulps: f64,
) -> Result<(), String> {
    if exact.is_zero() {
        return verdict(result, exact, &Big::power(-1075), &Big::power(-1075));
    }
    let band = exact.abs().mul(&Big::power(-200));
    verdict(result, exact, &ulp(exact).mul(&Big::word(ulps)), &band)
}

/// κ = F² Σ z² ν D c/(R T), exact over the input words.
fn conductivity_exact(salt: &BinarySalt, concentration: f64, temperature: f64) -> Big {
    let (z_plus, z_minus) = salt.valences();
    let (nu_plus, nu_minus) = salt.stoichiometry();
    let (d_plus, d_minus) = salt.diffusivities();
    let term = |z: i32, nu: u32, d: f64| Big::product(&[f64::from(z * z) * f64::from(nu), d]);
    let weight = term(z_plus, nu_plus, d_plus).add(&term(z_minus, nu_minus, d_minus));
    Big::product(&[FARADAY, FARADAY, concentration])
        .mul(&weight)
        .div(&Big::product(&[GAS_CONSTANT, temperature]))
}

/// (T_L, T_R) = (D/h) B(±Δψ) c of the SG flux F = T_L − T_R.
fn sg_terms(d: f64, h: f64, left: f64, right: f64, jump: f64) -> (Big, Big) {
    let rate = Big::word(d).div(&Big::word(h));
    (
        rate.mul(&bernoulli_exact(jump)).mul(&Big::word(left)),
        rate.mul(&bernoulli_exact(-jump)).mul(&Big::word(right)),
    )
}

/// SG flux check: 8u of the gross flux |T_L| + |T_R|, plus half a
/// subnormal unit.
fn check_sg(d: f64, h: f64, left: f64, right: f64, jump: f64) -> Result<(), String> {
    let (forward, backward) = sg_terms(d, h, left, right, jump);
    let gross = forward.abs().add(&backward.abs());
    let bound = gross.mul(&Big::power(-50)).add(&Big::power(-1075));
    verdict(
        scharfetter_gummel_flux(d, h, left, right, jump),
        &forward.sub(&backward),
        &bound,
        &bound,
    )
    .map_err(|error| format!("sg({d:e}, {h:e}, {left:e}, {right:e}, {jump:e}): {error}"))
}

/// Salt checks: κ to one ulp, D_s to one ulp (4 for the ambipolar 1:1
/// word), t± to 3 ulps, and a refused salt only where t± rounds to zero.
fn check_salt(
    z: (i32, i32),
    d: (f64, f64),
    concentration: f64,
    temperature: f64,
) -> Result<(), String> {
    let tag = |error: String| format!("{z:?} {d:?} c={concentration:e} T={temperature:e}: {error}");
    let (zp, za) = (f64::from(z.0), f64::from(-z.1));
    let (plus, minus) = (Big::product(&[zp, d.0]), Big::product(&[za, d.1]));
    let gap = plus.add(&minus);
    let (t_plus, t_minus) = (plus.div(&gap), minus.div(&gap));
    let salt = match BinarySalt::new(z.0, z.1, d.0, d.1) {
        Ok(salt) => salt,
        Err(ElectrolyteError::Nonfinite) => {
            // Γ overflows, or t± is at most 2^-1074 (then t± rounds to zero).
            let small = Big::power(-1074);
            let refused = !gap.less_than(&overflow_threshold())
                || t_plus.less_than(&small)
                || t_minus.less_than(&small)
                || !small.less_than(&t_plus)
                || !small.less_than(&t_minus);
            return if refused {
                Ok(())
            } else {
                Err(tag("salt refused".into()))
            };
        }
        Err(error) => return Err(tag(format!("salt: {error}"))),
    };
    within_ulps(Ok(salt.transference_plus()), &t_plus, 3.0)
        .map_err(|error| tag(format!("t+: {error}")))?;
    within_ulps(Ok(salt.transference_minus()), &t_minus, 3.0)
        .map_err(|error| tag(format!("t-: {error}")))?;
    let diffusivity = Big::product(&[d.0, d.1, zp + za]).div(&gap);
    let ulps = if z == (1, -1) { 4.0 } else { 1.0 };
    within_ulps(Ok(salt.salt_diffusivity()), &diffusivity, ulps)
        .map_err(|error| tag(format!("D_s: {error}")))?;
    let exact = conductivity_exact(&salt, concentration, temperature);
    within_ulps(salt.conductivity(concentration, temperature), &exact, 1.0)
        .map_err(|error| tag(format!("κ: {error}")))
}

#[test]
fn reviewer_cases_keep_representable_results() {
    // R T = 8.3e308 overflows; κ = F² Σ z² ν D c/(R T) ≈ 6.718e-301 does not.
    let salt = BinarySalt::new(1, -1, 0.02, 0.04).unwrap();
    let kappa = salt.conductivity(1.0, 1e308).unwrap();
    assert!((kappa / 6.718e-301 - 1.0).abs() < 1e-3, "{kappa:e}");
    within_ulps(Ok(kappa), &conductivity_exact(&salt, 1.0, 1e308), 1.0).unwrap();
    // B(800) underflows on its own; c_L B(800) ≈ 2.9343e-45 does not.
    let flux = scharfetter_gummel_flux(1.0, 1.0, 1e300, 0.0, 800.0).unwrap();
    assert!((flux / 2.9343e-45 - 1.0).abs() < 1e-4, "{flux:e}");
    check_sg(1.0, 1.0, 1e300, 0.0, 800.0).unwrap();
    // Mirror jump: B(−800) = 800 carries c_R; F = −(D/h) 800 c_R.
    let mirror = scharfetter_gummel_flux(1.0, 1.0, 0.0, 1e300, -800.0).unwrap();
    assert_eq!(mirror, -flux);
    // D/h overflows; the flux (D/h)(c_L − c_R) does not.
    let flux = scharfetter_gummel_flux(1e300, 1e-10, 1e-300, 0.0, 0.0).unwrap();
    assert!((flux / 1e10 - 1.0).abs() < 1e-15, "{flux:e}");
    check_sg(1e300, 1e-10, 1e-300, 0.0, 0.0).unwrap();
    // A flux below 2^-1075 is refused, not read as zero.
    assert_eq!(
        scharfetter_gummel_flux(1.0, 1.0, 1.0, 0.0, 800.0),
        Err(ElectrolyteError::Nonfinite)
    );
    // D = 0 is an exact zero at every jump.
    assert_eq!(scharfetter_gummel_flux(0.0, 1.0, 1.0, 2.0, 800.0), Ok(0.0));
    // t+ = D+/(D+ + D−) ≈ 1.2e-324 rounds to zero: the salt is refused.
    assert_eq!(
        BinarySalt::new(1, -1, f64::from_bits(1), 4.0),
        Err(ElectrolyteError::Nonfinite)
    );
    let skewed = BinarySalt::new(1, -1, f64::from_bits(1), 0.5).unwrap();
    assert_eq!(skewed.transference_plus(), f64::from_bits(2));

    // A small addend decides which side of a subnormal midpoint is rounded.
    let least = f64::from_bits(1);
    let small = 2f64.powi(-120);
    assert_eq!(
        scharfetter_gummel_flux(least, 2.0, 1.0, -small, 0.0),
        Ok(least)
    );
    assert_eq!(
        scharfetter_gummel_flux(least, 2.0, 1.0, small, 0.0),
        Err(ElectrolyteError::Nonfinite)
    );
    assert_eq!(
        scharfetter_gummel_flux(f64::from_bits(3), 2.0, 1.0, -small, 0.0),
        Ok(f64::from_bits(2))
    );
    assert_eq!(
        scharfetter_gummel_flux(f64::from_bits(3), 2.0, 1.0, small, 0.0),
        Ok(least)
    );
    // The second term is over a thousand binary orders below the midpoint.
    assert_eq!(
        scharfetter_gummel_flux(least, 2.0, 1.0, -2f64.powi(-10), 1024.0),
        Ok(least)
    );
    assert_eq!(
        scharfetter_gummel_flux(least, 2.0, 1.0, 2f64.powi(-10), 1024.0),
        Err(ElectrolyteError::Nonfinite)
    );
    // Rounded ordinary terms overflow on subtraction, but the exact flux
    // rounds to the largest finite word.
    let concentration = f64::from_bits(0x7fe6_db6d_b6db_6db6);
    assert_eq!(
        scharfetter_gummel_flux(2.1, 3.0, concentration, -concentration, 0.0),
        Ok(f64::MAX)
    );
    // Rounding each quotient/product before the sum can cross the midpoint.
    assert_eq!(
        scharfetter_gummel_flux(least, 2.156, 1.078, -small, 0.0),
        Ok(least)
    );
    assert_eq!(
        scharfetter_gummel_flux(least, 2.156, 1.078, -1.078 / 1024.0, 1024.0),
        Ok(least)
    );
}

#[test]
fn tiny_nonzero_jump_boundary_classification() {
    let jump = 2f64.powi(-54);
    let observed = (
        scharfetter_gummel_flux(2f64.powi(1023), 1.0, 1.5, -0.5 + 2f64.powi(-53), jump),
        scharfetter_gummel_flux(f64::from_bits(1), 4.0, 1.5, -0.5, jump),
    );
    assert_eq!(observed, (Ok(f64::MAX), Err(ElectrolyteError::Nonfinite)));
}

#[test]
fn cancellation_cannot_hide_an_overflowing_sg_flux() {
    assert_eq!(
        scharfetter_gummel_flux(
            2f64.powi(1000),
            2f64.powi(-100),
            1.0 - 2f64.powi(-53),
            1.0 - 2f64.powi(-52),
            2f64.powi(-52),
        ),
        Err(ElectrolyteError::Nonfinite)
    );
}

#[test]
fn loop_current_retains_a_small_conductivity_contribution_at_underflow() {
    let salt = BinarySalt::new(
        1,
        -1,
        GAS_CONSTANT * 2f64.powi(-500),
        GAS_CONSTANT * 2f64.powi(-700),
    )
    .unwrap();
    assert_eq!(
        salt.loop_current(
            &[1.0; 3],
            15.0 * 2f64.powi(-51),
            FARADAY * 2f64.powi(524),
            5.0 * FARADAY,
        ),
        Ok(f64::from_bits(1))
    );
}

#[test]
fn nonuniform_loop_current_certifies_the_underflow_side() {
    let diffusivity = GAS_CONSTANT * 2f64.powi(-500);
    let salt = BinarySalt::new(1, -1, diffusivity, diffusivity).unwrap();
    assert_eq!(
        salt.loop_current(
            &[1.0, 3.0, 1.0, 3.0],
            f64::from_bits(0x3cda_5ddf_b803_8490),
            FARADAY * 2f64.powi(524),
            3.0 * FARADAY,
        ),
        Ok(f64::from_bits(1))
    );
}

#[test]
fn face_gradient_keeps_exact_cancellation_before_rounding() {
    let salt = BinarySalt::new(1, -1, 2.0, 1.0).unwrap();
    let gradients = salt
        .potential_gradient_faces(&[1.0, 2.0, 1.0], -FARADAY, 1.0, 1e-300)
        .unwrap();
    assert_eq!(gradients[0], 0.0);
    assert!(gradients[1].is_finite() && gradients[1] > 0.0);
    assert!(gradients[2].is_finite() && gradients[2] > 0.0);
}

#[test]
fn face_conductivity_accepts_the_least_subnormal() {
    let diffusivity = 2f64.powi(-1000);
    let salt = BinarySalt::new(1, -1, diffusivity, diffusivity).unwrap();
    let concentration = 9.211_419_660_891_869;
    assert_eq!(
        salt.loop_resistance(
            &[1.0, concentration, 1.0, concentration],
            f64::from_bits(1),
            3.128_574_525_397_672e32,
        ),
        Ok(8.0)
    );
}

#[test]
fn conductivity_keeps_the_smaller_diffusivity_at_underflow() {
    let salt = BinarySalt::new(
        1,
        -1,
        9.155_111_805_551_108e-153,
        2.963_445_203_043_732_7e-169,
    )
    .unwrap();
    assert_eq!(
        salt.conductivity(2f64.powi(-600), 1.0),
        Ok(f64::from_bits(1))
    );
}

#[test]
fn non_one_to_one_salt_rounds_the_exact_subnormal_diffusivity() {
    let least = f64::from_bits(1);
    let salt = BinarySalt::new(1, -2, least, 0.5).unwrap();
    assert_eq!(salt.salt_diffusivity().to_bits(), least.to_bits());
}

#[test]
fn normal_resistance_word_does_not_decide_emf_or_current_underflow() {
    let salt = BinarySalt::new(1, -1, GAS_CONSTANT, GAS_CONSTANT * 2f64.powi(-54)).unwrap();
    let field = [1.0; 4];
    let least = f64::from_bits(1);
    let next_temperature = f64::from_bits(FARADAY.to_bits() + 1);
    assert_eq!(
        salt.loop_resistance(&field, FARADAY / 8.0, next_temperature),
        Ok(0.5)
    );
    assert_eq!(
        salt.loop_emf(&field, least, FARADAY / 8.0, next_temperature),
        Ok(least)
    );
    let smaller_anion =
        BinarySalt::new(1, -1, GAS_CONSTANT, GAS_CONSTANT * 2f64.powi(-55)).unwrap();
    assert_eq!(
        smaller_anion.loop_resistance(&field, FARADAY / 2.0, FARADAY),
        Ok(2.0)
    );
    assert_eq!(
        smaller_anion.loop_current(&field, least, FARADAY / 2.0, FARADAY),
        Ok(least)
    );
}

#[test]
fn nonuniform_boundary_refuses_when_the_face_budget_is_exhausted() {
    let salt = BinarySalt::new(1, -1, 1.0, 1.0).unwrap();
    let field: Vec<f64> = (0..65)
        .map(|j| if j % 2 == 0 { 1.0 } else { 2.0 })
        .collect();
    assert_eq!(
        salt.loop_emf(&field, f64::from_bits(1), 1e5, 300.0),
        Err(ElectrolyteError::Indeterminate)
    );
}

#[test]
fn emf_uses_the_certified_resistance_word() {
    let salt = BinarySalt::new(1, -1, 1e-9, 1e-9).unwrap();
    let field = [1.0, 2.452_410_941_814_469_5, 1.0, 2.452_410_941_814_469_5];
    let spacing = 6.364_970_733_588_061e305;
    assert_eq!(
        salt.loop_resistance(&field, spacing, 256.0),
        Err(ElectrolyteError::Nonfinite)
    );
    assert_eq!(
        salt.loop_emf(&field, 1.0, spacing, 256.0),
        Err(ElectrolyteError::Nonfinite)
    );
}

#[test]
fn loop_readouts_keep_representable_results() {
    let salt = BinarySalt::new(2, -1, 0.0079, 0.0203).unwrap();
    let field = profile(8);
    let spacing = TAU / 8.0;
    let resistance = salt.loop_resistance(&field, spacing, ROOM).unwrap();
    // T = 2^1000 ROOM: R T overflows alone; R' = Σ h/κ_j scales by 2^1000
    // and the EMF of a current 2^-1000 I scales back.
    let hot = ROOM * 2f64.powi(1000);
    let scaled = salt.loop_resistance(&field, spacing, hot).unwrap();
    assert_eq!(scaled, resistance * 2f64.powi(1000));
    let emf = salt.loop_emf(&field, 1.0, spacing, ROOM).unwrap();
    assert_eq!(
        salt.loop_emf(&field, 2f64.powi(-1000), spacing, hot)
            .unwrap(),
        emf
    );
    // R' overflows (refused); I = 𝓔/R' is still representable.
    let huge = 2f64.powi(1020);
    assert_eq!(
        salt.loop_resistance(&field, huge, hot),
        Err(ElectrolyteError::Nonfinite)
    );
    let current = salt.loop_current(&field, 1e300, huge, hot).unwrap();
    let expected = 1e300 / (resistance * 2f64.powi(1000)) / huge * spacing;
    assert!(
        (current / expected - 1.0).abs() < 1e-14,
        "{current:e} {expected:e}"
    );
    // Zero current or EMF is an exact zero even when R' overflows.
    assert_eq!(salt.loop_emf(&field, 0.0, huge, hot), Ok(0.0));
    assert_eq!(salt.loop_current(&field, 0.0, huge, hot), Ok(0.0));
    // The gradient terms scale together: g(2^a I, T, 2^-a h) = 2^a g(I, T, h).
    let base = salt
        .potential_gradient_faces(&field, 3.0, spacing, ROOM)
        .unwrap();
    let shifted = salt
        .potential_gradient_faces(
            &field,
            3.0 * 2f64.powi(900),
            spacing * 2f64.powi(-900),
            ROOM,
        )
        .unwrap();
    for (a, b) in base.iter().zip(&shifted) {
        assert_eq!(*b, a * 2f64.powi(900));
    }
}

#[test]
fn every_extreme_salt_and_flux_matches_the_oracle() {
    let extremes = [
        f64::from_bits(1),
        1e-310,
        f64::MIN_POSITIVE,
        1e-200,
        1e-9,
        0.02,
        1.0,
        298.15,
        1e200,
        1e308,
        f64::MAX,
    ];
    for z in [(1, -1), (2, -1), (3, -2), (4, -4)] {
        for &d_plus in &extremes {
            for &d_minus in &extremes {
                for &c in &[0.0, 1e-300, 1.0, 1e300] {
                    for &t in &[f64::from_bits(1), 1e-300, 298.15, 1e308] {
                        check_salt(z, (d_plus, d_minus), c, t).unwrap();
                    }
                }
            }
        }
    }
    let jumps = [
        0.0, 1e-300, 1e-9, 0.5, -3.0, 36.8, -36.9, 400.0, 708.5, -745.0, 751.0, 800.0, -1e4, 1e6,
        -1e300,
    ];
    for &d in &[0.0, f64::from_bits(1), 1e-300, 1.0, 1e300] {
        for &h in &[f64::from_bits(1), 1e-300, 1.0, 1e300] {
            for &left in &[0.0, 1e-320, 1.0, -1e300] {
                for &right in &[0.0, 1e-300, 2.5, 1e308] {
                    for &jump in &jumps {
                        check_sg(d, h, left, right, jump).unwrap();
                    }
                }
            }
        }
    }
    for &s in &jumps {
        let exact = bernoulli_exact(s);
        // 2.7u on normal words (module docs), one unit below them.
        let bound = exact.mul(&Big::word(2.7 * UNIT)).add(&Big::power(-1074));
        verdict(bernoulli(s), &exact, &bound, &bound)
            .map_err(|error| format!("B({s:e}): {error}"))
            .unwrap();
    }
}

/// m·2^e for m in [1, 2); rounds once below 2^-1022.
fn word(mantissa: f64, exponent: i32) -> f64 {
    let exponent = exponent.clamp(-1074, 1023);
    let half = exponent / 2;
    mantissa * 2f64.powi(half) * 2f64.powi(exponent - half)
}

#[test]
fn resistance_scaling_crosses_the_certified_rounding_boundary() {
    let salt = BinarySalt::new(2, -1, 0.0079, 0.0203).unwrap();
    let field = [
        9.413_587_235_211_62,
        2.347_295_653_490_321_8,
        1.507_299_048_385_725_6,
    ];
    let base = salt.loop_resistance(&field, 0.5, 256.0).unwrap();
    let shifted = salt
        .loop_resistance(&field, word(1.0, 91), word(1.0, 959))
        .unwrap();
    // Independent 150-digit log-mean evaluation rounds to this boundary word.
    assert_eq!(shifted.to_bits(), 0x7fe9_6259_8486_c9b0);
    let exact = Big::word(base).mul(&Big::power(1043));
    let bound = ulp(&Big::word(base))
        .mul(&Big::power(1043))
        .add(&Big::power(-1075));
    verdict(Ok(shifted), &exact, &bound, &bound).unwrap();
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn compensating_extremes_match_the_oracle(
        m in prop::array::uniform4(1.0..2.0f64),
        e in prop::array::uniform3(-1000..1000i32),
        target in -1110..1060i32,
        z in prop::sample::select(vec![(1, -1), (2, -1), (3, -2), (1, -3)]),
        jump in prop_oneof![-60.0..60.0f64, -800.0..800.0f64, -5e3..5e3f64],
        signs in any::<(bool, bool)>(),
    ) {
        // κ: T brings F² Σ z² ν D c/(R T) near 2^target.
        let (d_plus, d_minus) = (word(m[0], e[0]), word(m[1], e[0] + e[1] / 8));
        let concentration = word(m[2], e[2]);
        let temperature = word(m[3], e[0] + e[2] + 34 - target);
        check_salt(z, (d_plus, d_minus), concentration, temperature)
            .map_err(TestCaseError::fail)?;
        // SG: h brings (D/h) B(Δψ) c near 2^target; D and c cross the range alone.
        let (d, left) = (word(m[0], e[0]), word(m[1], e[1]));
        let right = if signs.0 { -word(m[2], e[2]) } else { word(m[2], e[1]) };
        let decay = if jump > 0.0 { (jump * std::f64::consts::LOG2_E) as i32 } else { 0 };
        let h = word(m[3], e[0] + e[1] - decay - target);
        let left = if signs.1 { 0.0 } else { left };
        check_sg(d, h, left, right, jump).map_err(TestCaseError::fail)?;
    }

    #[test]
    fn loop_readouts_scale_exactly_by_powers_of_two(
        cells in 3usize..9,
        values in prop::collection::vec(0.1..10.0f64, 9),
        k in -1070..1020i32,
        j in -1070..1015i32,
        current in -1e3..1e3f64,
    ) {
        // The exact resistance scales by 2^(k+j); boundary certification can
        // round differently from the ordinary approximation of the base value.
        let salt = BinarySalt::new(2, -1, 0.0079, 0.0203).unwrap();
        let field = &values[..cells];
        let (spacing, temperature) = (0.5, 256.0);
        let base = salt.loop_resistance(field, spacing, temperature).unwrap();
        let (h, t) = (spacing * word(1.0, k), temperature * word(1.0, j));
        let exact = Big::word(base).mul(&Big::power(i64::from(k + j)));
        // One ulp of the base word plus the final rounding.
        let bound = ulp(&Big::word(base))
            .mul(&Big::power(i64::from(k + j)))
            .add(&Big::power(-1075));
        verdict(salt.loop_resistance(field, h, t), &exact, &bound, &bound)
            .map_err(TestCaseError::fail)?;
        // g(I 2^-k, h 2^k, T 2^j) = 2^(j−k) g(I, h, T); I/κ and the diffusion term
        // keep their own exponents until the sum.
        let moved = current * word(1.0, -k / 2) * word(1.0, k / 2 - k);
        if moved.is_normal() || current == 0.0 {
            let gradient = salt.potential_gradient_faces(field, current, spacing, temperature).unwrap();
            let shifted = salt.potential_gradient_faces(field, moved, h, t);
            match shifted {
                Ok(shifted) => {
                    for (a, b) in gradient.iter().zip(&shifted) {
                        let exact = Big::word(*a).mul(&Big::power(i64::from(j - k)));
                        let bound = exact.abs().mul(&Big::word(8.0 * UNIT)).add(&Big::power(-1074));
                        verdict(Ok(*b), &exact, &bound, &bound).map_err(TestCaseError::fail)?;
                    }
                }
                Err(error) => {
                    prop_assert_eq!(error, ElectrolyteError::Nonfinite);
                    let extreme = gradient.iter().map(|g| g.abs()).fold(0.0f64, f64::max);
                    let least = gradient
                        .iter()
                        .map(|g| g.abs())
                        .filter(|g| *g > 0.0)
                        .fold(f64::INFINITY, f64::min);
                    let scale = f64::from(j - k);
                    prop_assert!(
                        extreme.log2() + scale > 1023.0 || least.log2() + scale < -1073.0,
                        "{extreme:e} {least:e} 2^{scale}"
                    );
                }
            }
        }
    }
}

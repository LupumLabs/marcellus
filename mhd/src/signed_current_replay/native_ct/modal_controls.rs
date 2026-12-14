use super::{Shape, evaluate};
use std::{array::from_fn, f64::consts::TAU};

// Unit cell lengths, permeability, density and conductivity. The exchange
// numerators are doubled, while the resistive rate is already in physical units.
const UNIT_CELL: [u8; 3] = [1; 3];

struct PlaneWave<const PERIOD: usize> {
    extents: [usize; 3],
    phase_steps: [usize; 2],
    cosine: [i16; PERIOD],
    quadrature: [i16; PERIOD],
    stiffness: i64,
}

fn assert_plane_wave<const PERIOD: usize>(
    wave: &PlaneWave<PERIOD>,
    guide: [i16; 3],
    quadrature_factor: i64,
    planar_pressure: [i16; PERIOD],
) {
    let [nx, ny, _] = wave.extents;
    let [x_step, y_step] = wave.phase_steps;
    let shape = Shape::new(
        wave.extents,
        wave.extents.into_iter().product::<usize>() as u32,
    )
    .unwrap();
    let sites = shape.site_count();
    let zero = vec![[0; 3]; sites];
    let phase = |site| (x_step * (site % nx) + y_step * (site / nx % ny)) % PERIOD;
    let sample = |values: &[i16; PERIOD], t: usize, shear: bool| {
        let center = values[t];
        if shear {
            [0, 0, center]
        } else {
            // Curl of a z-edge potential. The two face offsets follow from the
            // differences, and the resulting field is exactly divergence-free.
            [
                values[(t + y_step) % PERIOD] - center,
                center - values[(t + x_step) % PERIOD],
                0,
            ]
        }
    };

    for shear in [true, false] {
        let field: Vec<_> = (0..sites)
            .map(|site| sample(&wave.cosine, phase(site), shear))
            .collect();
        for sign in [1, -1] {
            let guide = guide.map(|value| sign * value);
            // The cancelling cell pressure is -c dot b, with
            // c_j = guide_j cos(theta_j/2). The table stores doubled pressure.
            let pressure_at = |t: usize| i16::from(!shear) * sign * planar_pressure[t];
            let load_at = |t: usize| {
                [
                    pressure_at((t + PERIOD - x_step) % PERIOD) - pressure_at(t),
                    pressure_at((t + PERIOD - y_step) % PERIOD) - pressure_at(t),
                    0,
                ]
            };
            let pressure: Vec<_> = (0..sites).map(|site| pressure_at(phase(site))).collect();
            let ideal = evaluate(shape, UNIT_CELL, &field, &zero, &pressure, guide).unwrap();
            let magnetic = evaluate(shape, UNIT_CELL, &zero, &field, &pressure, guide).unwrap();
            let mut compression_residual = [0; 2];
            for (site, &input) in field.iter().enumerate() {
                let t = phase(site);
                let exchange = sample(&wave.quadrature, t, shear)
                    .map(|value| i64::from(sign) * quadrature_factor * i64::from(value));
                assert_eq!(ideal.ideal_rate_numerators[site], exchange, "induction");
                assert_eq!(
                    magnetic.resistive_rate_numerators[site],
                    input.map(|value| -wave.stiffness * i64::from(value)),
                    "resistive decay"
                );

                let pressure_load = load_at(t);
                let lorentz = magnetic.lorentz_numerators[site];
                let projected: [i64; 3] =
                    from_fn(|axis| lorentz[axis] + i64::from(pressure_load[axis]));
                assert_eq!(projected, exchange, "Lorentz with cancelling pressure");
                for (residual, probe_shear) in compression_residual.iter_mut().zip([true, false]) {
                    let probe = sample(&wave.quadrature, t, probe_shear);
                    for axis in 0..3 {
                        *residual += (lorentz[axis] - exchange[axis]) * i64::from(probe[axis]);
                    }
                }
            }
            assert_eq!(
                compression_residual, [0; 2],
                "transverse Lorentz compression"
            );
            assert_eq!(ideal.work.pressure_divergence_work_numerator, 0);
            assert_eq!(ideal.work.pressure_force_work_numerator, 0);
            let viscous_loss = i128::from(wave.stiffness)
                * field
                    .iter()
                    .flatten()
                    .map(|&entry| i128::from(entry).pow(2))
                    .sum::<i128>();
            assert_eq!(ideal.work.viscous_loss_numerator, viscous_loss);
            assert_eq!(ideal.work.viscous_force_work_numerator, -viscous_loss);
            if !shear {
                // The doubled adjoint pressure load is a longitudinal probe.
                // Pressure and Lorentz work use the same half-unit here.
                let probe: Vec<_> = (0..sites).map(|site| load_at(phase(site))).collect();
                let pressure_work = probe
                    .iter()
                    .flatten()
                    .map(|&entry| i128::from(entry).pow(2))
                    .sum::<i128>();
                assert!(pressure_work > 0);
                let work = evaluate(shape, UNIT_CELL, &probe, &field, &pressure, guide)
                    .unwrap()
                    .work;
                assert_eq!(work.pressure_force_work_numerator, pressure_work);
                assert_eq!(work.pressure_divergence_work_numerator, pressure_work);
                assert_eq!(work.lorentz_work_numerator, -pressure_work);
            }
        }
    }
}

#[test]
fn oblique_physical_and_discrete_nulls_differ() {
    // theta = (2 pi/3, pi/3, 0). The physical exchange is
    // (2 guide_x + guide_y) pi/3, and CT exchange is (guide_x + guide_y) sqrt(3)/2.
    // The tables sample 2 cos(t) and -2 sqrt(3) sin(t). The planar curl
    // gives the doubled cancelling pressure (guide_x - 3 guide_y) times 2 cos(t).
    let wave = PlaneWave {
        extents: [6, 6, 3],
        phase_steps: [2, 1],
        cosine: [2, 1, -1, -2, -1, 1],
        quadrature: [0, -3, -3, 0, 3, 3],
        stiffness: 4,
    };
    assert_plane_wave(&wave, [1, -2, 0], -1, wave.cosine.map(|value| 7 * value));
    assert_plane_wave(&wave, [1, -1, 0], 0, wave.cosine.map(|value| 4 * value));
}

#[test]
fn mixed_nyquist_shears_keep_signed_exchange() {
    // theta = (pi, pi/2, 0). The z shear is (-1)^x cos(pi y/2).
    // The CT exchange along the y guide is 1, and the two squared
    // difference symbols are 4 and 2. The planar pressure is -2(cos(t) - sin(t)).
    let wave = PlaneWave {
        extents: [8, 8, 5],
        phase_steps: [2, 1],
        cosine: [1, 0, -1, 0],
        quadrature: [0, -1, 0, 1],
        stiffness: 6,
    };
    let pressure = from_fn(|j| -2 * (wave.cosine[j] + wave.quadrature[j]));
    assert_plane_wave(&wave, [0, 1, 0], 2, pressure);
}

#[test]
fn aligned_even_nyquist_shears_keep_diffusion_with_zero_exchange() {
    let shape = Shape::new([8, 7, 5], 8 * 7 * 5).unwrap();
    let sites = shape.site_count();
    for axis in [1, 2] {
        let field: Vec<_> = (0..sites)
            .map(|site| {
                let mut row = [0; 3];
                row[axis] = [1, -1][site % 2];
                row
            })
            .collect();
        for sign in [1, -1] {
            for transverse in [0, sign] {
                let guide = [sign, transverse, transverse];
                // Twice the pressure that cancels the longitudinal force.
                let pressure: Vec<_> = field
                    .iter()
                    .map(|row| -2 * transverse * row[axis])
                    .collect();
                let tangent = evaluate(shape, UNIT_CELL, &field, &field, &pressure, guide).unwrap();
                assert_eq!(tangent.ideal_rate_numerators, vec![[0; 3]; sites]);
                let viscous_loss = 4 * sites as i128;
                assert_eq!(tangent.work.viscous_loss_numerator, viscous_loss);
                assert_eq!(tangent.work.viscous_force_work_numerator, -viscous_loss);
                for (site, &input) in field.iter().enumerate() {
                    let load = -2 * pressure[site];
                    assert_eq!(tangent.lorentz_numerators[site], [-i64::from(load), 0, 0]);
                    assert_eq!(
                        tangent.resistive_rate_numerators[site],
                        input.map(|value| -4 * i64::from(value))
                    );
                }
                if transverse != 0 {
                    let probe: Vec<_> = pressure.iter().map(|&value| [-2 * value, 0, 0]).collect();
                    let work = evaluate(shape, UNIT_CELL, &probe, &field, &pressure, guide)
                        .unwrap()
                        .work;
                    let pressure_work = 16 * sites as i128;
                    assert_eq!(work.pressure_force_work_numerator, pressure_work);
                    assert_eq!(work.pressure_divergence_work_numerator, pressure_work);
                    assert_eq!(work.lorentz_work_numerator, -pressure_work);
                }
            }
        }
    }
}

fn raw_coefficient(rows: &[[i64; 3]], theta: f64) -> [[f64; 2]; 3] {
    let mut coefficient = [[0.0; 2]; 3];
    for (x, row) in rows.iter().enumerate() {
        let (sin, cos) = (theta * x as f64).sin_cos();
        for (value, [real, imaginary]) in row.iter().zip(&mut coefficient) {
            *real += *value as f64 * cos;
            *imaginary -= *value as f64 * sin;
        }
    }
    coefficient
}

#[test]
fn highest_non_nyquist_bin_keeps_signed_exchange_on_odd_and_even_grids() {
    for nx in [15, 16] {
        let shape = Shape::new([nx, 1, 1], nx as u32).unwrap();
        let theta = TAU * ((nx - 1) / 2) as f64 / nx as f64;
        for axis in [1, 2] {
            // This real transverse impulse has raw DFT coefficient one at
            // every bin. The linear periodic stencil preserves each bin.
            let mut field = vec![[0; 3]; nx];
            field[0][axis] = 1;
            for sign in [1, -1] {
                let tangent =
                    evaluate(shape, UNIT_CELL, &field, &field, &vec![0; nx], [sign, 0, 0]).unwrap();
                let exchange = 2.0 * f64::from(sign) * theta.sin();
                let decay = -4.0 * (theta / 2.0).sin().powi(2);
                for (rows, expected) in [
                    (&tangent.ideal_rate_numerators, [0.0, exchange]),
                    (&tangent.lorentz_numerators, [0.0, exchange]),
                    (&tangent.resistive_rate_numerators, [decay, 0.0]),
                ] {
                    for (component, actual) in raw_coefficient(rows, theta).into_iter().enumerate()
                    {
                        let target = if component == axis {
                            expected
                        } else {
                            [0.0; 2]
                        };
                        for (value, wanted) in actual.into_iter().zip(target) {
                            // No input rounding. The tolerance covers the phase
                            // calculation and at most three nonzero stencil terms.
                            assert!(
                                (value - wanted).abs() < 1e-12,
                                "nx={nx}, guide sign={sign}, input axis={axis}, output axis={component}, expected {target:?}, got {actual:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}

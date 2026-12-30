//! A compact transverse pulse on a periodic 3D CT grid. Compare the same
//! target volume in an Alfven control, uniform Hall medium and Hall inclusion.
//! CSV on stdout. Supply a fresh directory for the three ParaView series.

#![allow(clippy::disallowed_methods)]

#[path = "experiment/ct.rs"]
mod ct;
mod experiment;

use std::{
    io::{self, Write},
    path::Path,
};

use experiment::{Result, Series, output_directory};
use mhd::hall_ct::coupled::{CoupledHallSpec, CoupledHallState};
use num_complex::Complex64;

const ETA: f64 = 1.0 / 128.0;
const DT: f64 = 0.25;
const GUIDE: [f64; 3] = [1.0, 0.0, 0.0];

#[derive(Clone, Copy)]
enum Medium {
    Alfven,
    Uniform,
    Inclusion,
}

impl Medium {
    fn parameters(self) -> (&'static str, f64, f64) {
        match self {
            Self::Alfven => ("alfven", 0.0, 0.0),
            Self::Uniform => ("uniform", 1.5, 1.5),
            Self::Inclusion => ("inclusion", 1.5, 3.0),
        }
    }
}

// Unit cells on a 2n by n by n mesh. The launching plane is x = n.
// Offsets refer to the lower corner until the component is specified.
fn offsets(n: usize, site: usize) -> [f64; 3] {
    let x = site % (2 * n);
    let y = site / (2 * n) % n;
    let z = site / (2 * n * n);
    let n = n as f64;
    [x as f64 - n, y as f64 - n / 2.0, z as f64 - n / 2.0]
}

fn in_target(n: usize, site: usize) -> bool {
    let [x, y, z] = offsets(n, site);
    let half = n as f64 / 2.0;
    // The target center is at (1.5 n + 0.5, n/2, n/2).
    (x - half).powi(2) + (y + 0.5).powi(2) + (z + 0.5).powi(2) <= (3.0 * half / 8.0).powi(2)
}

fn initial(n: usize, medium: Medium) -> Result<CoupledHallState> {
    let (_, outside, inside) = medium.parameters();
    let mut spec = CoupledHallSpec::uniform(
        [2 * n, n, n],
        [1.0; 3],
        GUIDE,
        1.0,
        1.0,
        ETA,
        outside,
        ETA,
        ct::GRID,
    )?;
    let mut potential = Vec::with_capacity(spec.induction.hall_coefficient.len());
    let scale = n as f64 / 16.0;
    for (i, h) in spec.induction.hall_coefficient.iter_mut().enumerate() {
        if in_target(n, i) {
            *h = inside;
        }
        let [x, y, z] = offsets(n, i);
        // A_z lives halfway along the z edge. The envelope and its first
        // two derivatives vanish at the boundary of the ellipsoid.
        let r2 =
            ((x / 4.0).powi(2) + (y / 5.0).powi(2) + ((z + 0.5) / 5.0).powi(2)) / scale.powi(2);
        let az = 0.25 * scale * (1.0 - r2).max(0.0).powi(3) * (1.05 * x / scale).cos();
        potential.push([0.0, 0.0, ct::dyadic(az)]);
    }
    let model = spec.build(ct::GRID)?;
    let flux = model.induction().flux_from_potential(&potential, GUIDE)?;
    Ok(CoupledHallState::new(
        model,
        vec![[0.0; 3]; flux.len()],
        flux,
        0.0,
        0.0,
        0.0,
    )?)
}

struct Signal {
    peak_bz: f64,
    target: f64,
    downstream: f64,
    rotation: f64,
}

fn signal(n: usize, field: &[[f64; 3]]) -> Signal {
    let mut target = 0.0;
    let mut downstream = 0.0;
    let mut peak_bz = 0.0_f64;
    for (i, &[x, y, z]) in field.iter().enumerate() {
        let energy = 0.5 * ((x - 1.0).powi(2) + y * y + z * z);
        peak_bz = peak_bz.max(z.abs());
        if in_target(n, i) {
            target += energy;
        }
        if i % (2 * n) >= 7 * n / 4 {
            downstream += energy;
        }
    }
    // Twice the signed area between neighboring transverse vectors,
    // divided by their total squared norm. Avoid the periodic seam.
    let mut area = 0.0;
    let mut weight = 0.0;
    for row in field.chunks_exact(2 * n) {
        for pair in row[n..].windows(2) {
            let [_, y, z] = pair[0];
            let [_, v, w] = pair[1];
            area += y * w - z * v;
            weight += y * y + z * z + v * v + w * w;
        }
    }
    Signal {
        peak_bz,
        target,
        downstream,
        rotation: if weight == 0.0 {
            0.0
        } else {
            2.0 * area / weight
        },
    }
}

// k = pi/2 along x and zero transverse wavenumbers. The two Elsasser
// fields then have rates -2 eta +/- i on this staggered grid.
fn mode(field: &[[f64; 3]]) -> Complex64 {
    let mut bins = [0.0; 4];
    for (i, row) in field.iter().enumerate() {
        bins[i % 4] += row[1];
    }
    Complex64::new(bins[0] - bins[2], bins[3] - bins[1])
}

fn check_alfven(state: &CoupledHallState, seed: Complex64) -> Result<()> {
    let h = Complex64::new(-ETA * DT, DT / 2.0);
    let gain = ((1.0 + h) / (1.0 - h)).powu(u32::try_from(state.step())?);
    let err_b = (mode(state.flux()) - seed * gain.re).norm();
    let err_u = (mode(state.velocity()) - seed * Complex64::i() * gain.im).norm();
    if err_b > 1e-8 || err_u > 1e-8 {
        return Err(format!(
            "Alfven mode mismatch at step {}: B {err_b}, u {err_u}",
            state.step()
        )
        .into());
    }
    Ok(())
}

fn sweep(n: usize, steps: u32, root: Option<&Path>, out: &mut impl Write) -> Result<()> {
    writeln!(
        out,
        "case,d_H_outer,d_H_target,peak_Bz_T,target_magnetic_J,downstream_magnetic_J,rotation_x,Bz_origin_T,{}",
        ct::COLUMNS
    )?;
    for medium in [Medium::Alfven, Medium::Uniform, Medium::Inclusion] {
        let (name, outside, inside) = medium.parameters();
        let state = initial(n, medium)?;
        let seed = mode(state.flux());
        let series = Series::new(root, name)?;
        ct::evolve(state, DT, steps, series, |sample| {
            let s = signal(n, &sample.field);
            if matches!(medium, Medium::Alfven) {
                check_alfven(sample.state, seed)?;
                if s.peak_bz > 1e-10 {
                    return Err("out-of-plane field in Alfven control".into());
                }
            }
            write!(
                out,
                "{name},{outside},{inside},{},{},{},{},{},",
                s.peak_bz, s.target, s.downstream, s.rotation, sample.field[0][2]
            )?;
            sample.write(out)
        })?;
    }
    out.flush()?;
    Ok(())
}

fn main() -> Result<()> {
    let root = output_directory()?;
    sweep(
        16,
        20,
        root.as_deref(),
        &mut io::BufWriter::new(io::stdout().lock()),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn matched_pulse_starts_outside_the_only_material_change() {
        let control = initial(16, Medium::Alfven).unwrap();
        let uniform = initial(16, Medium::Uniform).unwrap();
        let lens = initial(16, Medium::Inclusion).unwrap();
        assert_eq!(control.flux(), uniform.flux());
        assert_eq!(control.flux(), lens.flux());
        assert_eq!(lens.magnetic_divergence(), 0.0);
        // With S(x) the rounded A_z plane sum, odd offsets cancel at
        // k = π/2. The forward curl gives (1 - i) (S(16) - 2 S(18)).
        let amplitude = 7_121_112_952_348.0 * 2.0_f64.powi(-40);
        let seed = mode(control.flux());
        let expected = Complex64::new(amplitude, -amplitude);
        assert!((seed - expected).norm() < 1e-10, "launch mode {seed}");
        let mut changed = 0;
        for (i, &h) in lens
            .model()
            .induction()
            .hall_coefficient()
            .iter()
            .enumerate()
        {
            let reference = uniform.model().induction().hall_coefficient()[i];
            assert_eq!(reference, 1.5);
            if h != reference {
                changed += 1;
                assert_eq!(h, 3.0);
                assert_eq!(lens.flux()[i], GUIDE);
                let x = (i % 32) as f64 + 0.5;
                let y = (i / 32 % 16) as f64 + 0.5;
                let z = (i / 512) as f64 + 0.5;
                assert!((x - 24.5).powi(2) + (y - 8.0).powi(2) + (z - 8.0).powi(2) <= 9.0);
            }
        }
        assert_eq!(changed, 112);
    }

    proptest! {
        #[test]
        fn normalized_rotation_recovers_signed_sine(
            theta in -3.0_f64..3.0, amplitude in 1e-5_f64..3.0,
        ) {
            let field: Vec<_> = (0..128)
                .map(|i| {
                    let angle = (i % 8) as f64 * theta;
                    [1.0, amplitude * angle.cos(), amplitude * angle.sin()]
                })
                .collect();
            prop_assert!((signal(4, &field).rotation - theta.sin()).abs() < 1e-12);
        }
    }

    #[test]
    fn hall_and_material_effects_are_distinguishable_on_the_same_probe() {
        let run = |medium| {
            let state = initial(4, medium).unwrap();
            let mut downstream = 0.0;
            ct::evolve(state, DT, 3, Series::new(None, "test").unwrap(), |sample| {
                downstream = signal(4, &sample.field).downstream;
                Ok(())
            })
            .unwrap();
            downstream
        };
        let control = run(Medium::Alfven);
        let uniform = run(Medium::Uniform);
        let lens = run(Medium::Inclusion);
        assert!(uniform > 100.0 * control && lens > 2.0 * uniform);
    }

    #[test]
    fn all_three_volume_series_include_the_same_initial_time() {
        let mut run =
            experiment::check::Sweep::capture(4, |sizes, root, out| sweep(sizes[0], 3, root, out));
        run.first_step = 0;
        run.check_rows(
            3,
            12,
            &[
                "target_magnetic_J",
                "downstream_magnetic_J",
                "rotation_x",
                "peak_cell_J_A_m2",
                "max_abs_p_Pa",
                "segment_defect_J",
            ],
        );
        for case in ["alfven", "uniform", "inclusion"] {
            run.check_series(
                case,
                &format!("{case},"),
                4,
                DT,
                &["velocity", "magnetic_field", "current_density", "pressure"],
                |r| {
                    let initial = r.get("step") == 0.0;
                    assert_eq!(r.get("peak_Bz_T") < 1e-10, initial || case == "alfven");
                    assert_eq!(r.get("target_magnetic_J") == 0.0, initial);
                    assert!(r.get("rotation_x").abs() <= 1.0);
                    ("magnetic_field", 2, r.get("Bz_origin_T"))
                },
            );
        }
    }
}

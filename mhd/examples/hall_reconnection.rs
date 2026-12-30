//! Double Harris sheet on a periodic 2.5D grid. The Hall EMF sees the
//! evolving field. Only the uniform tangent guide couples to the fluid.
//! CSV on stdout. Supply a fresh directory for both ParaView series.

#![allow(clippy::disallowed_methods)]

#[path = "experiment/ct.rs"]
mod ct;
mod experiment;

use std::{
    f64::consts::TAU,
    io::{self, Write},
    path::Path,
};

use experiment::{Result, Series, output_directory};
use mhd::{
    hall_ct::coupled::{CoupledHallSpec, CoupledHallState},
    interop::Axis3,
    simplicial_helicity::axial_helicity,
};

const DT: f64 = 0.25;
const ETA: f64 = 1.0 / 32.0;
const GUIDE: [f64; 3] = [0.125, 0.0, 0.0];
const HALL: f64 = 3.0;

fn initial(n: usize, hall: f64) -> Result<CoupledHallState> {
    let spec = CoupledHallSpec::uniform(
        [n, n, 1],
        [1.0; 3],
        GUIDE,
        1.0,
        1.0,
        ETA,
        hall,
        ETA,
        ct::GRID,
    )?;
    let model = spec.build(ct::GRID)?;
    let k = TAU / n as f64;
    let potential: Vec<_> = (0..model.site_count())
        .map(|i| {
            let x = (i % n) as f64;
            let y = (i / n) as f64;
            [0.0, 0.0, ct::dyadic(-(k * x).cos() * (k * y).sin())]
        })
        .collect();
    let mut flux = model
        .induction()
        .flux_from_potential(&potential, [0.0; 3])?;
    // Bx lives half a cell above the z edges. Both perturbation and
    // reversing field share one dyadic lattice, so admission can demand zero.
    let half = n as f64 / 2.0;
    for (y, row) in flux.chunks_exact_mut(n).enumerate() {
        let distance = half / 2.0 - (y as f64 + 0.5 - half).abs();
        let bx = ct::dyadic((distance / 2.5).tanh());
        for b in row {
            b[0] += bx;
        }
    }
    Ok(CoupledHallState::new(
        model,
        vec![[0.0; 3]; n * n],
        flux,
        0.0,
        0.0,
        0.0,
    )?)
}

// Signed A_z(X) - A_z(O) on the lower sheet. Integrate staggered By
// along the native cut, before any averaging for display.
fn psi(state: &CoupledHallState) -> f64 {
    let n = state.model().extents()[0];
    let o = n * (n / 4);
    -state.flux()[o..o + n / 2].iter().map(|b| b[1]).sum::<f64>()
}

struct Quadrupole {
    peak: f64,
    signed_mean: f64,
    odd_defect: f64,
}

fn quadrupole(n: usize, b: &[[f64; 3]]) -> Quadrupole {
    let mut peak = 0.0_f64;
    let mut signed_sum = 0.0;
    let mut error = 0.0_f64;
    // Each sheet spans half the box. Reflections act on cell centers,
    // so neither symmetry axis passes through a Bz sample.
    let half = n / 2;
    for sheet in b.chunks_exact(n * half) {
        for (i, &[_, _, z]) in sheet.iter().enumerate() {
            let (x, y) = (i % n, i / n);
            let mirror_x = n * y + n - 1 - x;
            let mirror_y = n * (half - 1 - y) + x;
            peak = peak.max(z.abs());
            signed_sum += if (x < half) == (y < n / 4) { z } else { -z };
            error = error
                .max((z + sheet[mirror_x][2]).abs())
                .max((z + sheet[mirror_y][2]).abs());
        }
    }
    Quadrupole {
        peak,
        signed_mean: signed_sum / b.len() as f64,
        odd_defect: if peak == 0.0 {
            0.0
        } else {
            error / (2.0 * peak)
        },
    }
}

fn sweep(n: usize, steps: u32, root: Option<&Path>, out: &mut impl Write) -> Result<()> {
    writeln!(
        out,
        "case,d_H,peak_Bz_T,quadrupole_T,odd_defect,psi_Wb,delta_psi_Wb,axial_y_Wb2,Bz_origin_T,{}",
        ct::COLUMNS
    )?;
    for (name, hall) in [("resistive", 0.0), ("hall", HALL)] {
        let state = initial(n, hall)?;
        let start = psi(&state);
        let series = Series::new(root, name)?;
        ct::evolve(state, DT, steps, series, |sample| {
            let s = sample.state;
            let q = quadrupole(n, &sample.field);
            if q.odd_defect > 1e-9 || (q.peak == 0.0) != (hall == 0.0 || s.step() == 0) {
                return Err(format!(
                    "unexpected {name} Bz symmetry or amplitude at step {}",
                    s.step()
                )
                .into());
            }
            let flux = psi(s);
            let h = axial_helicity(s.model().extents(), s.flux(), Axis3::Y)?;
            write!(
                out,
                "{name},{hall},{},{},{},{flux},{},{h},{},",
                q.peak,
                q.signed_mean,
                q.odd_defect,
                flux - start,
                sample.field[0][2]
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
        64,
        32,
        root.as_deref(),
        &mut io::BufWriter::new(io::stdout().lock()),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(12))]
        #[test]
        fn discrete_curl_closes_even_across_periodic_seams(quarter in 2usize..=7) {
            let n = 4 * quarter;
            let s = initial(n, HALL).unwrap();
            prop_assert_eq!(s.magnetic_divergence(), 0.0);
            prop_assert_eq!(psi(&s), 2.0);
            for i in 0..n*n {
                let b = s.flux()[i];
                let east = s.flux()[i-i%n+(i+1)%n];
                let north = s.flux()[(i+n)%(n*n)];
                prop_assert_eq!((east[0]-b[0])+(north[1]-b[1]), 0.0);
                prop_assert_eq!(b[2], 0.0);
            }
        }
    }

    #[test]
    fn reversing_hall_reverses_the_quadrupole_and_preserves_in_plane_flux() {
        let run = |hall| {
            let mut samples = Vec::new();
            ct::evolve(
                initial(8, hall).unwrap(),
                DT,
                2,
                Series::new(None, "test").unwrap(),
                |s| {
                    samples.push((quadrupole(8, &s.field), psi(s.state)));
                    Ok(())
                },
            )
            .unwrap();
            samples
        };
        let mut positive = run(HALL);
        let mut negative = run(-HALL);
        let (p, a) = positive.pop().unwrap();
        let (m, b) = negative.pop().unwrap();
        assert!(p.signed_mean.abs() > 1e-3 && p.odd_defect < 1e-10);
        assert!((p.signed_mean + m.signed_mean).abs() < 1e-11);
        assert!((a - b).abs() < 1e-11);
    }

    #[test]
    fn odd_defect_detects_either_broken_reflection() {
        for axis in 0..2 {
            let b: Vec<_> = (0..64)
                .map(|i| {
                    let sign = if [i % 8, i / 8 % 4][axis] < [4, 2][axis] {
                        1.0
                    } else {
                        -1.0
                    };
                    [0.0, 0.0, sign]
                })
                .collect();
            let q = quadrupole(8, &b);
            assert_eq!(q.odd_defect, 1.0);
            assert_eq!(q.signed_mean, 0.0);
        }
    }

    #[test]
    fn control_stays_planar_and_hall_frames_follow_the_signed_probe() {
        let mut run =
            experiment::check::Sweep::capture(8, |sizes, root, out| sweep(sizes[0], 3, root, out));
        run.first_step = 0;
        run.check_rows(
            2,
            8,
            &[
                "psi_Wb",
                "axial_y_Wb2",
                "kinetic_J",
                "magnetic_J",
                "segment_defect_J",
            ],
        );
        for case in ["resistive", "hall"] {
            run.check_series(
                case,
                &format!("{case},"),
                4,
                DT,
                &["velocity", "pressure", "current_density", "magnetic_field"],
                |r| {
                    let initial = r.get("step") == 0.0;
                    assert_eq!(r.get("peak_Bz_T") == 0.0, initial || case == "resistive");
                    let delta = r.get("delta_psi_Wb");
                    assert_eq!(delta, r.get("psi_Wb") - 2.0);
                    if r.get("step") == 3.0 {
                        // Both cuts lose flux on this coarse, short run.
                        let expected = if case == "resistive" {
                            -0.06..-0.05
                        } else {
                            -0.12..-0.11
                        };
                        assert!(expected.contains(&delta), "{case} flux change {delta}");
                    }
                    assert!(r.get("odd_defect") < 1e-9);
                    assert!(r.get("max_div_B_Wb") <= 1e-10);
                    assert_eq!(r.get("ohmic_J") == 0.0, initial);
                    ("magnetic_field", 2, r.get("Bz_origin_T"))
                },
            );
        }
    }
}

//! Switched RL ring at fixed circumference and total inductance.
//! CSV on stdout. Optional ParaView output unwraps the periodic ring along x.

#![allow(clippy::disallowed_methods)]

mod experiment;

use std::{
    io::{self, Write},
    path::Path,
};

use experiment::{Result, Series, output_directory};
use mhd::{
    case::EddyRing,
    eddy::{Drive, Exact, Receipt},
    experiment::Run,
    io::{VtiEncoding, VtiField, VtiGrid, write_vti},
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::ToPrimitive;

// The ideal loop has R = 1 ohm, L = 1/4 H, and a 1 V net drive for half a second.
const RING: EddyRing = EddyRing {
    length: 7.0,
    area: 1.0,
    speed: 1.0,
    permeability: 1.0,
    magnetic_reynolds: 49.0,
    inductance: 0.25,
};

fn q(num: i64, den: i64) -> Q {
    Q::new(num.into(), den.into())
}

// The independent recurrence uses the exact observations, including any
// resistance change from rounding each link's conductance.
fn ratio(value: Exact<'_>) -> Q {
    let (n, d) = value.to_signed_bytes_le();
    Q::new(
        BigInt::from_signed_bytes_le(&n),
        BigInt::from_signed_bytes_le(&d),
    )
}

fn reference(value: &Q) -> Result<f64> {
    value
        .to_f64()
        .filter(|v| v.is_finite())
        .ok_or_else(|| "reference outside binary64".into())
}

fn continuum(t: f64) -> f64 {
    let driven = -(-4.0 * t.min(0.5)).exp_m1();
    driven * (-4.0 * (t - 0.5).max(0.0)).exp()
}

fn frame(series: &mut Series, t: f64, grid: VtiGrid, step: &Receipt) -> Result<()> {
    let current = step
        .links()
        .iter()
        .map(|e| e.current().to_f64())
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let induced = step
        .links()
        .iter()
        .map(|e| e.induced().to_f64())
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let heat = step
        .cell_heat()
        .map(Exact::to_f64)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let potential = step
        .potential()
        .map(Exact::to_f64)
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let fields = [
        VtiField::Scalar {
            name: "midpoint_current_A",
            values: &current,
        },
        VtiField::Scalar {
            name: "induced_V",
            values: &induced,
        },
        VtiField::Scalar {
            name: "potential_V",
            values: &potential,
        },
        VtiField::Scalar {
            name: "ohmic_heat_J",
            values: &heat,
        },
    ];
    series.frame(t, |path| {
        write_vti(path, grid, &fields, VtiEncoding::Base64Binary)
    })
}

fn pulse(n: usize, rate: u32, root: Option<&Path>, out: &mut impl Write) -> Result<f64> {
    let model = RING.build(n)?;
    let resistance = model.resistance(0, 0).ok_or("missing loop resistance")?;
    let r = &ratio(resistance);
    let dt = q(1, i64::from(rate));
    let step = 1.0 / f64::from(rate);
    let mut run = Run::new(step, rate)?;
    let mut state = model.state(&[0.0])?;
    let mut drive = vec![Drive::default(); n];
    let mut series = Series::new(root, &format!("ring-n{n}-hz{rate}"))?;
    let grid = VtiGrid::new([n, 1, 1], [RING.length / n as f64, 1.0, 1.0])?;
    let gain = (q(1, 2) - &dt * r) / (q(1, 2) + &dt * r);
    let mut predicted = Q::default();
    let mut source = Q::default();
    let mut mechanical = Q::default();
    let mut heat = Q::default();
    let mut peak_error = 0.0_f64;
    for target in [0.25, 0.5, 0.75, 1.0] {
        // One fixed source link keeps both loop voltages exact on every mesh.
        let active = target <= 0.5;
        drive[0] = if active {
            Drive {
                source: 1.25,
                motion: -0.25,
            }
        } else {
            Drive::default()
        };
        let voltage = q(i64::from(active), 1);
        let steady = &voltage / r;
        while let Some(s) = run.eddy(&mut state, target, &drive)? {
            let next = &steady + &gain * (&predicted - &steady);
            let mid = (&predicted + &next) * q(1, 2);
            let work = &dt * &voltage * &mid;
            let loss = &dt * r * &mid * &mid;
            let stored = &next * &next * q(1, 8);
            let current = s.currents().next().ok_or("missing winding current")?;
            let supplied = ratio(s.source_work());
            let extracted = ratio(s.mechanical_work());
            let dissipated = ratio(s.joule_heat());
            if ratio(current) != next
                || s.links().iter().any(|e| ratio(e.current()) != mid)
                || supplied != &work * q(5, 4)
                || extracted != &work * q(1, 4)
                || dissipated != loss
                || ratio(s.magnetic_after()) != stored
                || s.cell_heat()
                    .any(|j| ratio(j) * Q::from_integer(n.into()) != loss)
            {
                return Err(format!("ring step disagrees at {} s on {n} links", s.time()).into());
            }
            source += supplied;
            mechanical += extracted;
            heat += dissipated;
            if source != &mechanical + &stored + &heat {
                return Err("cumulative winding work does not close".into());
            }
            predicted = next;
            let t = s.time().to_f64()?;
            let measured = current.to_f64()?;
            let exact = continuum(t);
            peak_error = peak_error.max((measured - exact).abs());
            writeln!(
                out,
                "{n},{rate},{t},{},{},{measured},{exact},{},{},{},{},{},{}",
                resistance.to_f64()?,
                reference(&(r - q(1, 1)))?,
                s.links()[0].current().to_f64()?,
                s.magnetic_after().to_f64()?,
                s.joule_heat().to_f64()?,
                reference(&source)?,
                reference(&mechanical)?,
                reference(&heat)?
            )?;
            if root.is_some() && t == target {
                frame(&mut series, t, grid, &s)?;
            }
        }
    }
    Ok(peak_error)
}

fn main() -> Result<()> {
    let root = output_directory()?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    sweep(&[2, 8, 25, 32], root.as_deref(), &mut out)
}

fn sweep(sizes: &[usize], root: Option<&Path>, out: &mut impl Write) -> Result<()> {
    writeln!(
        out,
        "links,steps_per_s,time_s,resistance_ohm,delta_R_ohm,current_A,continuum_A,midpoint_A,magnetic_J,step_heat_J,source_total_J,mechanical_total_J,heat_total_J"
    )?;
    for &n in sizes {
        for rate in [8, 16, 32] {
            pulse(n, rate, root, out)?;
        }
    }
    out.flush()?;
    Ok(())
}

#[test]
fn current_refines_at_second_order_through_switch_off() {
    let mut out = io::sink();
    for n in [2, 8] {
        let coarse = pulse(n, 8, None, &mut out).unwrap();
        let medium = pulse(n, 16, None, &mut out).unwrap();
        let fine = pulse(n, 32, None, &mut out).unwrap();
        for ratio in [coarse / medium, medium / fine] {
            assert!((3.8..4.3).contains(&ratio));
        }
    }
}

#[test]
fn segment_rounding_is_separate_from_time_discretization() {
    let exact = RING.build(8).unwrap();
    let rounded = RING.build(25).unwrap();
    assert_eq!(exact.resistance(0, 0).map(ratio), Some(q(1, 1)));
    assert_ne!(rounded.resistance(0, 0).map(ratio), Some(q(1, 1)));
    pulse(25, 8, None, &mut io::sink()).unwrap();
}

#[test]
fn pulse_output_resolves_switch_off_in_every_refinement() {
    let run = experiment::check::Sweep::capture(2, sweep);
    run.check_rows(
        3,
        56,
        &[
            "current_A",
            "midpoint_A",
            "magnetic_J",
            "source_total_J",
            "heat_total_J",
        ],
    );
    for rate in [8, 16, 32] {
        run.check_series(
            &format!("ring-n2-hz{rate}"),
            &format!("2,{rate},"),
            rate,
            1.0 / rate as f64,
            &[
                "midpoint_current_A",
                "induced_V",
                "potential_V",
                "ohmic_heat_J",
            ],
            |row| ("midpoint_current_A", 0, row.get("midpoint_A")),
        );
    }
}

#[test]
fn free_decay_refines_independently_of_the_switch_current() {
    let errors = [8, 16, 32].map(|rate| {
        let mut out = Vec::new();
        pulse(2, rate, None, &mut out).unwrap();
        let csv = std::str::from_utf8(&out).unwrap();
        let mut decay = csv
            .lines()
            .map(|row| {
                let fields: Vec<_> = row.split(',').collect();
                (
                    fields[2].parse::<f64>().unwrap(),
                    fields[5].parse::<f64>().unwrap(),
                )
            })
            .skip(rate as usize / 2 - 1);
        let (switch, current) = decay.next().unwrap();
        assert_eq!(switch, 0.5);
        assert!(current > 0.0);
        assert_eq!(decay.clone().count(), rate as usize / 2);
        decay
            .map(|(t, i)| {
                assert!(t > switch && i > 0.0 && i < current);
                (i / current - (-4.0 * (t - switch)).exp()).abs()
            })
            .fold(0.0_f64, f64::max)
    });
    for w in errors.windows(2) {
        assert!((3.9..4.2).contains(&(w[0] / w[1])));
    }
}

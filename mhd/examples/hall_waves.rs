//! Circular Hall waves on successively refined periodic grids.
//! CSV on stdout. An optional new directory receives ParaView series.

#![allow(clippy::disallowed_methods)]

mod experiment;

use std::{
    f64::consts::{PI, TAU},
    io::{self, Write},
    num::NonZeroU32,
    path::Path,
};

use experiment::{Result, Series, output_directory};
use mhd::{
    case::{HallWave, Reference},
    experiment::{CoupledTrajectory, DriftBounds, Run},
    hall_ct::{
        HallCtBudget, HallCtControl, HallCtGridLimits, HallCtLimits, HallCtState, HallCtWorkspace,
        certify::{BranchCertifyConfig, CertifyError, LiveBranchStep, certify_midpoint_branch},
        coupled::{CoupledHallLimits, CoupledHallState, CoupledHallWorkspace},
    },
    interop::Axis3,
    io::{VtiEncoding, write_coupled_hall_vti, write_hall_ct_vti},
    simplicial_helicity::axial_helicity,
};
use num_complex::Complex64 as C;

const L: f64 = 8.0;
const AMP: f64 = 1.0 / 32.0;
// On the finest grid dt = 1/128 reaches the strict branch contraction cutoff.
const DT: f64 = 1.0 / 256.0;
const STEPS: u32 = 16;
const ETA: f64 = L / 128.0;
const GRID: HallCtGridLimits = HallCtGridLimits { max_sites: 128 };

#[derive(Clone, Copy, Debug)]
enum Mode {
    IdealHall,
    ResistiveHall,
    Fast,
    Slow,
    AlfvenPlus,
    AlfvenMinus,
}

const MODES: [Mode; 6] = [
    Mode::IdealHall,
    Mode::ResistiveHall,
    Mode::Fast,
    Mode::Slow,
    Mode::AlfvenPlus,
    Mode::AlfvenMinus,
];

impl Mode {
    fn hall_length(self) -> f64 {
        match self {
            Self::AlfvenPlus | Self::AlfvenMinus => 0.0,
            _ => 0.25,
        }
    }

    // Phase of Bx + i By increases with omega. The two-field roots obey
    // omega² - d_i k² omega - k² = 0 with unit Alfven speed.
    fn omega(self, k: f64) -> f64 {
        let h = self.hall_length() * k * k;
        let gap = h.hypot(2.0 * k);
        match self {
            Self::IdealHall | Self::ResistiveHall => h,
            Self::Fast | Self::AlfvenPlus => (h + gap) / 2.0,
            Self::Slow | Self::AlfvenMinus => (h - gap) / 2.0,
        }
    }
}

struct Wave {
    mode: Mode,
    n: usize,
    dz: f64,
    rate: f64,
    omega: f64,
    ratio: f64,
}

impl Wave {
    fn new(mode: Mode, n: usize) -> Self {
        let dz = L / n as f64;
        let half = PI / n as f64;
        let curl = 2.0 * half.sin() / dz;
        let k = curl * half.cos();
        let omega = mode.omega(k);
        let rate = if matches!(mode, Mode::IdealHall) {
            0.0
        } else {
            ETA * curl * curl
        };
        Self {
            mode,
            n,
            dz,
            rate,
            omega,
            ratio: k / omega,
        }
    }

    fn basis(&self, i: usize) -> C {
        C::from_polar(1.0, TAU * (i / 4) as f64 / self.n as f64)
    }

    fn solve(&self, root: Option<&Path>, out: &mut impl Write) -> Result<()> {
        let preset = HallWave {
            reference: Reference {
                length: L,
                speed: 1.0,
                density: 1.0,
            },
            magnetic_reynolds: 128.0,
            lundquist: 128.0,
            hall_length: self.mode.hall_length(),
            permeability: 1.0,
            viscosity: ETA,
            axis: Axis3::Z,
        };
        let mut spec = preset.spec([2, 2, self.n], [1.0, 1.0, self.dz], GRID)?;
        let sites = 4 * self.n;
        let flux = (0..sites)
            .map(|i| {
                let b = AMP * self.dz * self.basis(i);
                [b.re, b.im, 1.0]
            })
            .collect();
        let mut series = Series::new(root, &format!("{:?}-n{}", self.mode, self.n))?;
        let mut run = Run::new(DT, STEPS)?;
        let mut budget = HallCtBudget::new(64_000_000);
        let max_iterations = NonZeroU32::new(64).unwrap();
        let targets = (1..=STEPS / 4).map(|i| f64::from(4 * i) * DT);
        match self.mode {
            Mode::IdealHall | Mode::ResistiveHall => {
                if matches!(self.mode, Mode::IdealHall) {
                    spec.induction.resistivity = 0.0;
                }
                let model = spec.induction.build(GRID)?;
                let mut ws = HallCtWorkspace::for_model_with_anderson(&model, 4)?;
                let mut mid = vec![[0.0; 3]; sites];
                let limits = HallCtLimits {
                    max_iterations,
                    faraday_residual: 1e-13,
                    divergence: 1e-13,
                    energy_balance: 1e-12,
                    relaxation: 1.0,
                };
                let mut state = HallCtState::new(model, flux, 0.0, limits.divergence)?;
                for target in targets {
                    while let Some((r, margin)) = run.step(state.time(), target, |dt| {
                        let step = state.prepare(
                            dt,
                            HallCtControl::default(),
                            limits,
                            &mut ws,
                            &mut budget,
                        )?;
                        // Coercivity needs the unrounded midpoint current, available before commit.
                        let (step, margin) = if matches!(self.mode, Mode::ResistiveHall) {
                            let (step, cert) = step.certify_resistive_coercivity(&mut budget)?;
                            (step, Some(cert.coercivity_margin))
                        } else {
                            (step, None)
                        };
                        Ok::<_, CertifyError>((step.commit(), margin))
                    })? {
                        let evidence = if let Some(margin) = margin {
                            Evidence::Coercivity(margin)
                        } else {
                            if !ws.write_midpoint_flux(&mut mid)? {
                                return Err("accepted step lacks midpoint".into());
                            }
                            let cfg = BranchCertifyConfig::from_exact_f64(
                                r.duration(),
                                NonZeroU32::new(4).unwrap(),
                                limits,
                            )?;
                            let cert = certify_midpoint_branch(
                                LiveBranchStep {
                                    live_state: &state,
                                    solved_midpoint: &mid,
                                },
                                cfg,
                                &mut ws,
                                &mut budget,
                            )?;
                            if !cert.matches_endpoint(state.flux()) {
                                return Err("branch endpoint mismatch".into());
                            }
                            Evidence::Branch {
                                bound: cert.physical_endpoint_l2_error(),
                                attached: cert.attached_point().is_some(),
                            }
                        };
                        self.record(
                            Sample {
                                step: r.step(),
                                time: r.endpoint_time(),
                                flux: state.flux(),
                                velocity: None,
                                magnetic: r.magnetic_energy_after(),
                                kinetic: 0.0,
                                ohmic: r.ohmic_dissipation(),
                                viscous: 0.0,
                                defect: r.energy_defect().abs(),
                                div: r.max_divergence(),
                                residual: r.max_faraday_residual(),
                                evidence,
                            },
                            out,
                        )?;
                        if state.time() == target {
                            series.frame(target, |path| {
                                write_hall_ct_vti(path, &state, VtiEncoding::Base64Binary)
                            })?;
                        }
                    }
                }
            }
            _ => {
                let model = spec.build(GRID)?;
                let velocity = (0..sites)
                    .map(|i| {
                        let u = AMP * self.ratio * self.basis(i);
                        [u.re, u.im, 0.0]
                    })
                    .collect();
                let mut ws = CoupledHallWorkspace::for_model(&model)?;
                let mut limits = CoupledHallLimits::new(max_iterations);
                limits.velocity_residual = 1e-13;
                limits.magnetic_residual = 1e-13;
                limits.velocity_divergence = 1e-13;
                limits.magnetic_divergence = 1e-13;
                limits.energy_balance = 1e-12;
                let mut state = CoupledHallState::new(
                    model,
                    velocity,
                    flux,
                    0.0,
                    limits.velocity_divergence,
                    limits.magnetic_divergence,
                )?;
                let mut trajectory = CoupledTrajectory::new(&mut state);
                for target in targets {
                    while let Some(r) = run.step(trajectory.state().time(), target, |dt| {
                        trajectory.advance(dt, limits, &mut ws, &mut budget)
                    })? {
                        let state = trajectory.state();
                        let energy = r.energy();
                        self.record(
                            Sample {
                                step: r.step(),
                                time: r.endpoint_time(),
                                flux: state.flux(),
                                velocity: Some(state.velocity()),
                                magnetic: energy.magnetic_after(),
                                kinetic: energy.kinetic_after(),
                                ohmic: energy.resistive_dissipation(),
                                viscous: energy.viscous_dissipation(),
                                defect: energy.total_energy_defect(),
                                div: r.max_magnetic_divergence(),
                                residual: r.max_magnetic_residual(),
                                evidence: Evidence::Coupled(trajectory.bounds()?),
                            },
                            out,
                        )?;
                        if state.time() == target {
                            series.frame(target, |path| {
                                write_coupled_hall_vti(path, state, VtiEncoding::Base64Binary)
                            })?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn record(&self, s: Sample<'_>, out: &mut impl Write) -> Result<()> {
        // For nu = eta, the damping is scalar on both components.
        let half = C::new(-self.rate, self.omega) * (DT / 2.0);
        let factor = (1.0 + half) / (1.0 - half);
        let previous = AMP * factor.powu(u32::try_from(s.step - 1)?);
        let reference = previous * factor;
        let mut measured = C::default();
        for (i, &[x, y, z]) in s.flux.iter().enumerate() {
            let basis = self.basis(i);
            let b = C::new(x, y) / self.dz;
            let expected = reference * basis;
            check("transverse induction", (b - expected).norm(), 0.0)?;
            check("guide", z, 1.0)?;
            measured += b * basis.conj();
            if let Some(velocity) = s.velocity {
                let [u, v, w] = velocity[i];
                check(
                    "transverse velocity",
                    (C::new(u, v) - self.ratio * expected).norm(),
                    0.0,
                )?;
                check("axial velocity", w, 0.0)?;
            }
        }
        measured /= s.flux.len() as f64;
        let volume = 4.0 * L;
        let ratio = if s.velocity.is_some() {
            self.ratio
        } else {
            0.0
        };
        let energy = 0.5 * volume * reference.norm_sqr();
        let loss = volume * DT * self.rate * ((previous + reference) / 2.0).norm_sqr();
        check("magnetic energy", s.magnetic, volume / 2.0 + energy)?;
        check("kinetic energy", s.kinetic, energy * ratio * ratio)?;
        check("resistive loss", s.ohmic, loss)?;
        check("viscous loss", s.viscous, loss * ratio * ratio)?;
        let helicity = axial_helicity([2, 2, self.n], s.flux, Axis3::Z)?;
        let expected =
            -volume * self.dz * reference.norm_sqr() / (2.0 * (PI / self.n as f64).tan());
        check("axial helicity", helicity, expected)?;
        let k = TAU / L;
        let continuum_rate = if self.rate == 0.0 { 0.0 } else { ETA * k * k };
        let continuum = AMP * (-continuum_rate * s.time).exp();
        let phase = self.mode.omega(k) * s.time;
        write!(
            out,
            "{:?},{},{},{},{},{},{},{},{},{},{helicity},{},{},{},{},{},{},{},",
            self.mode,
            self.n,
            s.step,
            s.time,
            measured.norm(),
            reference.norm(),
            continuum,
            measured.arg(),
            reference.arg(),
            phase,
            s.magnetic,
            s.kinetic,
            s.ohmic,
            s.viscous,
            s.defect,
            s.div,
            s.residual
        )?;
        match s.evidence {
            Evidence::Branch { bound, attached } => {
                let source = if attached { "point" } else { "slab" };
                writeln!(out, "{source},{:016x},,,,", bound.to_bits())?;
            }
            Evidence::Coercivity(margin) => {
                writeln!(out, "jacobian,,{:016x},,,", margin.to_bits())?
            }
            Evidence::Coupled(drift) => writeln!(
                out,
                "none,,,{:016x},{:016x},{:016x}",
                drift.mean_flux().to_bits(),
                drift.divergence().to_bits(),
                drift.energy_balance().to_bits()
            )?,
        }
        Ok(())
    }
}

enum Evidence {
    Branch { bound: f64, attached: bool },
    Coercivity(f64),
    Coupled(DriftBounds),
}

struct Sample<'a> {
    step: u64,
    time: f64,
    flux: &'a [[f64; 3]],
    velocity: Option<&'a [[f64; 3]]>,
    magnetic: f64,
    kinetic: f64,
    ohmic: f64,
    viscous: f64,
    defect: f64,
    div: f64,
    residual: f64,
    evidence: Evidence,
}

fn check(name: &str, value: f64, predicted: f64) -> Result<()> {
    if (value - predicted).abs() <= 2e-10 {
        Ok(())
    } else {
        Err(format!("{name} measured {value}, predicted {predicted}").into())
    }
}

fn main() -> Result<()> {
    let root = output_directory()?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    sweep(&[8, 16, 32], root.as_deref(), &mut out)
}

fn sweep(sizes: &[usize], root: Option<&Path>, out: &mut impl Write) -> Result<()> {
    writeln!(
        out,
        "mode,n,step,time_s,amplitude_T,midpoint_T,continuum_T,phase_rad,midpoint_rad,continuum_rad,axial_Wb2,magnetic_J,kinetic_J,ohmic_J,viscous_J,abs_defect_J,max_div_Wb,residual_Wb,evidence,endpoint_upper_Wb_bits,margin_lower_bits,mean_drift_Wb_bits,divergence_drift_Wb_bits,balance_drift_J_bits"
    )?;
    for &n in sizes {
        for mode in MODES {
            Wave::new(mode, n).solve(root, out)?;
        }
    }
    out.flush()?;
    Ok(())
}

#[test]
fn both_phase_signs_losses_helicity_and_live_certificates() {
    let k = PI / 4.0;
    for mode in MODES {
        let mut out = Vec::new();
        Wave::new(mode, 8).solve(None, &mut out).unwrap();
        for row in std::str::from_utf8(&out).unwrap().lines() {
            let fields: Vec<_> = row.split(',').collect();
            let value = |i: usize| fields[i].parse::<f64>().unwrap();
            let sign = match mode {
                Mode::Slow | Mode::AlfvenMinus => -1.0,
                _ => 1.0,
            };
            for i in 7..=9 {
                assert!(sign * value(i) > 0.0, "{row}");
            }
            // Check the continuum law without using the initialization root.
            let omega = value(9) / value(3);
            let defect = match mode {
                Mode::IdealHall | Mode::ResistiveHall => omega - k * k / 4.0,
                Mode::Fast | Mode::Slow => omega * omega - k * k * (omega / 4.0 + 1.0),
                Mode::AlfvenPlus | Mode::AlfvenMinus => omega - sign * k,
            };
            assert!(defect.abs() < 1e-14, "{row}");
            let decay = if matches!(mode, Mode::IdealHall) {
                0.0
            } else {
                k * k / 16.0
            };
            assert!((value(6) - (-decay * value(3)).exp() / 32.0).abs() < 1e-15);
        }
    }
}

#[test]
fn finest_mesh_stays_inside_the_strict_branch_cutoff() {
    let mut out = Vec::new();
    Wave::new(Mode::IdealHall, 32)
        .solve(None, &mut out)
        .unwrap();
    let csv = std::str::from_utf8(&out).unwrap();
    assert_eq!(csv.lines().count(), STEPS as usize);
    for row in csv.lines() {
        let fields: Vec<_> = row.split(',').collect();
        assert_eq!(fields.len(), 24);
        assert!(matches!(fields[18], "point" | "slab"));
        let upper = f64::from_bits(u64::from_str_radix(fields[19], 16).unwrap());
        assert!((0.0..1.0).contains(&upper));
        assert_eq!(&fields[20..], ["", "", "", ""]);
    }
}

#[test]
fn wave_output_aligns_induction_and_coupled_fields_with_receipts() {
    let run = experiment::check::Sweep::capture(8, sweep);
    run.check_rows(
        6,
        96,
        &[
            "phase_rad",
            "midpoint_rad",
            "axial_Wb2",
            "ohmic_J",
            "max_div_Wb",
        ],
    );
    for mode in MODES {
        let fields: &[&str] = match mode {
            Mode::IdealHall | Mode::ResistiveHall => &["magnetic_field", "current_density"],
            _ => &["velocity", "pressure", "magnetic_field", "current_density"],
        };
        run.check_series(
            &format!("{mode:?}-n8"),
            &format!("{mode:?},8,"),
            16,
            DT,
            fields,
            |row| {
                (
                    "magnetic_field",
                    0,
                    row.get("amplitude_T") * row.get("phase_rad").cos(),
                )
            },
        );
    }
}

#[test]
fn refined_damped_modes_report_losses_and_only_applicable_bounds() {
    use num_rational::BigRational as Q;

    let mut header = Vec::new();
    sweep(&[], None, &mut header).unwrap();
    let columns: Vec<_> = std::str::from_utf8(&header)
        .unwrap()
        .trim_end()
        .split(',')
        .collect();
    assert_eq!(
        &columns[15..18],
        ["abs_defect_J", "max_div_Wb", "residual_Wb"]
    );
    assert_eq!(
        &columns[21..],
        [
            "mean_drift_Wb_bits",
            "divergence_drift_Wb_bits",
            "balance_drift_J_bits",
        ]
    );
    for mode in [
        Mode::ResistiveHall,
        Mode::Fast,
        Mode::Slow,
        Mode::AlfvenPlus,
        Mode::AlfvenMinus,
    ] {
        let mut out = Vec::new();
        Wave::new(mode, 32).solve(None, &mut out).unwrap();
        let csv = std::str::from_utf8(&out).unwrap();
        assert_eq!(csv.lines().count(), STEPS as usize);
        let mut previous = [0.0_f64; 3];
        let (mut residual, mut defect) = (Q::default(), Q::default());
        for row in csv.lines() {
            let fields: Vec<_> = row.split(',').collect();
            assert_eq!(fields.len(), 24);
            assert!(fields[13].parse::<f64>().unwrap() > 0.0);
            let viscous = fields[14].parse::<f64>().unwrap();
            if matches!(mode, Mode::ResistiveHall) {
                assert_eq!(viscous, 0.0);
                assert_eq!(&fields[18..20], ["jacobian", ""]);
                assert_eq!(fields[20].len(), 16);
                let lower = f64::from_bits(u64::from_str_radix(fields[20], 16).unwrap());
                assert!(lower > 0.0 && lower < 1.0);
                assert_eq!(&fields[21..], ["", "", ""]);
            } else {
                assert!(viscous > 0.0);
                assert_eq!(&fields[18..21], ["none", "", ""]);
                let exact = |i: usize| Q::from_float(fields[i].parse::<f64>().unwrap()).unwrap();
                residual += exact(17);
                defect += exact(15);
                let divergence = &residual * Q::from_integer(6.into());
                for ((bits, last), total) in
                    fields[21..]
                        .iter()
                        .zip(&mut previous)
                        .zip([&residual, &divergence, &defect])
                {
                    assert_eq!(bits.len(), 16);
                    let x = f64::from_bits(u64::from_str_radix(bits, 16).unwrap());
                    assert!(x.is_finite() && x.is_sign_positive() && x >= *last);
                    assert!(Q::from_float(x.next_down()).unwrap() < *total);
                    assert!(*total <= Q::from_float(x).unwrap());
                    *last = x;
                }
            }
        }
    }
}

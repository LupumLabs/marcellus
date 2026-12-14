//! Bounded autonomous periodic 3D decay, with every-step physical/numerical
//! ledger and independently sampled observations. See the dedicated contract.
use std::{
    error::Error,
    fs::OpenOptions,
    io::{BufWriter, Write},
    path::PathBuf,
    time::Instant,
};

#[path = "periodic_vortex_decay3/centered.rs"]
mod centered;
#[path = "periodic_vortex_decay3/radau.rs"]
mod radau;
#[path = "periodic_vortex_decay3/runner.rs"]
mod runner;
use runner::{Case, Experiment, Resources, Summary};

#[derive(Debug)]
enum Mode {
    Single(Case),
    Matrix,
    CenteredMatrix,
    RadauMatrix,
}
#[derive(Debug)]
struct Options {
    mode: Mode,
    output: PathBuf,
}
impl Options {
    fn parse(arguments: &[String]) -> Result<Self, Box<dyn Error>> {
        let single = Case {
            label: "single",
            shape: [16; 3],
            steps: 16,
            timestep: 1.0 / 64.0,
            stride: 4,
        };
        let options = if arguments.is_empty() {
            Self {
                mode: Mode::Single(single),
                output: "periodic-vortex-decay3.csv".into(),
            }
        } else if arguments.len() == 2 && arguments[0] == "--radau-matrix" {
            Self {
                mode: Mode::RadauMatrix,
                output: (&arguments[1]).into(),
            }
        } else if arguments.len() == 2 && arguments[0] == "--centered-matrix" {
            Self {
                mode: Mode::CenteredMatrix,
                output: (&arguments[1]).into(),
            }
        } else if arguments.len() == 2 && arguments[0] == "--matrix" {
            Self {
                mode: Mode::Matrix,
                output: (&arguments[1]).into(),
            }
        } else if arguments.len() == 7 {
            Self {
                mode: Mode::Single(Case {
                    shape: [
                        arguments[0].parse()?,
                        arguments[1].parse()?,
                        arguments[2].parse()?,
                    ],
                    steps: arguments[3].parse()?,
                    timestep: arguments[4].parse()?,
                    stride: arguments[5].parse()?,
                    ..single
                }),
                output: (&arguments[6]).into(),
            }
        } else {
            return Err("expected no arguments, --matrix output.csv, or nx ny nz steps dt_s stride output.csv".into());
        };
        if let Mode::Single(case) = options.mode {
            case.validate()?;
        }
        Ok(options)
    }
}

fn execute(
    case: Case,
    resources: &mut Resources,
    writer: &mut impl Write,
) -> Result<Summary, Box<dyn Error>> {
    let op = runner::operator(case.shape)?;
    let mut experiment = Experiment::new(&op, case, resources)?;
    let summary = experiment.run(resources, writer)?;
    let ledger = summary.ledger;
    let totals = ledger.totals;
    let denominator = totals.numerical + totals.physical;
    let share = if denominator > 0.0 {
        format!("{:.8}", totals.numerical / denominator)
    } else {
        "undefined".to_owned()
    };
    println!(
        "{}: cells={:?} steps={} dt={:.8} E0={:.12e} E={:.12e} E/E0={:.9} P={:.12e} N={:.12e} N_share={} Z={:.12e} closure={:.3e} abs_correction={:.3e} residual={:.3e} CFL={:.6} operations={} workspace_slots={} observation_cells={} seconds={:.3}",
        summary.case.label,
        summary.case.shape,
        summary.case.steps,
        summary.case.timestep,
        ledger.initial_energy,
        ledger.energy,
        ledger.energy / ledger.initial_energy,
        totals.physical,
        totals.numerical,
        share,
        summary.observation.enstrophy,
        totals.closure,
        totals.absolute_correction,
        ledger.maximum_momentum,
        ledger.maximum_cfl,
        ledger.operations,
        ledger.peak_workspace,
        summary.observation_operations,
        summary.seconds
    );
    Ok(summary)
}

#[derive(Debug, Clone, Copy)]
struct Contamination {
    energy: f64,
    physical: f64,
    numerical: f64,
}
impl Contamination {
    fn between(coarse: Summary, fine: Summary) -> Self {
        let scale = coarse.ledger.initial_energy;
        Self {
            energy: (coarse.ledger.energy - fine.ledger.energy).abs() / scale,
            physical: (coarse.ledger.totals.physical - fine.ledger.totals.physical).abs() / scale,
            numerical: (coarse.ledger.totals.numerical - fine.ledger.totals.numerical).abs()
                / scale,
        }
    }
    fn passes(self) -> bool {
        self.energy < 0.005 && self.physical < 0.01 && self.numerical < 0.01
    }
}

fn matrix(resources: &mut Resources, writer: &mut impl Write) -> Result<(), Box<dyn Error>> {
    let case = Case {
        label: "space16",
        shape: [16; 3],
        steps: 16,
        timestep: 1.0 / 64.0,
        stride: 4,
    };
    let coarse = execute(case, resources, writer)?;
    let fine = execute(
        Case {
            label: "space24",
            shape: [24; 3],
            ..case
        },
        resources,
        writer,
    )?;
    let half = execute(
        Case {
            label: "time24_half",
            steps: 32,
            timestep: 1.0 / 128.0,
            ..fine.case
        },
        resources,
        writer,
    )?;
    let contamination = Contamination::between(fine, half);
    println!(
        "24³ base/half timestep contamination per E0: {contamination:?}; pass={}",
        contamination.passes()
    );
    if !contamination.passes() {
        let quarter = execute(
            Case {
                label: "time24_quarter",
                steps: 64,
                timestep: 1.0 / 256.0,
                ..fine.case
            },
            resources,
            writer,
        )?;
        let controlled = Contamination::between(half, quarter);
        println!(
            "24³ half/quarter timestep contamination per E0: {controlled:?}; pass={}; base timestep remains unqualified",
            controlled.passes()
        );
        if !controlled.passes() {
            return Err(
                "time contamination exceeds the original criteria after the permitted refinement"
                    .into(),
            );
        }
    }
    if coarse.ledger.totals.numerical / coarse.ledger.initial_energy
        <= fine.ledger.totals.numerical / fine.ledger.initial_energy
    {
        return Err(
            "normalized numerical damping did not decrease from 16³ to 24³ at the common timestep"
                .into(),
        );
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let arguments: Vec<_> = std::env::args().skip(1).take(8).collect();
    if arguments.len() == 1 && matches!(arguments[0].as_str(), "-h" | "--help") {
        println!(
            "periodic_vortex_decay3 [nx ny nz steps dt_s stride output.csv]\nperiodic_vortex_decay3 --matrix output.csv\nperiodic_vortex_decay3 --centered-matrix output.csv\nperiodic_vortex_decay3 --radau-matrix output.csv\nDefault: 16³, 16 steps, dt=1/64 s, stride=4, T=1/4 s; domain (2π m)³, nu=.15 m²/s, zero forcing.\nBounds: each axis 3..24, steps/stride 1..64, T<=1/4 s; 150M numerical credits (400M centered, 1.4B Radau), 5M observation cells, 512 CSV rows, 2 MiB output. Output must be a new file.\nDonor matrix: 16³/24³ dt1/64, 24³ dt1/128; at most one further timestep half. Centered matrix: 16³/24³ dt1/128, 24³ dt1/256, separate labeled schema. Radau matrix: matched-cost16³ controls and24³ dt1/64/128, bounded references through256steps, separate stage-aware schema. Observations never choose physical steps."
        );
        return Ok(());
    }
    let options = Options::parse(&arguments)?;
    let file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&options.output)?;
    let mut writer = BufWriter::new(file);
    let numerical_limit = if matches!(options.mode, Mode::RadauMatrix) {
        1_400_000_000
    } else if matches!(options.mode, Mode::CenteredMatrix) {
        400_000_000
    } else {
        150_000_000
    };
    let mut resources = if numerical_limit != 150_000_000 {
        Resources::bounded(numerical_limit, 5_000_000, 512, 2 * 1024 * 1024, None)
    } else {
        Resources::new()
    };
    let started = Instant::now();
    if matches!(options.mode, Mode::RadauMatrix) {
        radau::write_header(&mut writer, &mut resources)?;
    } else if matches!(options.mode, Mode::CenteredMatrix) {
        centered::write_header(&mut writer, &mut resources)?;
    } else {
        runner::write_header(&mut writer, &mut resources)?;
    }
    match options.mode {
        Mode::Single(case) => {
            execute(case, &mut resources, &mut writer)?;
        }
        Mode::Matrix => matrix(&mut resources, &mut writer)?,
        Mode::CenteredMatrix => centered::matrix(&mut resources, &mut writer)?,
        Mode::RadauMatrix => radau::matrix(&mut resources, &mut writer)?,
    }
    writer.flush()?;
    println!(
        "Completed {} with {} numerical credits spent, {} observed cells, {} reserved CSV rows/{} bytes; total {:.3}s. Accepted state is never rolled back after an output failure.",
        options.output.display(),
        numerical_limit - resources.numerical.remaining(),
        resources.observation_spent,
        resources.rows_spent,
        resources.bytes_spent,
        started.elapsed().as_secs_f64()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn options_are_bounded_before_output_is_opened() {
        assert!(Options::parse(&[]).is_ok());
        assert!(Options::parse(&["--matrix".into(), "new.csv".into()]).is_ok());
        assert!(matches!(
            Options::parse(&["--centered-matrix".into(), "new.csv".into()])
                .unwrap()
                .mode,
            Mode::CenteredMatrix
        ));
        for args in [
            ["25", "16", "16", "16", "0.015625", "4", "x.csv"],
            ["16", "16", "16", "65", "0.001", "4", "x.csv"],
            ["16", "16", "16", "16", "NaN", "4", "x.csv"],
            ["16", "16", "16", "16", "0.1", "4", "x.csv"],
            ["16", "16", "16", "16", "0.015625", "0", "x.csv"],
        ] {
            let args: Vec<_> = args.into_iter().map(String::from).collect();
            assert!(Options::parse(&args).is_err());
        }
    }
    #[test]
    fn contamination_limits_are_separate_and_strict() {
        assert!(
            Contamination {
                energy: 0.0049,
                physical: 0.0099,
                numerical: 0.0099
            }
            .passes()
        );
        assert!(
            !Contamination {
                energy: 0.005,
                physical: 0.0,
                numerical: 0.0
            }
            .passes()
        );
        assert!(
            !Contamination {
                energy: 0.0,
                physical: 0.01,
                numerical: 0.0
            }
            .passes()
        );
        assert!(
            !Contamination {
                energy: 0.0,
                physical: 0.0,
                numerical: 0.01
            }
            .passes()
        );
    }

    #[test]
    fn compensated_totals_retain_small_channels_and_refuse_nonfinite_outputs() {
        let mut sum = runner::ledger::Sum::default();
        for value in [1e16, 1.0, -1e16] {
            sum.add(value).unwrap();
        }
        assert_eq!(sum.get().unwrap(), 1.0);
        assert!(sum.add(f64::NAN).is_err());
        let mut overflow = runner::ledger::Sum::default();
        overflow.add(f64::MAX).unwrap();
        assert!(overflow.add(f64::MAX).is_err());
        assert!(runner::ledger::Ledger::new(0.0).is_err());
    }
}

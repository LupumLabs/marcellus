//! Standalone public-API probe for the exact heat oracle.

use std::io::{self, Read, Write};

use max::heat::HeatCertificateError;
use max::{Axis, Circuit, Error, Face, Limits, Node, PotentialInputs, SolveError, SolveOptions};

struct Tokens<'a>(std::str::SplitWhitespace<'a>);

impl Tokens<'_> {
    fn next(&mut self) -> &str {
        self.0.next().expect("complete oracle input")
    }

    fn index(&mut self) -> usize {
        self.next().parse().expect("integer index")
    }

    fn word(&mut self) -> f64 {
        f64::from_bits(u64::from_str_radix(self.next(), 16).expect("binary64 bits"))
    }

    fn vector(&mut self) -> [f64; 3] {
        std::array::from_fn(|_| self.word())
    }
}

fn word(out: &mut impl Write, value: f64) -> io::Result<()> {
    write!(out, " {:016x}", value.to_bits())
}

fn same_words(left: &[f64], right: &[f64]) -> bool {
    left.iter()
        .map(|value| value.to_bits())
        .eq(right.iter().map(|value| value.to_bits()))
}

fn main() -> io::Result<()> {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input)?;
    let mut tokens = Tokens(input.split_whitespace());
    let mut out = io::BufWriter::new(io::stdout().lock());
    for index in 0..tokens.index() {
        let selector = tokens.next();
        let with_ports = selector == "port";
        let cells = if with_ports {
            tokens.index()
        } else {
            selector.parse().expect("cell count")
        };
        let electrodes = tokens.index();
        let faces = tokens.index();
        let options = SolveOptions {
            max_iterations: tokens.index(),
            tolerance_amperes: tokens.word(),
        };
        let electrode_potential: Vec<_> = (0..electrodes).map(|_| tokens.word()).collect();
        let boundary_inflow: Vec<_> = (0..cells).map(|_| tokens.word()).collect();
        let node = |i| {
            if i < cells {
                Node::Cell(i)
            } else {
                Node::Electrode(i - cells)
            }
        };
        let mut geometry = Vec::new();
        let mut velocity = Vec::new();
        let mut magnetic_induction = Vec::new();
        for _ in 0..faces {
            geometry.push(Face {
                tail: node(tokens.index()),
                head: node(tokens.index()),
                axis: [Axis::X, Axis::Y, Axis::Z][tokens.index()],
                conductivity: tokens.word(),
                area: tokens.word(),
                distance: tokens.word(),
            });
            velocity.push(tokens.vector());
            magnetic_induction.push(tokens.vector());
        }
        let circuit = match Circuit::new(
            vec![1.0; cells],
            electrodes,
            geometry,
            Limits {
                cells,
                electrodes,
                faces,
            },
        ) {
            Ok(circuit) => circuit,
            Err(err) => {
                writeln!(out, "{index} admission {err:?}")?;
                continue;
            }
        };
        let inputs = PotentialInputs {
            electrode_potential: &electrode_potential,
            boundary_inflow: &boundary_inflow,
            velocity: &velocity,
            magnetic_induction: &magnetic_induction,
        };
        let result = if with_ports {
            let result = circuit.solve_potential_with_port_heat_certificate(inputs, options);
            match (&result, circuit.solve_potential(inputs, options)) {
                (Ok(checked), Ok(measured)) => {
                    let solution = checked.solution();
                    assert_eq!(solution.iterations(), measured.iterations());
                    assert_eq!(solution.gauge_cells(), measured.gauge_cells());
                    assert!(same_words(
                        solution.cell_potential(),
                        measured.cell_potential()
                    ));
                    assert!(same_words(
                        solution.continuity_residual(),
                        measured.continuity_residual()
                    ));
                    assert_eq!(
                        solution.currents().power().ohmic_heat().to_bits(),
                        measured.currents().power().ohmic_heat().to_bits(),
                    );
                }
                (Err(checked), Err(measured)) => assert_eq!(*checked, measured),
                _ => panic!("port certification changed measured solve acceptance in case {index}"),
            }
            result
        } else {
            circuit.solve_potential_with_heat_certificate(inputs, options)
        };
        let checked = match result {
            Ok(checked) => checked,
            Err(SolveError::Nonconvergence {
                iterations,
                residual_amperes,
            }) => {
                write!(out, "{index} solve Nonconvergence {iterations}")?;
                word(&mut out, residual_amperes)?;
                writeln!(out)?;
                continue;
            }
            Err(SolveError::Evaluation(Error::Arithmetic { stage, index: at })) => {
                writeln!(out, "{index} solve Arithmetic Evaluation {stage:?} {at}")?;
                continue;
            }
            Err(SolveError::Arithmetic) => {
                writeln!(out, "{index} solve Arithmetic Solver")?;
                continue;
            }
            Err(err) => {
                writeln!(out, "{index} solve {err:?}")?;
                continue;
            }
        };
        let solution = checked.solution();
        write!(
            out,
            "{index} accepted {} {}",
            solution.iterations(),
            solution.gauge_cells().len()
        )?;
        for gauge in solution.gauge_cells() {
            write!(out, " {gauge}")?;
        }
        for &potential in solution.cell_potential() {
            word(&mut out, potential)?;
        }
        if with_ports {
            for &residual in solution.continuity_residual() {
                word(&mut out, residual)?;
            }
        }
        word(&mut out, solution.currents().power().ohmic_heat())?;
        match checked.certificate() {
            Ok(heat) => {
                for interval in [
                    heat.replay_heat(),
                    heat.steady_heat(),
                    heat.reported_error(),
                ] {
                    word(&mut out, interval.lower())?;
                    word(&mut out, interval.upper())?;
                }
                word(&mut out, heat.reported_heat())?;
                word(&mut out, heat.gap_upper())?;
                writeln!(out, " certified")?;
            }
            Err(HeatCertificateError::NonzeroPort { cell }) => {
                writeln!(out, " refusal NonzeroPort {cell}")?;
            }
            Err(HeatCertificateError::IncompatiblePorts { cell }) => {
                writeln!(out, " refusal IncompatiblePorts {cell}")?;
            }
            Err(HeatCertificateError::WitnessRange { cell }) if with_ports => {
                writeln!(out, " refusal WitnessRange {cell}")?;
            }
            Err(HeatCertificateError::EnclosureRange { face: Some(face) }) if with_ports => {
                writeln!(out, " refusal EnclosureRange {face}")?;
            }
            Err(err) => writeln!(out, " refusal {err:?}")?,
        }
    }
    assert!(tokens.0.next().is_none(), "trailing oracle input");
    out.flush()
}

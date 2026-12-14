//! Explicit comparison protocol. It has no donor U/F columns or predictor ledger.
use super::runner::{self, Case, Error, Resources, Row, finite, ledger::Sum, observation};
use navier::cartesian::{
    CenteredTransport3Limits, CenteredTransport3Receipt, PeriodicStokes3, Stokes3Limits,
    StokesState3,
};
use std::{fmt::Write as _, io::Write, time::Instant};

pub(super) fn policy(op: &PeriodicStokes3, energy: f64) -> CenteredTransport3Limits {
    CenteredTransport3Limits {
        endpoint: Stokes3Limits {
            workspace_values: 128 * op.grid().cells() + 32768,
            momentum: 1e-10,
            divergence: 1e-10,
            velocity_imaginary: 1e-10,
            pressure_imaginary: 1e-10,
            work_balance: 1e-8,
        },
        max_iterations: 12,
        outgoing_cfl: 0.25,
        source_divergence: 1e-10,
        divergence_inheritance: 1e-11,
        momentum_drift: 1e-8,
        residual_work: 1e-7,
        divergence_work: 1e-7,
        pressure_work: 1e-7,
        temporal_loss: 0.025 * energy,
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) struct Ledger {
    pub(super) initial: f64,
    pub(super) energy: f64,
    pub(super) time: f64,
    pub(super) steps: u64,
    pub(super) operations: u64,
    pub(super) workspace: usize,
    pub(super) max_iterations: usize,
    pub(super) max_residual: f64,
    pub(super) max_cfl: f64,
    pub(super) maximum_divergence: f64,
    last_viscous_rate: f64,
    sums: [Sum; 11],
    pub(super) values: [f64; 11],
    pub(super) closure: f64,
}
impl Ledger {
    pub(super) fn new(energy: f64) -> Result<Self, Error> {
        if !energy.is_finite() || energy <= 0.0 {
            return Err(Error::InitialEnergy);
        }
        Ok(Self {
            initial: energy,
            energy,
            time: 0.0,
            steps: 0,
            operations: 0,
            workspace: 0,
            max_iterations: 0,
            max_residual: 0.0,
            max_cfl: 0.0,
            maximum_divergence: 0.0,
            last_viscous_rate: 0.0,
            sums: [Sum::default(); 11],
            values: [0.0; 11],
            closure: 0.0,
        })
    }
    pub(super) fn append(self, r: &CenteredTransport3Receipt<'_>) -> Result<Self, Error> {
        if r.step() != self.steps.checked_add(1).ok_or(Error::Count)?
            || r.source_time().to_bits() != self.time.to_bits()
        {
            return Err(Error::Continuity("centered step/time"));
        }
        let w = r.diagnostics().work();
        bound(
            "centered source energy continuity",
            (w.source_energy - self.energy).abs(),
            1e-10 * self.initial,
        )?;
        if r.external_force().as_slice().iter().any(|f| *f != 0.0) || w.external_work != 0.0 {
            return Err(Error::ExternalForce);
        }
        let mut next = self;
        // B, P, Q, Wr, Wp, external, defect, |defect|, |Q|, |Wr|, |Wp|.
        for (sum, value) in next.sums.iter_mut().zip([
            w.temporal_dissipation,
            finite(
                r.timestep() * w.viscous_dissipation,
                "centered integrated viscosity",
            )?,
            w.divergence_work,
            w.residual_work,
            w.pressure_work,
            w.external_work,
            w.defect,
            w.defect.abs(),
            w.absolute_divergence_work,
            w.absolute_residual_work,
            w.absolute_pressure_work,
        ]) {
            sum.add(value)?;
        }
        for (value, sum) in next.values.iter_mut().zip(next.sums) {
            *value = sum.get()?;
        }
        let v = next.values;
        let mut closure = Sum::default();
        for x in [
            w.energy,
            -self.initial,
            v[0],
            v[1],
            v[2],
            -v[3],
            -v[4],
            -v[5],
            -v[6],
        ] {
            closure.add(x)?;
        }
        next.closure = closure.get()?;
        bound(
            "centered trajectory closure",
            next.closure.abs(),
            1e-9 * self.initial,
        )?;
        bound("centered absolute defect", v[7], 1e-8 * self.initial)?;
        bound(
            "centered absolute correction",
            v[8] + v[9] + v[10],
            1e-8 * self.initial,
        )?;
        bound("centered temporal B/E0", v[0] / self.initial, 0.025)?;
        let loss = v[0] + v[1];
        if loss > 0.0 && v[0] / loss >= 0.1 {
            return Err(Error::LedgerLimit {
                quantity: "centered numerical loss share (strict)",
                actual: v[0] / loss,
                limit: 0.1,
            });
        }
        next.energy = w.energy;
        next.time = r.endpoint_time();
        next.steps = r.step();
        next.last_viscous_rate = w.viscous_dissipation;
        next.operations = self
            .operations
            .checked_add(r.operations())
            .ok_or(Error::Count)?;
        next.workspace = self.workspace.max(r.workspace_values());
        next.max_iterations = self.max_iterations.max(r.iterations().len());
        next.max_residual = self.max_residual.max(r.diagnostics().maximum_momentum());
        next.maximum_divergence = self
            .maximum_divergence
            .max(r.diagnostics().maximum_divergence());
        next.max_cfl = self.max_cfl.max(r.source_cfl()).max(
            r.iterations()
                .iter()
                .fold(0.0_f64, |m, i| m.max(i.outgoing_cfl)),
        );
        Ok(next)
    }
}
fn bound(quantity: &'static str, actual: f64, limit: f64) -> Result<(), Error> {
    finite(actual, quantity)?;
    if actual > limit {
        Err(Error::LedgerLimit {
            quantity,
            actual,
            limit,
        })
    } else {
        Ok(())
    }
}

#[derive(Debug, Clone, Copy)]
struct Summary {
    case: Case,
    ledger: Ledger,
    enstrophy: f64,
    seconds: f64,
    observation_cells: u64,
}
fn execute(
    case: Case,
    resources: &mut Resources,
    writer: &mut impl Write,
) -> Result<Summary, Error> {
    case.validate()?;
    let op = runner::operator(case.shape)?;
    let n = op.grid().cells();
    let mut state = op.state(runner::initial_velocity(op.grid())?, runner::zeros(n)?, 0.0)?;
    let observed_start = resources.observation_spent;
    let initial = observation::measure(&op, state.current().velocity(), resources)?;
    let mut ledger = Ledger::new(initial.energy)?;
    let limits = policy(&op, ledger.initial);
    let clock = Instant::now();
    write_observation(writer, resources, case, &ledger, initial, None)?;
    let mut final_observation = initial;
    for step in 1..=case.steps {
        advance(&mut state, &mut ledger, limits, case.timestep, resources)?;
        if step % case.stride == 0 || step == case.steps {
            final_observation = observation::measure(&op, state.current().velocity(), resources)?;
            let loss = ledger.last_viscous_rate / op.viscosity();
            let gap = finite(
                loss - 2.0 * final_observation.enstrophy - final_observation.divergence_square,
                "centered receipt Hodge gap",
            )?;
            let scale = loss.max(final_observation.gradient_square);
            if gap.abs() > 1e-10 * scale {
                return Err(Error::ObservationHodge { gap, scale });
            }
            write_observation(
                writer,
                resources,
                case,
                &ledger,
                final_observation,
                Some(gap),
            )?;
        }
    }
    let summary = Summary {
        case,
        ledger,
        enstrophy: final_observation.enstrophy,
        seconds: clock.elapsed().as_secs_f64(),
        observation_cells: resources.observation_spent - observed_start,
    };
    println!(
        "centered_be {}: n={:?} dt={:.8} E0={:.12e} E={:.12e} B={:.12e} P={:.12e} B/E0={:.9} share={:.9} Z={:.12e} residual={:.3e} closure={:.3e} iterations={} operations={} workspace_slots={} observation_cells={} seconds={:.3}",
        summary.case.label,
        summary.case.shape,
        summary.case.timestep,
        ledger.initial,
        ledger.energy,
        ledger.values[0],
        ledger.values[1],
        ledger.values[0] / ledger.initial,
        ledger.values[0] / (ledger.values[0] + ledger.values[1]),
        summary.enstrophy,
        ledger.max_residual,
        ledger.closure,
        ledger.max_iterations,
        ledger.operations,
        ledger.workspace,
        summary.observation_cells,
        summary.seconds
    );
    Ok(summary)
}

pub(super) fn advance<'s, 'a>(
    state: &'s mut StokesState3<'a>,
    ledger: &mut Ledger,
    limits: CenteredTransport3Limits,
    dt: f64,
    resources: &mut Resources,
) -> Result<navier::cartesian::CenteredTransport3Outcome<'s, 'a>, Error> {
    let op = state.current().velocity().operator();
    let prepared = state.prepare_centered_transport(
        op.force(runner::zeros(op.grid().face_count())?)?,
        dt,
        limits,
        &mut resources.numerical,
    )?;
    let next = ledger.append(prepared.receipt())?;
    let outcome = prepared.commit();
    *ledger = next;
    Ok(outcome)
}

pub(super) fn write_header(
    writer: &mut impl Write,
    resources: &mut Resources,
) -> Result<(), Error> {
    resources.output(writer,b"method,case,nx,ny,nz,step,time_s,dt_s,nu_m2_s,E0_m5_s2,E_m5_s2,B_m5_s2,P_m5_s2,Q_m5_s2,Wr_m5_s2,Wp_m5_s2,Wf_m5_s2,defect_m5_s2,abs_defect_m5_s2,abs_Q_m5_s2,abs_Wr_m5_s2,abs_Wp_m5_s2,closure_m5_s2,Z_m3_s2,divnorm_m3_s2,hodge_m3_s2,receipt_hodge_m3_s2,max_iterations,residual_max,cfl_max,operations,workspace_slots\n")
}
fn write_observation(
    writer: &mut impl Write,
    resources: &mut Resources,
    case: Case,
    l: &Ledger,
    o: observation::Observation,
    gap: Option<f64>,
) -> Result<(), Error> {
    let mut row = Row::new();
    write!(
        &mut row,
        "centered_be,{},{},{},{},{},{:.17e},{:.17e},{:.17e}",
        case.label,
        case.shape[0],
        case.shape[1],
        case.shape[2],
        l.steps,
        l.time,
        case.timestep,
        runner::VISCOSITY
    )
    .map_err(|_| Error::OutputFormat)?;
    for x in [
        l.initial,
        l.energy,
        l.values[0],
        l.values[1],
        l.values[2],
        l.values[3],
        l.values[4],
        l.values[5],
        l.values[6],
        l.values[7],
        l.values[8],
        l.values[9],
        l.values[10],
        l.closure,
        o.enstrophy,
        o.divergence_square,
        o.hodge_gap,
    ] {
        write!(&mut row, ",{x:.17e}").map_err(|_| Error::OutputFormat)?;
    }
    write!(&mut row, ",").map_err(|_| Error::OutputFormat)?;
    if let Some(gap) = gap {
        write!(&mut row, "{gap:.17e}").map_err(|_| Error::OutputFormat)?;
    }
    writeln!(
        &mut row,
        ",{},{:.17e},{:.17e},{},{}",
        l.max_iterations, l.max_residual, l.max_cfl, l.operations, l.workspace
    )
    .map_err(|_| Error::OutputFormat)?;
    resources.output(writer, row.as_bytes())
}

pub(super) fn matrix(resources: &mut Resources, writer: &mut impl Write) -> Result<(), Error> {
    let base = Case {
        label: "space16",
        shape: [16; 3],
        steps: 32,
        timestep: 1.0 / 128.0,
        stride: 4,
    };
    execute(base, resources, writer)?;
    let fine = execute(
        Case {
            label: "space24",
            shape: [24; 3],
            ..base
        },
        resources,
        writer,
    )?;
    let half = execute(
        Case {
            label: "time24_half",
            steps: 64,
            timestep: 1.0 / 256.0,
            ..fine.case
        },
        resources,
        writer,
    )?;
    let energy = (half.ledger.energy - fine.ledger.energy).abs() / fine.ledger.initial;
    let physical = (half.ledger.values[1] - fine.ledger.values[1]).abs() / fine.ledger.initial;
    println!(
        "centered_be timestep contamination/E0: energy={energy:.12e} physical={physical:.12e}"
    );
    if energy >= 0.005 {
        return Err(Error::LedgerLimit {
            quantity: "centered energy time contamination (strict)",
            actual: energy,
            limit: 0.005,
        });
    }
    if physical >= 0.01 {
        return Err(Error::LedgerLimit {
            quantity: "centered physical time contamination (strict)",
            actual: physical,
            limit: 0.01,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn centered_comparison_has_its_own_schema_and_cadence_independent_ledger() {
        let mut reference = None;
        for stride in [1, 3] {
            let case = Case {
                label: "test",
                shape: [4, 5, 6],
                steps: 4,
                timestep: 1.0 / 256.0,
                stride,
            };
            let mut resources = Resources::new();
            let mut csv = Vec::new();
            write_header(&mut csv, &mut resources).unwrap();
            let summary = execute(case, &mut resources, &mut csv).unwrap();
            assert!(summary.ledger.values[0] > 0.0 && summary.ledger.values[1] > 0.0);
            assert_eq!(summary.ledger.values[5], 0.0);
            assert!(summary.ledger.closure.abs() < 1e-9 * summary.ledger.initial);
            let value = format!("{:?}", summary.ledger);
            if let Some(previous) = &reference {
                assert_eq!(&value, previous);
            } else {
                reference = Some(value);
            }
            let csv = String::from_utf8(csv).unwrap();
            let mut lines = csv.lines();
            let header: Vec<_> = lines.next().unwrap().split(',').collect();
            assert_eq!(header[0], "method");
            assert!(header.contains(&"B_m5_s2"));
            assert!(!header.contains(&"U_m5_s2") && !header.contains(&"F_m5_s2"));
            for line in lines {
                let cells: Vec<_> = line.split(',').collect();
                assert_eq!(cells.len(), header.len());
                assert_eq!(cells[0], "centered_be");
            }
        }
    }
    #[test]
    fn centered_comparison_refusal_keeps_both_source_and_ledger() {
        let op = runner::operator([4, 5, 6]).unwrap();
        let mut resources = Resources::new();
        let mut state = op
            .state(
                runner::initial_velocity(op.grid()).unwrap(),
                runner::zeros(op.grid().cells()).unwrap(),
                0.0,
            )
            .unwrap();
        let initial =
            observation::measure(&op, state.current().velocity(), &mut resources).unwrap();
        let mut ledger = Ledger::new(initial.energy).unwrap();
        let words: Vec<_> = state
            .current()
            .velocity()
            .as_slice()
            .iter()
            .map(|x| x.to_bits())
            .collect();
        let original = format!("{ledger:?}");
        let before = resources.numerical.remaining();
        let mut limits = policy(&op, initial.energy);
        limits.temporal_loss = 0.0;
        assert!(advance(&mut state, &mut ledger, limits, 1.0 / 256.0, &mut resources).is_err());
        assert_eq!(state.current().step(), 0);
        assert_eq!(
            state
                .current()
                .velocity()
                .as_slice()
                .iter()
                .map(|x| x.to_bits())
                .collect::<Vec<_>>(),
            words
        );
        assert_eq!(format!("{ledger:?}"), original);
        assert!(resources.numerical.remaining() < before);
    }
}

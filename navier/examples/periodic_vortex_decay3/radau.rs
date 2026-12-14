//! Explicit comparison protocol. It has no donor U/F columns or predictor ledger.
use super::runner::{self, Case, Error, Resources, Row, finite, ledger::Sum, observation};
use navier::cartesian::{
    PeriodicStokes3, RadauTransport3Forcing, RadauTransport3Limits, RadauTransport3Receipt,
    RadauTransport3Stage, Stokes3Limits, StokesState3,
};
use std::{fmt::Write as _, io::Write, time::Instant};

pub(super) fn policy(op: &PeriodicStokes3, energy: f64) -> RadauTransport3Limits {
    RadauTransport3Limits {
        endpoint: Stokes3Limits {
            workspace_values: 192 * op.grid().cells() + 32768,
            momentum: 1e-11,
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
        external_work: 0.0,
        temporal_loss: 0.01 * energy,
        stage_reconstruction: 1e-11,
        derivative_rounding: 1e-10,
        native_work: 1e-8,
        stage_time_error: 1e-12,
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
    sums: [Sum; 16],
    pub(super) values: [f64; 16],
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
            sums: [Sum::default(); 16],
            values: [0.0; 16],
            closure: 0.0,
        })
    }
    pub(super) fn append(self, r: &RadauTransport3Receipt<'_>) -> Result<Self, Error> {
        if r.step() != self.steps.checked_add(1).ok_or(Error::Count)?
            || r.times().source.to_bits() != self.time.to_bits()
        {
            return Err(Error::Continuity("radau step/time"));
        }
        let w = r.diagnostics().work();
        bound(
            "radau source energy continuity",
            (w.source_energy - self.energy).abs(),
            1e-10 * self.initial,
        )?;
        if [
            RadauTransport3Stage::OneThird,
            RadauTransport3Stage::Endpoint,
        ]
        .into_iter()
        .any(|s| r.forcing().at(s).as_slice().iter().any(|f| *f != 0.0))
            || w.external_work != 0.0
        {
            return Err(Error::ExternalForce);
        }
        let mut next = self;
        // B, P, Q, Wr, Wp, external, defect, |defect|, |Q|, |Wr|, |Wp|.
        for (sum, value) in next.sums.iter_mut().zip([
            w.temporal_dissipation,
            w.viscous_loss,
            w.divergence_work,
            w.residual_work,
            w.pressure_work,
            w.external_work,
            w.defect,
            w.defect.abs(),
            w.absolute_divergence_work,
            w.absolute_residual_work,
            w.absolute_pressure_work,
            w.derivative_rounding_work,
            w.absolute_derivative_rounding_work,
            w.residual_rounding_work,
            w.absolute_residual_rounding_work,
            w.absolute_external_work,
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
            "radau trajectory closure",
            next.closure.abs(),
            1e-9 * self.initial,
        )?;
        bound("radau absolute defect", v[7], 1e-8 * self.initial)?;
        bound(
            "radau absolute correction",
            v[8] + v[9] + v[10] + v[12] + v[14],
            1e-8 * self.initial,
        )?;
        bound("radau temporal T/E0", v[0] / self.initial, 0.025)?;
        let loss = v[0] + v[1];
        if loss > 0.0 && v[0] / loss >= 0.01 {
            return Err(Error::LedgerLimit {
                quantity: "radau numerical loss share (strict)",
                actual: v[0] / loss,
                limit: 0.01,
            });
        }
        next.energy = w.energy;
        next.time = r.times().endpoint;
        next.steps = r.step();
        next.last_viscous_rate = finite(
            r.diagnostics()
                .stage_work(RadauTransport3Stage::Endpoint)
                .viscous_loss
                / (r.timestep() * 0.25),
            "radau endpoint viscous rate",
        )?;
        next.operations = self
            .operations
            .checked_add(r.operations())
            .ok_or(Error::Count)?;
        next.workspace = self.workspace.max(r.workspace_values());
        next.max_iterations = self.max_iterations.max(r.iterations().len());
        next.max_residual = self.max_residual.max(
            [
                RadauTransport3Stage::OneThird,
                RadauTransport3Stage::Endpoint,
            ]
            .into_iter()
            .map(|s| r.diagnostics().maximum_momentum(s))
            .fold(0.0_f64, f64::max),
        );
        next.maximum_divergence = self.maximum_divergence.max(
            [
                RadauTransport3Stage::OneThird,
                RadauTransport3Stage::Endpoint,
            ]
            .into_iter()
            .map(|s| r.diagnostics().maximum_divergence(s))
            .fold(0.0_f64, f64::max),
        );
        next.max_cfl = self.max_cfl.max(r.source_cfl()).max(
            r.iterations()
                .iter()
                .fold(0.0_f64, |m, i| i.outgoing_cfl.into_iter().fold(m, f64::max)),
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

#[derive(Debug)]
struct Summary {
    case: Case,
    ledger: Ledger,
    enstrophy: f64,
    seconds: f64,
    observation_cells: u64,
    velocity: Vec<f64>,
}
fn execute(
    case: Case,
    resources: &mut Resources,
    writer: &mut impl Write,
) -> Result<Summary, Error> {
    if case.shape.into_iter().any(|n| !(3..=24).contains(&n))
        || !(1..=256).contains(&case.steps)
        || !(1..=256).contains(&case.stride)
        || !case.timestep.is_finite()
        || case.timestep <= 0.0
        || case.steps as f64 * case.timestep > 0.25
    {
        return Err(Error::Case);
    }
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
                "radau receipt Hodge gap",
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
    let mut velocity = Vec::new();
    velocity
        .try_reserve_exact(state.current().velocity().as_slice().len())
        .map_err(|_| Error::Allocation)?;
    velocity.extend_from_slice(state.current().velocity().as_slice());
    let summary = Summary {
        case,
        ledger,
        velocity,
        enstrophy: final_observation.enstrophy,
        seconds: clock.elapsed().as_secs_f64(),
        observation_cells: resources.observation_spent - observed_start,
    };
    println!(
        "radau_iia3 {}: n={:?} dt={:.8} E0={:.12e} E={:.12e} T={:.12e} P={:.12e} T/E0={:.9} share={:.9} Z={:.12e} residual={:.3e} closure={:.3e} iterations={} operations={} workspace_slots={} observation_cells={} seconds={:.3}",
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
    limits: RadauTransport3Limits,
    dt: f64,
    resources: &mut Resources,
) -> Result<navier::cartesian::RadauTransport3Outcome<'s, 'a>, Error> {
    let op = state.current().velocity().operator();
    let prepared = state.prepare_radau_transport(
        RadauTransport3Forcing::new(
            op.force(runner::zeros(op.grid().face_count())?)?,
            op.force(runner::zeros(op.grid().face_count())?)?,
        ),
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
    resources.output(writer,b"method,case,nx,ny,nz,step,time_s,dt_s,nu_m2_s,E0_m5_s2,E_m5_s2,T_m5_s2,P_m5_s2,Q_m5_s2,Wr_m5_s2,Wp_m5_s2,Wf_m5_s2,defect_m5_s2,abs_defect_m5_s2,abs_Q_m5_s2,abs_Wr_m5_s2,abs_Wp_m5_s2,kappa_round_work_m5_s2,abs_kappa_round_work_m5_s2,residual_round_work_m5_s2,abs_residual_round_work_m5_s2,abs_Wf_m5_s2,closure_m5_s2,Z_m3_s2,divnorm_m3_s2,hodge_m3_s2,receipt_hodge_m3_s2,max_iterations,residual_max,cfl_max,operations,workspace_slots\n")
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
        "radau_iia3,{},{},{},{},{},{:.17e},{:.17e},{:.17e}",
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
        l.values[11],
        l.values[12],
        l.values[13],
        l.values[14],
        l.values[15],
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

/// Empirical fixed-grid reference comparison, not an autonomous continuum oracle.
fn rms(a: &[f64], b: &[f64]) -> Result<f64, Error> {
    if a.len() != b.len() {
        return Err(Error::Count);
    }
    finite(
        (a.iter().zip(b).map(|(a, b)| (a - b).powi(2)).sum::<f64>() / a.len() as f64).sqrt(),
        "radau field RMS",
    )
}
fn be_reference(case: Case, resources: &mut Resources) -> Result<(Vec<f64>, u64), Error> {
    let op = runner::operator(case.shape)?;
    let n = op.grid().cells();
    let mut state = op.state(runner::initial_velocity(op.grid())?, runner::zeros(n)?, 0.0)?;
    let initial = observation::measure(&op, state.current().velocity(), resources)?;
    let mut ledger = super::centered::Ledger::new(initial.energy)?;
    let l = super::centered::policy(&op, initial.energy);
    let before = resources.numerical.remaining();
    let clock = Instant::now();
    for _ in 0..case.steps {
        super::centered::advance(&mut state, &mut ledger, l, case.timestep, resources)?;
    }
    let mut u = Vec::new();
    u.try_reserve_exact(state.current().velocity().as_slice().len())
        .map_err(|_| Error::Allocation)?;
    u.extend_from_slice(state.current().velocity().as_slice());
    println!(
        "radau comparator centered_be n={:?} dt={} T=.25 operations={} seconds={:.3} E0={:.17e} E={:.17e}",
        case.shape,
        case.timestep,
        before - resources.numerical.remaining(),
        clock.elapsed().as_secs_f64(),
        ledger.initial,
        ledger.energy
    );
    Ok((u, before - resources.numerical.remaining()))
}
pub(super) fn matrix(resources: &mut Resources, writer: &mut impl Write) -> Result<(), Error> {
    let case = Case {
        label: "cost16_coarse",
        shape: [16; 3],
        steps: 8,
        timestep: 1.0 / 32.0,
        stride: 4,
    };
    let coarse = execute(case, resources, writer)?;
    let half16 = execute(
        Case {
            label: "time16_half",
            steps: 16,
            timestep: 1.0 / 64.0,
            ..case
        },
        resources,
        writer,
    )?;
    let quarter16 = execute(
        Case {
            label: "time16_quarter",
            steps: 32,
            timestep: 1.0 / 128.0,
            ..case
        },
        resources,
        writer,
    )?;
    let reference = execute(
        Case {
            label: "reference16_256",
            steps: 64,
            timestep: 1.0 / 256.0,
            stride: 16,
            ..case
        },
        resources,
        writer,
    )?;
    let fine_reference = execute(
        Case {
            label: "reference16_512",
            steps: 128,
            timestep: 1.0 / 512.0,
            stride: 32,
            ..case
        },
        resources,
        writer,
    )?;
    let (be, be_operations) = be_reference(
        Case {
            label: "be16_comparator",
            steps: 32,
            timestep: 1.0 / 128.0,
            ..case
        },
        resources,
    )?;
    println!(
        "radau16 refinement actual final-field RMS coarse_to_half={:.17e} half_to_quarter={:.17e}; reference accuracy is qualified only for the matched-cost pair",
        rms(&coarse.velocity, &half16.velocity)?,
        rms(&half16.velocity, &quarter16.velocity)?
    );
    let check_reference = |a: &Summary, b: &Summary| -> Result<(f64, f64, f64), Error> {
        let radau_error = rms(&coarse.velocity, &b.velocity)?;
        let be_error = rms(&be, &b.velocity)?;
        let change = rms(&a.velocity, &b.velocity)?;
        Ok((radau_error, be_error, change))
    };
    let mut comparison = check_reference(&reference, &fine_reference)?;
    if comparison.2 >= 0.01 * comparison.0.min(comparison.1) {
        let finest = execute(
            Case {
                label: "reference16_1024",
                steps: 256,
                timestep: 1.0 / 1024.0,
                stride: 64,
                ..case
            },
            resources,
            writer,
        )?;
        comparison = check_reference(&fine_reference, &finest)?;
    }
    println!(
        "radau matched cost/field n16 coarse_error={:.17e} be_error={:.17e} empirical_reference_change={:.17e} reference_fraction={:.17e} credit_ratio={:.17e}",
        comparison.0,
        comparison.1,
        comparison.2,
        comparison.2 / comparison.0.min(comparison.1),
        coarse.ledger.operations as f64 / be_operations as f64
    );
    if comparison.2 >= 0.01 * comparison.0.min(comparison.1) {
        return Err(Error::LedgerLimit {
            quantity: "radau empirical reference field change (strict)",
            actual: comparison.2,
            limit: 0.01 * comparison.0.min(comparison.1),
        });
    }
    bound(
        "radau matched field error ratio",
        comparison.0 / comparison.1,
        0.25,
    )?;
    bound(
        "radau matched actual credit ratio",
        coarse.ledger.operations as f64 / be_operations as f64,
        1.25,
    )?;
    // Release n16 fields before increasing the live case size.
    drop(coarse);
    drop(half16);
    drop(quarter16);
    drop(reference);
    drop(fine_reference);
    drop(be);
    let fine = execute(
        Case {
            label: "space24",
            shape: [24; 3],
            steps: 16,
            timestep: 1.0 / 64.0,
            stride: 4,
        },
        resources,
        writer,
    )?;
    let half = execute(
        Case {
            label: "time24_half",
            shape: [24; 3],
            steps: 32,
            timestep: 1.0 / 128.0,
            stride: 4,
        },
        resources,
        writer,
    )?;
    let energy = (half.ledger.energy - fine.ledger.energy).abs() / fine.ledger.initial;
    let physical = (half.ledger.values[1] - fine.ledger.values[1]).abs() / fine.ledger.initial;
    println!("radau_iia3 timestep contamination/E0: energy={energy:.17e} physical={physical:.17e}");
    if energy >= 0.001 {
        return Err(Error::LedgerLimit {
            quantity: "radau energy time contamination (strict)",
            actual: energy,
            limit: 0.001,
        });
    }
    if physical >= 0.002 {
        return Err(Error::LedgerLimit {
            quantity: "radau physical time contamination (strict)",
            actual: physical,
            limit: 0.002,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn radau_cumulative_refusal_and_output_failure_preserve_their_actual_commit_boundaries() {
        use navier::cartesian::{Grid3, GridLimits};
        let op = PeriodicStokes3::new(
            Grid3::new(
                [4; 3],
                [4.0; 3],
                GridLimits {
                    cells: 64,
                    faces: 192,
                },
            )
            .unwrap(),
            2.0,
        )
        .unwrap();
        let mut initial = runner::zeros(192).unwrap();
        for z in 0..4 {
            for y in 0..4 {
                for x in 0..4 {
                    initial[x + 4 * (y + 4 * z)] = if y % 2 == 0 { 0.01 } else { -0.01 };
                }
            }
        }
        let mut state = op.state(initial, runner::zeros(64).unwrap(), 0.0).unwrap();
        let mut resources = Resources::new();
        let o = observation::measure(&op, state.current().velocity(), &mut resources).unwrap();
        let mut ledger = Ledger::new(o.energy).unwrap();
        advance(
            &mut state,
            &mut ledger,
            policy(&op, o.energy),
            1.0 / 800.0,
            &mut resources,
        )
        .unwrap();
        let snapshot = |state: &StokesState3<'_>| format!("{:?}", state);
        let words = snapshot(&state);
        let old = format!("{ledger:?}");
        let before = resources.numerical.remaining();
        let mut l = policy(&op, o.energy);
        l.temporal_loss = o.energy;
        let error = advance(&mut state, &mut ledger, l, 1.1 / 8.0, &mut resources).unwrap_err();
        assert!(
            matches!(
                error,
                Error::LedgerLimit {
                    quantity: "radau numerical loss share (strict)",
                    ..
                }
            ),
            "{error:?}"
        );
        assert_eq!(snapshot(&state), words);
        assert_eq!(format!("{ledger:?}"), old);
        assert!(resources.numerical.remaining() < before);
        struct Failing;
        impl std::io::Write for Failing {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("deliberate writer failure"))
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let o = observation::measure(&op, state.current().velocity(), &mut resources).unwrap();
        let rows = resources.rows_spent;
        assert!(
            write_observation(
                &mut Failing,
                &mut resources,
                Case {
                    label: "writer",
                    shape: [4; 3],
                    steps: 1,
                    timestep: 1.0 / 800.0,
                    stride: 1
                },
                &ledger,
                o,
                None
            )
            .is_err()
        );
        assert_eq!(snapshot(&state), words);
        assert_eq!(format!("{ledger:?}"), old);
        assert_eq!(resources.rows_spent, rows + 1);
        assert_eq!(state.current().step(), 1);
    }

    #[test]
    fn radau_comparison_has_its_own_schema_and_cadence_independent_ledger() {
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
            let value = (
                format!("{:?}", summary.ledger),
                summary
                    .velocity
                    .iter()
                    .map(|x| x.to_bits())
                    .collect::<Vec<_>>(),
            );
            if let Some(previous) = &reference {
                assert_eq!(&value, previous);
            } else {
                reference = Some(value);
            }
            let csv = String::from_utf8(csv).unwrap();
            let mut lines = csv.lines();
            let header: Vec<_> = lines.next().unwrap().split(',').collect();
            assert_eq!(header[0], "method");
            assert!(header.contains(&"T_m5_s2"));
            assert!(!header.contains(&"U_m5_s2") && !header.contains(&"F_m5_s2"));
            for line in lines {
                let cells: Vec<_> = line.split(',').collect();
                assert_eq!(cells.len(), header.len());
                assert_eq!(cells[0], "radau_iia3");
            }
        }
    }
    #[test]
    fn radau_comparison_refusal_keeps_both_source_and_ledger() {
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

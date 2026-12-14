#[path = "owned_episode/episode.rs"]
mod episode;

use std::{
    error::Error,
    ffi::OsString,
    fs::File,
    io::{self, Write},
    path::{Path, PathBuf},
};

use episode::{
    OwnerFlow, POST_RELEASE_MIN_CHANGE, Run, SCENARIOS, Scenario, Snapshot, TOTAL_AMOUNT,
    TOTAL_TOLERANCE, Trace, audit_matches_physical_return, field_change, run_scenario,
};
use navier::hybrid::{AuditedReleaseError, HybridError, State, program::Termination};

fn arguments(args: impl IntoIterator<Item = OsString>) -> io::Result<Option<PathBuf>> {
    let mut args = args.into_iter();
    match (args.next(), args.next(), args.next()) {
        (None, None, None) => Ok(None),
        (Some(flag), Some(path), None)
            if flag == "--csv"
                && !path.is_empty()
                && !path.to_str().is_some_and(|path| path.starts_with('-')) =>
        {
            Ok(Some(PathBuf::from(path)))
        }
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: owned_episode [--csv PATH]; PATH must name a new file",
        )),
    }
}

fn snapshot(out: &mut impl Write, phase: &str, snapshot: &Snapshot) -> io::Result<()> {
    writeln!(
        out,
        "  {phase}: t={:.2}s total={:.15}mol packet={:?} marking={:?} actions={} attempts={} accepted={} checks={} fuel={} audits={}",
        snapshot.state.time(),
        snapshot.state.total_salt(),
        snapshot.state.particle(),
        snapshot.marking,
        snapshot.actions,
        snapshot.delays.attempts,
        snapshot.delays.accepted,
        snapshot.checks,
        snapshot.fuel,
        snapshot.audits,
    )
}

fn render_run(out: &mut impl Write, run: &Run) -> io::Result<()> {
    snapshot(out, "before", &run.before)?;
    match &run.execution {
        Err(error) => writeln!(
            out,
            "  {}: ReturnedAllocationRefusal detail={error}; receiver_skipped=true",
            run.label
        )?,
        Ok(execution) => {
            writeln!(
                out,
                "  {}: source={} cancellation_polls={} committed_prefix={}",
                run.label,
                run.source_instructions,
                run.cancellation_checks,
                execution.steps.len()
            )?;
            for step in &execution.steps {
                writeln!(
                    out,
                    "    instruction={} receipt={:?} exact_inventory={} readout={:?}",
                    step.instruction,
                    step.receipt.measured.occurrence,
                    step.receipt.inventory.is_exact(),
                    step.readout
                )?;
            }
            match &execution.termination {
                Termination::Completed(Ok((retired, acceptance, audit))) => writeln!(
                    out,
                    "    CompletedReceiverOk release={:?} retired_packet={:?} audit_matches_return={:?} exact_release_numerator_zero={}",
                    acceptance.occurrence,
                    retired.particle(),
                    audit_matches_physical_return(run),
                    audit.numerator().is_zero()
                )?,
                Termination::Completed(Err(error)) => {
                    writeln!(out, "    CompletedReceiverErr detail={error}")?;
                }
                Termination::Cancelled { next } => {
                    writeln!(
                        out,
                        "    UpstreamCancelled next={next}; receiver_skipped=true"
                    )?;
                }
                Termination::FuelExhausted { next } => {
                    writeln!(
                        out,
                        "    UpstreamFuelExhausted next={next}; receiver_skipped=true"
                    )?;
                }
                Termination::Refused { instruction, error } => writeln!(
                    out,
                    "    UpstreamRefused instruction={instruction} detail={error}; receiver_skipped=true"
                )?,
            }
        }
    }
    snapshot(out, "returned", &run.after)?;
    write!(out, "    field_mol[{}]=", run.after.state.dissolved().len())?;
    for amount in run.after.state.dissolved() {
        write!(out, " {amount:.8}")?;
    }
    writeln!(out)
}

fn render_trace(out: &mut impl Write, trace: &Trace) -> io::Result<()> {
    let first = trace.runs.first().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "an episode has no returned call",
        )
    })?;
    if trace
        .runs
        .last()
        .is_some_and(|run| Snapshot::observe(&trace.returned) != run.after)
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "the recorded endpoint differs from the actual returned owner",
        ));
    }
    writeln!(
        out,
        "\n{} cells={} calls={}",
        trace.scenario.name(),
        first.before.state.dissolved().len(),
        trace.runs.len()
    )?;
    if matches!(trace.scenario, Scenario::Dimension65) {
        writeln!(out, "  empty source; release audit snapshot limit=64 cells")?;
    }
    for (index, run) in trace.runs.iter().enumerate() {
        if index == 1 {
            match trace.flow {
                OwnerFlow::ReturnedOwner => {
                    writeln!(
                        out,
                        "  continuation: actual full returned owner; credit_inflow=0"
                    )?;
                }
                OwnerFlow::NewAuditCredit { inflow, discarded } => writeln!(
                    out,
                    "  external intervention: actual returned control; audit_grant={inflow} discarded_audit={discarded}; control_refuel=0; full_owner_endpoint_changed=true"
                )?,
                OwnerFlow::OneCall => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "a second call has no declared owner flow",
                    ));
                }
            }
        }
        render_run(out, run)?;
    }
    if matches!(trace.scenario, Scenario::PostReleaseEvolution) {
        if let Some(second) = trace.runs.get(1)
            && first.execution.as_ref().is_ok_and(|execution| {
                matches!(execution.termination, Termination::Completed(Ok(_)))
            })
            && second
                .execution
                .as_ref()
                .is_ok_and(|execution| !execution.steps.is_empty())
        {
            let (changed, norm) =
                field_change(&first.after.state, &second.after.state).map_err(io::Error::other)?;
            let no_second_deposit = second.execution.as_ref().is_ok_and(|execution| {
                matches!(
                    execution.termination,
                    Termination::Completed(Err(AuditedReleaseError::Preparation(
                        HybridError::Selection(_)
                    )))
                )
            }) && second.after.state.particle().is_none()
                && second.after.actions == 0
                && second.after.marking == [0]
                && (second.after.state.total_salt() - TOTAL_AMOUNT).abs() <= TOTAL_TOLERANCE;
            writeln!(
                out,
                "  post-release transport: changed_words={changed}/16 linf_mol={norm:.15} change_above_fixture_min={} no_second_stock_deposit={no_second_deposit}",
                norm > POST_RELEASE_MIN_CHANGE,
            )?;
        } else {
            writeln!(out, "  post-release transport: comparison was not reached")?;
        }
    }
    Ok(())
}

fn csv_state(
    out: &mut impl Write,
    trace: &Trace,
    run: &Run,
    phase: &str,
    state: &State,
) -> io::Result<()> {
    for (cell, amount) in state.dissolved().iter().enumerate() {
        write!(
            out,
            "{},{},{},{:.17},{},{:.17},{:016x},{:.17}",
            trace.scenario.name(),
            run.label,
            phase,
            state.time(),
            cell,
            amount,
            amount.to_bits(),
            state.total_salt(),
        )?;
        if let Some(packet) = state.particle() {
            writeln!(out, ",{:.17},{:.17}", packet.position, packet.salt_amount)?;
        } else {
            writeln!(out, ",,")?;
        }
    }
    Ok(())
}

fn write_csv(path: &Path, traces: &[Trace]) -> io::Result<()> {
    let mut out = io::BufWriter::new(File::create_new(path)?);
    writeln!(
        out,
        "trace,call,phase,time_s,cell_index,field_salt_pairs_mol,field_binary64_bits_hex,total_salt_pairs_mol,packet_position_m,packet_salt_pairs_mol"
    )?;
    for trace in traces {
        for run in &trace.runs {
            csv_state(&mut out, trace, run, "before", &run.before.state)?;
            csv_state(&mut out, trace, run, "returned", &run.after.state)?;
            if let Ok(execution) = &run.execution
                && let Termination::Completed(Ok((retired, _, _))) = &execution.termination
            {
                csv_state(&mut out, trace, run, "release-source-receipt", retired)?;
            }
        }
    }
    out.flush()
}

fn main() -> Result<(), Box<dyn Error>> {
    let csv_path = arguments(std::env::args_os().skip(1))?;
    let traces = SCENARIOS
        .into_iter()
        .map(|scenario| {
            run_scenario(scenario).map_err(|error| format!("{}: {error}", scenario.name()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(path) = csv_path {
        write_csv(&path, &traces).map_err(|error| {
            io::Error::new(
                error.kind(),
                format!("writing CSV {}: {error}", path.display()),
            )
        })?;
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    writeln!(
        out,
        "Owned ring episodes: transport, observed horizons, audited stock release and returned-owner continuation."
    )?;
    writeln!(
        out,
        "Units: time=s, packet position=m, field/stock/total=mol salt pairs."
    )?;
    writeln!(
        out,
        "Nine fixed traces: at most 65 cells, 3 instructions per source and 2 calls per trace."
    )?;
    for trace in &traces {
        render_trace(&mut out, trace)?;
    }
    out.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{arguments, write_csv};
    use std::{
        ffi::OsString,
        fs,
        io::{self, Write},
        time::{SystemTime, UNIX_EPOCH},
    };

    #[test]
    fn cli_rejects_missing_extra_and_malformed_arguments() {
        assert!(arguments([]).expect("no arguments").is_none());
        assert_eq!(
            arguments([OsString::from("--csv"), OsString::from("new.csv")]).expect("CSV path"),
            Some("new.csv".into())
        );
        for args in [
            vec!["--csv"],
            vec!["--unknown"],
            vec!["--csv", ""],
            vec!["--csv", "--unknown"],
            vec!["--csv", "new.csv", "extra"],
            vec!["new.csv"],
        ] {
            assert_eq!(
                arguments(args.into_iter().map(OsString::from))
                    .expect_err("invalid arguments")
                    .kind(),
                io::ErrorKind::InvalidInput,
            );
        }
    }

    #[test]
    fn csv_refuses_to_overwrite_existing_output() -> Result<(), Box<dyn std::error::Error>> {
        let nonce = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let path = std::env::temp_dir().join(format!(
            "navier-owned-episode-{}-{nonce}.csv",
            std::process::id()
        ));
        let mut existing = fs::File::create_new(&path)?;
        struct Remove(std::path::PathBuf);
        impl Drop for Remove {
            fn drop(&mut self) {
                let _ = fs::remove_file(&self.0);
            }
        }
        let _remove = Remove(path.clone());
        existing.write_all(b"retain this exact output\n")?;
        existing.flush()?;
        drop(existing);
        let error = write_csv(&path, &[]).expect_err("existing output must be refused");
        assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(fs::read(&path)?, b"retain this exact output\n");
        Ok(())
    }
}

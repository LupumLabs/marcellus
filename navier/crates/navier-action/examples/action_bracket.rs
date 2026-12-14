//! End-to-end certified action bracket demonstration.
//!
//! Synthesizes untrusted polynomial dual and primal witnesses, verifies every
//! sign obligation through `navier_arith::unit_sign`, and commits each certified
//! bracket through `navier_core::Owner` under a single shared `WorkBudget`.

use std::process::ExitCode;

use navier_action::CertifiedBracket;
use navier_action::benchmarks::{
    run_anisotropic_corner, run_forced_jump, run_one_cell_radial, run_two_cell_stopping,
};
use navier_action::producer::ProducerError;
use navier_core::{Owner, PrepareError, WorkBudget, WorkUsage};

type BenchmarkFn =
    fn(WorkBudget) -> Result<(CertifiedBracket, WorkUsage, WorkUsage), ProducerError>;

fn run_one_cell_radial_deg8(
    budget: WorkBudget,
) -> Result<(CertifiedBracket, WorkUsage, WorkUsage), ProducerError> {
    run_one_cell_radial(8, 1_000_000_000, budget)
}

fn main() -> ExitCode {
    let mut ledger = Owner::new(
        Vec::<(&'static str, CertifiedBracket)>::new(),
        WorkBudget::new(1_000_000_000, 2_000, 16),
    );

    let runs: [(&'static str, BenchmarkFn); 4] = [
        ("forced_jump", run_forced_jump),
        ("anisotropic_corner", run_anisotropic_corner),
        ("two_cell_stopping(1/8)", run_two_cell_stopping),
        ("one_cell_radial(deg=8)", run_one_cell_radial_deg8),
    ];

    for (name, run_bench) in runs {
        let outcome = ledger
            .prepare::<(), ProducerError>(|state, meter| {
                let remaining = meter.remaining_budget();
                let (bracket, u_lo, u_hi) = match run_bench(remaining) {
                    Ok(res) => res,
                    Err(err) => {
                        meter
                            .charge(err.replay_usage())
                            .map_err(PrepareError::Budget)?;
                        return Err(PrepareError::Rejected(err));
                    }
                };
                meter.charge(u_lo).map_err(PrepareError::Budget)?;
                meter.charge(u_hi).map_err(PrepareError::Budget)?;
                let mut next = state.clone();
                next.push((name, bracket));
                Ok((next, ()))
            })
            .map(|prepared| prepared.commit());

        match outcome {
            Ok(receipt) => {
                let entry = &ledger.state().last().unwrap().1;
                let (lo, hi, rel) = entry.display_f64();
                let rel_str = rel
                    .map(|r| format!("{r:.3e}"))
                    .unwrap_or_else(|| "undef".to_string());
                let sign_checks = entry.lower().sign_checks() + entry.upper().sign_checks();
                println!(
                    "[{rev}] {name:24} exact={exact:<5} lower={lo:.12} upper={hi:.12} rel_gap={rel_str} sign_checks={sign_checks} words={words}",
                    rev = receipt.revision,
                    exact = entry.is_exact(),
                    words = receipt.charged.read_words,
                );
            }
            Err(err) => {
                let c = ledger.counters();
                let u = ledger.meter().used();
                eprintln!(
                    "Refused {name}: {err} | committed={}/{} refused={} | reads={} words, rounds={}, actions={}",
                    c.committed, c.attempted, c.refused, u.read_words, u.rounds, u.actions
                );
                return ExitCode::FAILURE;
            }
        }
    }

    let c = ledger.counters();
    let u = ledger.meter().used();
    println!(
        "Committed {}/{} brackets | total reads={} words, rounds={}, actions={}",
        c.committed, c.attempted, u.read_words, u.rounds, u.actions
    );
    ExitCode::SUCCESS
}

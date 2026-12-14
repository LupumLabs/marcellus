//! Pure-Rust Max proof extractor unifying `merci::capture` with Max's legacy
//! LLBC/Lean adapters.

mod accumulator;
mod heat;
mod heat_identity;
mod llbc;
mod nonzero;
mod simple;
mod whitney;
mod whitney_annulus;
mod whitney_wiring;

use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use merci::capture::extract::{CaptureAction, run_capture};
use merci::capture::manifest::CaptureManifest;
use merci::capture::toolchain::{VerifiedToolchain, resolve_aeneas_root, verify_and_stage};

const LEGACY_TARGETS: &[&str] = &[
    "box-transfer",
    "axis",
    "steady",
    "resistance-patch",
    "compact-update",
    "accumulator",
    "combine",
    "words",
    "rescan",
    "heat-arithmetic",
    "heat-enclosure",
    "heat-wire",
    "heat-witness",
    "heat-dispatch",
    "ledger-step",
    "switched-quadratic-read",
    "whitney-verdict",
    "whitney-annulus",
];

const USAGE: &str = "\
usage: max-proof-extract COMMAND [TARGET... | --all] [--repo-root DIR] [--aeneas-root DIR]

  list                                  list declarative + legacy capture targets
  check [TARGET... | --all]             extract and verify committed Lean byte-for-byte
  write TARGET...                       extract and update committed Lean files
";

fn main() -> ExitCode {
    match run(env::args().skip(1)) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("max-proof-extract: {err}");
            ExitCode::FAILURE
        }
    }
}

fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut repo_root: Option<PathBuf> = None;
    let mut aeneas_root: Option<PathBuf> = None;
    let mut all = false;
    let mut words = Vec::new();

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--help" | "-h" => {
                print!("{USAGE}");
                return Ok(());
            }
            "--all" => all = true,
            "--repo-root" => {
                let val = args.next().ok_or("--repo-root needs a value")?;
                repo_root = Some(PathBuf::from(val));
            }
            "--aeneas-root" => {
                let val = args.next().ok_or("--aeneas-root needs a value")?;
                aeneas_root = Some(PathBuf::from(val));
            }
            other if other.starts_with("--") => return Err(format!("unknown flag {other}")),
            _ => words.push(arg),
        }
    }

    let Some((cmd, targets)) = words.split_first() else {
        print!("{USAGE}");
        return Ok(());
    };
    let repo_root = match repo_root {
        Some(path) => path,
        None => env::current_dir().map_err(|e| format!("cannot read cwd: {e}"))?,
    };
    let manifest_path = repo_root.join("proofs/capture.toml");
    let manifest = CaptureManifest::load(&manifest_path).map_err(|e| e.to_string())?;

    match cmd.as_str() {
        "list" => {
            for name in manifest.captures.keys() {
                println!("{name}\tdeclarative");
            }
            for name in LEGACY_TARGETS {
                println!("{name}\tadapted");
            }
            Ok(())
        }
        "check" | "write" => {
            let write = cmd == "write";
            let selected: Vec<String> = if all {
                if write {
                    return Err("write does not accept --all".into());
                }
                if !targets.is_empty() {
                    return Err("cannot combine --all with explicit targets".into());
                }
                manifest
                    .captures
                    .keys()
                    .cloned()
                    .chain(LEGACY_TARGETS.iter().map(|s| (*s).to_owned()))
                    .collect()
            } else if !targets.is_empty() {
                targets.to_vec()
            } else {
                return Err(format!("{cmd} requires target name(s) or --all"));
            };

            let resolved_aeneas =
                resolve_aeneas_root(aeneas_root.as_deref()).map_err(|e| e.to_string())?;
            let toolchain = verify_and_stage(&manifest.toolchain, &resolved_aeneas, None)
                .map_err(|e| e.to_string())?;

            for name in &selected {
                let count = run_one(&repo_root, &manifest, &toolchain, name, write)?;
                let verb = if write { "wrote" } else { "ok" };
                println!("capture {name}\t{verb} ({count} file(s))");
            }
            Ok(())
        }
        other => Err(format!("unknown command `{other}`\n{USAGE}")),
    }
}

fn run_one(
    repo_root: &Path,
    manifest: &CaptureManifest,
    toolchain: &VerifiedToolchain,
    name: &str,
    write: bool,
) -> Result<usize, String> {
    if let Ok(spec) = manifest.capture(name) {
        let action = if write {
            CaptureAction::Write
        } else {
            CaptureAction::Check
        };
        let outcome = run_capture(manifest, spec, toolchain, repo_root, action, false)
            .map_err(|e| e.to_string())?;
        return Ok(outcome.files_checked);
    }
    match name {
        "box-transfer" => simple::run_box_transfer(repo_root, toolchain, write),
        "axis" => simple::run_axis(repo_root, toolchain, write),
        "steady" => simple::run_steady(repo_root, toolchain, write),
        "resistance-patch" => simple::run_resistance_patch(repo_root, toolchain, write),
        "compact-update" => accumulator::run_compact_update(repo_root, toolchain, write),
        "accumulator" => accumulator::run_accumulator(repo_root, toolchain, write),
        "combine" => accumulator::run_combine(repo_root, toolchain, write),
        "words" => accumulator::run_words(repo_root, toolchain, write),
        "rescan" => accumulator::run_rescan(repo_root, toolchain, write),
        "heat-arithmetic" => heat::run_heat_arithmetic(repo_root, toolchain, write),
        "heat-enclosure" => heat::run_heat_enclosure(repo_root, toolchain, write),
        "heat-wire" => heat::run_heat_wire(repo_root, toolchain, write),
        "heat-witness" => heat::run_heat_witness(repo_root, toolchain, write),
        "heat-dispatch" => heat::run_heat_dispatch(repo_root, toolchain, write),
        "ledger-step" => whitney::run_ledger_step(repo_root, toolchain, write),
        "switched-quadratic-read" => whitney::run_switched_quadratic_read(repo_root, toolchain, write),
        "whitney-verdict" => whitney::run_whitney_verdict(repo_root, toolchain, write),
        "whitney-annulus" => whitney_annulus::run_whitney_annulus(repo_root, toolchain, write),
        _ => Err(format!("unknown capture target `{name}`")),
    }
}

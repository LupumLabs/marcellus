//! `marci`: internal Marcellus CI integration CLI built on `merci`.

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

use marci::{
    Component, MarcellusRoot, check_coherence, check_ecosystem_hygiene, inspect_ecosystem,
    run_component_captures, run_component_verify,
};
use merci::capture::extract::CaptureAction;
use merci::verify::VerifyOptions;

const USAGE: &str = "\
usage: marci [--root DIR] [--component NAME]... [--json] COMMAND

  status                                    inventory components, captures, and verify suites
  coherence                                 check AGPL-3.0-only licensing and toolchain pin alignment
  hygiene                                   run merci hygiene with Marcellus per-component policies
  verify COMPONENT [SUITE... | --all] [--skip-lean] [--skip-cache-get] [--keep-scratch] [--aeneas-root DIR]
                                            run merci verify suites on a Marcellus component
  capture COMPONENT [TARGET... | --all] [--write] [--verify-profiles] [--keep-scratch] [--aeneas-root DIR]
                                            run merci capture checks/writes on a Marcellus component
  -h, --help                                print this help message
  -V, --version                             print the marci version
";

struct GlobalFlags {
    root: Option<PathBuf>,
    components: Vec<Component>,
    json: bool,
}

fn main() -> ExitCode {
    match run(env::args().skip(1).collect()) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("marci: {message}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: Vec<String>) -> Result<ExitCode, String> {
    let mut flags = GlobalFlags {
        root: None,
        components: Vec::new(),
        json: false,
    };
    let mut positionals = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" if positionals.is_empty() => {
                print!("{USAGE}");
                return Ok(ExitCode::SUCCESS);
            }
            "-V" | "--version" if positionals.is_empty() => {
                println!("marci {}", env!("CARGO_PKG_VERSION"));
                return Ok(ExitCode::SUCCESS);
            }
            "--root" => {
                i += 1;
                let value = args.get(i).ok_or("--root requires a directory")?;
                flags.root = Some(PathBuf::from(value));
            }
            "--component" => {
                i += 1;
                let value = args.get(i).ok_or("--component requires a name")?;
                flags.components.push(value.parse()?);
            }
            "--json" => {
                flags.json = true;
            }
            other => positionals.push(other.to_owned()),
        }
        i += 1;
    }

    let Some((command, rest)) = positionals.split_first() else {
        eprint!("{USAGE}");
        return Ok(ExitCode::from(2));
    };

    let root = MarcellusRoot::discover(flags.root.as_deref())?;
    match command.as_str() {
        "status" => cmd_status(&root, &flags, rest),
        "coherence" => cmd_coherence(&root, &flags, rest),
        "hygiene" => cmd_hygiene(&root, &flags, rest),
        "verify" => cmd_verify(&root, &flags, rest),
        "capture" => cmd_capture(&root, &flags, rest),
        other => Err(format!("unknown command '{other}'\n\n{USAGE}")),
    }
}

fn cmd_status(
    root: &MarcellusRoot,
    flags: &GlobalFlags,
    rest: &[String],
) -> Result<ExitCode, String> {
    if !rest.is_empty() {
        return Err(format!("status takes no positional arguments: {rest:?}"));
    }
    let inv = inspect_ecosystem(root, &flags.components)?;
    if flags.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&inv).map_err(|e| e.to_string())?
        );
    } else {
        println!(
            "root: {} ({})",
            inv.root,
            if inv.is_monorepo {
                "monorepo"
            } else {
                "sibling checkouts"
            }
        );
        for c in &inv.components {
            println!(
                "  {:<8} v{:<7} license={:<14} captures={:<3} suites={:<2} lean={} native={}",
                c.component,
                c.version.as_deref().unwrap_or("?"),
                c.license.as_deref().unwrap_or("missing"),
                c.capture_targets.len(),
                c.verify_suites.len(),
                if c.has_lean_workspace { "yes" } else { "no" },
                if c.has_native_proof_tool { "yes" } else { "no" },
            );
            for err in &c.manifest_errors {
                eprintln!("    error: {err}");
            }
        }
    }
    let has_errors = inv.components.iter().any(|c| !c.manifest_errors.is_empty());
    Ok(if has_errors {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}

fn cmd_coherence(
    root: &MarcellusRoot,
    flags: &GlobalFlags,
    rest: &[String],
) -> Result<ExitCode, String> {
    if !rest.is_empty() {
        return Err(format!("coherence takes no positional arguments: {rest:?}"));
    }
    let report = check_coherence(root, &flags.components)?;
    if flags.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
        );
    } else if report.is_clean() {
        println!(
            "coherence ok: {} component(s), {} capture manifest(s) aligned",
            report.components_checked.len(),
            report.capture_manifests_checked.len(),
        );
    } else {
        for finding in &report.findings {
            eprintln!("{finding}");
        }
    }
    Ok(if report.is_clean() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn cmd_hygiene(
    root: &MarcellusRoot,
    flags: &GlobalFlags,
    rest: &[String],
) -> Result<ExitCode, String> {
    if !rest.is_empty() {
        return Err(format!("hygiene takes no positional arguments: {rest:?}"));
    }
    let report = check_ecosystem_hygiene(root, &flags.components)?;
    if flags.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
        );
    } else {
        for comp in &report.components {
            let status = if comp.is_clean() { "ok" } else { "FAIL" };
            println!(
                "  {:<8} {:<4} manifests={} rust_files={} zero_deps={} findings={}",
                comp.component,
                status,
                comp.manifests_checked,
                comp.rust_files_checked,
                comp.zero_external_deps,
                comp.findings.len(),
            );
            for finding in &comp.findings {
                eprintln!(
                    "    [{}] {}: {}",
                    finding.rule, finding.path, finding.message
                );
            }
        }
    }
    Ok(if report.is_clean() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn cmd_verify(
    root: &MarcellusRoot,
    flags: &GlobalFlags,
    rest: &[String],
) -> Result<ExitCode, String> {
    let Some((comp_arg, args)) = rest.split_first() else {
        return Err("verify requires COMPONENT [SUITE... | --all]".to_owned());
    };
    let component: Component = comp_arg.parse()?;
    let mut suites = Vec::new();
    let mut all = false;
    let mut options = VerifyOptions::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--all" => all = true,
            "--skip-lean" => options.skip_lean = true,
            "--skip-cache-get" => options.skip_cache_get = true,
            "--keep-scratch" => options.keep_scratch = true,
            "--aeneas-root" => {
                i += 1;
                let value = args.get(i).ok_or("--aeneas-root requires a directory")?;
                options.aeneas_root = Some(PathBuf::from(value));
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown verify flag '{other}'"));
            }
            suite => suites.push(suite.to_owned()),
        }
        i += 1;
    }
    if all && !suites.is_empty() {
        return Err("verify accepts either --all or explicit suite names, not both".to_owned());
    }
    if !all && suites.is_empty() {
        return Err("verify requires at least one suite name or --all".to_owned());
    }
    let report = run_component_verify(root, component, &suites, &options)?;
    if flags.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
        );
    } else {
        println!(
            "verify ok ({}): {} suite(s), {} trace step(s)",
            report.component,
            report.outcomes.len(),
            report.trace_steps,
        );
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_capture(
    root: &MarcellusRoot,
    flags: &GlobalFlags,
    rest: &[String],
) -> Result<ExitCode, String> {
    let Some((comp_arg, args)) = rest.split_first() else {
        return Err("capture requires COMPONENT [TARGET... | --all]".to_owned());
    };
    let component: Component = comp_arg.parse()?;
    let mut targets = Vec::new();
    let mut all = false;
    let mut action = CaptureAction::Check;
    let mut verify_profiles = false;
    let mut keep_scratch = false;
    let mut aeneas_root = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--all" => all = true,
            "--write" => action = CaptureAction::Write,
            "--verify-profiles" => verify_profiles = true,
            "--keep-scratch" => keep_scratch = true,
            "--aeneas-root" => {
                i += 1;
                let value = args.get(i).ok_or("--aeneas-root requires a directory")?;
                aeneas_root = Some(PathBuf::from(value));
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown capture flag '{other}'"));
            }
            target => targets.push(target.to_owned()),
        }
        i += 1;
    }
    if all && !targets.is_empty() {
        return Err("capture accepts either --all or explicit target names, not both".to_owned());
    }
    if !all && targets.is_empty() {
        return Err("capture requires at least one target name or --all".to_owned());
    }
    let report = run_component_captures(
        root,
        component,
        &targets,
        action,
        verify_profiles,
        aeneas_root.as_deref(),
        keep_scratch,
    )?;
    if flags.json {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
        );
    } else {
        println!(
            "capture {} ok ({}): {} target(s)",
            match report.action {
                CaptureAction::Check => "check",
                CaptureAction::Write => "write",
            },
            report.component,
            report.outcomes.len(),
        );
    }
    Ok(ExitCode::SUCCESS)
}

mod export;

use std::error::Error;
use std::ffi::OsString;
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use navier_wavetable::CueOutcome;

const USAGE: &str = "Usage: navier-wavetable [--] NEW_OUTPUT_DIRECTORY
       navier-wavetable --guarded-restrike [--] NEW_OUTPUT_DIRECTORY
       navier-wavetable --paired-strokes [--] NEW_OUTPUT_DIRECTORY

Render three fixed four-second gestures to nine mono 24-bit PCM WAVs.
Each gesture has aligned mix, height, and velocity files at 48000 Hz.
The decoded integer mix is exactly height + velocity; solos have no makeup gain.

With --guarded-restrike, render one four-second gesture to three WAVs and
report the cue, its velocity sample window, and the observed signed mean.

With --paired-strokes, render nine four-second takes to 27 WAVs and report
signed velocity responses to positive and negative strokes in three histories.

The output directory must be new. Its existing parent must be caller-owned,
without group/other write access or extended ACLs. The complete set is published
atomically, preserving any existing destination.
";

#[derive(Debug, PartialEq, Eq)]
enum Args {
    Help,
    Export(PathBuf),
    GuardedRestrike(PathBuf),
    PairedStrokes(PathBuf),
}

fn parse_args(args: impl IntoIterator<Item = OsString>) -> Result<Args, &'static str> {
    let mut args = args.into_iter();
    let first = args.next().ok_or("missing output directory")?;
    if (first == "--help" || first == "-h") && args.next().is_none() {
        return Ok(Args::Help);
    }
    let (mode, argument): (fn(PathBuf) -> Args, _) = match first.as_encoded_bytes() {
        b"--guarded-restrike" => (
            Args::GuardedRestrike,
            args.next().ok_or("missing output directory")?,
        ),
        b"--paired-strokes" => (
            Args::PairedStrokes,
            args.next().ok_or("missing output directory")?,
        ),
        _ => (Args::Export, first),
    };
    let output = if argument == "--" {
        args.next().ok_or("missing output directory after --")?
    } else {
        if argument.as_encoded_bytes().starts_with(b"-") {
            return Err("unknown option; use -- before an output name starting with -");
        }
        argument
    };
    if args.next().is_some() {
        return Err("expected exactly one output directory");
    }
    Ok(mode(output.into()))
}

fn main() -> ExitCode {
    let args = match parse_args(std::env::args_os().skip(1)) {
        Ok(args) => args,
        Err(error) => {
            eprintln!("navier-wavetable: {error}\n\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let report_mode = matches!(&args, Args::GuardedRestrike(_) | Args::PairedStrokes(_));
    match run(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            if report_mode {
                // Nested publication diagnostics can also contain the destination.
                eprintln!("navier-wavetable: {:?}", error.to_string());
            } else {
                eprintln!("navier-wavetable: {error}");
            }
            ExitCode::FAILURE
        }
    }
}

fn run(args: Args) -> Result<(), Box<dyn Error>> {
    let mut stdout = io::stdout().lock();
    let report = match args {
        Args::Help => {
            stdout.write_all(USAGE.as_bytes())?;
            return Ok(());
        }
        Args::Export(output) => {
            export::export(&output)?;
            writeln!(
                stdout,
                "Exported 9 mono 24-bit PCM WAVs to {}",
                output.display()
            )
        }
        Args::GuardedRestrike(output) => {
            let (action, window) = match export::export_guarded(&output)? {
                CueOutcome::Restrike(window) => ("restrike", window),
                CueOutcome::Release(window) => ("release", window),
            };
            writeln!(
                stdout,
                "Exported 3 mono 24-bit PCM WAVs to {output:?}\n\
                 Cue {action} at sample {} from pre-quantization velocity samples [{}, {}), signed mean {} of full scale",
                window.end_sample(),
                window.start_sample(),
                window.end_sample(),
                window.mean(),
            )
        }
        Args::PairedStrokes(output) => {
            let report = export::export_paired(&output)?;
            writeln!(
                stdout,
                "Exported 27 mono 24-bit PCM WAVs to {output:?}\n{report}"
            )
        }
    };
    report.map_err(|error| {
        io::Error::other(format!(
            "WAVs were published, but cannot write report: {error}"
        ))
    })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Result<Args, &'static str> {
        parse_args(args.iter().map(OsString::from))
    }

    #[test]
    fn accepts_one_output_and_help() {
        assert_eq!(parse(&["out"]), Ok(Args::Export("out".into())));
        assert_eq!(parse(&["--", "-out"]), Ok(Args::Export("-out".into())));
        assert_eq!(
            parse(&["--", "--guarded-restrike"]),
            Ok(Args::Export("--guarded-restrike".into()))
        );
        assert_eq!(
            parse(&["--", "--paired-strokes"]),
            Ok(Args::Export("--paired-strokes".into()))
        );
        assert_eq!(parse(&["--help"]), Ok(Args::Help));
        assert_eq!(parse(&["-h"]), Ok(Args::Help));
    }

    #[test]
    fn guarded_restrike_accepts_one_output_and_the_option_terminator() {
        assert_eq!(
            parse(&["--guarded-restrike", "out"]),
            Ok(Args::GuardedRestrike("out".into()))
        );
        assert_eq!(
            parse(&["--guarded-restrike", "--", "-out"]),
            Ok(Args::GuardedRestrike("-out".into()))
        );
    }

    #[test]
    fn paired_strokes_accepts_one_output_and_the_option_terminator() {
        assert_eq!(
            parse(&["--paired-strokes", "out"]),
            Ok(Args::PairedStrokes("out".into()))
        );
        assert_eq!(
            parse(&["--paired-strokes", "--", "-out"]),
            Ok(Args::PairedStrokes("-out".into()))
        );
    }

    #[test]
    fn rejects_missing_extra_and_unknown_arguments() {
        for args in [
            &[][..],
            &["--"][..],
            &["one", "two"][..],
            &["--wat"][..],
            &["--help", "out"][..],
            &["--guarded-restrike"][..],
            &["--guarded-restrike", "--"][..],
            &["--guarded-restrike", "-out"][..],
            &["--guarded-restrike", "--help"][..],
            &["--guarded-restrike", "--guarded-restrike", "out"][..],
            &["--guarded-restrike", "one", "two"][..],
            &["--guarded-restrike", "--", "one", "two"][..],
            &["out", "--guarded-restrike"][..],
            &["--paired-strokes"][..],
            &["--paired-strokes", "--"][..],
            &["--paired-strokes", "-out"][..],
            &["--paired-strokes", "--guarded-restrike", "out"][..],
            &["--guarded-restrike", "--paired-strokes", "out"][..],
            &["--paired-strokes", "one", "two"][..],
            &["out", "--paired-strokes"][..],
        ] {
            assert!(parse(args).is_err(), "accepted {args:?}");
        }
    }
}

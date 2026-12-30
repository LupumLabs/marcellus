//! The `mhd` benchmark binary reports write failures instead of panicking.

use std::process::{Command, Stdio};

#[test]
fn closed_output_is_an_error_for_help_and_for_a_run() {
    for argument in ["--help", "1"] {
        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        let output = Command::new(env!("CARGO_BIN_EXE_mhd"))
            .arg(argument)
            .stdout(writer)
            .stderr(Stdio::piped())
            .output()
            .unwrap();
        let stderr = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(1), "{argument}: {stderr}");
        assert!(stderr.starts_with("mhd: ") && !stderr.contains("panicked"));
    }
}

#[test]
fn exit_codes_hold_when_standard_error_is_closed_too() {
    for (arguments, code) in [
        (["--help"].as_slice(), 1),
        (&["1"], 1),
        (&["bogus"], 2),
        (&["1", "2"], 2),
    ] {
        let (reader, writer) = std::io::pipe().unwrap();
        drop(reader);
        let status = Command::new(env!("CARGO_BIN_EXE_mhd"))
            .args(arguments)
            .stdout(writer.try_clone().unwrap())
            .stderr(writer)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(code), "{arguments:?}");
    }
}

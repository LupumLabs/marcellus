use std::{env, path::Path, process::Command};

fn run_python_boundary(relative: &str) {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("workspace root must exist");
    let test = workspace.join(relative);
    let python = env::var_os("PYTHON").unwrap_or_else(|| "python3".into());
    let output = Command::new(python)
        .args(["-I", "-S", "-B"])
        .arg(test)
        .current_dir(workspace)
        .env("PYTHONDONTWRITEBYTECODE", "1")
        .output()
        .expect("Python 3 must be available for experiment boundary tests");

    assert!(
        output.status.success(),
        "listening review invariant tests failed\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

#[test]
fn donor_lag_listening_review_invariants() {
    run_python_boundary(
        "experiments/synth12-haar-detail-donor-lag-band-sweep/listening_review_test.py",
    );
}

#[test]
fn cap64_stochastic_listening_review_invariants() {
    run_python_boundary(
        "experiments/synth12-haar-macro-prior-stochastic-physical-haar-energy-mlp256-cap64/listening_review_test.py",
    );
}

#[test]
#[cfg(target_os = "macos")]
fn local_innovation_listening_review_invariants() {
    run_python_boundary(
        "experiments/synth12-haar-macro-prior-stochastic-physical-haar-energy-variogram-local-innovation-mlp256-cap64/listening_review_test.py",
    );
}

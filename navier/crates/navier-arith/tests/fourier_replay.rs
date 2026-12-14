//! End-to-end numerical regression. The Lean implication still needs entry enclosures.

use std::path::Path;
use std::process::Command;

use navier_arith::hom_poly::{HomStatus, schur::check_direct_gram};

#[test]
#[ignore = "reconstructs 56 rational forms with Python 3.10+ from the repository root"]
fn paired_inverse_and_commutator_metrics() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (sector, n) in [("000", 447), ("001", 450), ("011", 454), ("111", 459)] {
        let output = Command::new("python3")
            .current_dir(&root)
            .args(["-B", "-m", "proofs.Navier.CyclicTail.FiveData.relaxation"])
            .args(["--case", "all", "--words", sector])
            .output()
            .expect("run the exact sector reconstruction");
        assert!(
            output.status.success(),
            "{sector} reconstruction failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        // Two inverse forms and three forms for each of the four metrics.
        let bytes = 2 * n * n * size_of::<i64>();
        assert_eq!(output.stdout.len(), 14 * bytes, "{sector} payload length");
        for (index, pair) in output.stdout.chunks_exact(bytes).enumerate() {
            let words: Vec<_> = pair
                .as_chunks::<8>()
                .0
                .iter()
                .copied()
                .map(i64::from_le_bytes)
                .collect();
            let (matrix, factor) = words.split_at(n * n);
            assert_eq!(
                check_direct_gram(matrix, factor, n),
                HomStatus::Ok,
                "sector {sector}, form {index}"
            );
        }
    }
}

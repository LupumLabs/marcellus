use super::*;

const fn edge(source: usize, target: usize, weight: i128) -> Edge {
    Edge {
        source,
        target,
        weight,
    }
}

#[test]
fn forward_scans_the_signed_row_and_checks_coordinates() {
    let edges = [edge(1, 0, 2), edge(1, 2, 1)];
    let values = [3, 9, -7];
    assert_eq!(fold_forward(&edges, 1, &values), Some(-1));
    assert_eq!(fold_forward(&edges, 0, &values), None);
    assert_eq!(fold_forward(&[edge(1, 3, 1)], 1, &values), None);
    assert_eq!(fold_forward(&[], 3, &values), None);
    assert_eq!(fold_forward(&[], 0, &[0; MAX_STATES + 1]), None);
    let oversized = vec![edge(0, 0, 0); MAX_EDGES + 1];
    assert_eq!(fold_forward(&oversized, 0, &[0]), None);
}

#[test]
fn adjoint_reads_weights_and_source_masses_from_the_indexed_edges() {
    let edges = [edge(0, 1, 3), edge(0, 0, 9), edge(2, 1, 2)];
    let masses = [2, 5, 7];
    let values = [4, 6, -3];
    assert_eq!(
        fold_weighted_adjoint(&edges, &[2, 0], 1, &masses, &values),
        Some(-18)
    );
    assert_eq!(
        fold_weighted_adjoint(&edges, &[1], 1, &masses, &values),
        None
    );
    assert_eq!(
        fold_weighted_adjoint(&edges, &[3], 1, &masses, &values),
        None
    );
    assert_eq!(
        fold_weighted_adjoint(&[edge(3, 1, 2)], &[0], 1, &masses, &values),
        None
    );
    assert_eq!(
        fold_weighted_adjoint(&edges, &[], 1, &masses[..2], &values),
        None
    );
}

#[test]
fn checked_pairing_and_arithmetic_refusals() {
    assert_eq!(fold_pairing(&[2, 3], &[3, -5], &[-1, 4]), Some(-66));
    assert_eq!(fold_pairing(&[2], &[3, -5], &[-1, 4]), None);
    assert_eq!(fold_pairing(&[i128::MAX], &[2], &[0]), None);
    assert_eq!(fold_pairing(&[1], &[i128::MIN], &[-1]), None);
    let edges = [edge(0, 0, i128::MAX), edge(0, 0, 1)];
    assert_eq!(fold_forward(&edges, 0, &[1]), None);
    assert_eq!(fold_weighted_adjoint(&edges, &[0], 0, &[2], &[1]), None);
}

const fn comparison(lhs: i128, rhs: i128) -> Comparison {
    Comparison { lhs, rhs }
}

#[test]
fn signs_require_every_prefix_and_residue_comparison() {
    let prefix = [comparison(i128::MIN, i128::MAX), comparison(0, 0)];
    let mut residues = [
        comparison(-1, 0),
        comparison(0, 0),
        comparison(1, 2),
        comparison(2, 2),
    ];
    assert!(check_signs(&prefix, &residues, 3, 2, 2));
    assert!(!check_signs(&prefix[..1], &residues, 3, 2, 2));
    assert!(!check_signs(&prefix, &residues[..3], 3, 2, 2));
    residues[3] = comparison(i128::MAX, i128::MIN);
    assert!(!check_signs(&prefix, &residues, 3, 2, 2));
    assert!(check_signs(&[], &residues[..1], 0, 1, 1));
    assert!(!check_signs(&[], &[], 1, 0, 1));
    assert!(!check_signs(&[], &[], 1, 1, 0));
    assert!(!check_signs(&[], &[], MAX_ENTRY + 1, 1, 1));
    assert!(!check_signs(&[], &[], 1, usize::MAX, usize::MAX));
}

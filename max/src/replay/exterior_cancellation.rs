//! Exact controls for the admitted exterior cancellation API.

use crate::replay::whitney::{
    ExteriorCancellationError, ExteriorCancellationModel, ExteriorCancellationWitness,
    ExteriorDefectRow, ExteriorFactorTerm, ExteriorModelError, ExteriorRowOwner,
    ExteriorStencilTerm,
};

const fn coefficient(column: usize, numerator: i32) -> ExteriorStencilTerm {
    ExteriorStencilTerm { column, numerator }
}

const fn weight(row: usize, numerator: i32) -> ExteriorFactorTerm {
    ExteriorFactorTerm { row, numerator }
}

const fn row(owner: ExteriorRowOwner, end: usize) -> ExteriorDefectRow {
    ExteriorDefectRow { owner, end }
}

// Numerators of the active child and endpoint return on one common scale of 16.
const CHILD: [[i32; 6]; 6] = [
    [4, 4, 2, 0, 0, 0],
    [4, 12, -2, 0, 0, 0],
    [2, -2, 0, 0, 1, 1],
    [0; 6],
    [0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0, 0],
];

fn path_defect(
    vertices: usize,
    delta_word: i32,
    swapped: Option<usize>,
) -> Vec<(ExteriorRowOwner, Vec<ExteriorStencilTerm>)> {
    use ExteriorRowOwner::{Seam, Vertex};
    let gauge = |vertex, port| match port {
        2 if Some(vertex) == swapped => 3,
        3 if Some(vertex) == swapped => 2,
        port => port,
    };
    (0..6 * vertices)
        .map(|row| {
            let vertex = row / 6;
            let (neighbor, output) = match gauge(vertex, row % 6) {
                4 if vertex > 0 => (vertex - 1, 5),
                5 if vertex + 1 < vertices => (vertex + 1, 4),
                port => (vertex, port),
            };
            let owner = if neighbor == vertex {
                Vertex(vertex)
            } else {
                Seam(vertex, neighbor)
            };
            let stencil = (0..6 * vertices)
                .filter_map(|column| {
                    let input = gauge(neighbor, column % 6);
                    let returned = if column / 6 != neighbor {
                        0
                    } else if output == 3 && input == 3 {
                        if neighbor == 0 { 8 } else { 16 - delta_word }
                    } else {
                        CHILD[output][input]
                    };
                    let defect = if row == column { 16 } else { 0 } - returned;
                    (defect != 0).then(|| coefficient(column, defect))
                })
                .collect();
            (owner, stencil)
        })
        .collect()
}

#[test]
fn same_root_factor_in_large_and_singular_swapped_completions() {
    let factor = ExteriorCancellationWitness {
        denominator: 1,
        factor: &[weight(0, 1), weight(1, 1)],
    };
    for vertices in [1, 3, 17] {
        let mut retained = vec![false; vertices];
        retained[0] = true;
        for delta_word in [0, 1, 2] {
            for swapped in [None, (vertices > 1).then_some(vertices - 1)] {
                let original = path_defect(vertices, delta_word, swapped);
                let mut entries = Vec::new();
                let rows: Vec<_> = original
                    .iter()
                    .map(|(owner, terms)| {
                        entries.extend_from_slice(terms);
                        row(*owner, entries.len())
                    })
                    .collect();
                let target = [coefficient(0, 8)];
                let model = ExteriorCancellationModel::new(
                    6 * vertices,
                    16,
                    &retained,
                    &rows,
                    &entries,
                    &target,
                )
                .unwrap();
                assert_eq!(model.state_columns(), 6 * vertices);
                assert_eq!(model.denominator(), 16);
                assert_eq!(model.verify_cancellation(&factor), Ok(()));
                if vertices > 1 {
                    let offset = 6 * (vertices - 1);
                    let weak = offset + if swapped.is_some() { 2 } else { 3 };
                    let active = offset + if swapped.is_some() { 3 } else { 2 };
                    // The weak direction moves in the original column directory.
                    let entries_in_column =
                        |column| entries.iter().filter(|t| t.column == column).count();
                    assert_eq!(entries_in_column(weak), usize::from(delta_word != 0));
                    assert!(entries_in_column(active) > 0);
                }
            }
        }
    }
}

#[test]
fn actual_halo_coefficient_blocks_truncated_factor_until_rank_loss() {
    let target = [coefficient(0, 4)];
    let local = ExteriorCancellationWitness {
        denominator: 2,
        factor: &[weight(0, 1)],
    };
    let full = ExteriorCancellationWitness {
        denominator: 2,
        factor: &[weight(0, 1), weight(1, 1)],
    };
    let entries = [coefficient(0, 8), coefficient(1, -1), coefficient(1, 1)];
    let exterior_rows = [
        row(ExteriorRowOwner::Vertex(0), 2),
        row(ExteriorRowOwner::Seam(0, 1), 3),
    ];
    let restricted =
        ExteriorCancellationModel::new(2, 8, &[true, false], &exterior_rows, &entries, &target)
            .unwrap();
    assert_eq!(
        restricted.verify_cancellation(&local),
        Err(ExteriorCancellationError::IdentityMismatch),
    );
    assert_eq!(
        restricted.verify_cancellation(&full),
        Err(ExteriorCancellationError::OutsideRegion(1)),
    );
    let both =
        ExteriorCancellationModel::new(2, 8, &[true, true], &exterior_rows, &entries, &target)
            .unwrap();
    assert_eq!(both.verify_cancellation(&full), Ok(()));
    let endpoint = [
        row(ExteriorRowOwner::Vertex(0), 1),
        row(ExteriorRowOwner::Seam(0, 1), 1),
    ];
    let endpoint =
        ExteriorCancellationModel::new(2, 8, &[true, false], &endpoint, &entries[..1], &target)
            .unwrap();
    assert_eq!(endpoint.verify_cancellation(&local), Ok(()));
}

#[test]
fn exact_factor_requires_retained_vertex_and_both_seam_endpoints() {
    use ExteriorRowOwner::{Seam, Vertex};
    let stencil = [coefficient(0, 1)];
    let witness = ExteriorCancellationWitness {
        denominator: 1,
        factor: &[weight(0, 1)],
    };
    for (owner, retained, expected) in [
        (Vertex(0), [true, false], true),
        (Vertex(0), [false, true], false),
        (Seam(0, 1), [true, true], true),
        (Seam(0, 1), [true, false], false),
        (Seam(0, 1), [false, true], false),
        (Seam(0, 1), [false, false], false),
    ] {
        let rows = [row(owner, 1)];
        let model =
            ExteriorCancellationModel::new(1, 1, &retained, &rows, &stencil, &stencil).unwrap();
        assert_eq!(
            model.verify_cancellation(&witness),
            if expected {
                Ok(())
            } else {
                Err(ExteriorCancellationError::OutsideRegion(0))
            },
            "owner {owner:?}, retained {retained:?}",
        );
    }
}

#[test]
fn rejects_rows_that_would_alias_or_rebind_the_factor() {
    let entries = [coefficient(0, 1), coefficient(0, 2)];
    let rows = [
        row(ExteriorRowOwner::Vertex(0), 1),
        row(ExteriorRowOwner::Vertex(0), 2),
    ];
    let model =
        ExteriorCancellationModel::new(1, 1, &[true], &rows, &entries, &entries[..1]).unwrap();
    let check = |factor: &[ExteriorFactorTerm]| {
        model.verify_cancellation(&ExteriorCancellationWitness {
            denominator: 1,
            factor,
        })
    };
    assert_eq!(check(&[weight(0, 1)]), Ok(()));
    assert_eq!(check(&[]), Err(ExteriorCancellationError::IdentityMismatch));
    assert_eq!(
        check(&[weight(1, 1)]),
        Err(ExteriorCancellationError::IdentityMismatch)
    );
    assert_eq!(
        check(&[weight(2, 1)]),
        Err(ExteriorCancellationError::RowId(2))
    );
    assert_eq!(
        check(&[weight(0, 1), weight(0, 1)]),
        Err(ExteriorCancellationError::RowId(0))
    );
    assert_eq!(
        check(&[weight(1, 1), weight(0, 1)]),
        Err(ExteriorCancellationError::RowId(0))
    );
    assert_eq!(
        check(&[weight(0, 0)]),
        Err(ExteriorCancellationError::ZeroWeight(0))
    );
    assert_eq!(
        model.verify_cancellation(&ExteriorCancellationWitness {
            denominator: 0,
            factor: &[]
        }),
        Err(ExteriorCancellationError::ZeroDenominator),
    );
}

#[test]
fn admission_rejects_invalid_physical_directories() {
    use ExteriorRowOwner::{Seam, Vertex};
    let duplicate = [coefficient(0, 1), coefficient(0, -1)];
    for stencil in [
        duplicate.as_slice(),
        &[coefficient(1, 1), coefficient(0, 1)],
        &[coefficient(2, 1)],
        &[coefficient(0, 0)],
    ] {
        let rows = [row(Vertex(0), stencil.len())];
        assert_eq!(
            ExteriorCancellationModel::new(2, 1, &[true], &rows, stencil, &[]).unwrap_err(),
            ExteriorModelError::RowStencil(0),
        );
    }
    for owner in [Vertex(1), Seam(0, 1), Seam(1, 0), Seam(0, 0)] {
        let rows = [row(owner, 0)];
        assert_eq!(
            ExteriorCancellationModel::new(1, 1, &[true], &rows, &[], &[]).unwrap_err(),
            ExteriorModelError::RowOwner(0),
        );
    }
    assert_eq!(
        ExteriorCancellationModel::new(1, 1, &[], &[], &[], &duplicate).unwrap_err(),
        ExteriorModelError::TargetStencil,
    );
    assert_eq!(
        ExteriorCancellationModel::new(1, 0, &[], &[], &[], &[]).unwrap_err(),
        ExteriorModelError::ZeroDenominator,
    );
    let entry = [coefficient(0, 1)];
    for (rows, error) in [
        (
            [row(Vertex(0), 2), row(Vertex(0), 2)],
            ExteriorModelError::RowStencil(0),
        ),
        (
            [row(Vertex(0), 1), row(Vertex(0), 0)],
            ExteriorModelError::RowStencil(1),
        ),
        (
            [row(Vertex(0), 0), row(Vertex(0), 0)],
            ExteriorModelError::UnassignedTerms,
        ),
    ] {
        assert_eq!(
            ExteriorCancellationModel::new(1, 1, &[true], &rows, &entry, &[]).unwrap_err(),
            error
        );
    }
}

#[test]
fn admission_caps_each_defect_and_target_stencil() {
    let words: [_; 65] = std::array::from_fn(|j| coefficient(j, 1));
    let owner = ExteriorRowOwner::Vertex(0);
    assert!(
        ExteriorCancellationModel::new(65, 1, &[true], &[row(owner, 64)], &words[..64], &[])
            .is_ok()
    );
    assert_eq!(
        ExteriorCancellationModel::new(65, 1, &[true], &[row(owner, 65)], &words, &[]).unwrap_err(),
        ExteriorModelError::RowStencil(0),
    );
    assert!(ExteriorCancellationModel::new(65, 1, &[], &[], &[], &words[..64]).is_ok());
    assert_eq!(
        ExteriorCancellationModel::new(65, 1, &[], &[], &[], &words).unwrap_err(),
        ExteriorModelError::TargetStencil,
    );
}

#[test]
fn exact_signed_prefixes_at_the_replay_boundary() {
    let entries = [coefficient(0, i32::MIN); 64];
    let rows: [_; 64] = std::array::from_fn(|i| row(ExteriorRowOwner::Vertex(0), i + 1));
    let model = ExteriorCancellationModel::new(1, u32::MAX, &[true], &rows, &entries, &[]).unwrap();
    let factor: [_; 64] =
        std::array::from_fn(|i| weight(i, if i < 32 { i32::MAX } else { -i32::MAX }));
    let check = |terms: &[ExteriorFactorTerm]| {
        model.verify_cancellation(&ExteriorCancellationWitness {
            denominator: u32::MAX,
            factor: terms,
        })
    };
    // The first 32 products sum below i64::MIN and cancel exactly afterwards.
    assert_eq!(check(&factor), Ok(()));
    assert_eq!(
        check(&factor[..63]),
        Err(ExteriorCancellationError::IdentityMismatch)
    );
}

#[test]
fn factor_limit_counts_retained_empty_rows() {
    let rows = [row(ExteriorRowOwner::Vertex(0), 0); 65];
    let model = ExteriorCancellationModel::new(1, 1, &[true], &rows, &[], &[]).unwrap();
    let factor: [_; 65] = std::array::from_fn(|i| weight(i, 1));
    let check = |terms: &[ExteriorFactorTerm]| {
        model.verify_cancellation(&ExteriorCancellationWitness {
            denominator: 1,
            factor: terms,
        })
    };
    assert_eq!(check(&factor[..64]), Ok(()));
    assert_eq!(check(&factor), Err(ExteriorCancellationError::TermLimit));
}

#[test]
fn combined_budget_counts_stencil_and_target_entries() {
    let owner = ExteriorRowOwner::Vertex(0);
    let witness = ExteriorCancellationWitness {
        denominator: 1,
        factor: &[weight(0, 1), weight(1, -1)],
    };
    let target = [coefficient(0, 1)];
    let mut entries: Vec<_> = (0..32).chain(1..32).map(|j| coefficient(j, 1)).collect();
    let rows = [row(owner, 32), row(owner, 63)];
    let at_limit =
        ExteriorCancellationModel::new(32, 1, &[true], &rows, &entries, &target).unwrap();
    assert_eq!(at_limit.verify_cancellation(&witness), Ok(()));

    // Add the same contribution to column zero in both rows, so their difference is unchanged.
    entries[0].numerator = 2;
    entries.insert(32, coefficient(0, 1));
    let rows = [row(owner, 32), row(owner, 64)];
    let over_limit =
        ExteriorCancellationModel::new(32, 1, &[true], &rows, &entries, &target).unwrap();
    assert_eq!(
        over_limit.verify_cancellation(&witness),
        Err(ExteriorCancellationError::TermLimit),
    );
}

#[test]
fn a_zero_target_accepts_an_empty_factor() {
    let model = ExteriorCancellationModel::new(0, 1, &[], &[], &[], &[]).unwrap();
    assert_eq!(
        model.verify_cancellation(&ExteriorCancellationWitness {
            denominator: 1,
            factor: &[]
        }),
        Ok(()),
    );
}

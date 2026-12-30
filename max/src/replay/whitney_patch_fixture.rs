//! Admit the exported bipyramid before running its Whitney witness checks.

use crate::mesh::{TetraMesh, TetraTransfer, TetraTransferError};

use super::fixtures::whitney_patch_curl as fixture;

#[test]
fn exported_overlap_admits_only_the_declared_parent_assignment() {
    let transfer = TetraTransfer::new(
        &fixture::SOURCE_CELLS,
        &fixture::TARGET_CELLS,
        &fixture::REFINEMENT,
    );
    assert!(transfer.is_ok(), "{transfer:?}");

    let mut wrong_parent = fixture::REFINEMENT;
    wrong_parent[0].conductor = 5;
    assert_eq!(
        TetraTransfer::new(
            &fixture::SOURCE_CELLS,
            &fixture::TARGET_CELLS,
            &wrong_parent
        )
        .unwrap_err(),
        TetraTransferError::OutsideParent {
            piece: 0,
            mesh: TetraMesh::Conductor,
            cell: 5,
        }
    );
}

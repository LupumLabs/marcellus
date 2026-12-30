//! Two-patch replay of each arc cut of the branching Whitney tree fixture.

use std::num::{NonZeroU32, NonZeroU64};

use crate::mesh::TetraTransfer;
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkTest, RationalValue,
    SquaredCurlBudget,
};
use crate::replay::whitney::{
    PatchSide, WhitneyEdge, WhitneyMesh, WhitneyPatchAdjoint, WhitneyPatchCoordinates,
    WhitneyPatchCurlSystem, WhitneyPatchError, WhitneyPatchGeometry, WhitneyPatchSource,
    WhitneyTickLength,
};

use super::fixtures::whitney_patch_tree as fixture;

use PatchSide::{Left, Right};
use fixture::*;

const TESTS: [FrozenWorkTest<'static>; 1] = [FrozenWorkTest {
    numerators: &PROBE,
    denominator: NonZeroU32::new(PROBE_DENOMINATOR).unwrap(),
}];
const ORIGINAL_GRAM: FrozenWorkGram<'static> = FrozenWorkGram {
    numerators: &GRAM,
    denominator: NonZeroU32::new(GRAM_DENOMINATOR).unwrap(),
};
const ORIGINAL_COEFFICIENTS: FrozenWorkCoordinates<'static> = FrozenWorkCoordinates {
    numerators: &SOURCE,
    denominator: NonZeroU32::new(SOURCE_DENOMINATOR).unwrap(),
};
const ORIGINAL_MOMENTS: FrozenWorkCoordinates<'static> = FrozenWorkCoordinates {
    numerators: &[MOMENT.0],
    denominator: NonZeroU32::new(MOMENT.1).unwrap(),
};

fn rational((numerator, denominator): (i64, u64)) -> RationalValue {
    RationalValue {
        numerator,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

fn budget((numerator, denominator): (u32, u32)) -> SquaredCurlBudget {
    SquaredCurlBudget {
        numerator,
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

fn directed_edge([tail, head]: [[i16; 3]; 2]) -> WhitneyEdge {
    WhitneyEdge { tail, head }
}

// Patch `child` and every later patch whose parent chain reaches it.
fn subtree(child: usize) -> Vec<usize> {
    let mut members = vec![child];
    for patch in child + 1..=PARENT.len() {
        if members.contains(&PARENT[patch - 1]) {
            members.push(patch);
        }
    }
    members
}

fn edge_union(patches: impl Iterator<Item = usize>) -> Vec<usize> {
    let mut edges: Vec<_> = patches.flat_map(|p| PATCH_EDGES[p]).copied().collect();
    edges.sort_unstable();
    edges.dedup();
    edges
}

fn restrict(field: &[RationalValue], edges: &[usize]) -> Vec<RationalValue> {
    edges.iter().map(|&edge| field[edge]).collect()
}

#[test]
fn nonnested_meshes_join_three_faces_of_the_hub() {
    assert!(TetraTransfer::new(&SOURCE_CELLS, &TARGET_CELLS, &REFINEMENT).is_ok());
    assert!(REFINEMENT.iter().any(|first| {
        REFINEMENT
            .iter()
            .any(|second| first.conductor == second.conductor && first.field != second.field)
    }));
    assert!(REFINEMENT.iter().any(|first| {
        REFINEMENT
            .iter()
            .any(|second| first.field == second.field && first.conductor != second.conductor)
    }));

    let mut adjacent_owners = Vec::new();
    for (later, cell) in TARGET_CELLS.iter().enumerate() {
        for (earlier, neighbor) in TARGET_CELLS[..later].iter().enumerate() {
            if cell
                .iter()
                .filter(|&vertex| neighbor.contains(vertex))
                .count()
                == 3
            {
                adjacent_owners.push([OWNER[earlier], OWNER[later]]);
            }
        }
    }
    adjacent_owners.sort_unstable();
    assert_eq!(adjacent_owners, [[0, 1], [1, 2], [1, 3], [3, 3]]);
    let arcs: Vec<_> = (1..=PARENT.len())
        .map(|child| [PARENT[child - 1], child])
        .collect();
    assert_eq!(arcs, [[0, 1], [1, 2], [1, 3]]);
    assert_eq!(
        arcs.iter().filter(|arc| arc.contains(&HUB)).count(),
        3,
        "the hub has three face neighbours"
    );
}

#[test]
fn every_arc_cut_replays_the_exact_threshold() {
    let source_edges = SOURCE_ENDPOINTS.map(directed_edge);
    let target_edges = TARGET_ENDPOINTS.map(directed_edge);
    // Seam s separates the subtree of patch s + 1, on the right, from the rest.
    let owners: [_; PARENT.len()] = std::array::from_fn(|seam| {
        let below = subtree(seam + 1);
        OWNER.map(|owner| if below.contains(&owner) { Right } else { Left })
    });
    let sources = owners.each_ref().map(|target_patches| {
        WhitneyPatchSource::new(
            WhitneyPatchGeometry {
                source: WhitneyMesh {
                    cells: &SOURCE_CELLS,
                    edges: &source_edges,
                },
                target: WhitneyMesh {
                    cells: &TARGET_CELLS,
                    edges: &target_edges,
                },
                refinement: &REFINEMENT,
                target_patches,
                tests: &TESTS,
                tick_length: WhitneyTickLength {
                    numerator: NonZeroU32::new(TICK_LENGTH.0).unwrap(),
                    denominator: NonZeroU32::new(TICK_LENGTH.1).unwrap(),
                },
            },
            ORIGINAL_GRAM,
            ORIGINAL_COEFFICIENTS,
        )
        .unwrap()
    });
    let original = sources[0].frozen_work();
    let receipt = original.check_receipt(ORIGINAL_MOMENTS).unwrap();
    assert_eq!(
        original
            .check_receipt(FrozenWorkCoordinates {
                numerators: &[-MOMENT.0],
                ..ORIGINAL_MOMENTS
            })
            .unwrap_err(),
        FrozenWorkError::MomentMismatch { row: 0 }
    );

    assert_eq!(BELOW_MINIMUM, (MINIMUM.0 - 1, MINIMUM.1));
    let exact = budget(MINIMUM);
    let below = budget(BELOW_MINIMUM);
    let field = FIELD.map(rational);
    let retargeted_source = SOURCE.map(|n| rational((n, u64::from(SOURCE_DENOMINATOR))));
    let covector = [rational(WORK_COVECTOR)];

    for (seam, source) in sources.iter().enumerate() {
        let cut_receipt = if seam == 0 {
            receipt
        } else {
            assert_eq!(
                WhitneyPatchCurlSystem::new(source, receipt).unwrap_err(),
                WhitneyPatchError::ForeignReceipt,
                "seam {seam}"
            );
            source
                .frozen_work()
                .check_receipt(receipt.moments())
                .unwrap()
        };
        let system = WhitneyPatchCurlSystem::new(source, cut_receipt)
            .unwrap_or_else(|error| panic!("seam {seam} admission failed: {error}"));
        let below_seam = subtree(seam + 1);
        let above: Vec<_> = (0..PATCH_EDGES.len())
            .filter(|p| !below_seam.contains(p))
            .collect();
        assert_eq!(
            system.patch_edges(Left),
            edge_union(above.iter().copied()),
            "seam {seam}"
        );
        assert_eq!(
            system.patch_edges(Right),
            edge_union(below_seam.iter().copied()),
            "seam {seam}"
        );
        // Running intersection on the tree makes the cut interface one seam.
        assert_eq!(system.shared_edges(), SEAM_EDGES[seam], "seam {seam}");
        assert_eq!(
            system.check_global_primal(exact, &retargeted_source),
            Err(WhitneyPatchError::WorkMismatch { row: 0 }),
            "seam {seam}"
        );

        let left = restrict(&field, system.patch_edges(Left));
        let right = restrict(&field, system.patch_edges(Right));
        let local = WhitneyPatchCoordinates {
            left: &left,
            right: &right,
        };
        let reaction: Vec<_> = SEAM_REACTION[seam].iter().copied().map(rational).collect();
        let adjoint = WhitneyPatchAdjoint {
            field: local,
            work_multipliers: &covector,
            left_reaction: &reaction,
        };
        for (limit, primal, dual) in [
            (exact, Ok(()), Err(WhitneyPatchError::AdjointDoesNotExclude)),
            (below, Err(WhitneyPatchError::PrimalExceedsBudget), Ok(())),
        ] {
            assert_eq!(
                system.check_global_primal(limit, &field),
                primal,
                "seam {seam}"
            );
            assert_eq!(
                system.check_patch_primal(limit, local),
                primal,
                "seam {seam}"
            );
            assert_eq!(
                system.check_global_adjoint(limit, &field, &covector),
                dual,
                "seam {seam}"
            );
            assert_eq!(
                system.check_patch_adjoint(limit, adjoint),
                dual,
                "seam {seam}"
            );
        }

        // The parent side carries the positive reaction.
        let edge = SEAM_EDGES[seam][0];
        let mut flipped = reaction.clone();
        flipped[0].numerator *= -1;
        assert_eq!(
            system.check_patch_adjoint(
                below,
                WhitneyPatchAdjoint {
                    left_reaction: &flipped,
                    ..adjoint
                }
            ),
            Err(WhitneyPatchError::PatchEquilibrium {
                patch: Left,
                column: system.patch_edges(Left).binary_search(&edge).unwrap(),
            }),
            "seam {seam}"
        );

        let mut wrong_trace = right.clone();
        wrong_trace[system.patch_edges(Right).binary_search(&edge).unwrap()].numerator += 1;
        assert_eq!(
            system.check_patch_primal(
                exact,
                WhitneyPatchCoordinates {
                    right: &wrong_trace,
                    ..local
                }
            ),
            Err(WhitneyPatchError::TraceMismatch { edge }),
            "seam {seam}"
        );
    }
}

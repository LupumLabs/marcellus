//! The cyclic three-wedge ball fixture through the tree and chain verifiers.

use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};

use crate::mesh::TetraTransfer;
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkGram, FrozenWorkTest, RationalValue, SquaredCurlBudget,
};
use crate::replay::whitney::{
    PatchSide, WhitneyEdge, WhitneyMesh, WhitneyPatchAdjoint, WhitneyPatchChainAdjoint,
    WhitneyPatchChainCurlSystem, WhitneyPatchChainError as ChainError, WhitneyPatchChainGeometry,
    WhitneyPatchChainSource, WhitneyPatchCoordinates, WhitneyPatchCurlSystem, WhitneyPatchError,
    WhitneyPatchGeometry, WhitneyPatchSource, WhitneyPatchTreeAdjoint, WhitneyPatchTreeCurlSystem,
    WhitneyPatchTreeError as TreeError, WhitneyPatchTreeGeometry, WhitneyPatchTreeSource,
    WhitneyTickLength,
};

use super::fixtures::whitney_patch_graph as fixture;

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

fn edges(endpoints: &[[[i16; 3]; 2]]) -> Vec<WhitneyEdge> {
    endpoints
        .iter()
        .map(|&[tail, head]| WhitneyEdge { tail, head })
        .collect()
}

fn patches<'a>(
    source_edges: &'a [WhitneyEdge],
    target_edges: &'a [WhitneyEdge],
    owner: &'a [usize],
) -> WhitneyPatchChainGeometry<'a> {
    WhitneyPatchChainGeometry {
        source: WhitneyMesh {
            cells: &SOURCE_CELLS,
            edges: source_edges,
        },
        target: WhitneyMesh {
            cells: &TARGET_CELLS,
            edges: target_edges,
        },
        refinement: &REFINEMENT,
        target_patches: owner,
        patch_count: NonZeroUsize::new(owner.iter().max().unwrap() + 1).unwrap(),
        tests: &TESTS,
        tick_length: WhitneyTickLength {
            numerator: NonZeroU32::new(TICK_LENGTH.0).unwrap(),
            denominator: NonZeroU32::new(TICK_LENGTH.1).unwrap(),
        },
    }
}

fn admit_tree(
    patches: WhitneyPatchChainGeometry<'_>,
    parents: &[usize],
    gram: FrozenWorkGram<'_>,
) -> Result<(), TreeError> {
    let source = WhitneyPatchTreeSource::new(
        WhitneyPatchTreeGeometry { patches, parents },
        gram,
        ORIGINAL_COEFFICIENTS,
    )
    .unwrap();
    let receipt = source
        .frozen_work()
        .check_receipt(ORIGINAL_MOMENTS)
        .unwrap();
    WhitneyPatchTreeCurlSystem::new(&source, receipt).map(|_| ())
}

#[test]
fn every_rooted_tree_on_the_wedges_passes_the_gram_and_splits_an_edge() {
    // Each half cell of the source straddles all three wedges.
    assert!(TetraTransfer::new(&SOURCE_CELLS, &TARGET_CELLS, &REFINEMENT).is_ok());
    for half in 0..SOURCE_CELLS.len() {
        let wedges = REFINEMENT.iter().filter(|p| p.conductor == half).count();
        assert_eq!(wedges, TARGET_CELLS.len());
    }
    let source_edges = edges(&SOURCE_ENDPOINTS);
    let target_edges = edges(&TARGET_ENDPOINTS);
    // Relabeled wedges with either parent array give every rooted spanning tree. The
    // scan runs after the receipt, geometry, ownership and full cross-Gram checks.
    assert_eq!(ROOTED_TREES.len(), 12);
    for (owner, parents, edge) in &ROOTED_TREES {
        let patches = patches(&source_edges, &target_edges, owner);
        assert_eq!(
            admit_tree(patches, parents, ORIGINAL_GRAM),
            Err(TreeError::Patches(ChainError::RunningIntersection {
                edge: *edge
            })),
            "{owner:?} {parents:?}"
        );
        // A path tree is a chain on the same labeling, with the same split edge.
        if parents == &[0, 1] {
            let chain = WhitneyPatchChainSource::new(patches, ORIGINAL_GRAM, ORIGINAL_COEFFICIENTS)
                .unwrap();
            let receipt = chain.frozen_work().check_receipt(ORIGINAL_MOMENTS).unwrap();
            assert_eq!(
                WhitneyPatchChainCurlSystem::new(&chain, receipt).unwrap_err(),
                ChainError::RunningIntersection { edge: *edge },
                "{owner:?}"
            );
        }
    }

    // A Gram change orthogonal to the source coefficients keeps the receipt valid,
    // and the physical cross Gram refuses it before the scan, at its first entry.
    let mut changed = GRAM;
    changed[0] += i32::try_from(SOURCE[1]).unwrap();
    changed[1] -= i32::try_from(SOURCE[0]).unwrap();
    let gram = FrozenWorkGram {
        numerators: &changed,
        ..ORIGINAL_GRAM
    };
    let patches = patches(&source_edges, &target_edges, &OWNER);
    assert_eq!(
        admit_tree(patches, &[0, 1], gram),
        Err(TreeError::Patches(ChainError::SourceGramMismatch {
            row: 0,
            edge: 0
        }))
    );
}

#[test]
fn one_patch_ball_admits_three_quarters_and_excludes_below() {
    // All wedges in one patch need no seams, so the global field and covector decide.
    let source_edges = edges(&SOURCE_ENDPOINTS);
    let target_edges = edges(&TARGET_ENDPOINTS);
    let owner = [0; TARGET_CELLS.len()];
    let patches = patches(&source_edges, &target_edges, &owner);
    let source = WhitneyPatchTreeSource::new(
        WhitneyPatchTreeGeometry {
            patches,
            parents: &[],
        },
        ORIGINAL_GRAM,
        ORIGINAL_COEFFICIENTS,
    )
    .unwrap();
    let receipt = source
        .frozen_work()
        .check_receipt(ORIGINAL_MOMENTS)
        .unwrap();
    let system = WhitneyPatchTreeCurlSystem::new(&source, receipt).unwrap();
    let all: Vec<usize> = (0..TARGET_ENDPOINTS.len()).collect();
    assert_eq!(system.patch_edges(0), Some(&all[..]));

    let field = FIELD.map(rational);
    let fields: [&[RationalValue]; 1] = [&field];
    let covector = [rational(WORK_COVECTOR)];
    let adjoint = WhitneyPatchTreeAdjoint {
        field: &fields,
        work_multipliers: &covector,
        reactions: &[],
    };
    let patches = TreeError::Patches;
    assert_eq!(system.check_primal(budget(MINIMUM), &fields), Ok(()));
    assert_eq!(
        system.check_adjoint(budget(MINIMUM), adjoint),
        Err(patches(ChainError::AdjointDoesNotExclude))
    );
    for below in [BELOW_MINIMUM, TIGHT_BELOW_MINIMUM] {
        assert_eq!(
            system.check_primal(budget(below), &fields),
            Err(patches(ChainError::PrimalExceedsBudget))
        );
        assert_eq!(system.check_adjoint(budget(below), adjoint), Ok(()));
    }
}

// Exact sum of two small rational words.
fn add((a, b): (i64, u64), (c, d): (i64, u64)) -> (i64, u64) {
    let (b, d) = (i64::try_from(b).unwrap(), i64::try_from(d).unwrap());
    (a * d + c * b, u64::try_from(b * d).unwrap())
}

#[test]
fn balanced_nonconforming_cut_adjoints_exclude_on_two_patches_chains_and_trees() {
    // Wedge 0 against wedges 1 and 2: one seam carrying faces abc0 and abc1.
    let cut = [0, 1, 1];
    let source_edges = edges(&SOURCE_ENDPOINTS);
    let target_edges = edges(&TARGET_ENDPOINTS);
    let patches = patches(&source_edges, &target_edges, &cut);
    let chain_source =
        WhitneyPatchChainSource::new(patches, ORIGINAL_GRAM, ORIGINAL_COEFFICIENTS).unwrap();
    let receipt = chain_source
        .frozen_work()
        .check_receipt(ORIGINAL_MOMENTS)
        .unwrap();
    let chain = WhitneyPatchChainCurlSystem::new(&chain_source, receipt).unwrap();
    let tree_source = WhitneyPatchTreeSource::new(
        WhitneyPatchTreeGeometry {
            patches,
            parents: &[0],
        },
        ORIGINAL_GRAM,
        ORIGINAL_COEFFICIENTS,
    )
    .unwrap();
    let receipt = tree_source
        .frozen_work()
        .check_receipt(ORIGINAL_MOMENTS)
        .unwrap();
    let tree = WhitneyPatchTreeCurlSystem::new(&tree_source, receipt).unwrap();
    let sides = cut.map(|patch| [PatchSide::Left, PatchSide::Right][patch]);
    let pair_source = WhitneyPatchSource::new(
        WhitneyPatchGeometry {
            source: patches.source,
            target: patches.target,
            refinement: &REFINEMENT,
            target_patches: &sides,
            tests: &TESTS,
            tick_length: patches.tick_length,
        },
        ORIGINAL_GRAM,
        ORIGINAL_COEFFICIENTS,
    )
    .unwrap();
    let receipt = pair_source
        .frozen_work()
        .check_receipt(ORIGINAL_MOMENTS)
        .unwrap();
    let pair = WhitneyPatchCurlSystem::new(&pair_source, receipt).unwrap();
    let shared = chain.seam_edges(0).unwrap();
    assert_eq!(shared, [0, 1, 2, 3, 4]);
    assert_eq!(pair.shared_edges(), shared);
    assert_eq!(chain.patch_edges(0), Some(PATCH_EDGES[0]));

    // The cut reaction is the force on wedge 0 from graph seams 01 and 02, where
    // wedge 0 is the lower end.
    let reaction: Vec<_> = shared
        .iter()
        .map(|&edge| {
            let words = (0..2).filter_map(|seam| {
                let slot = SEAM_EDGES[seam].iter().position(|&e| e == edge)?;
                Some(SEAM_REACTION[seam][slot])
            });
            rational(words.fold((0, 1), add))
        })
        .collect();
    let mut flipped = reaction.clone();
    flipped[1].numerator *= -1;
    assert_ne!(flipped[1].numerator, 0);

    let global = FIELD.map(rational);
    let local: Vec<Vec<_>> = (0..2)
        .map(|p| {
            let edges = chain.patch_edges(p).unwrap();
            edges.iter().map(|&e| global[e]).collect()
        })
        .collect();
    // Adding the zero-curl wedge-0 gradient breaks the seam on edges 1 and 2.
    let broken: Vec<_> = local[0]
        .iter()
        .zip(BROKEN_FIELD[0])
        .map(|(value, &extra)| {
            let value = (value.numerator, value.denominator.get());
            rational(add(value, extra))
        })
        .collect();
    let covector = [rational(WORK_COVECTOR)];
    let check = |field: [&[RationalValue]; 2], reaction: &[RationalValue], limit| {
        let words = [reaction];
        let chain = chain.check_adjoint(
            budget(limit),
            WhitneyPatchChainAdjoint {
                field: &field,
                work_multipliers: &covector,
                reactions: &words,
            },
        );
        let tree = tree.check_adjoint(
            budget(limit),
            WhitneyPatchTreeAdjoint {
                field: &field,
                work_multipliers: &covector,
                reactions: &words,
            },
        );
        let pair = pair.check_patch_adjoint(
            budget(limit),
            WhitneyPatchAdjoint {
                field: WhitneyPatchCoordinates {
                    left: field[0],
                    right: field[1],
                },
                work_multipliers: &covector,
                left_reaction: reaction,
            },
        );
        (chain, tree, pair)
    };
    // Balance, not matching, excludes (Balanced.excludes in
    // proofs/Max/WhitneyPatchGraphSoundness.lean). The gradient has zero curl, so
    // the energy is still 3/4 and equality at the minimum is not excluded.
    for field in [[&local[0][..], &local[1]], [&broken, &local[1]]] {
        for below in [BELOW_MINIMUM, TIGHT_BELOW_MINIMUM] {
            assert_eq!(check(field, &reaction, below), (Ok(()), Ok(()), Ok(())));
        }
        let refused = ChainError::AdjointDoesNotExclude;
        assert_eq!(
            check(field, &reaction, MINIMUM),
            (
                Err(refused),
                Err(TreeError::Patches(refused)),
                Err(WhitneyPatchError::AdjointDoesNotExclude)
            )
        );
    }
    // One flipped reaction sign still fails balance on wedge 0 at edge 1.
    let unbalanced = ChainError::PatchEquilibrium {
        patch: 0,
        column: 1,
    };
    assert_eq!(
        check([&broken, &local[1]], &flipped, BELOW_MINIMUM),
        (
            Err(unbalanced),
            Err(TreeError::Patches(unbalanced)),
            Err(WhitneyPatchError::PatchEquilibrium {
                patch: PatchSide::Left,
                column: 1
            })
        )
    );
    // The primal still compares the seam traces.
    let field = [&broken[..], &local[1]];
    let mismatch = ChainError::TraceMismatch { seam: 0, edge: 1 };
    assert_eq!(chain.check_primal(budget(MINIMUM), &field), Err(mismatch));
    assert_eq!(
        tree.check_primal(budget(MINIMUM), &field),
        Err(TreeError::Patches(mismatch))
    );
    assert_eq!(
        pair.check_patch_primal(
            budget(MINIMUM),
            WhitneyPatchCoordinates {
                left: field[0],
                right: field[1],
            }
        ),
        Err(WhitneyPatchError::TraceMismatch { edge: 1 })
    );
}

//! Whitney replay of a four-patch affine chain and its three cuts.

use std::{
    num::{NonZeroU32, NonZeroU64, NonZeroUsize},
    ptr,
};

use crate::mesh::TetraOverlapPiece;
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkError, FrozenWorkGram, FrozenWorkTest, RationalValue,
    SquaredCurlBudget,
};
use crate::replay::whitney::{
    PatchSide, WhitneyChartEvidence, WhitneyChartIdentity, WhitneyEdge, WhitneyMesh,
    WhitneyPatchAdjoint, WhitneyPatchChainAdjoint, WhitneyPatchChainCheck,
    WhitneyPatchChainCurlSystem, WhitneyPatchChainError as ChainError, WhitneyPatchChainGeometry,
    WhitneyPatchChainSource, WhitneyPatchChainVector, WhitneyPatchCoordinates,
    WhitneyPatchCurlSystem, WhitneyPatchError, WhitneyPatchGeometry, WhitneyPatchSource,
    WhitneyPort, WhitneyTickLength,
};

use super::fixtures::whitney_patch_chain as fixture;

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

fn rationals(words: &[(i64, u64)]) -> Vec<RationalValue> {
    words.iter().copied().map(rational).collect()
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

fn chain_geometry<'a>(
    source_edges: &'a [WhitneyEdge],
    target_edges: &'a [WhitneyEdge],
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
        target_patches: &OWNER,
        patch_count: NonZeroUsize::new(PATCH_EDGES.len()).unwrap(),
        tests: &TESTS,
        tick_length: WhitneyTickLength {
            numerator: NonZeroU32::new(TICK_LENGTH.0).unwrap(),
            denominator: NonZeroU32::new(TICK_LENGTH.1).unwrap(),
        },
    }
}

fn chain_source(geometry: WhitneyPatchChainGeometry<'_>) -> WhitneyPatchChainSource<'_> {
    WhitneyPatchChainSource::new(geometry, ORIGINAL_GRAM, ORIGINAL_COEFFICIENTS).unwrap()
}

fn admit_chain<'a>(
    source: &'a WhitneyPatchChainSource<'a>,
) -> Result<WhitneyPatchChainCurlSystem<'a>, ChainError> {
    let receipt = source
        .frozen_work()
        .check_receipt(ORIGINAL_MOMENTS)
        .unwrap();
    WhitneyPatchChainCurlSystem::new(source, receipt)
}

fn restrict(field: &[RationalValue], edges: &[usize]) -> Vec<RationalValue> {
    edges.iter().map(|&edge| field[edge]).collect()
}

fn edge_union(blocks: &[&[usize]]) -> Vec<usize> {
    let mut edges: Vec<_> = blocks.iter().flat_map(|&edges| edges).copied().collect();
    edges.sort_unstable();
    edges.dedup();
    edges
}

fn project(
    system: &WhitneyPatchCurlSystem<'_>,
    field: &[RationalValue],
) -> [Vec<RationalValue>; 2] {
    [Left, Right].map(|side| restrict(field, system.patch_edges(side)))
}

#[test]
fn nonnested_meshes_have_the_intended_face_chain() {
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
    assert_eq!(adjacent_owners, [[0, 1], [1, 2], [2, 3], [3, 3]]);
}

#[test]
fn affine_whitney_chain_replays_every_prefix_cut() {
    let source_edges = SOURCE_ENDPOINTS.map(directed_edge);
    let target_edges = TARGET_ENDPOINTS.map(directed_edge);
    let owners: [_; 3] =
        std::array::from_fn(|cut| OWNER.map(|owner| if owner <= cut { Left } else { Right }));
    let chain = chain_geometry(&source_edges, &target_edges);
    let geometry = WhitneyPatchGeometry {
        source: chain.source,
        target: chain.target,
        refinement: chain.refinement,
        target_patches: &owners[0],
        tests: chain.tests,
        tick_length: chain.tick_length,
    };
    let sources = owners.each_ref().map(|target_patches| {
        WhitneyPatchSource::new(
            WhitneyPatchGeometry {
                target_patches,
                ..geometry
            },
            ORIGINAL_GRAM,
            ORIGINAL_COEFFICIENTS,
        )
        .unwrap()
    });
    let moments = ORIGINAL_MOMENTS;
    let original = sources[0].frozen_work();
    let receipt = original.check_receipt(moments).unwrap();
    assert_eq!(
        original
            .check_receipt(FrozenWorkCoordinates {
                numerators: &[-MOMENT.0],
                ..moments
            })
            .unwrap_err(),
        FrozenWorkError::MomentMismatch { row: 0 }
    );

    // Each registration fixes its ownership. All cuts check the original signed moments.
    let systems: [_; 3] = std::array::from_fn(|cut| {
        let source = &sources[cut];
        let cut_receipt = if cut == 0 {
            receipt
        } else {
            assert_eq!(
                WhitneyPatchCurlSystem::new(source, receipt).unwrap_err(),
                WhitneyPatchError::ForeignReceipt,
                "cut {cut}"
            );
            source
                .frozen_work()
                .check_receipt(receipt.moments())
                .unwrap()
        };
        let system = WhitneyPatchCurlSystem::new(source, cut_receipt)
            .unwrap_or_else(|error| panic!("cut {cut} admission failed: {error}"));
        let used = system.receipt();
        assert!(ptr::eq(used.origin(), source.frozen_work()));
        assert_eq!(used.moments().numerators, moments.numerators);
        assert_eq!(used.moments().denominator, moments.denominator);
        system
    });
    let [first, middle, last] = systems.each_ref().map(WhitneyPatchCurlSystem::shared_edges);
    assert!(
        middle
            .iter()
            .any(|edge| first.contains(edge) && last.contains(edge)),
        "the spine edge belongs to all three cut interfaces"
    );

    assert_eq!(BELOW_MINIMUM, (MINIMUM.0 - 1, MINIMUM.1));
    let exact = budget(MINIMUM);
    let below = budget(BELOW_MINIMUM);
    let field = FIELD.map(rational);
    let reversed_field = FIELD.map(|(n, d)| rational((-n, d)));
    let retargeted_source = SOURCE.map(|n| rational((n, u64::from(SOURCE_DENOMINATOR))));
    let covector = [rational(WORK_COVECTOR)];

    for (cut, system) in systems.iter().enumerate() {
        assert_eq!(
            system.patch_edges(Left),
            edge_union(&PATCH_EDGES[..=cut]),
            "cut {cut}"
        );
        assert_eq!(
            system.patch_edges(Right),
            edge_union(&PATCH_EDGES[cut + 1..]),
            "cut {cut}"
        );
        assert_eq!(system.shared_edges(), SEAM_EDGES[cut], "cut {cut}");
        assert_eq!(
            system.check_global_primal(exact, &retargeted_source),
            Err(WhitneyPatchError::WorkMismatch { row: 0 }),
            "cut {cut}"
        );

        let [left, right] = project(system, &field);
        let local = WhitneyPatchCoordinates {
            left: &left,
            right: &right,
        };
        let reaction = rationals(SEAM_REACTION[cut]);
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
                "cut {cut}"
            );
            assert_eq!(system.check_patch_primal(limit, local), primal, "cut {cut}");
            assert_eq!(
                system.check_global_adjoint(limit, &field, &covector),
                dual,
                "cut {cut}"
            );
            assert_eq!(
                system.check_patch_adjoint(limit, adjoint),
                dual,
                "cut {cut}"
            );
        }

        let [reversed_left, reversed_right] = project(system, &reversed_field);
        assert_eq!(
            system.check_patch_primal(
                exact,
                WhitneyPatchCoordinates {
                    left: &reversed_left,
                    right: &reversed_right,
                }
            ),
            Err(WhitneyPatchError::WorkMismatch { row: 0 }),
            "cut {cut}"
        );

        let slot = reaction
            .iter()
            .position(|value| value.numerator != 0)
            .expect("each seam has a nonzero reaction");
        let edge = system.shared_edges()[slot];
        let left_column = system.patch_edges(Left).binary_search(&edge).unwrap();
        let right_column = system.patch_edges(Right).binary_search(&edge).unwrap();
        let mut wrong_reaction = reaction.clone();
        wrong_reaction[slot].numerator *= -1;
        assert_eq!(
            system.check_patch_adjoint(
                below,
                WhitneyPatchAdjoint {
                    left_reaction: &wrong_reaction,
                    ..adjoint
                }
            ),
            Err(WhitneyPatchError::PatchEquilibrium {
                patch: Left,
                column: left_column
            }),
            "cut {cut}"
        );

        let mut wrong_trace = right.clone();
        wrong_trace[right_column].numerator += 1;
        assert_eq!(
            system.check_patch_primal(
                exact,
                WhitneyPatchCoordinates {
                    right: &wrong_trace,
                    ..local
                }
            ),
            Err(WhitneyPatchError::TraceMismatch { edge }),
            "cut {cut}"
        );
    }
}

#[test]
fn affine_whitney_chain_replays_full_and_reduced_witnesses() {
    let source_edges = SOURCE_ENDPOINTS.map(directed_edge);
    let target_edges = TARGET_ENDPOINTS.map(directed_edge);
    let source = chain_source(chain_geometry(&source_edges, &target_edges));
    let system = admit_chain(&source).unwrap();
    assert!(ptr::eq(system.receipt().origin(), source.frozen_work()));
    assert_eq!(system.patch_count(), PATCH_EDGES.len());
    for (patch, (&edges, &trace)) in PATCH_EDGES.iter().zip(&TRACE_EDGES).enumerate() {
        assert_eq!(system.patch_edges(patch), Some(edges));
        assert_eq!(system.patch_trace_edges(patch), Some(trace));
    }
    for (seam, &edges) in SEAM_EDGES.iter().enumerate() {
        assert_eq!(system.seam_edges(seam), Some(edges));
    }

    let ports: [_; PATCH_EDGES.len()] = std::array::from_fn(|patch| {
        let mut ports: Vec<_> = TRACE_EDGES[patch]
            .iter()
            .copied()
            .map(WhitneyPort::SharedEdge)
            .collect();
        if RETAINS_WORK[patch] {
            ports.push(WhitneyPort::Work(0));
        }
        ports
    });
    let lifts = LIFT.map(rationals);
    let evidence: [_; PATCH_EDGES.len()] = std::array::from_fn(|patch| WhitneyChartEvidence {
        ports: &ports[patch],
        lift: &lifts[patch],
    });
    let charts = system.check_charts(&evidence).unwrap();
    for (patch, field) in REDUCED_FIELD.iter().enumerate() {
        assert_eq!(charts.width(patch), Some(field.len()));
    }

    let global = FIELD.map(rational);
    let local = PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let reaction_words = SEAM_REACTION.map(rationals);
    let reactions = reaction_words.each_ref().map(Vec::as_slice);
    let covector = [rational(WORK_COVECTOR)];
    let adjoint = WhitneyPatchChainAdjoint {
        field: &full,
        work_multipliers: &covector,
        reactions: &reactions,
    };
    let reduced_adjoint = WhitneyPatchChainAdjoint {
        field: &reduced,
        ..adjoint
    };
    let exact = budget(MINIMUM);
    let below = budget(BELOW_MINIMUM);
    for (limit, primal, dual) in [
        (exact, Ok(()), Err(ChainError::AdjointDoesNotExclude)),
        (below, Err(ChainError::PrimalExceedsBudget), Ok(())),
    ] {
        assert_eq!(system.check_primal(limit, &full), primal);
        assert_eq!(system.check_adjoint(limit, adjoint), dual);
        assert_eq!(charts.check_primal(limit, &reduced), primal);
        assert_eq!(charts.check_adjoint(limit, reduced_adjoint), dual);
    }

    let seam = 1;
    let spine = 0;
    let index = SEAM_EDGES[seam].binary_search(&spine).unwrap();
    let mut changed_reaction = reaction_words[seam].clone();
    changed_reaction[index].numerator *= -1;
    let mut wrong_reactions = reactions;
    wrong_reactions[seam] = &changed_reaction;
    assert_eq!(
        system.check_adjoint(
            below,
            WhitneyPatchChainAdjoint {
                reactions: &wrong_reactions,
                ..adjoint
            },
        ),
        Err(ChainError::PatchEquilibrium {
            patch: seam,
            column: PATCH_EDGES[seam].binary_search(&spine).unwrap(),
        })
    );
    assert_eq!(
        charts.check_adjoint(
            below,
            WhitneyPatchChainAdjoint {
                reactions: &wrong_reactions,
                ..reduced_adjoint
            },
        ),
        Err(ChainError::PatchEquilibrium {
            patch: seam,
            column: TRACE_EDGES[seam].binary_search(&spine).unwrap(),
        })
    );

    let mut changed_trace = local[seam + 1].clone();
    changed_trace[PATCH_EDGES[seam + 1].binary_search(&spine).unwrap()].numerator += 1;
    let mut wrong_fields = full;
    wrong_fields[seam + 1] = &changed_trace;
    assert_eq!(
        system.check_primal(exact, &wrong_fields),
        Err(ChainError::TraceMismatch { seam, edge: spine })
    );

    // Drop just the independent work port and its lift column.
    let patch = RETAINS_WORK.iter().position(|&retains| retains).unwrap();
    let trace_width = TRACE_EDGES[patch].len();
    let shorter_lift: Vec<_> = lifts[patch]
        .chunks_exact(ports[patch].len())
        .flat_map(|row| row[..trace_width].iter().copied())
        .collect();
    let mut incomplete = evidence;
    incomplete[patch] = WhitneyChartEvidence {
        ports: &ports[patch][..trace_width],
        lift: &shorter_lift,
    };
    let error = system.check_charts(&incomplete).unwrap_err();
    assert!(
        matches!(
            error,
            ChainError::ChartMismatch {
                patch: failed,
                identity: WhitneyChartIdentity::Complete,
                row,
                ..
            } if failed == patch && row == trace_width
        ),
        "{error}"
    );
}

#[test]
fn chain_refuses_reused_source_coordinates_and_work_overflow() {
    let source_edges = SOURCE_ENDPOINTS.map(directed_edge);
    let target_edges = TARGET_ENDPOINTS.map(directed_edge);
    let source = chain_source(chain_geometry(&source_edges, &target_edges));
    let system = admit_chain(&source).unwrap();
    let exact = budget(MINIMUM);

    let retargeted = SOURCE.map(|n| rational((n, u64::from(SOURCE_DENOMINATOR))));
    let local = PATCH_EDGES.map(|edges| restrict(&retargeted, edges));
    assert_eq!(
        system.check_primal(exact, &local.each_ref().map(Vec::as_slice)),
        Err(ChainError::WorkMismatch { row: 0 })
    );

    // Both private edges contribute to the first patch's work dot product.
    let mut overwide = [rational((0, 1)); FIELD.len()];
    overwide[4] = rational((1, u64::MAX));
    overwide[5] = rational((1, u64::MAX - 1));
    let local = PATCH_EDGES.map(|edges| restrict(&overwide, edges));
    assert_eq!(
        system.check_primal(exact, &local.each_ref().map(Vec::as_slice)),
        Err(ChainError::ArithmeticOutOfRange(
            WhitneyPatchChainCheck::Primal
        ))
    );
}

#[test]
fn chain_binds_receipt_identity_and_the_full_signed_gram() {
    let source_edges = SOURCE_ENDPOINTS.map(directed_edge);
    let target_edges = TARGET_ENDPOINTS.map(directed_edge);
    let geometry = chain_geometry(&source_edges, &target_edges);
    let source = chain_source(geometry);
    let other = chain_source(geometry);
    let foreign = other.frozen_work().check_receipt(ORIGINAL_MOMENTS).unwrap();
    assert_eq!(
        WhitneyPatchChainCurlSystem::new(&source, foreign).unwrap_err(),
        ChainError::ForeignReceipt
    );

    // The changes cancel in the source dot product and leave the moment intact.
    let mut wrong_gram = GRAM;
    wrong_gram[2] += 1;
    wrong_gram[5] += 1;
    let changed = WhitneyPatchChainSource::new(
        geometry,
        FrozenWorkGram {
            numerators: &wrong_gram,
            ..ORIGINAL_GRAM
        },
        ORIGINAL_COEFFICIENTS,
    )
    .unwrap();
    assert_eq!(
        admit_chain(&changed).unwrap_err(),
        ChainError::SourceGramMismatch { row: 0, edge: 2 }
    );
}

#[test]
fn chain_checks_dense_owners_and_running_intersection() {
    let source_edges = SOURCE_ENDPOINTS.map(directed_edge);
    let target_edges = TARGET_ENDPOINTS.map(directed_edge);
    let geometry = chain_geometry(&source_edges, &target_edges);
    for (owners, count, error) in [
        (&OWNER[..], 65, ChainError::PatchCount { actual: 65 }),
        (
            &OWNER[..OWNER.len() - 1],
            4,
            ChainError::OwnerShape {
                expected: OWNER.len(),
                actual: OWNER.len() - 1,
            },
        ),
        (
            &[0, 1, 2, 4, 3],
            4,
            ChainError::OwnerOutOfRange { cell: 3, patch: 4 },
        ),
        (&[0, 1, 1, 3, 3], 4, ChainError::EmptyPatch { patch: 2 }),
        (
            &[0, 2, 1, 3, 3],
            4,
            ChainError::RunningIntersection { edge: 1 },
        ),
    ] {
        let source = chain_source(WhitneyPatchChainGeometry {
            target_patches: owners,
            patch_count: NonZeroUsize::new(count).unwrap(),
            ..geometry
        });
        assert_eq!(admit_chain(&source).unwrap_err(), error);
    }
}

#[test]
fn one_patch_can_have_no_seams_or_selected_coordinates() {
    let geometry = WhitneyPatchChainGeometry {
        target_patches: &[0; OWNER.len()],
        patch_count: NonZeroUsize::MIN,
        tests: &[],
        ..chain_geometry(&[], &[])
    };
    let no_coordinates = FrozenWorkCoordinates {
        numerators: &[],
        denominator: NonZeroU32::MIN,
    };
    let source = WhitneyPatchChainSource::new(
        geometry,
        FrozenWorkGram {
            numerators: &[],
            denominator: NonZeroU32::MIN,
        },
        no_coordinates,
    )
    .unwrap();
    let receipt = source.frozen_work().check_receipt(no_coordinates).unwrap();
    let system = WhitneyPatchChainCurlSystem::new(&source, receipt).unwrap();
    assert_eq!(system.patch_count(), 1);
    assert_eq!(system.patch_edges(0), Some(&[][..]));
    assert_eq!(system.patch_trace_edges(0), Some(&[][..]));
    assert_eq!(system.seam_edges(0), None);

    let zero = budget((0, 1));
    let field: [&[RationalValue]; 1] = [&[]];
    let adjoint = WhitneyPatchChainAdjoint {
        field: &field,
        work_multipliers: &[],
        reactions: &[],
    };
    assert_eq!(system.check_primal(zero, &field), Ok(()));
    assert_eq!(
        system.check_adjoint(zero, adjoint),
        Err(ChainError::AdjointDoesNotExclude)
    );
    assert_eq!(
        system.check_adjoint(
            zero,
            WhitneyPatchChainAdjoint {
                reactions: &[&[]],
                ..adjoint
            }
        ),
        Err(ChainError::Shape {
            vector: WhitneyPatchChainVector::Reactions,
            expected: 0,
            actual: 1
        }),
    );

    let charts = system
        .check_charts(&[WhitneyChartEvidence {
            ports: &[],
            lift: &[],
        }])
        .unwrap();
    assert_eq!(charts.width(0), Some(0));
    assert_eq!(charts.check_primal(zero, &field), Ok(()));
    assert_eq!(
        charts.check_adjoint(zero, adjoint),
        Err(ChainError::AdjointDoesNotExclude)
    );
}

#[test]
fn empty_seam_keeps_its_reaction_slot() {
    let edges = [TARGET_ENDPOINTS[3], TARGET_ENDPOINTS[7]].map(directed_edge);
    let mesh = WhitneyMesh {
        cells: &TARGET_CELLS,
        edges: &edges,
    };
    let refinement: [_; TARGET_CELLS.len()] = std::array::from_fn(|cell| TetraOverlapPiece {
        conductor: cell,
        field: cell,
        vertices: TARGET_CELLS[cell],
    });
    let tests = [[1, 0], [0, 1]]
        .each_ref()
        .map(|numerators| FrozenWorkTest {
            numerators,
            denominator: NonZeroU32::MIN,
        });
    let geometry = WhitneyPatchChainGeometry {
        source: mesh,
        target: mesh,
        refinement: &refinement,
        target_patches: &[0, 1, 1, 2, 2],
        patch_count: NonZeroUsize::new(3).unwrap(),
        tests: &tests,
        ..chain_geometry(&edges, &edges)
    };

    // The edges never share a cell. The shared edge has masses 47/320 and
    // 11/80 and curl energies 17/24 and 3/2 on patches 1 and 2 respectively.
    // The private edge has mass 41/240 and curl energy 3/2 on patch 2.
    let denominator = NonZeroU32::new(960).unwrap();
    let source = WhitneyPatchChainSource::new(
        geometry,
        FrozenWorkGram {
            numerators: &[273, 0, 0, 164],
            denominator,
        },
        FrozenWorkCoordinates {
            numerators: &[1, 1],
            denominator: NonZeroU32::MIN,
        },
    )
    .unwrap();
    let receipt = source
        .frozen_work()
        .check_receipt(FrozenWorkCoordinates {
            numerators: &[273, 164],
            denominator,
        })
        .unwrap();
    let system = WhitneyPatchChainCurlSystem::new(&source, receipt).unwrap();
    assert_eq!(system.seam_edges(0), Some(&[][..]));
    assert_eq!(system.seam_edges(1), Some(&[0][..]));

    let one = rational((1, 1));
    let field: [&[RationalValue]; 3] = [&[], &[one], &[one, one]];
    let exact = budget((89, 24));
    assert_eq!(system.check_primal(exact, &field), Ok(()));
    let reaction = [rational((-118, 273))];
    let adjoint = WhitneyPatchChainAdjoint {
        field: &field,
        work_multipliers: &[(2120, 273), (360, 41)].map(rational),
        reactions: &[&[], &reaction],
    };
    let below = budget((88, 24));
    assert_eq!(system.check_adjoint(below, adjoint), Ok(()));
    for (reactions, vector, expected) in [
        (&[&reaction[..]][..], WhitneyPatchChainVector::Reactions, 2),
        (
            &[&reaction[..], &[]],
            WhitneyPatchChainVector::Reaction(0),
            0,
        ),
    ] {
        assert_eq!(
            system.check_adjoint(
                below,
                WhitneyPatchChainAdjoint {
                    reactions,
                    ..adjoint
                }
            ),
            Err(ChainError::Shape {
                vector,
                expected,
                actual: 1
            }),
        );
    }

    // The private edge changes only the second work row.
    let changed = [one, rational((2, 1))];
    assert_eq!(
        system.check_primal(budget((9, 1)), &[field[0], field[1], &changed]),
        Err(ChainError::WorkMismatch { row: 1 }),
    );
}

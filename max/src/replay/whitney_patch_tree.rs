//! Whitney replay of a branching four-patch tree and of the path case.

use std::{
    num::{NonZeroU32, NonZeroU64, NonZeroUsize},
    ptr,
};

use crate::mesh::{TetraMesh, TetraOverlapPiece, TickTetrahedron};
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkGram, FrozenWorkTest, RationalValue, SquaredCurlBudget,
};
use crate::replay::whitney::{
    WhitneyChartEvidence, WhitneyEdge, WhitneyGeometryError, WhitneyMesh, WhitneyPatchChainAdjoint,
    WhitneyPatchChainCheck, WhitneyPatchChainCurlSystem, WhitneyPatchChainError as ChainError,
    WhitneyPatchChainGeometry, WhitneyPatchChainSource, WhitneyPatchChainVector,
    WhitneyPatchTreeAdjoint, WhitneyPatchTreeCurlSystem, WhitneyPatchTreeError as TreeError,
    WhitneyPatchTreeGeometry, WhitneyPatchTreeSource, WhitneyPort, WhitneyTickLength,
};

use super::fixtures::whitney_patch_tree as fixture;

use super::fixtures::whitney_patch_chain as chain;

use TreeError::Patches;
use fixture::*;

// Physical declaration and original signed work of one generated fixture.
struct Data<'a> {
    source_cells: &'a [TickTetrahedron],
    source_endpoints: &'a [[[i16; 3]; 2]],
    target_cells: &'a [TickTetrahedron],
    target_endpoints: &'a [[[i16; 3]; 2]],
    refinement: &'a [TetraOverlapPiece],
    owner: &'a [usize],
    tests: [FrozenWorkTest<'a>; 1],
    gram: FrozenWorkGram<'a>,
    coefficients: FrozenWorkCoordinates<'a>,
    moments: FrozenWorkCoordinates<'a>,
}

const TREE: Data<'static> = Data {
    source_cells: &SOURCE_CELLS,
    source_endpoints: &SOURCE_ENDPOINTS,
    target_cells: &TARGET_CELLS,
    target_endpoints: &TARGET_ENDPOINTS,
    refinement: &REFINEMENT,
    owner: &OWNER,
    tests: [FrozenWorkTest {
        numerators: &PROBE,
        denominator: NonZeroU32::new(PROBE_DENOMINATOR).unwrap(),
    }],
    gram: FrozenWorkGram {
        numerators: &GRAM,
        denominator: NonZeroU32::new(GRAM_DENOMINATOR).unwrap(),
    },
    coefficients: FrozenWorkCoordinates {
        numerators: &SOURCE,
        denominator: NonZeroU32::new(SOURCE_DENOMINATOR).unwrap(),
    },
    moments: FrozenWorkCoordinates {
        numerators: &[MOMENT.0],
        denominator: NonZeroU32::new(MOMENT.1).unwrap(),
    },
};

const CHAIN: Data<'static> = Data {
    source_cells: &chain::SOURCE_CELLS,
    source_endpoints: &chain::SOURCE_ENDPOINTS,
    target_cells: &chain::TARGET_CELLS,
    target_endpoints: &chain::TARGET_ENDPOINTS,
    refinement: &chain::REFINEMENT,
    owner: &chain::OWNER,
    tests: [FrozenWorkTest {
        numerators: &chain::PROBE,
        denominator: NonZeroU32::new(chain::PROBE_DENOMINATOR).unwrap(),
    }],
    gram: FrozenWorkGram {
        numerators: &chain::GRAM,
        denominator: NonZeroU32::new(chain::GRAM_DENOMINATOR).unwrap(),
    },
    coefficients: FrozenWorkCoordinates {
        numerators: &chain::SOURCE,
        denominator: NonZeroU32::new(chain::SOURCE_DENOMINATOR).unwrap(),
    },
    moments: FrozenWorkCoordinates {
        numerators: &[chain::MOMENT.0],
        denominator: NonZeroU32::new(chain::MOMENT.1).unwrap(),
    },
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

fn edges(endpoints: &[[[i16; 3]; 2]]) -> Vec<WhitneyEdge> {
    endpoints
        .iter()
        .map(|&[tail, head]| WhitneyEdge { tail, head })
        .collect()
}

fn restrict(field: &[RationalValue], edges: &[usize]) -> Vec<RationalValue> {
    edges.iter().map(|&edge| field[edge]).collect()
}

fn tick_length() -> WhitneyTickLength {
    WhitneyTickLength {
        numerator: NonZeroU32::new(TICK_LENGTH.0).unwrap(),
        denominator: NonZeroU32::new(TICK_LENGTH.1).unwrap(),
    }
}

impl<'a> Data<'a> {
    fn patches(
        &'a self,
        source_edges: &'a [WhitneyEdge],
        target_edges: &'a [WhitneyEdge],
    ) -> WhitneyPatchChainGeometry<'a> {
        WhitneyPatchChainGeometry {
            source: WhitneyMesh {
                cells: self.source_cells,
                edges: source_edges,
            },
            target: WhitneyMesh {
                cells: self.target_cells,
                edges: target_edges,
            },
            refinement: self.refinement,
            target_patches: self.owner,
            patch_count: NonZeroUsize::new(self.owner.iter().max().unwrap() + 1).unwrap(),
            tests: &self.tests,
            tick_length: tick_length(),
        }
    }

    fn tree_source(
        &self,
        patches: WhitneyPatchChainGeometry<'a>,
        parents: &'a [usize],
    ) -> WhitneyPatchTreeSource<'a> {
        WhitneyPatchTreeSource::new(
            WhitneyPatchTreeGeometry { patches, parents },
            self.gram,
            self.coefficients,
        )
        .unwrap()
    }

    fn admit_tree(
        &self,
        source: &'a WhitneyPatchTreeSource<'a>,
    ) -> Result<WhitneyPatchTreeCurlSystem<'a>, TreeError> {
        let receipt = source.frozen_work().check_receipt(self.moments).unwrap();
        WhitneyPatchTreeCurlSystem::new(source, receipt)
    }
}

// Every trace edge, then the work row where it adds rank.
fn chart_ports(trace: &[&[usize]], retains_work: &[bool]) -> Vec<Vec<WhitneyPort>> {
    trace
        .iter()
        .zip(retains_work)
        .map(|(&edges, &work)| {
            let mut ports: Vec<_> = edges.iter().copied().map(WhitneyPort::SharedEdge).collect();
            if work {
                ports.push(WhitneyPort::Work(0));
            }
            ports
        })
        .collect()
}

fn evidence<'a>(
    ports: &'a [Vec<WhitneyPort>],
    lifts: &'a [Vec<RationalValue>],
) -> Vec<WhitneyChartEvidence<'a>> {
    ports
        .iter()
        .zip(lifts)
        .map(|(ports, lift)| WhitneyChartEvidence { ports, lift })
        .collect()
}

#[test]
fn branching_tree_admits_the_exact_budget_and_excludes_one_step_below() {
    let source_edges = edges(TREE.source_endpoints);
    let target_edges = edges(TREE.target_endpoints);
    let source = TREE.tree_source(TREE.patches(&source_edges, &target_edges), &PARENT);
    let system = TREE.admit_tree(&source).unwrap();
    assert!(ptr::eq(system.receipt().origin(), source.frozen_work()));
    assert_eq!(system.patch_count(), PATCH_EDGES.len());
    assert_eq!(system.parent(0), None);
    assert_eq!(system.parent(PATCH_EDGES.len()), None);
    for (patch, (&edges, &trace)) in PATCH_EDGES.iter().zip(&TRACE_EDGES).enumerate() {
        assert_eq!(system.patch_edges(patch), Some(edges));
        assert_eq!(system.patch_trace_edges(patch), Some(trace));
    }
    for (seam, &edges) in SEAM_EDGES.iter().enumerate() {
        assert_eq!(system.parent(seam + 1), Some(PARENT[seam]));
        assert_eq!(system.seam_edges(seam), Some(edges));
        assert!(!edges.is_empty(), "seam {seam}");
    }
    assert_eq!(system.seam_edges(SEAM_EDGES.len()), None);

    // The hub meets three seams. Its two children share spoke 2 with it.
    let hub_seams: Vec<_> = (0..PARENT.len())
        .filter(|&seam| seam + 1 == HUB || PARENT[seam] == HUB)
        .collect();
    assert_eq!(hub_seams, [0, 1, 2]);
    assert_eq!([PARENT[1], PARENT[2]], [HUB, HUB]);
    for patch in [HUB, 2, 3] {
        assert!(PATCH_EDGES[patch].contains(&2), "patch {patch}");
    }
    let mut union: Vec<_> = hub_seams
        .iter()
        .flat_map(|&seam| SEAM_EDGES[seam])
        .copied()
        .collect();
    union.sort_unstable();
    union.dedup();
    assert_eq!(system.patch_trace_edges(HUB), Some(&union[..]));

    let ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    let lifts = LIFT.map(rationals);
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();
    for (patch, field) in REDUCED_FIELD.iter().enumerate() {
        assert_eq!(charts.width(patch), Some(field.len()));
    }
    assert_eq!(charts.width(REDUCED_FIELD.len()), None);

    let global = FIELD.map(rational);
    let local = PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let reaction_words = SEAM_REACTION.map(rationals);
    let reactions = reaction_words.each_ref().map(Vec::as_slice);
    let covector = [rational(WORK_COVECTOR)];
    let adjoint = WhitneyPatchTreeAdjoint {
        field: &full,
        work_multipliers: &covector,
        reactions: &reactions,
    };
    let reduced_adjoint = WhitneyPatchTreeAdjoint {
        field: &reduced,
        ..adjoint
    };
    assert_eq!(MINIMUM, (70127, 1736656));
    assert_eq!(BELOW_MINIMUM, (MINIMUM.0 - 1, MINIMUM.1));
    let exact = budget(MINIMUM);
    let below = budget(BELOW_MINIMUM);
    for (limit, primal, dual) in [
        (
            exact,
            Ok(()),
            Err(Patches(ChainError::AdjointDoesNotExclude)),
        ),
        (below, Err(Patches(ChainError::PrimalExceedsBudget)), Ok(())),
    ] {
        assert_eq!(system.check_primal(limit, &full), primal);
        assert_eq!(system.check_adjoint(limit, adjoint), dual);
        assert_eq!(charts.check_primal(limit, &reduced), primal);
        assert_eq!(charts.check_adjoint(limit, reduced_adjoint), dual);
    }

    // Seam 2 joins patch 3 to the hub, so a changed spoke trace names seam 2.
    let mut changed = local[3].clone();
    changed[PATCH_EDGES[3].binary_search(&2).unwrap()].numerator += 1;
    let mut wrong_fields = full;
    wrong_fields[3] = &changed;
    assert_eq!(
        system.check_primal(exact, &wrong_fields),
        Err(Patches(ChainError::TraceMismatch { seam: 2, edge: 2 }))
    );
    let retargeted = SOURCE.map(|n| rational((n, u64::from(SOURCE_DENOMINATOR))));
    let local = PATCH_EDGES.map(|edges| restrict(&retargeted, edges));
    assert_eq!(
        system.check_primal(exact, &local.each_ref().map(Vec::as_slice)),
        Err(Patches(ChainError::WorkMismatch { row: 0 }))
    );

    // Both private edges contribute to the first patch's work dot product.
    let mut overwide = [rational((0, 1)); FIELD.len()];
    overwide[3] = rational((1, u64::MAX));
    overwide[4] = rational((1, u64::MAX - 1));
    let local = PATCH_EDGES.map(|edges| restrict(&overwide, edges));
    assert_eq!(
        system.check_primal(exact, &local.each_ref().map(Vec::as_slice)),
        Err(Patches(ChainError::ArithmeticOutOfRange(
            WhitneyPatchChainCheck::Primal
        )))
    );
}

#[test]
fn reactions_must_match_their_seam_and_sign() {
    let source_edges = edges(TREE.source_endpoints);
    let target_edges = edges(TREE.target_endpoints);
    let patches = TREE.patches(&source_edges, &target_edges);
    let source = TREE.tree_source(patches, &PARENT);
    let other = TREE.tree_source(patches, &PARENT);
    let foreign = other.frozen_work().check_receipt(TREE.moments).unwrap();
    assert_eq!(
        WhitneyPatchTreeCurlSystem::new(&source, foreign).unwrap_err(),
        Patches(ChainError::ForeignReceipt)
    );

    let system = TREE.admit_tree(&source).unwrap();
    let ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    let lifts = LIFT.map(rationals);
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();
    let global = FIELD.map(rational);
    let local = PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let reaction_words = SEAM_REACTION.map(rationals);
    let covector = [rational(WORK_COVECTOR)];
    let below = budget(BELOW_MINIMUM);

    let mut altered = reaction_words[0].clone();
    altered[1].numerator += 1;
    let mut flipped = reaction_words[2].clone();
    flipped[0].numerator *= -1;
    // Each case fails at the first patch checked: the parent of the changed seam.
    for (seam, words, patch, edge) in [
        (0, &altered, PARENT[0], SEAM_EDGES[0][1]),
        (2, &flipped, PARENT[2], SEAM_EDGES[2][0]),
        // Swapping the two child seams of the hub moves both reactions.
        (1, &reaction_words[2], HUB, 0),
    ] {
        let mut reactions = reaction_words.each_ref().map(Vec::as_slice);
        reactions[seam] = words;
        if seam == 1 {
            reactions[2] = &reaction_words[1];
        }
        for (field, columns, reduced_path) in
            [(&full, &PATCH_EDGES, false), (&reduced, &TRACE_EDGES, true)]
        {
            let witness = WhitneyPatchTreeAdjoint {
                field,
                work_multipliers: &covector,
                reactions: &reactions,
            };
            let verdict = if reduced_path {
                charts.check_adjoint(below, witness)
            } else {
                system.check_adjoint(below, witness)
            };
            assert_eq!(
                verdict,
                Err(Patches(ChainError::PatchEquilibrium {
                    patch,
                    column: columns[patch].binary_search(&edge).unwrap(),
                })),
                "seam {seam}, reduced {reduced_path}"
            );
        }
    }
}

#[test]
fn hub_child_reactions_sum_with_checked_arithmetic() {
    let source_edges = edges(TREE.source_endpoints);
    let target_edges = edges(TREE.target_endpoints);
    let source = TREE.tree_source(TREE.patches(&source_edges, &target_edges), &PARENT);
    let system = TREE.admit_tree(&source).unwrap();
    let ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    let lifts = LIFT.map(rationals);
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();
    let global = FIELD.map(rational);
    let local = PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let covector = [rational(WORK_COVECTOR)];

    // Seams 1 and 2 are the hub's children and share edge 2. Patch 0 still balances.
    let mut words = SEAM_REACTION.map(rationals);
    let [left, right] = [1, 2].map(|seam| SEAM_EDGES[seam].binary_search(&2).unwrap());
    words[1][left] = rational((1, u64::MAX));
    words[2][right] = rational((1, u64::MAX - 1));
    let reactions = words.each_ref().map(Vec::as_slice);
    for (field, reduced_path) in [(&full, false), (&reduced, true)] {
        let witness = WhitneyPatchTreeAdjoint {
            field,
            work_multipliers: &covector,
            reactions: &reactions,
        };
        let verdict = if reduced_path {
            charts.check_adjoint(budget(BELOW_MINIMUM), witness)
        } else {
            system.check_adjoint(budget(BELOW_MINIMUM), witness)
        };
        assert_eq!(
            verdict,
            Err(Patches(ChainError::ArithmeticOutOfRange(
                WhitneyPatchChainCheck::Adjoint
            ))),
            "reduced {reduced_path}"
        );
    }
}

#[test]
fn hub_adds_child_reactions_before_its_parent_reaction() {
    // One chain cell per patch: patch 0 owns cell 1, the hub owns cell 2, its children own
    // cells 3 and 4, and patch 4 owns cell 0 below the root. The spine edge 0 lies on every
    // seam, so the hub's parent seam and both child seams carry it.
    let source_edges = edges(CHAIN.source_endpoints);
    let target_edges = edges(CHAIN.target_endpoints);
    let star = Data {
        owner: &[4, 0, 1, 2, 3],
        ..CHAIN
    };
    let source = star.tree_source(star.patches(&source_edges, &target_edges), &[0, 1, 1, 0]);
    let system = star.admit_tree(&source).unwrap();
    for (seam, edges) in [&[0, 2][..], &[0, 3], &[0], &[0, 1]]
        .into_iter()
        .enumerate()
    {
        assert_eq!(system.seam_edges(seam), Some(edges));
    }

    // The root's children cancel on the spine. At the hub, the parent reaction equals the
    // first child reaction, so subtracting it first would cancel. Children first overflow.
    let [zero, small, smaller, negative] =
        [(0, 1), (1, u64::MAX), (1, u64::MAX - 1), (-1, u64::MAX)].map(rational);
    let words: [&[RationalValue]; 4] = [
        &[small, zero],
        &[small, zero],
        &[smaller],
        &[negative, zero],
    ];
    let fields: Vec<_> = (0..system.patch_count())
        .map(|patch| vec![zero; system.patch_edges(patch).unwrap().len()])
        .collect();
    let field = fields.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let witness = WhitneyPatchTreeAdjoint {
        field: &field,
        work_multipliers: &[zero],
        reactions: &words,
    };
    assert_eq!(
        system.check_adjoint(budget(chain::BELOW_MINIMUM), witness),
        Err(Patches(ChainError::ArithmeticOutOfRange(
            WhitneyPatchChainCheck::Adjoint
        )))
    );
    // With equal child words the root still balances and the hub force is assembled.
    let equal: [&[RationalValue]; 4] = [words[0], words[1], &[small], words[3]];
    assert_eq!(
        system.check_adjoint(
            budget(chain::BELOW_MINIMUM),
            WhitneyPatchTreeAdjoint {
                reactions: &equal,
                ..witness
            }
        ),
        Err(Patches(ChainError::PatchEquilibrium {
            patch: 1,
            column: 0
        }))
    );
}

#[test]
fn child_reactions_are_added_in_increasing_seam_order() {
    // One chain cell per patch: the root owns cell 1 and its children own cells 2, 0 and 4.
    // Patch 4 owns cell 3 below patch 1. The spine edge 0 lies on all three root seams.
    let source_edges = edges(CHAIN.source_endpoints);
    let target_edges = edges(CHAIN.target_endpoints);
    let star = Data {
        owner: &[2, 0, 1, 4, 3],
        ..CHAIN
    };
    let source = star.tree_source(star.patches(&source_edges, &target_edges), &[0, 0, 0, 1]);
    let system = star.admit_tree(&source).unwrap();
    for (seam, edges) in [&[0, 2][..], &[0, 1], &[0], &[0, 3]]
        .into_iter()
        .enumerate()
    {
        assert_eq!(system.seam_edges(seam), Some(edges));
    }

    // In seam order the first two spine reactions overflow. In reverse order the last two
    // would cancel, leaving a nonzero root force that fails equilibrium instead.
    let [zero, small, smaller, negative] =
        [(0, 1), (1, u64::MAX), (1, u64::MAX - 1), (-1, u64::MAX)].map(rational);
    let words: [&[RationalValue]; 4] =
        [&[smaller, zero], &[small, zero], &[negative], &[zero, zero]];
    let fields: Vec<_> = (0..system.patch_count())
        .map(|patch| vec![zero; system.patch_edges(patch).unwrap().len()])
        .collect();
    let field = fields.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let witness = WhitneyPatchTreeAdjoint {
        field: &field,
        work_multipliers: &[zero],
        reactions: &words,
    };
    assert_eq!(
        system.check_adjoint(budget(chain::BELOW_MINIMUM), witness),
        Err(Patches(ChainError::ArithmeticOutOfRange(
            WhitneyPatchChainCheck::Adjoint
        )))
    );
    // With an equal first word the root force is assembled and fails to balance.
    let equal: [&[RationalValue]; 4] = [&[small, zero], words[1], words[2], words[3]];
    assert_eq!(
        system.check_adjoint(
            budget(chain::BELOW_MINIMUM),
            WhitneyPatchTreeAdjoint {
                reactions: &equal,
                ..witness
            }
        ),
        Err(Patches(ChainError::PatchEquilibrium {
            patch: 0,
            column: 0
        }))
    );
}

#[test]
fn chain_order_splits_a_spoke_that_the_tree_joins() {
    let source_edges = edges(TREE.source_endpoints);
    let target_edges = edges(TREE.target_endpoints);
    let patches = TREE.patches(&source_edges, &target_edges);
    let chain = WhitneyPatchChainSource::new(patches, TREE.gram, TREE.coefficients).unwrap();
    let receipt = chain.frozen_work().check_receipt(TREE.moments).unwrap();
    // Spoke 1 lies on patches 0, 1 and 3: a gap in patch order, two arcs of the tree.
    assert_eq!(
        WhitneyPatchChainCurlSystem::new(&chain, receipt).unwrap_err(),
        ChainError::RunningIntersection { edge: 1 }
    );
    let tree = TREE.tree_source(patches, &PARENT);
    assert!(TREE.admit_tree(&tree).is_ok());
}

#[test]
fn path_parents_reproduce_the_four_patch_chain() {
    let source_edges = edges(CHAIN.source_endpoints);
    let target_edges = edges(CHAIN.target_endpoints);
    let patches = CHAIN.patches(&source_edges, &target_edges);
    let chain_source =
        WhitneyPatchChainSource::new(patches, CHAIN.gram, CHAIN.coefficients).unwrap();
    let receipt = chain_source
        .frozen_work()
        .check_receipt(CHAIN.moments)
        .unwrap();
    let path = WhitneyPatchChainCurlSystem::new(&chain_source, receipt).unwrap();
    let tree_source = CHAIN.tree_source(patches, &[0, 1, 2]);
    let tree = CHAIN.admit_tree(&tree_source).unwrap();
    assert_eq!(tree.patch_count(), path.patch_count());
    for patch in 0..=path.patch_count() {
        assert_eq!(tree.patch_edges(patch), path.patch_edges(patch));
        assert_eq!(tree.patch_trace_edges(patch), path.patch_trace_edges(patch));
        assert_eq!(tree.seam_edges(patch), path.seam_edges(patch));
        assert_eq!(
            tree.parent(patch),
            patch.checked_sub(1).filter(|&p| p + 1 < path.patch_count())
        );
    }

    let ports = chart_ports(&chain::TRACE_EDGES, &chain::RETAINS_WORK);
    let lifts = chain::LIFT.map(rationals);
    let evidence = evidence(&ports, &lifts);
    let path_charts = path.check_charts(&evidence).unwrap();
    let tree_charts = tree.check_charts(&evidence).unwrap();
    let global = chain::FIELD.map(rational);
    let local = chain::PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = chain::REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let reaction_words = chain::SEAM_REACTION.map(rationals);
    let covector = [rational(chain::WORK_COVECTOR)];
    let mut flipped = reaction_words[1].clone();
    flipped[0].numerator *= -1;
    let mut wrong_reactions = reaction_words.each_ref().map(Vec::as_slice);
    wrong_reactions[1] = &flipped;

    assert_eq!(chain::MINIMUM, (65347, 3279827360));
    assert_eq!(chain::BELOW_MINIMUM, (65346, 3279827360));
    let exact = budget(chain::MINIMUM);
    let below = budget(chain::BELOW_MINIMUM);
    for (reactions, at_exact, at_below) in [
        (
            reaction_words.each_ref().map(Vec::as_slice),
            Err(ChainError::AdjointDoesNotExclude),
            Ok(()),
        ),
        (
            wrong_reactions,
            Err(ChainError::PatchEquilibrium {
                patch: 1,
                column: 0,
            }),
            Err(ChainError::PatchEquilibrium {
                patch: 1,
                column: 0,
            }),
        ),
    ] {
        for (limit, primal, dual) in [
            (exact, Ok(()), at_exact),
            (below, Err(ChainError::PrimalExceedsBudget), at_below),
        ] {
            let path_full = WhitneyPatchChainAdjoint {
                field: &full,
                work_multipliers: &covector,
                reactions: &reactions,
            };
            let path_reduced = WhitneyPatchChainAdjoint {
                field: &reduced,
                ..path_full
            };
            let tree_full = WhitneyPatchTreeAdjoint {
                field: &full,
                work_multipliers: &covector,
                reactions: &reactions,
            };
            let tree_reduced = WhitneyPatchTreeAdjoint {
                field: &reduced,
                ..tree_full
            };
            assert_eq!(path.check_primal(limit, &full), primal);
            assert_eq!(path.check_adjoint(limit, path_full), dual);
            assert_eq!(path_charts.check_primal(limit, &reduced), primal);
            assert_eq!(path_charts.check_adjoint(limit, path_reduced), dual);
            assert_eq!(tree.check_primal(limit, &full), primal.map_err(Patches));
            assert_eq!(tree.check_adjoint(limit, tree_full), dual.map_err(Patches));
            assert_eq!(
                tree_charts.check_primal(limit, &reduced),
                primal.map_err(Patches)
            );
            assert_eq!(
                tree_charts.check_adjoint(limit, tree_reduced),
                dual.map_err(Patches)
            );
        }
    }
}

#[test]
fn a_rerooted_chain_routes_reactions_to_interleaved_children() {
    // Rooting the four-patch chain at its third patch gives parents [0, 1, 0]. The root's
    // child seams 0 and 2 are both nonempty, and seam 1 below patch 1 lies between them.
    const ORDER: [usize; 4] = [2, 1, 0, 3];
    let rerooted = Data {
        owner: &[2, 1, 0, 3, 3],
        ..CHAIN
    };
    let source_edges = edges(CHAIN.source_endpoints);
    let target_edges = edges(CHAIN.target_endpoints);
    let patches = rerooted.patches(&source_edges, &target_edges);
    let source = rerooted.tree_source(patches, &[0, 1, 0]);
    let system = rerooted.admit_tree(&source).unwrap();
    for (patch, old) in ORDER.into_iter().enumerate() {
        assert_eq!(system.patch_edges(patch), Some(chain::PATCH_EDGES[old]));
        assert_eq!(
            system.patch_trace_edges(patch),
            Some(chain::TRACE_EDGES[old])
        );
    }
    for (seam, old) in [1, 0, 2].into_iter().enumerate() {
        assert_eq!(system.seam_edges(seam), Some(chain::SEAM_EDGES[old]));
    }

    // A child on the left of its chain seam reverses that reaction.
    let negate = |words: &[(i64, u64)]| {
        let mut values = rationals(words);
        for value in &mut values {
            value.numerator *= -1;
        }
        values
    };
    let reaction_words = [
        negate(chain::SEAM_REACTION[1]),
        negate(chain::SEAM_REACTION[0]),
        rationals(chain::SEAM_REACTION[2]),
    ];
    let reactions = reaction_words.each_ref().map(Vec::as_slice);
    let mut later = reaction_words[2].clone();
    later[0].numerator *= -1;
    let mut flipped = reactions;
    flipped[2] = &later;

    let ports = chart_ports(
        &ORDER.map(|old| chain::TRACE_EDGES[old]),
        &ORDER.map(|old| chain::RETAINS_WORK[old]),
    );
    let lifts = ORDER.map(|old| rationals(chain::LIFT[old]));
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();
    let global = chain::FIELD.map(rational);
    let local = ORDER.map(|old| restrict(&global, chain::PATCH_EDGES[old]));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = ORDER.map(|old| rationals(chain::REDUCED_FIELD[old]));
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let covector = [rational(chain::WORK_COVECTOR)];
    let exact = budget(chain::MINIMUM);
    let below = budget(chain::BELOW_MINIMUM);
    for (field, reduced_path) in [(&full, false), (&reduced, true)] {
        let check = |limit, reactions: &[&[RationalValue]]| {
            let witness = WhitneyPatchTreeAdjoint {
                field,
                work_multipliers: &covector,
                reactions,
            };
            if reduced_path {
                charts.check_adjoint(limit, witness)
            } else {
                system.check_adjoint(limit, witness)
            }
        };
        let primal = if reduced_path {
            charts.check_primal(exact, field)
        } else {
            system.check_primal(exact, field)
        };
        assert_eq!(primal, Ok(()), "reduced {reduced_path}");
        assert_eq!(check(below, &reactions), Ok(()), "reduced {reduced_path}");
        assert_eq!(
            check(exact, &reactions),
            Err(Patches(ChainError::AdjointDoesNotExclude)),
            "reduced {reduced_path}"
        );
        // The root reads the later child seam on spoke 0.
        assert_eq!(
            check(below, &flipped),
            Err(Patches(ChainError::PatchEquilibrium {
                patch: 0,
                column: 0
            })),
            "reduced {reduced_path}"
        );
    }
}

#[test]
fn parents_that_split_an_occurrence_set_are_refused() {
    let source_edges = edges(TREE.source_endpoints);
    let target_edges = edges(TREE.target_endpoints);
    let patches = TREE.patches(&source_edges, &target_edges);
    for (parents, edge) in [
        // Siblings 1 and 2 share spoke 2, which their parent 0 lacks.
        (&[0, 0, 1][..], 2),
        (&[0, 0, 0], 2),
        (&[0, 1, 0], 2),
        // The path parents of the chain separate spoke 1 on patches 0 and 3.
        (&[0, 1, 2], 1),
    ] {
        let source = TREE.tree_source(patches, parents);
        assert_eq!(
            TREE.admit_tree(&source).unwrap_err(),
            Patches(ChainError::RunningIntersection { edge }),
            "{parents:?}"
        );
    }
}

#[test]
fn malformed_parent_lists_are_refused_before_assembly() {
    let source_edges = edges(TREE.source_endpoints);
    let target_edges = edges(TREE.target_endpoints);
    let patches = TREE.patches(&source_edges, &target_edges);
    let single = WhitneyPatchChainGeometry {
        target_patches: &[0; OWNER.len()],
        patch_count: NonZeroUsize::MIN,
        ..patches
    };
    for (patches, parents, error) in [
        (
            patches,
            &[0, 1][..],
            TreeError::ParentShape {
                expected: 3,
                actual: 2,
            },
        ),
        (
            patches,
            &[0, 1, 1, 1],
            TreeError::ParentShape {
                expected: 3,
                actual: 4,
            },
        ),
        (
            single,
            &[0],
            TreeError::ParentShape {
                expected: 0,
                actual: 1,
            },
        ),
        // A patch that is its own parent.
        (
            patches,
            &[0, 2, 1],
            TreeError::ParentOrder {
                patch: 2,
                parent: 2,
            },
        ),
        // Forward parents, including one beyond the patch count.
        (
            patches,
            &[2, 1, 1],
            TreeError::ParentOrder {
                patch: 1,
                parent: 2,
            },
        ),
        (
            patches,
            &[0, 1, 7],
            TreeError::ParentOrder {
                patch: 3,
                parent: 7,
            },
        ),
    ] {
        let source = TREE.tree_source(patches, parents);
        assert_eq!(TREE.admit_tree(&source).unwrap_err(), error, "{parents:?}");
    }

    let source = TREE.tree_source(single, &[]);
    let root = TREE.admit_tree(&source).unwrap();
    assert_eq!(root.patch_count(), 1);
    assert_eq!(root.parent(0), None);
    assert_eq!(root.seam_edges(0), None);
    assert_eq!(root.patch_trace_edges(0), Some(&[][..]));

    // The 64-patch cap precedes every parent check.
    let parents: Vec<_> = (0..64).collect();
    let mut late = parents.clone();
    late[0] = 1;
    for parents in [&parents[..], &late[..], &parents[..3]] {
        let source = TREE.tree_source(
            WhitneyPatchChainGeometry {
                patch_count: NonZeroUsize::new(65).unwrap(),
                ..patches
            },
            parents,
        );
        assert_eq!(
            TREE.admit_tree(&source).unwrap_err(),
            Patches(ChainError::PatchCount { actual: 65 })
        );
    }
    // A foreign receipt does not displace the count bound on a 65-patch path.
    let other = TREE.tree_source(patches, &PARENT);
    let foreign = other.frozen_work().check_receipt(TREE.moments).unwrap();
    let source = TREE.tree_source(
        WhitneyPatchChainGeometry {
            patch_count: NonZeroUsize::new(65).unwrap(),
            ..patches
        },
        &parents,
    );
    assert_eq!(
        WhitneyPatchTreeCurlSystem::new(&source, foreign).unwrap_err(),
        Patches(ChainError::PatchCount { actual: 65 })
    );
    // The same late parent within the cap is a parent error.
    let source = TREE.tree_source(
        WhitneyPatchChainGeometry {
            patch_count: NonZeroUsize::new(64).unwrap(),
            ..patches
        },
        &late[..63],
    );
    assert_eq!(
        TREE.admit_tree(&source).unwrap_err(),
        TreeError::ParentOrder {
            patch: 1,
            parent: 1
        }
    );
}

#[test]
fn hub_trace_width_is_bounded_by_typed_refusals() {
    let source_edges = edges(TREE.source_endpoints);
    let target_edges = edges(TREE.target_endpoints);
    let patches = TREE.patches(&source_edges, &target_edges);
    let source = TREE.tree_source(patches, &PARENT);
    let system = TREE.admit_tree(&source).unwrap();
    // The union of the three hub seams fills the hub frame.
    assert_eq!(system.patch_trace_edges(HUB), system.patch_edges(HUB));
    let mut ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    ports[HUB].push(WhitneyPort::Work(0));
    let lifts = LIFT.map(rationals);
    let error = system.check_charts(&evidence(&ports, &lifts)).unwrap_err();
    assert_eq!(
        error,
        Patches(ChainError::ChartWidth {
            patch: HUB,
            local_width: PATCH_EDGES[HUB].len(),
            actual: PATCH_EDGES[HUB].len() + 1,
        })
    );

    // A trace is a subset of its patch frame, so the target frame bounds it.
    let wide: Vec<_> = (0..65)
        .map(|x| WhitneyEdge {
            tail: [0, 0, 0],
            head: [x + 1, 0, 0],
        })
        .collect();
    let source = TREE.tree_source(
        WhitneyPatchChainGeometry {
            target: WhitneyMesh {
                cells: &TARGET_CELLS,
                edges: &wide,
            },
            ..patches
        },
        &PARENT,
    );
    assert_eq!(
        TREE.admit_tree(&source).unwrap_err(),
        Patches(ChainError::Geometry(WhitneyGeometryError::EdgeLimit {
            mesh: TetraMesh::Field,
            actual: 65,
        }))
    );
}

#[test]
fn empty_seams_beside_a_nonempty_seam_keep_their_slots() {
    let edges = edges(&[chain::TARGET_ENDPOINTS[3], chain::TARGET_ENDPOINTS[7]]);
    let mesh = WhitneyMesh {
        cells: &chain::TARGET_CELLS,
        edges: &edges,
    };
    let refinement: [_; chain::TARGET_CELLS.len()] =
        std::array::from_fn(|cell| TetraOverlapPiece {
            conductor: cell,
            field: cell,
            vertices: chain::TARGET_CELLS[cell],
        });
    let tests = [[1, 0], [0, 1]]
        .each_ref()
        .map(|numerators| FrozenWorkTest {
            numerators,
            denominator: NonZeroU32::MIN,
        });
    let denominator = NonZeroU32::new(960).unwrap();
    let gram = FrozenWorkGram {
        numerators: &[273, 0, 0, 164],
        denominator,
    };
    let coefficients = FrozenWorkCoordinates {
        numerators: &[1, 1],
        denominator: NonZeroU32::MIN,
    };
    let moments = FrozenWorkCoordinates {
        numerators: &[273, 164],
        denominator,
    };
    let geometry = |target_patches, patch_count, parents| WhitneyPatchTreeGeometry {
        patches: WhitneyPatchChainGeometry {
            source: mesh,
            target: mesh,
            refinement: &refinement,
            target_patches,
            patch_count: NonZeroUsize::new(patch_count).unwrap(),
            tests: &tests,
            tick_length: tick_length(),
        },
        parents,
    };

    // The edges never share a cell. Edge 0 lies on cells 2 and 3, edge 1 on cell 4.
    let siblings =
        WhitneyPatchTreeSource::new(geometry(&[0, 1, 1, 2, 2], 3, &[0, 0]), gram, coefficients)
            .unwrap();
    let receipt = siblings.frozen_work().check_receipt(moments).unwrap();
    let error = WhitneyPatchTreeCurlSystem::new(&siblings, receipt).unwrap_err();
    assert_eq!(error, Patches(ChainError::RunningIntersection { edge: 0 }));
    // Edge 0 lies on consecutive patches, so the tree states the subtree condition.
    assert_eq!(
        error.to_string(),
        "the patches containing target edge 0 do not induce a connected subtree"
    );
    assert_eq!(
        ChainError::RunningIntersection { edge: 0 }.to_string(),
        "target edge 0 has a gap in its patch occurrences"
    );
    // A source walk must not repeat the failure in chain wording.
    let mut causes = Vec::new();
    let mut cause = std::error::Error::source(&error);
    while let Some(inner) = cause {
        causes.push(inner.to_string());
        cause = inner.source();
    }
    assert!(causes.iter().all(|message| !message.contains("gap")));
    assert!(std::error::Error::source(&Patches(ChainError::Allocation)).is_none());
    assert_eq!(
        Patches(ChainError::Allocation).to_string(),
        "could not reserve Whitney tree replay storage"
    );
    assert_eq!(
        ChainError::Allocation.to_string(),
        "could not reserve Whitney chain replay storage"
    );

    // Patch 0 has two empty child seams. Seam 1 carries edge 0 between patches 1 and 2.
    let branching = WhitneyPatchTreeSource::new(
        geometry(&[0, 1, 1, 2, 3], 4, &[0, 1, 0]),
        gram,
        coefficients,
    )
    .unwrap();
    let receipt = branching.frozen_work().check_receipt(moments).unwrap();
    let system = WhitneyPatchTreeCurlSystem::new(&branching, receipt).unwrap();
    let empty: &[usize] = &[];
    assert_eq!(system.seam_edges(0), Some(empty));
    assert_eq!(system.seam_edges(1), Some(&[0][..]));
    assert_eq!(system.seam_edges(2), Some(empty));
    for (patch, trace) in [empty, &[0], &[0], empty].into_iter().enumerate() {
        assert_eq!(system.patch_trace_edges(patch), Some(trace));
    }
    assert_eq!(system.patch_edges(3), Some(&[1][..]));

    // Curl energies 17/24, 3/2 and 3/2 on patches 1, 2 and 3 of the unit field.
    let one = rational((1, 1));
    let field: [&[RationalValue]; 4] = [&[], &[one], &[one], &[one]];
    let exact = budget((89, 24));
    let below = budget((88, 24));
    assert_eq!(system.check_primal(exact, &field), Ok(()));
    assert_eq!(
        system.check_primal(below, &field),
        Err(Patches(ChainError::PrimalExceedsBudget))
    );
    let reaction = [rational((-118, 273))];
    let adjoint = WhitneyPatchTreeAdjoint {
        field: &field,
        work_multipliers: &[(2120, 273), (360, 41)].map(rational),
        reactions: &[&[], &reaction, &[]],
    };
    assert_eq!(system.check_adjoint(below, adjoint), Ok(()));
    assert_eq!(
        system.check_adjoint(exact, adjoint),
        Err(Patches(ChainError::AdjointDoesNotExclude))
    );
    for (reactions, vector, expected, actual) in [
        (
            &[&[][..], &reaction][..],
            WhitneyPatchChainVector::Reactions,
            3,
            2,
        ),
        (
            &[&[], &reaction, &reaction],
            WhitneyPatchChainVector::Reaction(2),
            0,
            1,
        ),
    ] {
        assert_eq!(
            system.check_adjoint(
                below,
                WhitneyPatchTreeAdjoint {
                    reactions,
                    ..adjoint
                }
            ),
            Err(Patches(ChainError::Shape {
                vector,
                expected,
                actual,
            })),
        );
    }
}

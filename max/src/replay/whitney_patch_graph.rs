//! Whitney replay of the cyclic three-wedge ball on declared seam graphs.

use std::{
    num::{NonZeroU32, NonZeroU64, NonZeroUsize},
    ptr,
};

use crate::mesh::{TetraMesh, TetraOverlapPiece, TickTetrahedron};
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkGram, FrozenWorkTest, RationalValue, SquaredCurlBudget,
};
use crate::replay::whitney::{
    WhitneyChartEvidence, WhitneyEdge, WhitneyGeometryError, WhitneyMesh, WhitneyPatchChainCheck,
    WhitneyPatchChainError as ChainError, WhitneyPatchChainGeometry, WhitneyPatchChainVector,
    WhitneyPatchGraphAdjoint, WhitneyPatchGraphCurlSystem, WhitneyPatchGraphError as GraphError,
    WhitneyPatchGraphGeometry, WhitneyPatchGraphSource, WhitneyPatchTreeCurlSystem,
    WhitneyPatchTreeError as TreeError, WhitneyPatchTreeGeometry, WhitneyPatchTreeSource,
    WhitneyPort, WhitneyTickLength,
};

use super::fixtures::whitney_patch_graph as fixture;

use super::fixtures::whitney_patch_chain as chain;

use GraphError::Patches;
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
    tick: (u32, u32),
}

const BALL: Data<'static> = Data {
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
    tick: TICK_LENGTH,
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
    tick: chain::TICK_LENGTH,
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

fn tick_length((numerator, denominator): (u32, u32)) -> WhitneyTickLength {
    WhitneyTickLength {
        numerator: NonZeroU32::new(numerator).unwrap(),
        denominator: NonZeroU32::new(denominator).unwrap(),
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
            tick_length: tick_length(self.tick),
        }
    }

    fn graph_source(
        &self,
        patches: WhitneyPatchChainGeometry<'a>,
        seams: &'a [[usize; 2]],
    ) -> WhitneyPatchGraphSource<'a> {
        WhitneyPatchGraphSource::new(
            WhitneyPatchGraphGeometry { patches, seams },
            self.gram,
            self.coefficients,
        )
        .unwrap()
    }

    fn admit_graph(
        &self,
        source: &'a WhitneyPatchGraphSource<'a>,
    ) -> Result<WhitneyPatchGraphCurlSystem<'a>, GraphError> {
        let receipt = source.frozen_work().check_receipt(self.moments).unwrap();
        WhitneyPatchGraphCurlSystem::new(source, receipt)
    }

    fn admit_tree(
        &self,
        patches: WhitneyPatchChainGeometry<'a>,
        parents: &'a [usize],
    ) -> Result<(), TreeError> {
        let source = WhitneyPatchTreeSource::new(
            WhitneyPatchTreeGeometry { patches, parents },
            self.gram,
            self.coefficients,
        )
        .unwrap();
        let receipt = source.frozen_work().check_receipt(self.moments).unwrap();
        WhitneyPatchTreeCurlSystem::new(&source, receipt).map(|_| ())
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

// Exact equality of two rational words by cross multiplication.
fn same(left: RationalValue, right: RationalValue) -> bool {
    i128::from(left.numerator) * i128::from(right.denominator.get())
        == i128::from(right.numerator) * i128::from(left.denominator.get())
}

fn column(edges: &[usize], edge: usize) -> usize {
    edges.binary_search(&edge).unwrap()
}

#[test]
fn cyclic_ball_admits_the_exact_budget_and_excludes_below_it() {
    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    let source = BALL.graph_source(BALL.patches(&source_edges, &target_edges), &SEAMS);
    let system = BALL.admit_graph(&source).unwrap();
    assert!(ptr::eq(system.receipt().origin(), source.frozen_work()));
    assert_eq!(system.patch_count(), 3);
    for (patch, (&edges, &trace)) in PATCH_EDGES.iter().zip(&TRACE_EDGES).enumerate() {
        assert_eq!(system.patch_edges(patch), Some(edges));
        assert_eq!(system.patch_trace_edges(patch), Some(trace));
    }
    for (seam, (&pair, &edges)) in SEAMS.iter().zip(&SEAM_EDGES).enumerate() {
        assert_eq!(system.seam_patches(seam), Some(pair));
        assert_eq!(system.seam_edges(seam), Some(edges));
        // Every face seam carries the axis and two off-axis edges.
        assert_eq!(edges.len(), 3);
        assert_eq!(edges[0], 0);
    }
    assert_eq!(system.seam_patches(SEAMS.len()), None);
    assert_eq!(system.seam_edges(SEAMS.len()), None);
    assert_eq!(system.patch_edges(3), None);

    let ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    let lifts = LIFT.map(rationals);
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();
    for (patch, field) in REDUCED_FIELD.iter().enumerate() {
        assert_eq!(charts.width(patch), Some(field.len()));
    }
    assert_eq!(charts.width(3), None);

    let global = FIELD.map(rational);
    let local = PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let reaction_words = SEAM_REACTION.map(rationals);
    let reactions = reaction_words.each_ref().map(Vec::as_slice);
    let covector = [rational(WORK_COVECTOR)];
    let adjoint = WhitneyPatchGraphAdjoint {
        field: &full,
        work_multipliers: &covector,
        reactions: &reactions,
    };
    let reduced_adjoint = WhitneyPatchGraphAdjoint {
        field: &reduced,
        ..adjoint
    };
    // The conforming minimum E(1) = 3/4, one step below it, and one step below
    // it at the largest u32 denominator divisible by 4.
    assert_eq!(MINIMUM, (3, 4));
    assert_eq!(BELOW_MINIMUM, (2, 4));
    assert_eq!(
        TIGHT_BELOW_MINIMUM,
        (3 * (u32::MAX / 4) - 1, 4 * (u32::MAX / 4))
    );
    let exact = budget(MINIMUM);
    for (limit, primal, dual) in [
        (
            exact,
            Ok(()),
            Err(Patches(ChainError::AdjointDoesNotExclude)),
        ),
        (
            budget(BELOW_MINIMUM),
            Err(Patches(ChainError::PrimalExceedsBudget)),
            Ok(()),
        ),
        (
            budget(TIGHT_BELOW_MINIMUM),
            Err(Patches(ChainError::PrimalExceedsBudget)),
            Ok(()),
        ),
    ] {
        assert_eq!(system.check_primal(limit, &full), primal);
        assert_eq!(system.check_adjoint(limit, adjoint), dual);
        assert_eq!(charts.check_primal(limit, &reduced), primal);
        assert_eq!(charts.check_adjoint(limit, reduced_adjoint), dual);
    }

    // Each seam compares its own lower and higher patch on its own edges.
    for (patch, edge, seam) in [(1, 3, 0), (2, 1, 1), (2, 5, 2)] {
        let mut changed = local[patch].clone();
        changed[column(PATCH_EDGES[patch], edge)].numerator += 1;
        let mut wrong_fields = full;
        wrong_fields[patch] = &changed;
        assert_eq!(
            system.check_primal(exact, &wrong_fields),
            Err(Patches(ChainError::TraceMismatch { seam, edge })),
            "patch {patch}"
        );
    }
    let mut shifted = global;
    shifted[PATCH_EDGES[0][5]].numerator += 1;
    // The source words on the same directed target edges, with a zero axis, give work 13/3.
    assert_eq!(SOURCE_ENDPOINTS[..], TARGET_ENDPOINTS[1..]);
    let mut retargeted = [rational((0, 1)); TARGET_ENDPOINTS.len()];
    for (value, &numerator) in retargeted[1..].iter_mut().zip(&SOURCE) {
        *value = rational((numerator, SOURCE_DENOMINATOR.into()));
    }
    for field in [shifted, retargeted] {
        let local = PATCH_EDGES.map(|edges| restrict(&field, edges));
        assert_eq!(
            system.check_primal(exact, &local.each_ref().map(Vec::as_slice)),
            Err(Patches(ChainError::WorkMismatch { row: 0 }))
        );
    }
}

#[test]
fn rooted_pairs_and_two_seam_lists_fail_the_scan() {
    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    // The sorted pairs of each rooted tree on the relabeled wedges fail the scan at
    // the edge where the tree verifier's top count fails.
    for (owner, parents, edge) in &ROOTED_TREES {
        let relabeled = Data { owner, ..BALL };
        let mut seams: Vec<[usize; 2]> = parents
            .iter()
            .enumerate()
            .map(|(seam, &parent)| [parent, seam + 1])
            .collect();
        seams.sort_unstable();
        let source =
            relabeled.graph_source(relabeled.patches(&source_edges, &target_edges), &seams);
        assert_eq!(
            relabeled.admit_graph(&source).unwrap_err(),
            Patches(ChainError::RunningIntersection { edge: *edge }),
            "{owner:?} {parents:?}"
        );
    }

    // Each two-seam list fails the scan, and the full cycle passes it.
    let patches = BALL.patches(&source_edges, &target_edges);
    for (seams, edge) in [
        (&[[0, 1], [0, 2]], 5),
        (&[[0, 1], [1, 2]], 1),
        (&[[0, 2], [1, 2]], 0),
    ] {
        let source = BALL.graph_source(patches, seams);
        let error = BALL.admit_graph(&source).unwrap_err();
        assert_eq!(
            error,
            Patches(ChainError::RunningIntersection { edge }),
            "{seams:?}"
        );
        assert_eq!(
            error.to_string(),
            format!(
                "a patch containing target edge {edge}, other than the least, has no declared seam from a smaller patch containing it"
            )
        );
        // A source walk must not repeat the failure in chain wording.
        assert!(std::error::Error::source(&error).is_none());
    }
    let source = BALL.graph_source(patches, &SEAMS);
    assert!(BALL.admit_graph(&source).is_ok());
}

#[test]
fn two_arcs_alone_would_admit_a_broken_gradient_at_budget_zero() {
    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    let patches = BALL.patches(&source_edges, &target_edges);
    let source = BALL.graph_source(patches, &SEAMS);
    let system = BALL.admit_graph(&source).unwrap();

    // The wedge-0 gradient at c0, scaled to unit work, has zero curl. It agrees
    // with the zero fields of wedges 1 and 2 on seams 01 and 12.
    let broken_values = BROKEN_FIELD.map(rationals);
    let broken = broken_values.each_ref().map(Vec::as_slice);
    let value = |patch: usize, edge| broken[patch][column(PATCH_EDGES[patch], edge)];
    for (seam, agrees) in [(0, true), (1, false), (2, true)] {
        let [lower, higher] = SEAMS[seam];
        let same = SEAM_EDGES[seam]
            .iter()
            .all(|&edge| same(value(lower, edge), value(higher, edge)));
        assert_eq!(same, agrees, "seam {seam}");
    }
    let c0 = TARGET_ENDPOINTS[1][0];
    for (&edge, &coefficient) in PATCH_EDGES[0].iter().zip(broken[0]) {
        let [tail, head] = TARGET_ENDPOINTS[edge];
        let gradient = i64::from(head == c0) - i64::from(tail == c0);
        assert_eq!(coefficient.numerator, -11 * gradient, "edge {edge}");
    }

    // The closed face 02 refuses it at every budget, here zero, in full and in
    // chart coordinates, where wedge 0 keeps its unit work.
    let ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    let lifts = LIFT.map(rationals);
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();
    let reduced_values = BROKEN_REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    assert_eq!(BROKEN_REDUCED_FIELD[0][5], (1, 1));
    let zero = budget((0, 1));
    let refused = Err(Patches(ChainError::TraceMismatch { seam: 1, edge: 1 }));
    assert_eq!(system.check_primal(zero, &broken), refused);
    assert_eq!(charts.check_primal(zero, &reduced), refused);
    // Without seam 02, edge c0a occurs on wedges 0 and 2 only and the scan refuses the list.
    let open = BALL.graph_source(patches, &[[0, 1], [1, 2]]);
    assert_eq!(
        BALL.admit_graph(&open).unwrap_err(),
        Patches(ChainError::RunningIntersection { edge: 1 })
    );
    assert_eq!(
        BALL.admit_tree(patches, &[0, 1]).unwrap_err(),
        TreeError::Patches(ChainError::RunningIntersection { edge: 1 })
    );
}

#[test]
fn nonconforming_adjoints_exclude_by_balance_alone() {
    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    let source = BALL.graph_source(BALL.patches(&source_edges, &target_edges), &SEAMS);
    let system = BALL.admit_graph(&source).unwrap();
    let ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    let lifts = LIFT.map(rationals);
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();

    // Add the zero-curl wedge-0 gradient to the conforming adjoint. It breaks seam 02.
    let global = FIELD.map(rational);
    let broken = rationals(BROKEN_FIELD[0]);
    let sum = |a: RationalValue, b: RationalValue| {
        let denominator = a.denominator.get() * b.denominator.get();
        rational((
            a.numerator * b.denominator.get() as i64 + b.numerator * a.denominator.get() as i64,
            denominator,
        ))
    };
    let mut local = PATCH_EDGES.map(|edges| restrict(&global, edges));
    for (value, &extra) in local[0].iter_mut().zip(&broken) {
        *value = sum(*value, extra);
    }
    let full = local.each_ref().map(Vec::as_slice);
    // The wedge-0 chart keeps every trace edge and the work row, so its
    // coordinates are the trace values and the work of the full field.
    let mut reduced_values = REDUCED_FIELD.map(rationals);
    for (value, &edge) in reduced_values[0].iter_mut().zip(TRACE_EDGES[0]) {
        *value = sum(*value, broken[column(PATCH_EDGES[0], edge)]);
    }
    *reduced_values[0].last_mut().unwrap() = sum(reduced_values[0][5], rational((1, 1)));
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let reaction_words = SEAM_REACTION.map(rationals);
    let reactions = reaction_words.each_ref().map(Vec::as_slice);
    let covector = [rational(WORK_COVECTOR)];
    let mut flipped = reaction_words.clone();
    flipped[1][1].numerator *= -1;
    let flipped = flipped.each_ref().map(Vec::as_slice);
    // The gradient has zero curl, so balance and energy are unchanged. Balance,
    // not matching, excludes (Balanced.excludes in
    // proofs/Max/WhitneyPatchGraphSoundness.lean).
    for (field, columns, reduced_path) in
        [(&full, &PATCH_EDGES, false), (&reduced, &TRACE_EDGES, true)]
    {
        let check = |limit, reactions: &[&[RationalValue]]| {
            let witness = WhitneyPatchGraphAdjoint {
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
        for below in [BELOW_MINIMUM, TIGHT_BELOW_MINIMUM] {
            assert_eq!(
                check(budget(below), &reactions),
                Ok(()),
                "reduced {reduced_path}"
            );
        }
        // Equality at the minimum shows the adjoint energy is still 3/4.
        assert_eq!(
            check(budget(MINIMUM), &reactions),
            Err(Patches(ChainError::AdjointDoesNotExclude)),
            "reduced {reduced_path}"
        );
        // A flipped reaction sign still fails balance at the lower patch of seam 02.
        assert_eq!(
            check(budget(BELOW_MINIMUM), &flipped),
            Err(Patches(ChainError::PatchEquilibrium {
                patch: 0,
                column: column(columns[0], SEAM_EDGES[1][1]),
            })),
            "reduced {reduced_path}"
        );
    }
    // The primal still refuses the same field on seam 02.
    assert_eq!(
        system.check_primal(budget(MINIMUM), &full),
        Err(Patches(ChainError::TraceMismatch { seam: 1, edge: 1 }))
    );
}

#[test]
fn reactions_must_match_their_seam_and_sign() {
    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    let patches = BALL.patches(&source_edges, &target_edges);
    let source = BALL.graph_source(patches, &SEAMS);
    let other = BALL.graph_source(patches, &SEAMS);
    let foreign = other.frozen_work().check_receipt(BALL.moments).unwrap();
    assert_eq!(
        WhitneyPatchGraphCurlSystem::new(&source, foreign).unwrap_err(),
        Patches(ChainError::ForeignReceipt)
    );

    let system = BALL.admit_graph(&source).unwrap();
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

    let mut flipped = reaction_words[1].clone();
    flipped[1].numerator *= -1;
    let mut altered = reaction_words[2].clone();
    altered[1].numerator += 1;
    // Each case fails at the first patch checked: the lower end of the changed seam.
    for (seam, words, patch, edge) in [
        (1, &flipped, 0, SEAM_EDGES[1][1]),
        (2, &altered, 1, SEAM_EDGES[2][1]),
        // Seam 12 carries a different reaction on edges c2a and bc2 than seam 01 on ac1 and c1b.
        (0, &reaction_words[2], 0, SEAM_EDGES[0][1]),
    ] {
        let mut reactions = reaction_words.each_ref().map(Vec::as_slice);
        reactions[seam] = words;
        for (field, columns, reduced_path) in
            [(&full, &PATCH_EDGES, false), (&reduced, &TRACE_EDGES, true)]
        {
            let witness = WhitneyPatchGraphAdjoint {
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
                    column: column(columns[patch], edge),
                })),
                "seam {seam}, reduced {reduced_path}"
            );
        }
    }
}

#[test]
fn graph_witness_shape_errors_follow_submission_order() {
    use WhitneyPatchChainVector::{
        Fields, LocalField, Reaction, Reactions, ReducedField, WorkMultipliers,
    };

    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    let source = BALL.graph_source(BALL.patches(&source_edges, &target_edges), &SEAMS);
    let system = BALL.admit_graph(&source).unwrap();
    let ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    let lifts = LIFT.map(rationals);
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();

    let global = FIELD.map(rational);
    let local = PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let reaction_values = SEAM_REACTION.map(rationals);
    let reactions = reaction_values.each_ref().map(Vec::as_slice);
    let short_reactions = [reactions[0], &reactions[1][..2], &reactions[2][..1]];
    let late_short_reaction = [reactions[0], reactions[1], &reactions[2][..2]];
    let multipliers = [rational(WORK_COVECTOR), rational((7, 9))];
    let below = budget(BELOW_MINIMUM);
    let shape = |vector, expected, actual| {
        Err(Patches(ChainError::Shape {
            vector,
            expected,
            actual,
        }))
    };

    for (field, reduced_path, width_error) in [
        (&full, false, shape(LocalField(1), 6, 4)),
        (&reduced, true, shape(ReducedField(1), 5, 4)),
    ] {
        let short_fields = [field[0], &field[1][..4], &field[2][..2]];
        for (field, expected) in [
            (&short_fields[..2], shape(Fields, 3, 2)),
            (&short_fields[..], width_error),
        ] {
            let verdict = if reduced_path {
                charts.check_primal(below, field)
            } else {
                system.check_primal(below, field)
            };
            assert_eq!(verdict, expected, "reduced {reduced_path}");
        }

        // Repair one shape at a time, leaving the later shape errors in place.
        let valid_multipliers = &multipliers[..1];
        for (field, work_multipliers, reactions, expected) in [
            (
                &short_fields[..2],
                &multipliers[..],
                &short_reactions[..2],
                shape(Fields, 3, 2),
            ),
            (
                &short_fields[..],
                &multipliers,
                &short_reactions[..2],
                width_error,
            ),
            (
                &field[..],
                &multipliers,
                &short_reactions[..2],
                shape(WorkMultipliers, 1, 2),
            ),
            (
                field,
                valid_multipliers,
                &short_reactions[..2],
                shape(Reactions, 3, 2),
            ),
            (
                field,
                valid_multipliers,
                &short_reactions,
                shape(Reaction(1), 3, 2),
            ),
            (
                field,
                valid_multipliers,
                &late_short_reaction,
                shape(Reaction(2), 3, 2),
            ),
        ] {
            let witness = WhitneyPatchGraphAdjoint {
                field,
                work_multipliers,
                reactions,
            };
            let verdict = if reduced_path {
                charts.check_adjoint(below, witness)
            } else {
                system.check_adjoint(below, witness)
            };
            assert_eq!(verdict, expected, "reduced {reduced_path}");
        }
    }
}

#[test]
fn axis_circulation_balances_and_reaches_both_higher_seams_of_patch_2() {
    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    let source = BALL.graph_source(BALL.patches(&source_edges, &target_edges), &SEAMS);
    let system = BALL.admit_graph(&source).unwrap();
    let ports = chart_ports(&TRACE_EDGES, &RETAINS_WORK);
    let lifts = LIFT.map(rationals);
    let charts = system.check_charts(&evidence(&ports, &lifts)).unwrap();
    let global = FIELD.map(rational);
    let local = PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let covector = [rational(WORK_COVECTOR)];

    // The fixture adds (1, -1, 1) in seam order to the axis reactions, which are zero.
    for seam in 0..SEAMS.len() {
        assert_eq!(SEAM_EDGES[seam][0], 0);
        assert_eq!(SEAM_REACTION[seam][0], (0, 1));
        assert_eq!(CIRCULATED_REACTION[seam][1..], SEAM_REACTION[seam][1..]);
    }
    let words = CIRCULATED_REACTION.map(rationals);
    let circulated = words.each_ref().map(Vec::as_slice);
    // Seam 12 carries 2 instead of 1: patch 0 still balances and patch 1 does not.
    let mut wrong_words = words.clone();
    wrong_words[2][0] = rational((2, 1));
    let wrong = wrong_words.each_ref().map(Vec::as_slice);
    for (field, reduced_path) in [(&full, false), (&reduced, true)] {
        let check = |limit, reactions: &[&[RationalValue]]| {
            let witness = WhitneyPatchGraphAdjoint {
                field,
                work_multipliers: &covector,
                reactions,
            };
            if reduced_path {
                charts.check_adjoint(budget(limit), witness)
            } else {
                system.check_adjoint(budget(limit), witness)
            }
        };
        // Patch 2 is the higher end of seams 02 and 12, whose axis reactions -1
        // and 1 cancel only when both are read.
        for (limit, dual) in [
            (MINIMUM, Err(Patches(ChainError::AdjointDoesNotExclude))),
            (BELOW_MINIMUM, Ok(())),
            (TIGHT_BELOW_MINIMUM, Ok(())),
        ] {
            assert_eq!(check(limit, &circulated), dual, "reduced {reduced_path}");
        }
        assert_eq!(
            check(BELOW_MINIMUM, &wrong),
            Err(Patches(ChainError::PatchEquilibrium {
                patch: 1,
                column: 0
            })),
            "reduced {reduced_path}"
        );
    }
}

#[test]
fn malformed_unordered_duplicate_and_out_of_range_pairs_are_refused() {
    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    let patches = BALL.patches(&source_edges, &target_edges);
    for (seams, error) in [
        // A reversed pair, a self pair and a pair beyond the three patches.
        (
            &[[0, 1], [2, 1]][..],
            GraphError::SeamEndpoints {
                seam: 1,
                pair: [2, 1],
            },
        ),
        (
            &[[1, 1]],
            GraphError::SeamEndpoints {
                seam: 0,
                pair: [1, 1],
            },
        ),
        (
            &[[0, 1], [0, 2], [1, 3]],
            GraphError::SeamEndpoints {
                seam: 2,
                pair: [1, 3],
            },
        ),
        // A duplicate pair and pairs out of lexicographic order.
        (
            &[[0, 1], [0, 1], [1, 2]],
            GraphError::SeamOrder {
                seam: 1,
                pair: [0, 1],
            },
        ),
        (
            &[[0, 2], [0, 1], [1, 2]],
            GraphError::SeamOrder {
                seam: 1,
                pair: [0, 1],
            },
        ),
        (
            &[[1, 2], [0, 2]],
            GraphError::SeamOrder {
                seam: 1,
                pair: [0, 2],
            },
        ),
    ] {
        let source = BALL.graph_source(patches, seams);
        assert_eq!(BALL.admit_graph(&source).unwrap_err(), error, "{seams:?}");
    }
    assert_eq!(
        GraphError::SeamEndpoints {
            seam: 1,
            pair: [2, 1]
        }
        .to_string(),
        "seam 1 joins patches 2 and 1, which are not increasing below the patch count"
    );
    assert_eq!(
        GraphError::SeamOrder {
            seam: 1,
            pair: [0, 1]
        }
        .to_string(),
        "seam 1 joins patches 0 and 1, which do not follow the previous seam"
    );
    // A pair check precedes the receipt check.
    let other = BALL.graph_source(patches, &SEAMS);
    let foreign = other.frozen_work().check_receipt(BALL.moments).unwrap();
    let reversed = BALL.graph_source(patches, &[[1, 0]]);
    assert_eq!(
        WhitneyPatchGraphCurlSystem::new(&reversed, foreign).unwrap_err(),
        GraphError::SeamEndpoints {
            seam: 0,
            pair: [1, 0]
        }
    );
}

#[test]
fn seam_count_is_capped_before_any_scan() {
    let source_edges = edges(BALL.source_endpoints);
    let target_edges = edges(BALL.target_endpoints);
    let patches = BALL.patches(&source_edges, &target_edges);
    let complete: Vec<[usize; 2]> = (0..64)
        .flat_map(|left| (left + 1..64).map(move |right| [left, right]))
        .collect();
    assert_eq!(complete.len(), 2016);
    // One pair over the cap, starting with a reversed pair that a scan would report.
    let mut over = vec![[1, 0]];
    over.extend_from_slice(&complete);
    let other = BALL.graph_source(patches, &SEAMS);
    let foreign = other.frozen_work().check_receipt(BALL.moments).unwrap();
    let source = BALL.graph_source(patches, &over);
    assert_eq!(
        BALL.admit_graph(&source).unwrap_err(),
        GraphError::SeamCount { actual: 2017 }
    );
    assert_eq!(
        WhitneyPatchGraphCurlSystem::new(&source, foreign).unwrap_err(),
        GraphError::SeamCount { actual: 2017 }
    );
    assert_eq!(
        GraphError::SeamCount { actual: 2017 }.to_string(),
        "expected at most 2016 declared seams, received 2017"
    );
    // The patch cap precedes the seam cap.
    let wide = WhitneyPatchChainGeometry {
        patch_count: NonZeroUsize::new(65).unwrap(),
        ..patches
    };
    let source = BALL.graph_source(wide, &over);
    assert_eq!(
        BALL.admit_graph(&source).unwrap_err(),
        Patches(ChainError::PatchCount { actual: 65 })
    );
    // Every pair of 64 patches passes the count and pair checks. The fixture
    // owns cells in three patches only.
    let full = WhitneyPatchChainGeometry {
        patch_count: NonZeroUsize::new(64).unwrap(),
        ..patches
    };
    let source = BALL.graph_source(full, &complete);
    assert_eq!(
        BALL.admit_graph(&source).unwrap_err(),
        Patches(ChainError::EmptyPatch { patch: 3 })
    );
}

#[test]
fn a_path_through_a_later_patch_needs_the_earlier_pair() {
    // Owners 0, 2, 1, 1, 1 on the chain cells give a face path 0-2-1. Patches 0 and 1
    // share only the spine edge 0, which patch 2 also contains.
    let source_edges = edges(CHAIN.source_endpoints);
    let target_edges = edges(CHAIN.target_endpoints);
    let path = Data {
        owner: &[0, 2, 1, 1, 1],
        ..CHAIN
    };
    let patches = path.patches(&source_edges, &target_edges);
    let source = path.graph_source(patches, &[[0, 2], [1, 2]]);
    // The spine's occurrences are connected through patch 2, yet patch 1 has no
    // seam from patch 0 and the scan refuses it.
    assert_eq!(
        path.admit_graph(&source).unwrap_err(),
        Patches(ChainError::RunningIntersection { edge: 0 })
    );
    let repaired = path.graph_source(patches, &[[0, 1], [0, 2], [1, 2]]);
    let system = path.admit_graph(&repaired).unwrap();
    assert_eq!(system.seam_edges(0), Some(&[0][..]));
    for (seam, edges) in [&[0, 1][..], &[0, 2]].into_iter().enumerate() {
        assert_eq!(system.seam_edges(seam + 1), Some(edges));
    }

    // The same global field and threshold as the four-patch chain.
    let global = chain::FIELD.map(rational);
    let local: Vec<_> = (0..3)
        .map(|patch| restrict(&global, system.patch_edges(patch).unwrap()))
        .collect();
    let full: Vec<_> = local.iter().map(Vec::as_slice).collect();
    assert_eq!(system.check_primal(budget(chain::MINIMUM), &full), Ok(()));
    assert_eq!(
        system.check_primal(budget(chain::BELOW_MINIMUM), &full),
        Err(Patches(ChainError::PrimalExceedsBudget))
    );
}

#[test]
fn empty_seams_keep_their_slots_and_isolated_patches_need_none() {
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
    let patches = WhitneyPatchChainGeometry {
        source: mesh,
        target: mesh,
        refinement: &refinement,
        target_patches: &[0, 1, 1, 2, 3],
        patch_count: NonZeroUsize::new(4).unwrap(),
        tests: &tests,
        tick_length: tick_length(chain::TICK_LENGTH),
    };

    // Edge 0 lies on cells 2 and 3, owned by patches 1 and 2, and edge 1 on cell 4.
    // Curl energies 17/24, 3/2 and 3/2 on patches 1, 2 and 3 of the unit field.
    let one = rational((1, 1));
    let field: [&[RationalValue]; 4] = [&[], &[one], &[one], &[one]];
    let exact = budget((89, 24));
    let below = budget((88, 24));
    let reaction = [rational((-118, 273))];
    let multipliers = [(2120, 273), (360, 41)].map(rational);
    for (seams, carrier) in [(&[[0, 1], [0, 3], [1, 2], [2, 3]][..], 2), (&[[1, 2]], 0)] {
        let source = WhitneyPatchGraphSource::new(
            WhitneyPatchGraphGeometry { patches, seams },
            gram,
            coefficients,
        )
        .unwrap();
        let receipt = source.frozen_work().check_receipt(moments).unwrap();
        let system = WhitneyPatchGraphCurlSystem::new(&source, receipt).unwrap();
        let empty: &[usize] = &[];
        for seam in 0..seams.len() {
            let expected = if seam == carrier { &[0][..] } else { empty };
            assert_eq!(system.seam_edges(seam), Some(expected), "{seams:?}");
        }
        for (patch, trace) in [empty, &[0], &[0], empty].into_iter().enumerate() {
            assert_eq!(system.patch_trace_edges(patch), Some(trace));
        }
        assert_eq!(system.check_primal(exact, &field), Ok(()));
        assert_eq!(
            system.check_primal(below, &field),
            Err(Patches(ChainError::PrimalExceedsBudget))
        );
        let mut words: Vec<&[RationalValue]> = vec![&[]; seams.len()];
        words[carrier] = &reaction;
        let adjoint = WhitneyPatchGraphAdjoint {
            field: &field,
            work_multipliers: &multipliers,
            reactions: &words,
        };
        assert_eq!(system.check_adjoint(below, adjoint), Ok(()));
        assert_eq!(
            system.check_adjoint(exact, adjoint),
            Err(Patches(ChainError::AdjointDoesNotExclude))
        );
        if seams.len() > 1 {
            // An empty seam takes an empty reaction.
            let mut wrong = words.clone();
            wrong[0] = &reaction;
            assert_eq!(
                system.check_adjoint(
                    below,
                    WhitneyPatchGraphAdjoint {
                        reactions: &wrong,
                        ..adjoint
                    }
                ),
                Err(Patches(ChainError::Shape {
                    vector: WhitneyPatchChainVector::Reaction(0),
                    expected: 0,
                    actual: 1,
                }))
            );
        }
    }
}

// One chain cell per patch with every pair declared. The spine edge 0 lies on all ten
// seams, at the first reaction slot, and every other slot is zero.
const STAR: Data<'static> = Data {
    owner: &[0, 1, 2, 3, 4],
    ..CHAIN
};

const COMPLETE: [[usize; 2]; 10] = [
    [0, 1],
    [0, 2],
    [0, 3],
    [0, 4],
    [1, 2],
    [1, 3],
    [1, 4],
    [2, 3],
    [2, 4],
    [3, 4],
];

fn spine_verdict(
    system: &WhitneyPatchGraphCurlSystem<'_>,
    spine: [(i64, u64); 10],
) -> Result<(), GraphError> {
    let zero = rational((0, 1));
    let words: Vec<Vec<RationalValue>> = (0..COMPLETE.len())
        .map(|seam| {
            let mut words = vec![zero; system.seam_edges(seam).unwrap().len()];
            words[0] = rational(spine[seam]);
            words
        })
        .collect();
    let reactions: Vec<_> = words.iter().map(Vec::as_slice).collect();
    let fields: Vec<_> = (0..system.patch_count())
        .map(|patch| vec![zero; system.patch_edges(patch).unwrap().len()])
        .collect();
    let field: Vec<_> = fields.iter().map(Vec::as_slice).collect();
    system.check_adjoint(
        budget(chain::BELOW_MINIMUM),
        WhitneyPatchGraphAdjoint {
            field: &field,
            work_multipliers: &[zero],
            reactions: &reactions,
        },
    )
}

const SMALL: (i64, u64) = (1, u64::MAX);
const SMALLER: (i64, u64) = (1, u64::MAX - 1);
const ZERO: (i64, u64) = (0, 1);

fn neg((numerator, denominator): (i64, u64)) -> (i64, u64) {
    (-numerator, denominator)
}

#[test]
fn graph_force_sums_higher_seams_before_one_subtraction() {
    let source_edges = edges(CHAIN.source_endpoints);
    let target_edges = edges(CHAIN.target_endpoints);
    let source = STAR.graph_source(STAR.patches(&source_edges, &target_edges), &COMPLETE);
    let system = STAR.admit_graph(&source).unwrap();
    for seam in 0..COMPLETE.len() {
        assert_eq!(system.seam_edges(seam).unwrap()[0], 0);
    }

    // Patches 0 and 1 cancel on the spine. Patch 2 has lower seams 23 and 24 and
    // higher seams 02 and 12. Its higher sum overflows; subtracting each higher
    // reaction in turn would first cancel seam 02 against seam 23.
    let spine = [
        ZERO,
        SMALL,
        neg(SMALL),
        ZERO,
        SMALLER,
        neg(SMALLER),
        ZERO,
        SMALL,
        ZERO,
        ZERO,
    ];
    assert_eq!(
        spine_verdict(&system, spine),
        Err(Patches(ChainError::ArithmeticOutOfRange(
            WhitneyPatchChainCheck::Adjoint
        )))
    );
    // With one denominator the force on patch 2 is assembled and fails to balance.
    let mut equal = spine;
    equal[4] = SMALL;
    equal[5] = neg(SMALL);
    assert_eq!(
        spine_verdict(&system, equal),
        Err(Patches(ChainError::PatchEquilibrium {
            patch: 2,
            column: 0
        }))
    );
}

#[test]
fn graph_force_adds_higher_seams_in_increasing_seam_order() {
    let source_edges = edges(CHAIN.source_endpoints);
    let target_edges = edges(CHAIN.target_endpoints);
    let source = STAR.graph_source(STAR.patches(&source_edges, &target_edges), &COMPLETE);
    let system = STAR.admit_graph(&source).unwrap();

    // Patches 0, 1 and 2 balance on the spine. Patch 3 has higher seams 03, 13 and
    // 23 and lower seam 34. In seam order the first two higher reactions overflow.
    // In reverse order the last two cancel and every patch balances.
    let spine = [
        ZERO,
        ZERO,
        SMALLER,
        neg(SMALLER),
        neg(SMALL),
        SMALL,
        ZERO,
        neg(SMALL),
        ZERO,
        SMALLER,
    ];
    assert_eq!(
        spine_verdict(&system, spine),
        Err(Patches(ChainError::ArithmeticOutOfRange(
            WhitneyPatchChainCheck::Adjoint
        )))
    );
    // With one denominator every patch balances, and a zero adjoint excludes nothing.
    let mut equal = spine;
    for seam in [2, 9] {
        equal[seam] = SMALL;
    }
    equal[3] = neg(SMALL);
    assert_eq!(
        spine_verdict(&system, equal),
        Err(Patches(ChainError::AdjointDoesNotExclude))
    );
}

#[test]
fn graph_errors_render_in_graph_terms_and_forward_causes() {
    assert_eq!(
        Patches(ChainError::Allocation).to_string(),
        "could not reserve Whitney graph replay storage"
    );
    assert!(std::error::Error::source(&Patches(ChainError::Allocation)).is_none());
    let geometry = WhitneyGeometryError::EdgeLimit {
        mesh: TetraMesh::Field,
        actual: 65,
    };
    let error = Patches(ChainError::Geometry(geometry));
    assert_eq!(error.to_string(), geometry.to_string());
    let cause = std::error::Error::source(&error).unwrap();
    assert_eq!(cause.to_string(), geometry.to_string());
    assert!(std::error::Error::source(&GraphError::SeamCount { actual: 2017 }).is_none());
    assert_eq!(
        Patches(ChainError::TraceMismatch { seam: 1, edge: 1 }).to_string(),
        "seam 1 trace differs at target edge 1"
    );
}

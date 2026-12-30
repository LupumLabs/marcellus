//! Rooted parents as declared seam graphs: the tree, chain and rerooted chain fixtures.

use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};

use crate::mesh::{TetraOverlapPiece, TickTetrahedron};
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkGram, FrozenWorkTest, RationalValue, SquaredCurlBudget,
};
use crate::replay::whitney::{
    WhitneyChartEvidence, WhitneyEdge, WhitneyMesh, WhitneyPatchChainAdjoint,
    WhitneyPatchChainCheck, WhitneyPatchChainCurlSystem, WhitneyPatchChainError as ChainError,
    WhitneyPatchChainGeometry, WhitneyPatchChainSource, WhitneyPatchGraphAdjoint,
    WhitneyPatchGraphCurlSystem, WhitneyPatchGraphError as GraphError, WhitneyPatchGraphGeometry,
    WhitneyPatchGraphSource, WhitneyPatchTreeAdjoint, WhitneyPatchTreeCurlSystem,
    WhitneyPatchTreeError as TreeError, WhitneyPatchTreeGeometry, WhitneyPatchTreeSource,
    WhitneyPort, WhitneyTickLength,
};

use super::fixtures::whitney_patch_tree as tree;

use super::fixtures::whitney_patch_chain as chain;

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

const TREE: Data<'static> = Data {
    source_cells: &tree::SOURCE_CELLS,
    source_endpoints: &tree::SOURCE_ENDPOINTS,
    target_cells: &tree::TARGET_CELLS,
    target_endpoints: &tree::TARGET_ENDPOINTS,
    refinement: &tree::REFINEMENT,
    owner: &tree::OWNER,
    tests: [FrozenWorkTest {
        numerators: &tree::PROBE,
        denominator: NonZeroU32::new(tree::PROBE_DENOMINATOR).unwrap(),
    }],
    gram: FrozenWorkGram {
        numerators: &tree::GRAM,
        denominator: NonZeroU32::new(tree::GRAM_DENOMINATOR).unwrap(),
    },
    coefficients: FrozenWorkCoordinates {
        numerators: &tree::SOURCE,
        denominator: NonZeroU32::new(tree::SOURCE_DENOMINATOR).unwrap(),
    },
    moments: FrozenWorkCoordinates {
        numerators: &[tree::MOMENT.0],
        denominator: NonZeroU32::new(tree::MOMENT.1).unwrap(),
    },
    tick: tree::TICK_LENGTH,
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
            tick_length: WhitneyTickLength {
                numerator: NonZeroU32::new(self.tick.0).unwrap(),
                denominator: NonZeroU32::new(self.tick.1).unwrap(),
            },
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

    fn admit_tree(
        &self,
        source: &'a WhitneyPatchTreeSource<'a>,
    ) -> Result<WhitneyPatchTreeCurlSystem<'a>, TreeError> {
        let receipt = source.frozen_work().check_receipt(self.moments).unwrap();
        WhitneyPatchTreeCurlSystem::new(source, receipt)
    }

    fn admit_graph(
        &self,
        source: &'a WhitneyPatchGraphSource<'a>,
    ) -> Result<WhitneyPatchGraphCurlSystem<'a>, GraphError> {
        let receipt = source.frozen_work().check_receipt(self.moments).unwrap();
        WhitneyPatchGraphCurlSystem::new(source, receipt)
    }
}

// The pair list of rooted parents in lexicographic order, and the graph index of each
// tree seam. A parent precedes its child, so it is the lower end and keeps the sign.
fn rooted_pairs(parents: &[usize]) -> (Vec<[usize; 2]>, Vec<usize>) {
    let tree: Vec<_> = parents
        .iter()
        .enumerate()
        .map(|(seam, &parent)| [parent, seam + 1])
        .collect();
    let mut pairs = tree.clone();
    pairs.sort_unstable();
    let index = tree
        .iter()
        .map(|pair| pairs.binary_search(pair).unwrap())
        .collect();
    (pairs, index)
}

// Renumber tree seams in graph order.
fn permute<T: Copy>(tree: &[T], index: &[usize]) -> Vec<T> {
    let mut graph = tree.to_vec();
    for (seam, &position) in index.iter().enumerate() {
        graph[position] = tree[seam];
    }
    graph
}

fn graph_error(error: TreeError, index: &[usize]) -> GraphError {
    match error {
        TreeError::Patches(ChainError::TraceMismatch { seam, edge }) => {
            GraphError::Patches(ChainError::TraceMismatch {
                seam: index[seam],
                edge,
            })
        }
        TreeError::Patches(error) => GraphError::Patches(error),
        error => panic!("no graph counterpart for {error:?}"),
    }
}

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

// One rooted fixture: its declaration, parents and fixture witnesses in tree seam order.
struct Rooted<'a> {
    data: Data<'a>,
    parents: &'a [usize],
    // Fixture patch of each registered patch.
    order: &'a [usize],
    patch_edges: &'a [&'a [usize]],
    trace_edges: &'a [&'a [usize]],
    retains_work: &'a [bool],
    lift: &'a [&'a [(i64, u64)]],
    reduced_field: &'a [&'a [(i64, u64)]],
    field: &'a [(i64, u64)],
    reactions: Vec<Vec<RationalValue>>,
    covector: (i64, u64),
    minimum: (u32, u32),
    below: (u32, u32),
}

fn negate(words: &[(i64, u64)]) -> Vec<RationalValue> {
    let mut values = rationals(words);
    for value in &mut values {
        value.numerator *= -1;
    }
    values
}

fn fixtures() -> [Rooted<'static>; 3] {
    [
        Rooted {
            data: TREE,
            parents: &tree::PARENT,
            order: &[0, 1, 2, 3],
            patch_edges: &tree::PATCH_EDGES,
            trace_edges: &tree::TRACE_EDGES,
            retains_work: &tree::RETAINS_WORK,
            lift: &tree::LIFT,
            reduced_field: &tree::REDUCED_FIELD,
            field: &tree::FIELD,
            reactions: tree::SEAM_REACTION.iter().map(|r| rationals(r)).collect(),
            covector: tree::WORK_COVECTOR,
            minimum: tree::MINIMUM,
            below: tree::BELOW_MINIMUM,
        },
        Rooted {
            data: CHAIN,
            parents: &[0, 1, 2],
            order: &[0, 1, 2, 3],
            patch_edges: &chain::PATCH_EDGES,
            trace_edges: &chain::TRACE_EDGES,
            retains_work: &chain::RETAINS_WORK,
            lift: &chain::LIFT,
            reduced_field: &chain::REDUCED_FIELD,
            field: &chain::FIELD,
            reactions: chain::SEAM_REACTION.iter().map(|r| rationals(r)).collect(),
            covector: chain::WORK_COVECTOR,
            minimum: chain::MINIMUM,
            below: chain::BELOW_MINIMUM,
        },
        // The chain rooted at its third patch: its pairs (0, 1), (1, 2) and (0, 3)
        // sort into graph order (0, 1), (0, 3), (1, 2).
        Rooted {
            data: Data {
                owner: &[2, 1, 0, 3, 3],
                ..CHAIN
            },
            parents: &[0, 1, 0],
            order: &[2, 1, 0, 3],
            patch_edges: &chain::PATCH_EDGES,
            trace_edges: &chain::TRACE_EDGES,
            retains_work: &chain::RETAINS_WORK,
            lift: &chain::LIFT,
            reduced_field: &chain::REDUCED_FIELD,
            field: &chain::FIELD,
            reactions: vec![
                negate(chain::SEAM_REACTION[1]),
                negate(chain::SEAM_REACTION[0]),
                rationals(chain::SEAM_REACTION[2]),
            ],
            covector: chain::WORK_COVECTOR,
            minimum: chain::MINIMUM,
            below: chain::BELOW_MINIMUM,
        },
    ]
}

#[test]
fn rooted_pairs_reproduce_tree_and_chain_verdicts() {
    for (case, rooted) in fixtures().iter().enumerate() {
        let data = &rooted.data;
        let source_edges = edges(data.source_endpoints);
        let target_edges = edges(data.target_endpoints);
        let patches = data.patches(&source_edges, &target_edges);
        let (pairs, index) = rooted_pairs(rooted.parents);
        assert!(pairs.is_sorted());
        let tree_source = data.tree_source(patches, rooted.parents);
        let tree = data.admit_tree(&tree_source).unwrap();
        let graph_source = data.graph_source(patches, &pairs);
        let graph = data.admit_graph(&graph_source).unwrap();
        assert_eq!(graph.patch_count(), tree.patch_count());
        for patch in 0..=tree.patch_count() {
            assert_eq!(graph.patch_edges(patch), tree.patch_edges(patch));
            assert_eq!(
                graph.patch_trace_edges(patch),
                tree.patch_trace_edges(patch)
            );
        }
        for (seam, &position) in index.iter().enumerate() {
            assert_eq!(graph.seam_edges(position), tree.seam_edges(seam));
            assert_eq!(
                graph.seam_patches(position),
                Some([tree.parent(seam + 1).unwrap(), seam + 1])
            );
        }

        let order = rooted.order;
        let ports = chart_ports(
            &order
                .iter()
                .map(|&p| rooted.trace_edges[p])
                .collect::<Vec<_>>(),
            &order
                .iter()
                .map(|&p| rooted.retains_work[p])
                .collect::<Vec<_>>(),
        );
        let lifts: Vec<_> = order.iter().map(|&p| rationals(rooted.lift[p])).collect();
        let evidence: Vec<_> = ports
            .iter()
            .zip(&lifts)
            .map(|(ports, lift)| WhitneyChartEvidence { ports, lift })
            .collect();
        let tree_charts = tree.check_charts(&evidence).unwrap();
        let graph_charts = graph.check_charts(&evidence).unwrap();
        let global: Vec<_> = rooted.field.iter().copied().map(rational).collect();
        let local: Vec<_> = order
            .iter()
            .map(|&p| restrict(&global, rooted.patch_edges[p]))
            .collect();
        let full: Vec<_> = local.iter().map(Vec::as_slice).collect();
        let reduced_values: Vec<_> = order
            .iter()
            .map(|&p| rationals(rooted.reduced_field[p]))
            .collect();
        let reduced: Vec<_> = reduced_values.iter().map(Vec::as_slice).collect();
        let covector = [rational(rooted.covector)];
        let mut flipped = rooted.reactions.clone();
        flipped[1][0].numerator *= -1;
        let exact = budget(rooted.minimum);
        let below = budget(rooted.below);

        for (words, conforming) in [(&rooted.reactions, true), (&flipped, false)] {
            let tree_reactions: Vec<_> = words.iter().map(Vec::as_slice).collect();
            let graph_reactions = permute(&tree_reactions, &index);
            for (limit, at_exact) in [(exact, true), (below, false)] {
                for (field, reduced_path) in [(&full, false), (&reduced, true)] {
                    let tree_witness = WhitneyPatchTreeAdjoint {
                        field,
                        work_multipliers: &covector,
                        reactions: &tree_reactions,
                    };
                    let graph_witness = WhitneyPatchGraphAdjoint {
                        field,
                        work_multipliers: &covector,
                        reactions: &graph_reactions,
                    };
                    let (tree_primal, tree_dual, graph_primal, graph_dual) = if reduced_path {
                        (
                            tree_charts.check_primal(limit, field),
                            tree_charts.check_adjoint(limit, tree_witness),
                            graph_charts.check_primal(limit, field),
                            graph_charts.check_adjoint(limit, graph_witness),
                        )
                    } else {
                        (
                            tree.check_primal(limit, field),
                            tree.check_adjoint(limit, tree_witness),
                            graph.check_primal(limit, field),
                            graph.check_adjoint(limit, graph_witness),
                        )
                    };
                    let label = format!("case {case}, {limit:?}, reduced {reduced_path}");
                    assert_eq!(
                        graph_primal,
                        tree_primal.map_err(|e| graph_error(e, &index))
                    );
                    assert_eq!(graph_dual, tree_dual.map_err(|e| graph_error(e, &index)));
                    // The fixtures' own thresholds.
                    assert_eq!(
                        tree_primal,
                        if at_exact {
                            Ok(())
                        } else {
                            Err(TreeError::Patches(ChainError::PrimalExceedsBudget))
                        },
                        "{label}"
                    );
                    if conforming {
                        assert_eq!(
                            tree_dual,
                            if at_exact {
                                Err(TreeError::Patches(ChainError::AdjointDoesNotExclude))
                            } else {
                                Ok(())
                            },
                            "{label}"
                        );
                    } else {
                        assert!(
                            matches!(
                                tree_dual,
                                Err(TreeError::Patches(ChainError::PatchEquilibrium { .. }))
                            ),
                            "{label}"
                        );
                    }
                }
            }
        }

        // A changed trace names the same seam in graph numbering.
        let child = rooted.parents.len();
        let shared = tree.seam_edges(child - 1).unwrap()[0];
        let mut changed = local[child].clone();
        changed[tree
            .patch_edges(child)
            .unwrap()
            .binary_search(&shared)
            .unwrap()]
        .numerator += 1;
        let mut wrong_fields = full.clone();
        wrong_fields[child] = &changed;
        let error = tree.check_primal(exact, &wrong_fields).unwrap_err();
        assert_eq!(
            error,
            TreeError::Patches(ChainError::TraceMismatch {
                seam: child - 1,
                edge: shared
            })
        );
        assert_eq!(
            graph.check_primal(exact, &wrong_fields),
            Err(graph_error(error, &index))
        );

        // The same field as an adjoint, with conforming reactions.
        let tree_reactions: Vec<_> = rooted.reactions.iter().map(Vec::as_slice).collect();
        let graph_reactions = permute(&tree_reactions, &index);
        let tree_dual = tree.check_adjoint(
            below,
            WhitneyPatchTreeAdjoint {
                field: &wrong_fields,
                work_multipliers: &covector,
                reactions: &tree_reactions,
            },
        );
        let graph_dual = graph.check_adjoint(
            below,
            WhitneyPatchGraphAdjoint {
                field: &wrong_fields,
                work_multipliers: &covector,
                reactions: &graph_reactions,
            },
        );
        assert_eq!(graph_dual, tree_dual.map_err(|e| graph_error(e, &index)));
        // The adjoint does not compare traces, which exclusion does not need
        // (Balanced.excludes in proofs/Max/WhitneyPatchGraphSoundness.lean). The
        // changed coefficient has nonzero curl, so the changed patch, checked last,
        // fails balance.
        assert!(
            matches!(
                tree_dual,
                Err(TreeError::Patches(ChainError::PatchEquilibrium { patch, .. })) if patch == child
            ),
            "case {case}: {tree_dual:?}"
        );
        if rooted.parents == [0, 1, 2] && rooted.order == [0, 1, 2, 3] {
            let chain_source =
                WhitneyPatchChainSource::new(patches, data.gram, data.coefficients).unwrap();
            let receipt = chain_source
                .frozen_work()
                .check_receipt(data.moments)
                .unwrap();
            let path = WhitneyPatchChainCurlSystem::new(&chain_source, receipt).unwrap();
            let chain_dual = path.check_adjoint(
                below,
                WhitneyPatchChainAdjoint {
                    field: &wrong_fields,
                    work_multipliers: &covector,
                    reactions: &tree_reactions,
                },
            );
            assert_eq!(chain_dual.map_err(TreeError::Patches), tree_dual);
        }
    }
}

// Replay one tree overflow regression on the tree and on its sorted pairs.
fn spine_verdicts(
    owner: &'static [usize],
    parents: &'static [usize],
    words: [&[RationalValue]; 4],
) -> (Result<(), TreeError>, Result<(), GraphError>) {
    let star = Data { owner, ..CHAIN };
    let source_edges = edges(star.source_endpoints);
    let target_edges = edges(star.target_endpoints);
    let patches = star.patches(&source_edges, &target_edges);
    let (pairs, index) = rooted_pairs(parents);
    let tree_source = star.tree_source(patches, parents);
    let tree = star.admit_tree(&tree_source).unwrap();
    let graph_source = star.graph_source(patches, &pairs);
    let graph = star.admit_graph(&graph_source).unwrap();
    let zero = rational((0, 1));
    let fields: Vec<_> = (0..tree.patch_count())
        .map(|patch| vec![zero; tree.patch_edges(patch).unwrap().len()])
        .collect();
    let field: Vec<_> = fields.iter().map(Vec::as_slice).collect();
    let limit = budget(chain::BELOW_MINIMUM);
    let graph_words = permute(&words, &index);
    (
        tree.check_adjoint(
            limit,
            WhitneyPatchTreeAdjoint {
                field: &field,
                work_multipliers: &[zero],
                reactions: &words,
            },
        ),
        graph.check_adjoint(
            limit,
            WhitneyPatchGraphAdjoint {
                field: &field,
                work_multipliers: &[zero],
                reactions: &graph_words,
            },
        ),
    )
}

#[test]
fn graph_order_reproduces_the_tree_overflow_regressions() {
    let [zero, small, smaller, negative] =
        [(0, 1), (1, u64::MAX), (1, u64::MAX - 1), (-1, u64::MAX)].map(rational);
    let overflow = ChainError::ArithmeticOutOfRange(WhitneyPatchChainCheck::Adjoint);
    // The hub's parent reaction equals its first child reaction. Adding the children
    // first overflows. An interleaved signed sum in graph seam order would visit the
    // parent seam (0, 1) first, cancel, and keep a word.
    let hub = [
        &[small, zero][..],
        &[small, zero],
        &[smaller],
        &[negative, zero],
    ];
    let equal = [hub[0], hub[1], &[small][..], hub[3]];
    // Three root children on the spine. In seam order the first two overflow.
    let root = [
        &[smaller, zero][..],
        &[small, zero],
        &[negative],
        &[zero, zero],
    ];
    let first = [&[small, zero][..], root[1], root[2], root[3]];
    for (owner, parents, words, expected) in [
        (&[4, 0, 1, 2, 3][..], &[0, 1, 1, 0][..], hub, overflow),
        (
            &[4, 0, 1, 2, 3],
            &[0, 1, 1, 0],
            equal,
            ChainError::PatchEquilibrium {
                patch: 1,
                column: 0,
            },
        ),
        (&[2, 0, 1, 4, 3], &[0, 0, 0, 1], root, overflow),
        (
            &[2, 0, 1, 4, 3],
            &[0, 0, 0, 1],
            first,
            ChainError::PatchEquilibrium {
                patch: 0,
                column: 0,
            },
        ),
    ] {
        let (tree, graph) = spine_verdicts(owner, parents, words);
        assert_eq!(tree, Err(TreeError::Patches(expected)), "{parents:?}");
        assert_eq!(graph, Err(GraphError::Patches(expected)), "{parents:?}");
    }
}

#[test]
fn redundant_seams_keep_verdicts_and_add_a_reaction() {
    // The hub's children 2 and 3 share spoke 2, so pair (2, 3) closes a cycle with
    // the hub without adding a trace edge.
    let source_edges = edges(TREE.source_endpoints);
    let target_edges = edges(TREE.target_endpoints);
    let patches = TREE.patches(&source_edges, &target_edges);
    let seams = [[0, 1], [1, 2], [1, 3], [2, 3]];
    let source = TREE.graph_source(patches, &seams);
    let system = TREE.admit_graph(&source).unwrap();
    assert_eq!(system.seam_edges(3), Some(&[2][..]));
    for (patch, &trace) in tree::TRACE_EDGES.iter().enumerate() {
        assert_eq!(system.patch_trace_edges(patch), Some(trace));
    }

    let ports = chart_ports(&tree::TRACE_EDGES, &tree::RETAINS_WORK);
    let lifts = tree::LIFT.map(rationals);
    let evidence: Vec<_> = ports
        .iter()
        .zip(&lifts)
        .map(|(ports, lift)| WhitneyChartEvidence { ports, lift })
        .collect();
    let charts = system.check_charts(&evidence).unwrap();
    let global = tree::FIELD.map(rational);
    let local = tree::PATCH_EDGES.map(|edges| restrict(&global, edges));
    let full = local.each_ref().map(Vec::as_slice);
    let reduced_values = tree::REDUCED_FIELD.map(rationals);
    let reduced = reduced_values.each_ref().map(Vec::as_slice);
    let covector = [rational(tree::WORK_COVECTOR)];

    // A zero reaction on the redundant seam, then a unit circulation on spoke 2
    // around the cycle 1-2-3, which balances on every patch.
    let mut words: Vec<Vec<RationalValue>> =
        tree::SEAM_REACTION.iter().map(|r| rationals(r)).collect();
    words.push(vec![rational((0, 1))]);
    let mut stressed = words.clone();
    for (seam, sign) in [(1, 1), (2, -1), (3, 1)] {
        let slot = system.seam_edges(seam).unwrap().binary_search(&2).unwrap();
        let value = &mut stressed[seam][slot];
        value.numerator += sign * value.denominator.get() as i64;
    }
    for reactions in [&words, &stressed] {
        let reactions: Vec<_> = reactions.iter().map(Vec::as_slice).collect();
        for (limit, primal, dual) in [
            (
                budget(tree::MINIMUM),
                Ok(()),
                Err(GraphError::Patches(ChainError::AdjointDoesNotExclude)),
            ),
            (
                budget(tree::BELOW_MINIMUM),
                Err(GraphError::Patches(ChainError::PrimalExceedsBudget)),
                Ok(()),
            ),
        ] {
            let adjoint = WhitneyPatchGraphAdjoint {
                field: &full,
                work_multipliers: &covector,
                reactions: &reactions,
            };
            let reduced_adjoint = WhitneyPatchGraphAdjoint {
                field: &reduced,
                ..adjoint
            };
            assert_eq!(system.check_primal(limit, &full), primal);
            assert_eq!(system.check_adjoint(limit, adjoint), dual);
            assert_eq!(charts.check_primal(limit, &reduced), primal);
            assert_eq!(charts.check_adjoint(limit, reduced_adjoint), dual);
        }
    }
    // The redundant seam still takes a reaction slot.
    let reactions: Vec<_> = words[..3].iter().map(Vec::as_slice).collect();
    assert_eq!(
        system.check_adjoint(
            budget(tree::BELOW_MINIMUM),
            WhitneyPatchGraphAdjoint {
                field: &full,
                work_multipliers: &covector,
                reactions: &reactions,
            }
        ),
        Err(GraphError::Patches(ChainError::Shape {
            vector: crate::replay::whitney::WhitneyPatchChainVector::Reactions,
            expected: 4,
            actual: 3,
        }))
    );
}

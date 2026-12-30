//! Physical two-patch Whitney replay on independently split tetrahedra.

use std::{
    num::{NonZeroU32, NonZeroU64},
    ptr,
};

use crate::mesh::{
    TetraMesh, TetraOverlapPiece, TetraTransfer, TetraTransferError, TickTetrahedron,
};
use crate::replay::curl::{
    FrozenWorkCoordinates, FrozenWorkGram, FrozenWorkTest, RationalValue, SquaredCurlBudget,
};
use crate::replay::whitney::{
    PatchSide, WhitneyChartEvidence, WhitneyChartIdentity, WhitneyEdge, WhitneyGeometryError,
    WhitneyMesh, WhitneyPatchAdjoint, WhitneyPatchCheck, WhitneyPatchCoordinates,
    WhitneyPatchCurlSystem, WhitneyPatchError, WhitneyPatchGeometry, WhitneyPatchSource,
    WhitneyPort, WhitneyTickLength,
};

use super::fixtures::whitney_patch_curl as fixture;

use PatchSide::{Left, Right};
use fixture::*;

const SOURCE_EDGES: [WhitneyEdge; 5] = directed_edges(SOURCE_ENDPOINTS);
const TARGET_EDGES: [WhitneyEdge; 5] = directed_edges(TARGET_ENDPOINTS);
const OWNERS: [PatchSide; 6] = {
    let mut owners = [Left; 6];
    let mut cell = 0;
    while cell < owners.len() {
        owners[cell] = if RIGHT_OWNER[cell] { Right } else { Left };
        cell += 1;
    }
    owners
};

const PORTS: [WhitneyPort; 3] = [
    WhitneyPort::SharedEdge(2),
    WhitneyPort::SharedEdge(3),
    WhitneyPort::SharedEdge(4),
];

const TESTS: [FrozenWorkTest<'static>; 1] = [test(&PROBE)];

const fn directed_edges(endpoints: [[[i16; 3]; 2]; 5]) -> [WhitneyEdge; 5] {
    let mut edges = [WhitneyEdge {
        tail: [0; 3],
        head: [0; 3],
    }; 5];
    let mut edge = 0;
    while edge < endpoints.len() {
        let [tail, head] = endpoints[edge];
        edges[edge] = WhitneyEdge { tail, head };
        edge += 1;
    }
    edges
}

const fn test(numerators: &[i32]) -> FrozenWorkTest<'_> {
    FrozenWorkTest {
        numerators,
        denominator: NonZeroU32::MIN,
    }
}

fn nonzero(value: u32) -> NonZeroU32 {
    NonZeroU32::new(value).unwrap()
}

fn rational((numerator, denominator): (i64, u64)) -> RationalValue {
    RationalValue {
        numerator,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

fn budget(numerator: u32) -> SquaredCurlBudget {
    SquaredCurlBudget {
        numerator,
        denominator: nonzero(MINIMUM.1),
    }
}

fn moment(value: &(i64, u32)) -> FrozenWorkCoordinates<'_> {
    FrozenWorkCoordinates {
        numerators: std::slice::from_ref(&value.0),
        denominator: nonzero(value.1),
    }
}

fn original<'a>(
    geometry: WhitneyPatchGeometry<'a>,
    numerators: &'a [i32],
    denominator: u32,
) -> WhitneyPatchSource<'a> {
    WhitneyPatchSource::new(
        geometry,
        FrozenWorkGram {
            numerators,
            denominator: nonzero(denominator),
        },
        FrozenWorkCoordinates {
            numerators: &SOURCE,
            denominator: NonZeroU32::MIN,
        },
    )
    .unwrap()
}

fn replay<'a>(
    source: &'a WhitneyPatchSource<'a>,
    moments: &'a (i64, u32),
) -> Result<WhitneyPatchCurlSystem<'a>, WhitneyPatchError> {
    let receipt = source.frozen_work().check_receipt(moment(moments)).unwrap();
    WhitneyPatchCurlSystem::new(source, receipt)
}

fn geometry<'a>(tests: &'a [FrozenWorkTest<'a>]) -> WhitneyPatchGeometry<'a> {
    WhitneyPatchGeometry {
        source: WhitneyMesh {
            cells: &SOURCE_CELLS,
            edges: &SOURCE_EDGES,
        },
        target: WhitneyMesh {
            cells: &TARGET_CELLS,
            edges: &TARGET_EDGES,
        },
        refinement: &REFINEMENT,
        target_patches: &OWNERS,
        tests,
        tick_length: WhitneyTickLength {
            numerator: nonzero(TICK_LENGTH.0),
            denominator: nonzero(TICK_LENGTH.1),
        },
    }
}

fn chart(lift: &[RationalValue]) -> WhitneyChartEvidence<'_> {
    WhitneyChartEvidence {
        ports: &PORTS,
        lift,
    }
}

#[test]
fn independently_split_bipyramid_agrees_on_all_three_replays() {
    let source = original(geometry(&TESTS), &GRAM, GRAM_DENOMINATOR);
    let system = replay(&source, &MOMENT).unwrap();
    assert!(ptr::eq(system.receipt().origin(), source.frozen_work()));
    assert_eq!(system.patch_edges(Left), &[0, 2, 3, 4]);
    assert_eq!(system.patch_edges(Right), &[1, 2, 3, 4]);
    assert_eq!(system.shared_edges(), &[2, 3, 4]);

    let field = FIELD.map(rational);
    let [a, b, r0, r1, r2] = field;
    let left = [a, r0, r1, r2];
    let right = [b, r0, r1, r2];
    let shared = [r0, r1, r2];
    let covector = [rational(WORK_COVECTOR)];
    let reaction = REACTION.map(rational);
    let full = WhitneyPatchAdjoint {
        field: WhitneyPatchCoordinates {
            left: &left,
            right: &right,
        },
        work_multipliers: &covector,
        left_reaction: &reaction,
    };
    let reduced = WhitneyPatchAdjoint {
        field: WhitneyPatchCoordinates {
            left: &shared,
            right: &shared,
        },
        ..full
    };
    let lift = LIFT.map(rational);
    let charts = system.check_charts(chart(&lift), chart(&lift)).unwrap();
    assert_eq!(charts.widths(), [3, 3]);

    for (limit, primal, adjoint) in [
        (
            budget(MINIMUM.0),
            Ok(()),
            Err(WhitneyPatchError::AdjointDoesNotExclude),
        ),
        (
            budget(MINIMUM.0 - 1),
            Err(WhitneyPatchError::PrimalExceedsBudget),
            Ok(()),
        ),
    ] {
        assert_eq!(system.check_global_primal(limit, &field), primal);
        assert_eq!(system.check_patch_primal(limit, full.field), primal);
        assert_eq!(charts.check_primal(limit, reduced.field), primal);

        assert_eq!(
            system.check_global_adjoint(limit, &field, &covector),
            adjoint
        );
        assert_eq!(system.check_patch_adjoint(limit, full), adjoint);
        assert_eq!(charts.check_adjoint(limit, reduced), adjoint);
    }

    let zero = [rational((0, 1)); 5];
    let zero_adjoint = WhitneyPatchAdjoint {
        field: WhitneyPatchCoordinates {
            left: &zero[..4],
            right: &zero[..4],
        },
        work_multipliers: &zero[..1],
        left_reaction: &zero[..3],
    };
    let zero_reduced = WhitneyPatchAdjoint {
        field: WhitneyPatchCoordinates {
            left: &zero[..3],
            right: &zero[..3],
        },
        ..zero_adjoint
    };
    let limit = budget(0);
    assert_eq!(
        [
            system.check_global_adjoint(limit, &zero, zero_adjoint.work_multipliers),
            system.check_patch_adjoint(limit, zero_adjoint),
            charts.check_adjoint(limit, zero_reduced),
        ],
        [Err(WhitneyPatchError::AdjointDoesNotExclude); 3]
    );

    let bad_left = [a, r2, r1, r2];
    assert_eq!(
        system.check_patch_primal(
            budget(MINIMUM.0),
            WhitneyPatchCoordinates {
                left: &bad_left,
                right: &right
            },
        ),
        Err(WhitneyPatchError::TraceMismatch { edge: 2 })
    );
    let reversed_reaction = REACTION.map(|(n, d)| rational((-n, d)));
    assert_eq!(
        system.check_patch_adjoint(
            budget(MINIMUM.0 - 1),
            WhitneyPatchAdjoint {
                left_reaction: &reversed_reaction,
                ..full
            },
        ),
        Err(WhitneyPatchError::PatchEquilibrium {
            patch: Left,
            column: 1
        })
    );
    assert_eq!(
        charts.check_adjoint(
            budget(MINIMUM.0 - 1),
            WhitneyPatchAdjoint {
                left_reaction: &reversed_reaction,
                ..reduced
            },
        ),
        Err(WhitneyPatchError::PatchEquilibrium {
            patch: Left,
            column: 0
        })
    );
}

#[test]
fn ordered_rational_tests_and_tick_length_scale_the_functionals() {
    let negative_probe = PROBE.map(|value| -value);
    let tests = [
        FrozenWorkTest {
            denominator: nonzero(2),
            ..test(&PROBE)
        },
        test(&negative_probe),
    ];
    let mut geometry = geometry(&tests);
    geometry.tick_length.numerator = nonzero(2);

    // Doubling ticks doubles work and halves squared curl at the same edge
    // line integrals. The test coefficients scale the two work rows separately.
    let gram = [GRAM, GRAM.map(|value| -2 * value)].concat();
    let source = original(geometry, &gram, GRAM_DENOMINATOR);
    let values = [MOMENT.0, -2 * MOMENT.0];
    let receipt = source
        .frozen_work()
        .check_receipt(FrozenWorkCoordinates {
            numerators: &values,
            denominator: nonzero(MOMENT.1),
        })
        .unwrap();
    let system = WhitneyPatchCurlSystem::new(&source, receipt).unwrap();
    let exact = SquaredCurlBudget {
        numerator: MINIMUM.0,
        denominator: nonzero(2 * MINIMUM.1),
    };
    let below = SquaredCurlBudget {
        numerator: exact.numerator - 1,
        ..exact
    };
    let field = FIELD.map(rational);
    let covector = [
        rational((WORK_COVECTOR.0, 2 * WORK_COVECTOR.1)),
        rational((0, 1)),
    ];
    assert_eq!(system.check_global_primal(exact, &field), Ok(()));
    assert_eq!(
        system.check_global_primal(below, &field),
        Err(WhitneyPatchError::PrimalExceedsBudget)
    );
    assert_eq!(
        system.check_global_adjoint(below, &field, &covector),
        Ok(())
    );
}

#[test]
fn chart_checks_right_inverse_stationarity_and_completeness() {
    let source = original(geometry(&TESTS), &GRAM, GRAM_DENOMINATOR);
    let system = replay(&source, &MOMENT).unwrap();
    let lift = LIFT.map(rational);

    // The zero final lift column preserves both factor checks.
    let duplicate_lift = std::array::from_fn::<_, 16, _>(|i| {
        let (row, column) = (i / 4, i % 4);
        if column == 3 {
            rational((0, 1))
        } else {
            lift[row * 3 + column]
        }
    });
    assert_eq!(
        system
            .check_charts(
                WhitneyChartEvidence {
                    ports: &[PORTS[0], PORTS[1], PORTS[2], PORTS[0]],
                    lift: &duplicate_lift,
                },
                chart(&lift),
            )
            .unwrap_err(),
        WhitneyPatchError::ChartMismatch {
            patch: Left,
            identity: WhitneyChartIdentity::RightInverse,
            row: 3,
            column: 0,
        }
    );

    let mut nonstationary = lift;
    nonstationary[0] = rational((0, 1));
    assert_eq!(
        system
            .check_charts(chart(&nonstationary), chart(&lift))
            .unwrap_err(),
        WhitneyPatchError::ChartMismatch {
            patch: Left,
            identity: WhitneyChartIdentity::Stationary,
            row: 0,
            column: 0,
        }
    );

    let omitted = std::array::from_fn::<_, 8, _>(|i| lift[i / 2 * 3 + i % 2]);
    assert_eq!(
        system
            .check_charts(
                WhitneyChartEvidence {
                    ports: &PORTS[..2],
                    lift: &omitted
                },
                chart(&lift),
            )
            .unwrap_err(),
        WhitneyPatchError::ChartMismatch {
            patch: Left,
            identity: WhitneyChartIdentity::Complete,
            row: 2,
            column: 3,
        }
    );

    let axial_tests = [test(&AXIAL_PROBE)];
    let source = original(geometry(&axial_tests), &AXIAL_GRAM, AXIAL_GRAM_DENOMINATOR);
    let axial = replay(&source, &AXIAL_MOMENT).unwrap();
    assert_eq!(
        axial.check_charts(chart(&lift), chart(&lift)).unwrap_err(),
        WhitneyPatchError::ChartMismatch {
            patch: Left,
            identity: WhitneyChartIdentity::Complete,
            row: 3,
            column: 0,
        }
    );

    // The left row is [11/48, 47/720, 47/720, 7/90] in local edge order.
    // The lift copies the trace and solves that row for the private edge.
    #[rustfmt::skip]
    const AXIAL_LIFT: [(i64, u64); 16] = [
        (-47, 165), (-47, 165), (-56, 165), (48, 11),
        (1, 1),     (0, 1),     (0, 1),     (0, 1),
        (0, 1),     (1, 1),     (0, 1),     (0, 1),
        (0, 1),     (0, 1),     (1, 1),     (0, 1),
    ];
    let axial_charts = axial
        .check_charts(
            WhitneyChartEvidence {
                ports: &[PORTS[0], PORTS[1], PORTS[2], WhitneyPort::Work(0)],
                lift: &AXIAL_LIFT.map(rational),
            },
            chart(&lift),
        )
        .unwrap();
    assert_eq!(axial_charts.widths(), [4, 3]);

    let shared = [(1, 1), (0, 1), (0, 1)].map(rational);
    let [r0, r1, r2] = shared;
    let full = WhitneyPatchCoordinates {
        left: &[rational((1493, 330)), r0, r1, r2],
        right: &[rational((1, 3)), r0, r1, r2],
    };
    let reduced = WhitneyPatchCoordinates {
        left: &[
            r0,
            r1,
            r2,
            rational((AXIAL_MOMENT.0, u64::from(AXIAL_MOMENT.1))),
        ],
        right: &shared,
    };
    let exact = SquaredCurlBudget {
        numerator: 335_419,
        denominator: nonzero(3025),
    };
    for (limit, result) in [
        (exact, Ok(())),
        (
            SquaredCurlBudget {
                numerator: exact.numerator - 1,
                ..exact
            },
            Err(WhitneyPatchError::PrimalExceedsBudget),
        ),
    ] {
        assert_eq!(axial.check_patch_primal(limit, full), result);
        assert_eq!(axial_charts.check_primal(limit, reduced), result);
    }

    // Equal edge weights represent a curl-free gradient with nonzero axial work.
    let gradient = rational((529, 210));
    let full_gradient = WhitneyPatchCoordinates {
        left: &[gradient; 4],
        right: &[gradient; 4],
    };
    let reduced_gradient = WhitneyPatchCoordinates {
        left: &[gradient, gradient, gradient, reduced.left[3]],
        right: &[gradient; 3],
    };
    assert_eq!(axial.check_global_primal(budget(0), &[gradient; 5]), Ok(()));
    assert_eq!(axial.check_patch_primal(budget(0), full_gradient), Ok(()));
    assert_eq!(
        axial_charts.check_primal(budget(0), reduced_gradient),
        Ok(())
    );
}

#[test]
fn chart_arithmetic_refusal_leaves_global_replay_available() {
    let source = original(geometry(&TESTS), &GRAM, GRAM_DENOMINATOR);
    let system = replay(&source, &MOMENT).unwrap();
    let lift = LIFT.map(rational);
    let mut overwide = lift;
    // Only a private coefficient changes, so the trace and work maps agree.
    overwide[0] = rational((i64::MAX, 1));
    assert_eq!(
        system
            .check_charts(chart(&overwide), chart(&lift))
            .unwrap_err(),
        WhitneyPatchError::ArithmeticOutOfRange(WhitneyPatchCheck::Chart(Left))
    );
    assert_eq!(
        system.check_global_primal(budget(MINIMUM.0), &FIELD.map(rational)),
        Ok(())
    );
}

fn reverse(WhitneyEdge { tail, head }: WhitneyEdge) -> WhitneyEdge {
    WhitneyEdge {
        tail: head,
        head: tail,
    }
}

#[test]
fn receipt_and_signed_edge_frames_bind_the_physical_geometry() {
    let base = geometry(&TESTS);
    let source = original(base, &GRAM, GRAM_DENOMINATOR);
    let receipt = source.frozen_work().check_receipt(moment(&MOMENT)).unwrap();
    let foreign = original(base, &GRAM, GRAM_DENOMINATOR);
    assert_eq!(
        WhitneyPatchCurlSystem::new(&foreign, receipt).unwrap_err(),
        WhitneyPatchError::ForeignReceipt
    );

    let mut source_edges = SOURCE_EDGES;
    source_edges[2] = reverse(source_edges[2]);
    let changed = WhitneyPatchGeometry {
        source: WhitneyMesh {
            edges: &source_edges,
            ..base.source
        },
        ..base
    };
    let reversed_source = original(changed, &GRAM, GRAM_DENOMINATOR);
    assert_eq!(
        replay(&reversed_source, &MOMENT).unwrap_err(),
        WhitneyPatchError::SourceGramMismatch { row: 0, edge: 2 }
    );

    let mut target_edges = TARGET_EDGES;
    target_edges[2] = reverse(target_edges[2]);
    let mut probe = PROBE;
    probe[2] = -probe[2];
    let tests = [test(&probe)];
    let changed = WhitneyPatchGeometry {
        target: WhitneyMesh {
            edges: &target_edges,
            ..base.target
        },
        tests: &tests,
        ..base
    };
    let source = original(changed, &GRAM, GRAM_DENOMINATOR);
    let system = replay(&source, &MOMENT).unwrap();
    let mut field = FIELD.map(rational);
    assert_eq!(
        system.check_global_primal(budget(MINIMUM.0), &field),
        Err(WhitneyPatchError::WorkMismatch { row: 0 })
    );
    field[2].numerator = -field[2].numerator;
    assert_eq!(
        system.check_global_primal(budget(MINIMUM.0), &field),
        Ok(())
    );
}

#[test]
fn equal_source_grams_do_not_authorize_a_different_physical_test() {
    let left = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]];
    let right = left.map(|[x, y, z]| [x + 2, y, z]);
    let cells = [left, right];
    let edges = cells.map(|[tail, head, _, _]| WhitneyEdge { tail, head });
    let geometry = WhitneyPatchGeometry {
        source: WhitneyMesh {
            cells: &cells,
            edges: &edges[..1],
        },
        target: WhitneyMesh {
            cells: &cells,
            edges: &edges,
        },
        refinement: &[piece(0, 0, left), piece(1, 1, right)],
        target_patches: &[Left, Right],
        tests: &[test(&[1, 0])],
        tick_length: WhitneyTickLength {
            numerator: NonZeroU32::MIN,
            denominator: NonZeroU32::MIN,
        },
    };

    // The source edge is supported on the left, so both tests give 1/12.
    let gram = FrozenWorkGram {
        numerators: &[1],
        denominator: nonzero(12),
    };
    let original = WhitneyPatchSource::new(geometry, gram, moment(&(1, 1))).unwrap();
    let replacement_tests = [test(&[1, 1])];
    let replacement = WhitneyPatchSource::new(
        WhitneyPatchGeometry {
            tests: &replacement_tests,
            ..geometry
        },
        gram,
        moment(&(1, 1)),
    )
    .unwrap();
    let receipt = original
        .frozen_work()
        .check_receipt(moment(&(1, 12)))
        .unwrap();
    assert_eq!(
        WhitneyPatchCurlSystem::new(&replacement, receipt).unwrap_err(),
        WhitneyPatchError::ForeignReceipt
    );

    let limit = SquaredCurlBudget {
        numerator: 1,
        denominator: NonZeroU32::MIN,
    };
    let field = [(1, 2); 2].map(rational);
    let original = WhitneyPatchCurlSystem::new(&original, receipt).unwrap();
    assert_eq!(
        original.check_global_primal(limit, &field),
        Err(WhitneyPatchError::WorkMismatch { row: 0 })
    );
    let replacement = replay(&replacement, &(1, 12)).unwrap();
    assert_eq!(replacement.check_global_primal(limit, &field), Ok(()));
}

#[test]
fn vertex_permutations_preserve_oriented_line_integral_coordinates() {
    let base = geometry(&TESTS);
    let mut source_cells = SOURCE_CELLS;
    let mut target_cells = TARGET_CELLS;
    let mut refinement = REFINEMENT;
    source_cells[0].swap(0, 1);
    target_cells[5].swap(0, 1);
    refinement[4].vertices.swap(0, 1);
    let changed = WhitneyPatchGeometry {
        source: WhitneyMesh {
            cells: &source_cells,
            ..base.source
        },
        target: WhitneyMesh {
            cells: &target_cells,
            ..base.target
        },
        refinement: &refinement,
        ..base
    };
    let source = original(changed, &GRAM, GRAM_DENOMINATOR);
    let system = replay(&source, &MOMENT).unwrap();
    assert_eq!(
        system.check_global_primal(budget(MINIMUM.0), &FIELD.map(rational)),
        Ok(())
    );
}

#[test]
fn invalid_refinement_edges_and_patch_ownership_are_refused() {
    let base = geometry(&TESTS);
    let incomplete = WhitneyPatchGeometry {
        refinement: &REFINEMENT[..REFINEMENT.len() - 1],
        ..base
    };
    let source = original(incomplete, &GRAM, GRAM_DENOMINATOR);
    assert!(matches!(
        replay(&source, &MOMENT),
        Err(WhitneyPatchError::Geometry(WhitneyGeometryError::Transfer(
            TetraTransferError::Coverage { .. }
        )))
    ));
    let one_patch = WhitneyPatchGeometry {
        target_patches: &[Left; TARGET_CELLS.len()],
        ..base
    };
    let source = original(one_patch, &GRAM, GRAM_DENOMINATOR);
    assert_eq!(
        replay(&source, &MOMENT).unwrap_err(),
        WhitneyPatchError::Geometry(WhitneyGeometryError::EmptyPatch(Right))
    );
    let tail = SOURCE_EDGES[0].tail;
    for (edge, error) in [
        (
            SOURCE_EDGES[0],
            WhitneyGeometryError::DuplicateEdge {
                mesh: TetraMesh::Conductor,
                first: 0,
                second: 4,
            },
        ),
        (
            reverse(SOURCE_EDGES[0]),
            WhitneyGeometryError::DuplicateEdge {
                mesh: TetraMesh::Conductor,
                first: 0,
                second: 4,
            },
        ),
        (
            WhitneyEdge { tail, head: tail },
            WhitneyGeometryError::DegenerateEdge {
                mesh: TetraMesh::Conductor,
                edge: 4,
            },
        ),
        (
            WhitneyEdge {
                tail,
                head: SOURCE_EDGES[1].tail,
            },
            WhitneyGeometryError::AbsentEdge {
                mesh: TetraMesh::Conductor,
                edge: 4,
            },
        ),
    ] {
        let mut edges = SOURCE_EDGES;
        edges[4] = edge;
        let invalid = WhitneyPatchGeometry {
            source: WhitneyMesh {
                edges: &edges,
                ..base.source
            },
            ..base
        };
        let source = original(invalid, &GRAM, GRAM_DENOMINATOR);
        assert_eq!(
            replay(&source, &MOMENT).unwrap_err(),
            WhitneyPatchError::Geometry(error)
        );
    }
}

fn piece(conductor: usize, field: usize, vertices: TickTetrahedron) -> TetraOverlapPiece {
    TetraOverlapPiece {
        conductor,
        field,
        vertices,
    }
}

#[test]
fn volume_coverage_alone_cannot_admit_a_hanging_face() {
    let o = [0, 0, 0];
    let x = [2, 0, 0];
    let y = [0, 2, 0];
    let u = [0, 0, 2];
    let d = [0, 0, -2];
    let m = [1, 0, 0];
    let conforming = [[o, m, y, u], [m, x, y, u], [o, m, y, d]];
    let hanging = [[o, x, y, u], [o, m, y, d]];
    let pieces = [
        piece(0, 0, conforming[0]),
        piece(1, 0, conforming[1]),
        piece(2, 1, conforming[2]),
    ];
    let transposed = pieces.map(|p| piece(p.field, p.conductor, p.vertices));
    let conforming = WhitneyMesh {
        cells: &conforming,
        edges: &[],
    };
    let hanging = WhitneyMesh {
        cells: &hanging,
        edges: &[],
    };

    let empty = FrozenWorkCoordinates {
        numerators: &[],
        denominator: NonZeroU32::MIN,
    };
    let empty_gram = FrozenWorkGram {
        numerators: &[],
        denominator: NonZeroU32::MIN,
    };
    for (source, target, refinement, owners, mesh) in [
        (
            conforming,
            hanging,
            &pieces,
            &[Left, Right][..],
            TetraMesh::Field,
        ),
        (
            hanging,
            conforming,
            &transposed,
            &[Left, Left, Right][..],
            TetraMesh::Conductor,
        ),
    ] {
        TetraTransfer::new(source.cells, target.cells, refinement).unwrap();
        let invalid = WhitneyPatchGeometry {
            source,
            target,
            refinement,
            target_patches: owners,
            tests: &[],
            tick_length: WhitneyTickLength {
                numerator: NonZeroU32::MIN,
                denominator: NonZeroU32::MIN,
            },
        };
        let source = WhitneyPatchSource::new(invalid, empty_gram, empty).unwrap();
        let receipt = source.frozen_work().check_receipt(empty).unwrap();
        assert_eq!(
            WhitneyPatchCurlSystem::new(&source, receipt).unwrap_err(),
            WhitneyPatchError::Geometry(WhitneyGeometryError::NonconformingCells {
                mesh,
                first: 0,
                second: 1,
            })
        );
    }
}

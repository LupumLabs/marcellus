use super::*;
use std::num::NonZeroU64;

const LIMITS: Limits = Limits {
    edges: 8,
    vertices: 8,
    support: 8,
};

fn edge(tail: usize, head: usize, resistance: u64, source: i64) -> Edge {
    Edge::new(tail, head, NonZeroU64::new(resistance).unwrap(), source)
}

fn modulus(value: u32) -> OddModulus {
    OddModulus::new(value).unwrap()
}

fn triangle(source: i64) -> [Edge; 3] {
    [edge(0, 1, 3, source), edge(1, 2, 3, 0), edge(2, 0, 3, 0)]
}

const UNIT_CYCLE: [SupportedCurrent; 3] = [
    SupportedCurrent::new(0, 1),
    SupportedCurrent::new(1, 1),
    SupportedCurrent::new(2, 1),
];

#[test]
fn composite_detection_can_be_a_nonunit() {
    let edges = triangle(1);
    let problem = Problem::new(&edges, 3, LIMITS).unwrap();
    let result = problem
        .verify(modulus(9), &UNIT_CYCLE, &[0, 3, 6])
        .unwrap()
        .unwrap();
    assert_eq!(result.detection().get(), 3);
    assert_eq!(result.modulus().get(), 9);
    assert_eq!(result.problem().vertices(), 3);
    assert!(std::ptr::eq(result.problem().edges(), edges.as_slice()));
    assert!(
        problem
            .verify(modulus(3), &UNIT_CYCLE, &[0, 0, 0])
            .unwrap()
            .is_none()
    );
}

#[test]
fn obstruction_debug_reports_counts_without_source_words() {
    let edges = triangle(i64::MIN);
    let result = Problem::new(&edges, 3, LIMITS)
        .unwrap()
        .verify(modulus(9), &UNIT_CYCLE, &[0, 3, 6])
        .unwrap()
        .unwrap();
    let diagnostic = format!("{result:?}");
    assert!(diagnostic.contains("edge_count: 3"));
    assert!(diagnostic.contains("vertex_count: 3"));
    assert!(diagnostic.contains("support_limit: 8"));
    assert!(!diagnostic.contains(&i64::MIN.to_string()));
}

#[test]
fn reversing_both_signed_values_preserves_detection() {
    let m = modulus(9);
    let mut edges = triangle(1);
    edges[0] = edge(1, 0, 3, -1);
    let mut support = UNIT_CYCLE;
    support[0] = SupportedCurrent::new(0, m.residue(-1));
    let problem = Problem::new(&edges, 3, LIMITS).unwrap();
    assert_eq!(
        problem
            .verify(m, &support, &[0, 3, 6])
            .unwrap()
            .unwrap()
            .detection()
            .get(),
        3
    );
    assert_eq!(
        problem.verify(m, &UNIT_CYCLE, &[0, 3, 6]).unwrap_err(),
        ObstructionError::DropMismatch(0)
    );
}

#[test]
fn omitted_edge_still_checks_the_dense_potential() {
    let [first, second, third] = triangle(1);
    let edges = [first, second, third, edge(0, 3, 5, i64::MIN)];
    let problem = Problem::new(&edges, 4, LIMITS).unwrap();
    assert_eq!(
        problem
            .verify(modulus(9), &UNIT_CYCLE, &[0, 3, 6, 0])
            .unwrap()
            .unwrap()
            .detection()
            .get(),
        3
    );
    assert_eq!(
        problem
            .verify(modulus(9), &UNIT_CYCLE, &[0, 3, 6, 1])
            .unwrap_err(),
        ObstructionError::DropMismatch(3)
    );
}

#[test]
fn sparse_gaps_parallel_edges_and_loop_conserve_signed_inflow() {
    let edges = [
        edge(0, 0, 5, i64::MAX),
        edge(0, 1, 3, 1),
        edge(0, 2, 5, i64::MIN),
        edge(1, 1, 9, i64::MAX),
        edge(1, 0, 6, 0),
        edge(1, 1, 5, i64::MAX),
    ];
    let support = [
        SupportedCurrent::new(1, 1),
        SupportedCurrent::new(3, 7),
        SupportedCurrent::new(4, 1),
    ];
    let result = Problem::new(&edges, 3, LIMITS)
        .unwrap()
        .verify(modulus(9), &support, &[0, 3, 0])
        .unwrap()
        .unwrap();
    assert_eq!(result.detection().get(), 3);
}

#[test]
fn zero_detection_does_not_excuse_nonzero_inflow() {
    let edges = [edge(0, 1, 3, 0)];
    let problem = Problem::new(&edges, 2, LIMITS).unwrap();
    assert_eq!(
        problem
            .verify(modulus(9), &UNIT_CYCLE[..1], &[0, 3])
            .unwrap_err(),
        ObstructionError::Unbalanced {
            vertex: 0,
            residue: 8,
        }
    );
}

#[test]
fn first_nonzero_inflow_can_follow_an_isolated_vertex() {
    let edges = [edge(1, 2, 3, 1)];
    let problem = Problem::new(&edges, 3, LIMITS).unwrap();
    assert_eq!(
        problem
            .verify(modulus(9), &UNIT_CYCLE[..1], &[0, 0, 3])
            .unwrap_err(),
        ObstructionError::Unbalanced {
            vertex: 1,
            residue: 8,
        }
    );
}

#[test]
fn full_words_reduce_before_products() {
    let m = modulus(u32::MAX);
    let edges = [
        edge(0, 1, u64::MAX - 1, i64::MIN),
        edge(1, 2, u64::MAX - 1, i64::MAX),
        edge(2, 0, 2, -1),
    ];
    let support = UNIT_CYCLE.map(|entry| SupportedCurrent::new(entry.edge, m.residue(-1)));
    let result = Problem::new(&edges, 3, LIMITS)
        .unwrap()
        .verify(m, &support, &[0, 1, 2])
        .unwrap()
        .unwrap();
    assert_eq!(result.detection().get(), 1);
    assert_eq!(
        i128::from(m.residue(i64::MIN)),
        i128::from(i64::MIN).rem_euclid(i128::from(m.get()))
    );
}

#[test]
fn checks_dimensions_and_canonical_encoding() {
    for value in [0, 1, 2, 4, 10, u32::MAX - 1] {
        assert!(OddModulus::new(value).is_none());
    }
    let m = modulus(9);
    let edges = triangle(1);
    assert_eq!(
        Problem::new(&edges, 3, Limits { edges: 2, ..LIMITS }).unwrap_err(),
        ObstructionError::LimitExceeded {
            dimension: Dimension::Edges,
            count: 3,
            limit: 2,
        }
    );
    assert_eq!(
        Problem::new(&edges, usize::MAX, LIMITS).unwrap_err(),
        ObstructionError::LimitExceeded {
            dimension: Dimension::Vertices,
            count: usize::MAX,
            limit: LIMITS.vertices,
        }
    );
    assert_eq!(
        Problem::new(&edges, 2, LIMITS).unwrap_err(),
        ObstructionError::InvalidEndpoint { edge: 1, vertex: 2 }
    );
    let limited = Problem::new(
        &edges,
        3,
        Limits {
            support: 2,
            ..LIMITS
        },
    )
    .unwrap();
    assert_eq!(
        limited.verify(m, &UNIT_CYCLE, &[0, 3, 6]).unwrap_err(),
        ObstructionError::LimitExceeded {
            dimension: Dimension::Support,
            count: 3,
            limit: 2,
        }
    );
    let problem = Problem::new(&edges, 4, LIMITS).unwrap();
    assert_eq!(
        problem.verify(m, &UNIT_CYCLE, &[0, 3, 6]).unwrap_err(),
        ObstructionError::PotentialCount {
            expected: 4,
            actual: 3
        }
    );
    assert_eq!(
        problem.verify(m, &UNIT_CYCLE, &[0, 3, 6, 9]).unwrap_err(),
        ObstructionError::InvalidPotentialResidue(3)
    );
    for (support, expected) in [
        (
            vec![SupportedCurrent::new(3, 1)],
            ObstructionError::InvalidSupportEdge { entry: 0, edge: 3 },
        ),
        (
            vec![SupportedCurrent::new(0, 0)],
            ObstructionError::InvalidSupportResidue(0),
        ),
        (
            vec![SupportedCurrent::new(0, 9)],
            ObstructionError::InvalidSupportResidue(0),
        ),
        (
            vec![UNIT_CYCLE[0]; 2],
            ObstructionError::UnorderedSupport(1),
        ),
        (
            vec![UNIT_CYCLE[1], UNIT_CYCLE[0]],
            ObstructionError::UnorderedSupport(1),
        ),
    ] {
        assert_eq!(
            problem.verify(m, &support, &[0, 3, 6, 0]).unwrap_err(),
            expected
        );
    }
}

#[test]
fn small_moduli_match_dense_signed_arithmetic() {
    let edges = [edge(0, 1, 3, -2), edge(1, 0, 6, 1), edge(0, 1, 1, -1)];
    let problem = Problem::new(&edges, 2, LIMITS).unwrap();
    let mut saw_obstruction = false;
    for m in [3, 5, 9] {
        let integer_modulus = i64::from(m);
        for first in 0..m {
            for second in 0..m {
                for third in 0..m {
                    let current = [first, second, third];
                    let support: Vec<_> = current
                        .iter()
                        .enumerate()
                        .filter(|&(_, &y)| y != 0)
                        .map(|(i, &y)| SupportedCurrent::new(i, y))
                        .collect();
                    for jump in 0..m {
                        let potential = [0, jump];
                        let expected_bad = edges.iter().zip(current).position(|(e, y)| {
                            let drop = i64::from(potential[e.head]) - i64::from(potential[e.tail]);
                            (e.resistance as i64 * i64::from(y) - drop).rem_euclid(integer_modulus)
                                != 0
                        });
                        let inflow = (i64::from(second) - i64::from(first) - i64::from(third))
                            .rem_euclid(integer_modulus)
                            as u32;
                        let detection = edges
                            .iter()
                            .zip(current)
                            .map(|(e, y)| e.resistance as i64 * i64::from(y) * e.source)
                            .sum::<i64>()
                            .rem_euclid(integer_modulus)
                            as u32;
                        let actual = problem
                            .verify(modulus(m), &support, &potential)
                            .map(|out| out.map(|obstruction| obstruction.detection().get()));
                        let expected = if let Some(edge) = expected_bad {
                            Err(ObstructionError::DropMismatch(edge))
                        } else if inflow != 0 {
                            Err(ObstructionError::Unbalanced {
                                vertex: 0,
                                residue: inflow,
                            })
                        } else {
                            Ok(NonZeroU32::new(detection).map(NonZeroU32::get))
                        };
                        assert_eq!(
                            actual, expected,
                            "modulus {m}, currents {current:?}, jump {jump}"
                        );
                        saw_obstruction |= matches!(actual, Ok(Some(_)));
                    }
                }
            }
        }
    }
    assert!(saw_obstruction);
}

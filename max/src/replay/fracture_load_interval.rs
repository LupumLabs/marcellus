//! Exact load-interval receipts for small spring forests.

use crate::replay::fracture::collective_fracture::{
    Breakpoint, Cell, Fault, Join, NodeOutput, NodeTrace, OrderedJoin, ParentSpring, Polynomial,
    Rational, ReplayError, Span, Stage, Trace, Vertex,
};
use crate::replay::fracture::fracture_load_interval::{Endpoint, Error, Lift, verify};

const fn rat(numerator: i64, denominator: u64) -> Rational {
    Rational {
        numerator,
        denominator,
    }
}

const ZERO: Rational = rat(0, 1);
const ONE: Rational = rat(1, 1);
const STANDARD_DISPLACEMENT: [Rational; 2] = [rat(-2, 1), ZERO];
const STANDARD_PREFIX: [Rational; 2] = [rat(4, 1); 2];

fn standard_lift() -> Lift<'static, 'static> {
    Lift {
        displacement: &STANDARD_DISPLACEMENT,
        intact_prefix: &STANDARD_PREFIX,
    }
}

fn spring(parent: usize, stiffness: i64, charge: i64) -> ParentSpring {
    ParentSpring {
        vertex: parent,
        stiffness: rat(stiffness, 1),
        charge: rat(charge, 1),
    }
}

fn shifted_square(center: i64, numerator: i64, denominator: u64) -> Polynomial {
    Polynomial {
        quadratic: numerator,
        linear: -2 * numerator * center,
        constant: numerator * center * center,
        denominator,
    }
}

fn constant(value: i64) -> Polynomial {
    Polynomial {
        quadratic: 0,
        linear: 0,
        constant: value,
        denominator: 1,
    }
}

#[derive(Default)]
struct Evidence {
    nodes: Vec<NodeTrace>,
    joins: Vec<Join>,
    polynomials: Vec<Polynomial>,
    kept: Vec<usize>,
    cells: Vec<Cell>,
}

impl Evidence {
    // All fixtures have a centered retained branch followed by a constant cap.
    fn capped(&mut self, candidates: &[Polynomial], center: i64, radius: i64) -> Stage {
        let cells = [
            Cell {
                upper: Some(Breakpoint::Rational(rat(center - radius, 1))),
                winner: 1,
            },
            Cell {
                upper: Some(Breakpoint::Rational(rat(center + radius, 1))),
                winner: 0,
            },
            Cell {
                upper: None,
                winner: 1,
            },
        ];
        let stage = Stage {
            candidates: Span {
                start: self.polynomials.len(),
                len: candidates.len(),
            },
            kept: Span {
                start: self.kept.len(),
                len: 2,
            },
            cells: Span {
                start: self.cells.len(),
                len: cells.len(),
            },
        };
        self.polynomials.extend_from_slice(candidates);
        self.kept.extend_from_slice(&[0, candidates.len() - 1]);
        self.cells.extend_from_slice(&cells);
        stage
    }

    fn node(&mut self, joins: &[Join], minimum: Rational, output: NodeOutput) {
        let span = Span {
            start: self.joins.len(),
            len: joins.len(),
        };
        self.joins.extend_from_slice(joins);
        self.nodes.push(NodeTrace {
            joins: span,
            minimum,
            output,
        });
    }

    fn trace(&self) -> Trace<'_> {
        Trace {
            nodes: &self.nodes,
            joins: &self.joins,
            polynomials: &self.polynomials,
            kept: &self.kept,
            cells: &self.cells,
        }
    }
}

struct Fixture<const N: usize> {
    vertices: [Vertex; N],
    evidence: Evidence,
}

impl<const N: usize> Fixture<N> {
    fn endpoint(&self) -> Endpoint<'_, '_> {
        Endpoint {
            vertices: &self.vertices,
            trace: self.evidence.trace(),
        }
    }

    fn query(&self, left_anchor: Rational) -> [Vertex; N] {
        let mut vertices = self.vertices;
        vertices[0].anchor = Some(left_anchor);
        vertices
    }

    fn assert_bound(&self, bound: Rational) {
        assert_eq!(
            crate::replay::fracture::collective_fracture::verify(
                &self.vertices,
                &self.evidence.trace()
            ),
            Ok(bound)
        );
    }
}

fn one_spring(left: i64, right: Option<i64>, half_stiffness: i64, radius: i64) -> Fixture<2> {
    let charge = half_stiffness * radius * radius;
    let vertices = [
        Vertex {
            anchor: Some(rat(left, 1)),
            parent: Some(spring(1, 2 * half_stiffness, charge)),
        },
        Vertex {
            anchor: right.map(|value| rat(value, 1)),
            parent: None,
        },
    ];
    let mut evidence = Evidence::default();
    let stage = evidence.capped(
        &[shifted_square(left, half_stiffness, 1), constant(charge)],
        left,
        radius,
    );
    evidence.node(&[], ZERO, NodeOutput::ToParent(stage));
    let minimum = right.map_or(ZERO, |value| {
        rat(charge.min(half_stiffness * (value - left).pow(2)), 1)
    });
    evidence.node(
        &[Join::Cartesian(stage)],
        minimum,
        NodeOutput::Root(minimum),
    );
    Fixture { vertices, evidence }
}

fn free_middle(left: i64) -> Fixture<3> {
    let vertices = [
        Vertex {
            anchor: Some(rat(left, 1)),
            parent: Some(spring(1, 2, 4)),
        },
        Vertex {
            anchor: None,
            parent: Some(spring(2, 2, 2)),
        },
        Vertex {
            anchor: Some(ZERO),
            parent: None,
        },
    ];
    let mut evidence = Evidence::default();
    let first = evidence.capped(&[shifted_square(left, 1, 1), constant(4)], left, 2);
    evidence.node(&[], ZERO, NodeOutput::ToParent(first));
    let retained = shifted_square(left, 1, 2);
    let second = evidence.capped(&[retained, constant(4), constant(2)], left, 2);
    evidence.node(
        &[Join::Cartesian(first)],
        ZERO,
        NodeOutput::ToParent(second),
    );
    let last = evidence.capped(&[retained, constant(2)], left, 2);
    let minimum = rat(1, 2);
    evidence.node(&[Join::Cartesian(last)], minimum, NodeOutput::Root(minimum));
    Fixture { vertices, evidence }
}

#[test]
fn corrected_secant_is_sharp_at_zero_and_reuses_the_receipt() {
    let start = one_spring(1, Some(0), 1, 2);
    let end = one_spring(-1, Some(0), 1, 2);
    start.assert_bound(ONE);
    end.assert_bound(ONE);
    let receipt = verify(start.endpoint(), end.endpoint(), standard_lift()).unwrap();

    // The same intact spring costs (1 - 2t)^2. Its rupture cost is four.
    assert_eq!(receipt.verify_at(&start.vertices, ZERO, ONE), Ok(ONE));
    assert_eq!(receipt.verify_at(&end.vertices, ONE, ONE), Ok(ONE));
    let midpoint = start.query(ZERO);
    assert_eq!(receipt.verify_at(&midpoint, rat(1, 2), ZERO), Ok(ZERO));
    assert_eq!(
        receipt.verify_at(&midpoint, rat(1, 2), rat(1, 8)),
        Err(Error::LowerTooHigh)
    );

    let quarter = start.query(rat(1, 2));
    assert_eq!(
        receipt.verify_at(&quarter, rat(1, 4), rat(2, 8)),
        Ok(rat(2, 8))
    );
    assert_eq!(
        receipt.verify_at(&quarter, rat(1, 4), rat(1, 8)),
        Ok(rat(1, 8))
    );
    assert!(matches!(
        receipt.verify_at(&quarter, rat(1, 4), rat(1, 3)),
        Err(Error::LowerTooHigh)
    ));
    assert_eq!(
        receipt.verify_at(&start.query(rat(-1, 2)), rat(3, 4), rat(1, 4)),
        Ok(rat(1, 4))
    );
}

#[test]
fn registers_and_reuses_a_receipt_with_an_ordered_endpoint() {
    let start = one_spring(1, Some(0), 1, 2);
    let mut end = one_spring(-1, Some(0), 1, 2);
    let evidence = &mut end.evidence;
    let Join::Cartesian(stage) = evidence.joins[0] else {
        unreachable!()
    };
    let branches = Span {
        start: evidence.polynomials.len(),
        len: 2,
    };
    evidence
        .polynomials
        .extend([constant(4), shifted_square(-1, 1, 1)]);
    let cells = Span {
        start: evidence.cells.len(),
        len: stage.cells.len,
    };
    evidence
        .cells
        .extend_from_within(stage.cells.start..stage.cells.start + stage.cells.len);
    for entry in &mut evidence.cells[cells.start..] {
        entry.winner = 1 - entry.winner;
    }
    evidence.joins[0] = Join::Ordered(OrderedJoin { branches, cells });

    let receipt = verify(start.endpoint(), end.endpoint(), standard_lift()).unwrap();
    assert_eq!(receipt.verify_at(&end.vertices, ONE, ONE), Ok(ONE));
    assert_eq!(
        receipt.verify_at(&start.query(ZERO), rat(1, 2), ZERO),
        Ok(ZERO)
    );
}

#[test]
fn asymmetric_endpoints_certify_the_exact_quadratic_on_a_rational_grid() {
    let start = one_spring(1, Some(0), 1, 3);
    let end = one_spring(2, Some(0), 1, 3);
    start.assert_bound(ONE);
    end.assert_bound(rat(4, 1));
    let lift = Lift {
        displacement: &[ONE, ZERO],
        intact_prefix: &[ONE, ONE],
    };
    let receipt = verify(start.endpoint(), end.endpoint(), lift).unwrap();

    for denominator in [1_u32, 3, 4, 7, 12] {
        let d = i64::from(denominator);
        for numerator in 0..=d {
            let t = rat(numerator, u64::from(denominator));
            let target = start.query(rat(d + numerator, u64::from(denominator)));
            let energy = (d + numerator).pow(2);
            let energy_denominator = u64::from(denominator).pow(2);
            let bound = rat(energy, energy_denominator);
            assert_eq!(receipt.verify_at(&target, t, bound), Ok(bound));
            assert_eq!(
                receipt.verify_at(&target, t, rat(energy + 1, energy_denominator)),
                Err(Error::LowerTooHigh)
            );
        }
    }
}

#[test]
fn corrected_bound_applies_across_an_intact_to_ruptured_switch() {
    let start = one_spring(1, Some(0), 1, 2);
    let end = one_spring(3, Some(0), 1, 2);
    start.assert_bound(ONE);
    end.assert_bound(rat(4, 1));
    let lift = Lift {
        displacement: &[rat(2, 1), ZERO],
        intact_prefix: &STANDARD_PREFIX,
    };
    let receipt = verify(start.endpoint(), end.endpoint(), lift).unwrap();

    // At t = 3/4 the intact energy is 25/4 and rupture costs four.
    let target = start.query(rat(5, 2));
    assert_eq!(
        receipt.verify_at(&target, rat(3, 4), rat(5, 2)),
        Ok(rat(5, 2))
    );
    assert_eq!(
        receipt.verify_at(&target, rat(3, 4), rat(3, 1)),
        Err(Error::LowerTooHigh)
    );
}

#[test]
fn empty_forest_accepts_zero_and_rejects_a_positive_claim() {
    let empty = Fixture {
        vertices: [],
        evidence: Evidence::default(),
    };
    let lift = Lift {
        displacement: &[],
        intact_prefix: &[],
    };
    let receipt = verify(empty.endpoint(), empty.endpoint(), lift).unwrap();
    assert_eq!(receipt.verify_at(&[], rat(2, 3), ZERO), Ok(ZERO));
    assert_eq!(
        receipt.verify_at(&[], rat(2, 3), ONE),
        Err(Error::LowerTooHigh)
    );
}

#[test]
fn rejects_incompatible_endpoints_even_when_their_bounds_replay() {
    let start = one_spring(1, Some(0), 1, 2);
    let other_stiffness = one_spring(-1, Some(0), 4, 1);
    other_stiffness.assert_bound(rat(4, 1));
    assert!(matches!(
        verify(
            start.endpoint(),
            other_stiffness.endpoint(),
            standard_lift()
        ),
        Err(Error::Model(0))
    ));

    let other_support = one_spring(-1, None, 1, 2);
    other_support.assert_bound(ZERO);
    assert!(matches!(
        verify(start.endpoint(), other_support.endpoint(), standard_lift()),
        Err(Error::Model(1))
    ));
}

#[test]
fn rejects_forged_and_stale_endpoint_evidence() {
    let mut start = one_spring(1, Some(0), 1, 2);
    let end = one_spring(-1, Some(0), 1, 2);
    let stale = Endpoint {
        vertices: &end.vertices,
        trace: start.evidence.trace(),
    };
    assert!(matches!(
        verify(start.endpoint(), stale, standard_lift()),
        Err(Error::End(ReplayError {
            vertex: Some(0),
            fault: Fault::Algebra
        }))
    ));

    start.evidence.nodes[1].minimum = rat(4, 1);
    start.evidence.nodes[1].output = NodeOutput::Root(rat(4, 1));
    assert!(matches!(
        verify(start.endpoint(), end.endpoint(), standard_lift()),
        Err(Error::Start(ReplayError {
            vertex: Some(1),
            fault: Fault::Algebra
        }))
    ));
}

#[test]
fn binds_lift_boundary_and_requires_each_intact_prefix() {
    let start = one_spring(1, Some(0), 1, 2);
    let end = one_spring(-1, Some(0), 1, 2);
    let bad_boundary = Lift {
        displacement: &[rat(-1, 1), ZERO],
        intact_prefix: &STANDARD_PREFIX,
    };
    assert!(matches!(
        verify(start.endpoint(), end.endpoint(), bad_boundary),
        Err(Error::Lift(0))
    ));

    let short_lift = Lift {
        displacement: &STANDARD_DISPLACEMENT[..1],
        intact_prefix: &STANDARD_PREFIX,
    };
    assert!(matches!(
        verify(start.endpoint(), end.endpoint(), short_lift),
        Err(Error::Length)
    ));

    let omitted = Lift {
        displacement: &STANDARD_DISPLACEMENT,
        intact_prefix: &STANDARD_PREFIX[..1],
    };
    assert!(matches!(
        verify(start.endpoint(), end.endpoint(), omitted),
        Err(Error::Length)
    ));

    let too_low = Lift {
        displacement: &STANDARD_DISPLACEMENT,
        intact_prefix: &[rat(3, 1); 2],
    };
    assert!(matches!(
        verify(start.endpoint(), end.endpoint(), too_low),
        Err(Error::IntactBound(0))
    ));

    let falls_at_root = Lift {
        displacement: &STANDARD_DISPLACEMENT,
        intact_prefix: &[rat(5, 1), rat(4, 1)],
    };
    assert!(matches!(
        verify(start.endpoint(), end.endpoint(), falls_at_root),
        Err(Error::IntactBound(1))
    ));

    let conservative = Lift {
        displacement: &STANDARD_DISPLACEMENT,
        intact_prefix: &[rat(5, 1); 2],
    };
    let receipt = verify(start.endpoint(), end.endpoint(), conservative).unwrap();
    let midpoint = start.query(ZERO);
    assert_eq!(
        receipt.verify_at(&midpoint, rat(1, 2), rat(-1, 4)),
        Ok(rat(-1, 4))
    );
    assert!(matches!(
        receipt.verify_at(&midpoint, rat(1, 2), ZERO),
        Err(Error::LowerTooHigh)
    ));
}

#[test]
fn refuses_a_zero_denominator_in_the_final_intact_prefix() {
    let start = one_spring(1, Some(0), 1, 2);
    let end = one_spring(-1, Some(0), 1, 2);
    let lift = Lift {
        displacement: &STANDARD_DISPLACEMENT,
        intact_prefix: &[rat(4, 1), rat(0, 0)],
    };
    assert_eq!(
        verify(start.endpoint(), end.endpoint(), lift).unwrap_err(),
        Error::IntactBound(1)
    );
}

#[test]
fn includes_the_spring_leaving_a_free_vertex_in_the_lift_charge() {
    let start = free_middle(1);
    let end = free_middle(-1);
    start.assert_bound(rat(1, 2));
    end.assert_bound(rat(1, 2));
    let displacement = [rat(-2, 1), rat(-1, 1), ZERO];
    let valid = Lift {
        displacement: &displacement,
        intact_prefix: &[ONE, rat(2, 1), rat(2, 1)],
    };
    let receipt = verify(start.endpoint(), end.endpoint(), valid).unwrap();
    assert_eq!(
        receipt.verify_at(&start.query(rat(1, 2)), rat(1, 4), rat(1, 8)),
        Ok(rat(1, 8))
    );

    let skips_free_vertex = Lift {
        displacement: &displacement,
        intact_prefix: &[ONE; 3],
    };
    assert_eq!(
        verify(start.endpoint(), end.endpoint(), skips_free_vertex).unwrap_err(),
        Error::IntactBound(1)
    );
}

#[test]
fn rejects_intermediate_target_rebinding_and_anchor_forgery() {
    let start = one_spring(1, Some(0), 1, 2);
    let end = one_spring(-1, Some(0), 1, 2);
    let receipt = verify(start.endpoint(), end.endpoint(), standard_lift()).unwrap();
    let parameter = rat(1, 4);
    let quarter = start.query(rat(1, 2));
    assert_eq!(
        receipt.verify_at(&quarter, parameter, rat(1, 4)),
        Ok(rat(1, 4))
    );
    let mut equivalent = start.query(rat(2, 4));
    equivalent[0].parent.as_mut().unwrap().stiffness = rat(4, 2);
    equivalent[0].parent.as_mut().unwrap().charge = rat(8, 2);
    equivalent[1].anchor = Some(rat(0, 3));
    assert_eq!(
        receipt.verify_at(&equivalent, parameter, rat(1, 4)),
        Ok(rat(1, 4))
    );

    let mut wrong_spring = quarter;
    wrong_spring[0].parent.as_mut().unwrap().charge = rat(1, 8);
    assert!(matches!(
        receipt.verify_at(&wrong_spring, parameter, rat(1, 4)),
        Err(Error::Target(0))
    ));
    let mut wrong_parent = quarter;
    wrong_parent[0].parent.as_mut().unwrap().vertex = 0;
    assert_eq!(
        receipt.verify_at(&wrong_parent, parameter, rat(1, 4)),
        Err(Error::Target(0))
    );
    let wrong_anchor = start.query(ZERO);
    assert!(matches!(
        receipt.verify_at(&wrong_anchor, parameter, rat(1, 4)),
        Err(Error::Target(0))
    ));
    let mut wrong_support = quarter;
    wrong_support[1].anchor = None;
    assert!(matches!(
        receipt.verify_at(&wrong_support, parameter, rat(1, 4)),
        Err(Error::Target(1))
    ));
    assert_eq!(
        receipt.verify_at(&quarter[..1], parameter, rat(1, 4)),
        Err(Error::Length)
    );
}

#[test]
fn refuses_zero_denominators_during_registration() {
    let start = free_middle(1);
    let end = free_middle(-1);
    let prefix = [ONE, rat(2, 1), rat(2, 1)];
    let malformed_free_vertex = Lift {
        displacement: &[rat(-2, 1), rat(0, 0), ZERO],
        intact_prefix: &prefix,
    };
    assert_eq!(
        verify(start.endpoint(), end.endpoint(), malformed_free_vertex).unwrap_err(),
        Error::Lift(1)
    );
    let lift = Lift {
        displacement: &[rat(-2, 1), rat(-1, 1), ZERO],
        intact_prefix: &prefix,
    };
    let receipt = verify(start.endpoint(), end.endpoint(), lift).unwrap();
    let mut target = start.vertices;
    target[0].parent.as_mut().unwrap().stiffness = rat(0, 0);
    assert_eq!(
        receipt.verify_at(&target, ZERO, ZERO),
        Err(Error::Target(0))
    );
    target = start.vertices;
    target[2].anchor = Some(rat(0, 0));
    assert_eq!(
        receipt.verify_at(&target, ZERO, ZERO),
        Err(Error::Target(2))
    );
}

#[test]
fn rejects_parameters_outside_the_closed_interval_and_invalid_words() {
    let start = one_spring(1, Some(0), 1, 2);
    let end = one_spring(-1, Some(0), 1, 2);
    let receipt = verify(start.endpoint(), end.endpoint(), standard_lift()).unwrap();
    for invalid in [rat(-1, 2), rat(3, 2), rat(0, 0)] {
        assert!(matches!(
            receipt.verify_at(&start.vertices, invalid, ZERO),
            Err(Error::Parameter)
        ));
    }
    assert!(matches!(
        receipt.verify_at(&start.vertices, ZERO, rat(1, 0)),
        Err(Error::LowerWord)
    ));
}

#[test]
fn refuses_a_query_whose_exact_words_exceed_intermediate_range() {
    let start = one_spring(1, Some(0), 1, 2);
    let end = one_spring(-1, Some(0), 1, 2);
    let receipt = verify(start.endpoint(), end.endpoint(), standard_lift()).unwrap();
    let midpoint = start.query(ZERO);
    assert_eq!(receipt.verify_at(&midpoint, rat(1, 2), ZERO), Ok(ZERO));

    // This is also exactly one half, but its denominator squared exceeds i128.
    assert!(matches!(
        receipt.verify_at(&midpoint, rat(i64::MAX, u64::MAX - 1), ZERO),
        Err(Error::Arithmetic)
    ));
}

//! Exact native lower-envelope controls for collective fracture.

use crate::replay::fracture::collective_fracture::{
    Breakpoint, Cell, Fault, Join, NodeOutput, NodeTrace, OrderedJoin, ParentSpring, Polynomial,
    Rational, ReplayError, Span, Stage, Trace, Vertex, verify,
};

const fn rational(numerator: i64, denominator: u64) -> Rational {
    Rational {
        numerator,
        denominator,
    }
}

const fn polynomial(quadratic: i64, linear: i64, constant: i64, denominator: u64) -> Polynomial {
    Polynomial {
        quadratic,
        linear,
        constant,
        denominator,
    }
}

const ZERO: Rational = rational(0, 1);
const HALF: Rational = rational(1, 2);
const ONE: Rational = rational(1, 1);
const ZERO_POLYNOMIAL: Polynomial = polynomial(0, 0, 0, 1);
const EMPTY_SPAN: Span = Span { start: 0, len: 0 };

fn vertex(anchor: Option<Rational>, parent: Option<usize>, charge: Rational) -> Vertex {
    Vertex {
        anchor,
        parent: parent.map(|vertex| ParentSpring {
            vertex,
            stiffness: rational(2, 1),
            charge,
        }),
    }
}

const fn cell(upper: Option<Breakpoint>, winner: usize) -> Cell {
    Cell { upper, winner }
}

const fn cut(value: i64) -> Option<Breakpoint> {
    Some(Breakpoint::Rational(rational(value, 1)))
}

fn irrational_cuts(center: i64) -> [Option<Breakpoint>; 2] {
    [false, true].map(|upper| {
        Some(Breakpoint::Quadratic {
            a: 2,
            b: -4 * center,
            c: 2 * center * center - 1,
            upper,
        })
    })
}

#[derive(Default)]
struct Tables {
    nodes: Vec<NodeTrace>,
    joins: Vec<Join>,
    polynomials: Vec<Polynomial>,
    kept: Vec<usize>,
    cells: Vec<Cell>,
}

impl Tables {
    fn stage(&mut self, polynomials: &[Polynomial], kept: &[usize], cells: &[Cell]) -> Stage {
        let stage = Stage {
            candidates: Span {
                start: self.polynomials.len(),
                len: polynomials.len(),
            },
            kept: Span {
                start: self.kept.len(),
                len: kept.len(),
            },
            cells: Span {
                start: self.cells.len(),
                len: cells.len(),
            },
        };
        self.polynomials.extend_from_slice(polynomials);
        self.kept.extend_from_slice(kept);
        self.cells.extend_from_slice(cells);
        stage
    }

    fn ordered(&mut self, branches: &[Polynomial], cells: &[Cell]) -> OrderedJoin {
        let join = OrderedJoin {
            branches: Span {
                start: self.polynomials.len(),
                len: branches.len(),
            },
            cells: Span {
                start: self.cells.len(),
                len: cells.len(),
            },
        };
        self.polynomials.extend_from_slice(branches);
        self.cells.extend_from_slice(cells);
        join
    }

    fn leaf(&mut self, output: Stage) {
        self.nodes.push(NodeTrace {
            joins: EMPTY_SPAN,
            minimum: ZERO,
            output: NodeOutput::ToParent(output),
        });
    }

    fn joins(&mut self, joins: &[Join]) -> Span {
        let span = Span {
            start: self.joins.len(),
            len: joins.len(),
        };
        self.joins.extend_from_slice(joins);
        span
    }

    fn check(&self, vertices: &[Vertex]) -> Result<Rational, ReplayError> {
        verify(
            vertices,
            &Trace {
                nodes: &self.nodes,
                joins: &self.joins,
                polynomials: &self.polynomials,
                kept: &self.kept,
                cells: &self.cells,
            },
        )
    }
}

fn capped_cells(cuts: [Option<Breakpoint>; 2]) -> [Cell; 3] {
    [cell(cuts[0], 1), cell(cuts[1], 0), cell(None, 1)]
}

fn free_center() -> ([Vertex; 3], Tables) {
    let vertices = [
        vertex(Some(rational(-1, 1)), Some(2), HALF),
        vertex(Some(ONE), Some(2), HALF),
        vertex(None, None, ZERO),
    ];
    let mut tables = Tables::default();
    let left = [polynomial(1, 2, 1, 1), polynomial(0, 0, 1, 2)];
    let right = [polynomial(1, -2, 1, 1), polynomial(0, 0, 1, 2)];
    let left_cuts = irrational_cuts(-1);
    let right_cuts = irrational_cuts(1);
    let left_stage = tables.stage(&left, &[0, 1], &capped_cells(left_cuts));
    let right_stage = tables.stage(&right, &[0, 1], &capped_cells(right_cuts));
    tables.leaf(left_stage);
    tables.leaf(right_stage);
    let total = tables.stage(
        &[
            polynomial(2, 0, 2, 1),
            polynomial(2, 4, 3, 2),
            polynomial(2, -4, 3, 2),
            polynomial(0, 0, 1, 1),
        ],
        &[1, 2, 3],
        &[
            cell(left_cuts[0], 2),
            cell(left_cuts[1], 0),
            cell(right_cuts[0], 2),
            cell(right_cuts[1], 1),
            cell(None, 2),
        ],
    );
    let joins = tables.joins(&[Join::Cartesian(left_stage), Join::Cartesian(total)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: HALF,
        output: NodeOutput::Root(HALF),
    });
    (vertices, tables)
}

fn ordered_center() -> ([Vertex; 3], Tables) {
    let (vertices, mut tables) = free_center();
    let left = irrational_cuts(-1);
    let right = irrational_cuts(1);
    tables.joins[1] = Join::Ordered(tables.ordered(
        &[
            polynomial(0, 0, 1, 1),
            polynomial(2, 4, 3, 2),
            polynomial(2, -4, 3, 2),
        ],
        &[
            cell(left[0], 0),
            cell(left[1], 1),
            cell(right[0], 0),
            cell(right[1], 2),
            cell(None, 0),
        ],
    ));
    (vertices, tables)
}

fn add_anchored_component(tables: &mut Tables, offset: usize, root_sum: Rational) -> [Vertex; 3] {
    let vertices = [
        vertex(Some(ZERO), Some(offset + 1), ONE),
        vertex(Some(ONE), Some(offset + 2), ONE),
        vertex(Some(rational(2, 1)), None, ZERO),
    ];
    let first = tables.stage(
        &[polynomial(1, 0, 0, 1), polynomial(0, 0, 1, 1)],
        &[0, 1],
        &capped_cells([cut(-1), cut(1)]),
    );
    tables.leaf(first);
    let second = tables.stage(
        &[polynomial(1, -2, 2, 1), polynomial(0, 0, 2, 1)],
        &[0, 1],
        &capped_cells([cut(0), cut(2)]),
    );
    let joins = tables.joins(&[Join::Cartesian(first)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: ONE,
        output: NodeOutput::ToParent(second),
    });
    let joins = tables.joins(&[Join::Cartesian(second)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: rational(2, 1),
        output: NodeOutput::Root(root_sum),
    });
    vertices
}

#[test]
fn accepts_an_empty_forest_with_normalized_zero() {
    assert_eq!(Tables::default().check(&[]), Ok(ZERO));
}

#[test]
fn matches_fixed_mask_minima_with_irrational_crossings() {
    let (vertices, tables) = free_center();
    // With both springs retained, (x + 1)^2 + (x - 1)^2 has minimum 2.
    // With one cut, the other anchor achieves its zero elastic minimum for a total of 1/2.
    // With both cut, the charges sum to 1.
    assert_eq!(tables.check(&vertices), Ok(HALF));
}

#[test]
fn accepts_fractional_anchor_and_stiffness_at_a_cap_tie() {
    let charge = rational(3, 4);
    let right_cut = rational(3, 2);
    let vertices = [
        Vertex {
            anchor: Some(HALF),
            parent: Some(ParentSpring {
                vertex: 1,
                stiffness: rational(3, 2),
                charge,
            }),
        },
        vertex(Some(right_cut), None, ZERO),
    ];
    let cuts = [rational(-1, 2), right_cut].map(|point| Some(Breakpoint::Rational(point)));
    let mut tables = Tables::default();
    let message = tables.stage(
        &[polynomial(12, -12, 3, 16), polynomial(0, 0, 3, 4)],
        &[0, 1],
        &capped_cells(cuts),
    );
    tables.leaf(message);
    let joins = tables.joins(&[Join::Cartesian(message)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: charge,
        output: NodeOutput::Root(charge),
    });

    // The prescribed endpoints differ by one. Retention and rupture both cost 3/4.
    assert_eq!(tables.check(&vertices), Ok(charge));
}

fn transported_center(ordered: bool) -> ([Vertex; 4], Tables) {
    let (vertices, mut tables) = if ordered {
        ordered_center()
    } else {
        free_center()
    };
    let vertices = [
        vertices[0],
        vertices[1],
        vertex(None, Some(3), HALF),
        vertex(Some(ZERO), None, ZERO),
    ];
    let left = polynomial(1, 2, 2, 2);
    let right = polynomial(1, -2, 2, 2);
    let cap = polynomial(0, 0, 1, 1);
    let (candidates, (left, right, tail)) = if ordered {
        ([cap, left, right, cap], (1, 2, 0))
    } else {
        ([left, right, cap, cap], (0, 1, 2))
    };
    let cells = [
        cell(cut(-2), tail),
        cell(cut(0), left),
        cell(cut(2), right),
        cell(None, tail),
    ];
    let message = tables.stage(&candidates, &[0, 1, 2], &cells);
    tables.nodes[2].output = NodeOutput::ToParent(message);
    let joined = tables.stage(&candidates[..3], &[0, 1, 2], &cells);
    let joins = tables.joins(&[Join::Cartesian(joined)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: ONE,
        output: NodeOutput::Root(ONE),
    });
    (vertices, tables)
}

#[test]
fn transports_a_free_interior_response_to_a_third_anchor() {
    let (vertices, tables) = transported_center(false);
    // Three retained springs cost at least 2. Two retained springs have anchors at
    // least one unit apart, so they cost at least 1/2 plus the cut charge 1/2.
    // One retained spring can take its anchor value and pay only the two cut charges.
    assert_eq!(tables.check(&vertices), Ok(ONE));
}

#[test]
fn ordered_join_feeds_free_retention_with_the_cartesian_bound() {
    let (vertices, cartesian) = transported_center(false);
    let (ordered_vertices, ordered) = transported_center(true);
    assert_eq!(ordered_vertices, vertices);
    let bound = cartesian.check(&vertices);
    assert_eq!(bound, Ok(ONE));
    assert_eq!(ordered.check(&vertices), bound);
}

#[test]
fn mixed_joins_coalesce_scaled_roots_using_the_left_cut_word() {
    let leaf = vertex(Some(ZERO), Some(4), HALF);
    let vertices = [
        leaf,
        leaf,
        leaf,
        vertex(Some(ZERO), Some(4), ONE),
        vertex(Some(HALF), None, ZERO),
    ];
    let mut tables = Tables::default();
    let cuts = irrational_cuts(0);
    let scaled = [false, true].map(|upper| {
        Some(Breakpoint::Quadratic {
            a: 4,
            b: 0,
            c: -2,
            upper,
        })
    });
    let square = polynomial(1, 0, 0, 1);
    let half_cap = polynomial(0, 0, 1, 2);
    let cap = polynomial(0, 0, 1, 1);
    let leaves = [
        tables.stage(&[square, half_cap], &[0, 1], &capped_cells(cuts)),
        tables.stage(&[square, half_cap], &[0, 1], &capped_cells(scaled)),
        tables.stage(&[square, cap], &[0, 1], &capped_cells([cut(-1), cut(1)])),
    ];
    for stage in [leaves[0], leaves[0], leaves[1], leaves[2]] {
        tables.leaf(stage);
    }
    let first = tables.ordered(
        &[half_cap, square],
        &[cell(cuts[0], 0), cell(cuts[1], 1), cell(None, 0)],
    );
    let square_plus_half = polynomial(2, 0, 1, 2);
    let second = tables.stage(
        &[
            square_plus_half,
            cap,
            polynomial(2, 0, 0, 1),
            square_plus_half,
        ],
        &[2, 1],
        &[
            cell(cuts[0], 1),
            cell(cut(0), 0),
            cell(cuts[1], 0),
            cell(None, 1),
        ],
    );
    let third = tables.ordered(
        &[polynomial(0, 0, 3, 2), polynomial(3, 0, 0, 1)],
        &[
            cell(cuts[0], 0),
            cell(cut(0), 1),
            cell(cuts[1], 1),
            cell(None, 0),
        ],
    );
    let fourth = tables.ordered(
        &[
            polynomial(0, 0, 5, 2),
            polynomial(2, 0, 3, 2),
            polynomial(4, 0, 0, 1),
        ],
        &[
            cell(cut(-1), 0),
            cell(cuts[0], 1),
            cell(cut(0), 2),
            cell(cuts[1], 2),
            cell(cut(1), 1),
            cell(None, 0),
        ],
    );
    let joins = tables.joins(&[
        Join::Ordered(first),
        Join::Cartesian(second),
        Join::Ordered(third),
        Join::Ordered(fourth),
    ]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: ONE,
        output: NodeOutput::Root(ONE),
    });

    assert_eq!(tables.check(&vertices), Ok(ONE));
    tables.cells[third.cells.start].upper = scaled[0];
    assert_eq!(tables.check(&vertices), Err(rejection(4, Fault::Coverage)));
}

#[test]
fn anchored_internal_vertex_and_disconnected_root_sum_allow_ties() {
    let (first, mut tables) = free_center();
    let second = add_anchored_component(&mut tables, first.len(), rational(5, 2));
    let vertices = [first, second].concat();
    // The second component pays exactly one per edge under every mask.
    // Each prescribed displacement is also an endpoint where its two responses tie.
    assert_eq!(tables.check(&vertices), Ok(rational(5, 2)));

    tables.nodes[5].output = NodeOutput::Root(rational(3, 1));
    assert_eq!(tables.check(&vertices), Err(rejection(5, Fault::Algebra)));
}

const fn rejection(vertex: usize, fault: Fault) -> ReplayError {
    ReplayError {
        vertex: Some(vertex),
        fault,
    }
}

#[test]
fn rejects_stale_internal_minimum_and_rupture_reset() {
    let mut tables = Tables::default();
    let vertices = add_anchored_component(&mut tables, 0, rational(2, 1));
    tables.nodes[1].minimum = ZERO;
    assert_eq!(tables.check(&vertices), Err(rejection(1, Fault::Algebra)));
    tables.nodes[1].minimum = rational(2, 1);
    assert_eq!(tables.check(&vertices), Err(rejection(1, Fault::Algebra)));

    tables.nodes[1].minimum = ONE;
    let NodeOutput::ToParent(stage) = tables.nodes[1].output else {
        unreachable!()
    };
    tables.polynomials[stage.candidates.start + 1] = polynomial(0, 0, 1, 1);
    assert_eq!(tables.check(&vertices), Err(rejection(1, Fault::Algebra)));
}

#[test]
fn rejects_omitted_or_extra_physical_join() {
    let (vertices, mut tables) = free_center();
    tables.nodes[2].joins.len = 1;
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Shape)));

    tables.joins.push(tables.joins[0]);
    tables.nodes[2].joins.len = 3;
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Shape)));
}

#[test]
fn rejects_a_forged_join_with_a_consistent_cover_and_root() {
    let (vertices, mut tables) = free_center();
    let Join::Cartesian(final_join) = tables.joins[1] else {
        unreachable!()
    };
    let final_join = final_join.candidates;
    for branch in &mut tables.polynomials[final_join.start..final_join.start + final_join.len] {
        branch.constant += i64::try_from(branch.denominator).unwrap();
    }
    let forged = rational(3, 2);
    tables.nodes[2].minimum = forged;
    tables.nodes[2].output = NodeOutput::Root(forged);

    // Shifting every branch preserves the cover and raises the claimed minimum by one.
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Algebra)));
}

#[test]
fn rejects_wrong_ordered_sums_for_new_and_reused_winners() {
    let (vertices, mut tables) = ordered_center();
    let Join::Ordered(joined) = tables.joins[1] else {
        unreachable!()
    };
    let tail = joined.cells.start + joined.cells.len - 1;
    tables.cells[tail].winner = 1;
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Algebra)));

    tables.cells[tail].winner = 0;
    let branches = joined.branches;
    for branch in &mut tables.polynomials[branches.start..branches.start + branches.len] {
        branch.constant += i64::try_from(branch.denominator).unwrap();
    }
    let forged = rational(3, 2);
    tables.nodes[2].minimum = forged;
    tables.nodes[2].output = NodeOutput::Root(forged);
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Algebra)));
}

#[test]
fn rejects_omitted_duplicate_and_misordered_ordered_cut_events() {
    let (vertices, mut tables) = ordered_center();
    let Join::Ordered(joined) = tables.joins[1] else {
        unreachable!()
    };
    let start = joined.cells.start;
    let cover = tables.cells[start..start + joined.cells.len].to_vec();
    let cases: [&[usize]; 3] = [&[0, 1, 3, 4], &[0, 1, 2, 2, 3, 4], &[1, 0, 2, 3, 4]];
    for offsets in cases {
        tables.cells.truncate(start);
        tables
            .cells
            .extend(offsets.iter().map(|&offset| cover[offset]));
        tables.joins[1] = Join::Ordered(OrderedJoin {
            cells: Span {
                start,
                len: offsets.len(),
            },
            ..joined
        });
        assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Coverage)));
    }
}

#[test]
fn rejects_out_of_range_and_out_of_order_ordered_winners() {
    let (vertices, mut tables) = ordered_center();
    let Join::Ordered(joined) = tables.joins[1] else {
        unreachable!()
    };
    let cells = joined.cells;
    tables.cells[cells.start].winner = joined.branches.len;
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Shape)));

    tables.cells[cells.start].winner = 0;
    tables
        .polynomials
        .swap(joined.branches.start, joined.branches.start + 1);
    for entry in &mut tables.cells[cells.start..cells.start + cells.len] {
        if entry.winner < 2 {
            entry.winner = 1 - entry.winner;
        }
    }
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Shape)));
}

#[test]
fn rejects_an_unused_ordered_branch() {
    let (vertices, mut tables) = ordered_center();
    let Join::Ordered(mut joined) = tables.joins[1] else {
        unreachable!()
    };
    tables.polynomials.push(polynomial(0, 0, 2, 1));
    joined.branches.len += 1;
    tables.joins[1] = Join::Ordered(joined);
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Shape)));
}

#[test]
fn rejects_empty_and_out_of_bounds_ordered_spans() {
    let (vertices, mut tables) = ordered_center();
    let Join::Ordered(joined) = tables.joins[1] else {
        unreachable!()
    };
    for invalid in [
        OrderedJoin {
            branches: EMPTY_SPAN,
            ..joined
        },
        OrderedJoin {
            cells: EMPTY_SPAN,
            ..joined
        },
        OrderedJoin {
            branches: Span {
                start: usize::MAX,
                len: 1,
            },
            ..joined
        },
        OrderedJoin {
            cells: Span {
                start: tables.cells.len(),
                len: 1,
            },
            ..joined
        },
    ] {
        tables.joins[1] = Join::Ordered(invalid);
        assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Shape)));
    }
}

#[test]
fn rejects_wrong_physical_binding_and_nonpostorder_edges() {
    let (vertices, tables) = free_center();
    let mut wrong = vertices;
    wrong[0].anchor = Some(ZERO);
    assert_eq!(tables.check(&wrong), Err(rejection(0, Fault::Algebra)));

    let mut wrong = vertices;
    wrong[0].parent.as_mut().unwrap().stiffness = ONE;
    assert_eq!(tables.check(&wrong), Err(rejection(0, Fault::Algebra)));

    let mut wrong = vertices;
    wrong[1].parent.as_mut().unwrap().charge = ONE;
    assert_eq!(tables.check(&wrong), Err(rejection(1, Fault::Algebra)));

    let mut wrong = vertices;
    wrong[1].parent.as_mut().unwrap().vertex = 0;
    assert_eq!(tables.check(&wrong), Err(rejection(1, Fault::Forest)));
}

#[test]
fn rejects_false_kept_provenance_and_interior_or_tail_winner() {
    let (vertices, mut tables) = free_center();
    let Join::Cartesian(joined) = tables.joins[1] else {
        unreachable!()
    };
    tables.kept[joined.kept.start] = joined.candidates.len;
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Shape)));

    tables.kept[joined.kept.start] = 0;
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Coverage)));

    tables.kept[joined.kept.start] = 1;
    // The cap ties at both interval endpoints and loses in the interior.
    tables.cells[joined.cells.start + 1].winner = 2;
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Coverage)));

    tables.cells[joined.cells.start + 1].winner = 0;
    // The retained quadratic ties at the start of the right tail and then grows.
    tables.cells[joined.cells.start + joined.cells.len - 1].winner = 1;
    assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Coverage)));
}

#[test]
fn rejects_a_cover_that_ends_at_a_finite_cut() {
    let vertices = [
        vertex(Some(ZERO), Some(1), ONE),
        vertex(Some(ZERO), None, ZERO),
    ];
    let mut tables = Tables::default();
    let cap = polynomial(0, 0, 1, 1);
    let truncated = tables.stage(&[polynomial(1, 0, 0, 1), cap], &[1], &[cell(cut(-1), 0)]);
    tables.leaf(truncated);
    let join = tables.stage(&[cap], &[0], &[cell(None, 0)]);
    let joins = tables.joins(&[Join::Cartesian(join)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: ONE,
        output: NodeOutput::Root(ONE),
    });

    // The cap is minimal on the submitted cell. The omitted coordinates include
    // zero, where the feasible retained spring has energy zero.
    assert_eq!(tables.check(&vertices), Err(rejection(0, Fault::Coverage)));
}

#[test]
fn refuses_an_exact_cut_when_its_discriminant_overflows() {
    let mut tables = Tables::default();
    let vertices = add_anchored_component(&mut tables, 0, rational(2, 1));
    let NodeOutput::ToParent(stage) = tables.nodes[0].output else {
        unreachable!()
    };
    let position = stage.cells.start;
    tables.cells[position].upper = Some(Breakpoint::Quadratic {
        a: 1,
        b: 0,
        c: -1,
        upper: false,
    });
    assert_eq!(tables.check(&vertices), Ok(rational(2, 1)));

    // Scaling x² - 1 leaves the cut at -1, but -4 times the squared scale exceeds i128.
    let scale = i64::MAX;
    tables.cells[position].upper = Some(Breakpoint::Quadratic {
        a: scale,
        b: 0,
        c: -scale,
        upper: false,
    });
    assert_eq!(
        tables.check(&vertices),
        Err(rejection(0, Fault::Arithmetic))
    );
}

#[test]
fn refuses_an_in_bounds_stage_that_exceeds_branch_width() {
    let (vertices, mut tables) = free_center();
    let NodeOutput::ToParent(mut stage) = tables.nodes[0].output else {
        unreachable!()
    };
    stage.candidates.len = 1025;
    tables
        .polynomials
        .resize(stage.candidates.len, ZERO_POLYNOMIAL);
    tables.nodes[0].output = NodeOutput::ToParent(stage);
    assert_eq!(tables.check(&vertices), Err(rejection(0, Fault::Budget)));
}

#[test]
fn refuses_in_bounds_ordered_joins_that_exceed_branch_or_cell_limits() {
    let (vertices, mut tables) = ordered_center();
    let Join::Ordered(joined) = tables.joins[1] else {
        unreachable!()
    };
    let branches = Span {
        len: 1025,
        ..joined.branches
    };
    let cells = Span {
        len: 2049,
        ..joined.cells
    };
    tables
        .polynomials
        .resize(branches.start + branches.len, ZERO_POLYNOMIAL);
    tables.cells.resize(cells.start + cells.len, cell(None, 0));
    for over_limit in [
        OrderedJoin { branches, ..joined },
        OrderedJoin { cells, ..joined },
    ] {
        tables.joins[1] = Join::Ordered(over_limit);
        assert_eq!(tables.check(&vertices), Err(rejection(2, Fault::Budget)));
    }
}

#[test]
fn refuses_an_ordered_sum_when_exact_cross_products_overflow() {
    let leaf = vertex(Some(ZERO), Some(2), ONE);
    let vertices = [leaf, leaf, vertex(None, None, ZERO)];
    let mut tables = Tables::default();
    let scale = i64::MAX;
    let cap = polynomial(0, 0, scale, u64::try_from(scale).unwrap());
    let candidates = [polynomial(1, 0, 0, 1), cap];
    let left = tables.stage(&candidates, &[0, 1], &capped_cells([cut(-1), cut(1)]));
    let right_cuts = [false, true].map(|upper| {
        Some(Breakpoint::Quadratic {
            a: 1,
            b: 0,
            c: -1,
            upper,
        })
    });
    let right = tables.stage(&candidates, &[0, 1], &capped_cells(right_cuts));
    tables.leaf(left);
    tables.leaf(right);
    let joined = tables.ordered(
        &[polynomial(0, 0, 2, 1), polynomial(2, 0, 0, 1)],
        &[cell(cut(-1), 0), cell(cut(1), 1), cell(None, 0)],
    );
    let joins = tables.joins(&[Join::Cartesian(left), Join::Ordered(joined)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: ZERO,
        output: NodeOutput::Root(ZERO),
    });
    assert_eq!(tables.check(&vertices), Ok(ZERO));

    // Writing the same sum as 4/2 doubles the cross product.
    tables.polynomials[joined.branches.start] = polynomial(0, 0, 4, 2);
    assert_eq!(
        tables.check(&vertices),
        Err(rejection(2, Fault::Arithmetic))
    );
}

fn check_constant_merge(
    left_cut: Breakpoint,
    right_cut: Breakpoint,
) -> Result<Rational, ReplayError> {
    let leaf = vertex(None, Some(2), ONE);
    let vertices = [leaf, leaf, vertex(None, None, ZERO)];
    let candidates = [ZERO_POLYNOMIAL, polynomial(0, 0, 1, 1)];
    let mut tables = Tables::default();
    let left_cells = [cell(Some(left_cut), 0), cell(None, 0)];
    let right_cells = [cell(Some(right_cut), 0), cell(None, 0)];
    let left = tables.stage(&candidates, &[0], &left_cells);
    let right = tables.stage(&candidates, &[0], &right_cells);
    tables.leaf(left);
    tables.leaf(right);

    let first = tables.stage(&[ZERO_POLYNOMIAL], &[0], &left_cells);
    let joined = tables.ordered(
        &[ZERO_POLYNOMIAL],
        &[
            cell(Some(right_cut), 0),
            cell(Some(left_cut), 0),
            cell(None, 0),
        ],
    );
    let joins = tables.joins(&[Join::Cartesian(first), Join::Ordered(joined)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: ZERO,
        output: NodeOutput::Root(ZERO),
    });
    tables.check(&vertices)
}

#[test]
fn merges_rational_cuts_with_wide_signed_cross_products() {
    for (left, right) in [
        (HALF, rational(-1, 1)),
        (rational(1, u64::MAX), rational(-1, 1)),
        (
            rational(i64::MAX, u64::MAX - 2),
            rational(i64::MIN, u64::MAX),
        ),
    ] {
        assert_eq!(
            check_constant_merge(Breakpoint::Rational(left), Breakpoint::Rational(right)),
            Ok(ZERO)
        );
    }
}

#[test]
fn refuses_an_ordered_merge_when_the_reverse_mixed_cut_comparison_overflows() {
    let root = Breakpoint::Quadratic {
        a: 1,
        b: 0,
        c: -2,
        upper: true,
    };
    assert_eq!(
        check_constant_merge(root, Breakpoint::Rational(HALF)),
        Ok(ZERO)
    );

    // The forward comparison evaluates 1 - 2¹²⁷ exactly. The reverse needs 8 × 2¹²⁶.
    let wide = Breakpoint::Rational(rational(1, 1 << 63));
    assert_eq!(
        check_constant_merge(root, wide),
        Err(rejection(2, Fault::Arithmetic))
    );
}

fn separated_cells(centers: &[i64]) -> Vec<Cell> {
    let mut cells = Vec::new();
    for (offset, &center) in centers.iter().enumerate() {
        cells.push(cell(cut(center - 1), 0));
        cells.push(cell(cut(center + 1), offset + 1));
    }
    cells.push(cell(None, 0));
    cells
}

#[test]
fn ordered_join_accepts_envelopes_whose_cartesian_product_exceeds_branch_limit() {
    let centers: [i64; 32] = std::array::from_fn(|i| 4 * i64::try_from(i).unwrap());
    let count = i64::try_from(centers.len()).unwrap();
    let mut tables = Tables::default();
    let mut child_joins = Vec::new();
    for (i, &center) in centers.iter().enumerate() {
        let message = tables.stage(
            &[
                polynomial(1, -2 * center, center * center, 1),
                polynomial(0, 0, 1, 1),
            ],
            &[0, 1],
            &capped_cells([cut(center - 1), cut(center + 1)]),
        );
        tables.leaf(message);

        // At most one leaf retains a spring on each cell.
        let prior = i64::try_from(i).unwrap();
        let mut branches = vec![polynomial(0, 0, prior + 1, 1)];
        branches.extend(
            centers[..=i]
                .iter()
                .map(|&point| polynomial(1, -2 * point, point * point + prior, 1)),
        );
        child_joins.push(Join::Ordered(
            tables.ordered(&branches, &separated_cells(&centers[..=i])),
        ));
    }

    let cells = separated_cells(&centers);
    let mut branches = vec![polynomial(0, 0, 2 * count - 1, 2)];
    branches.extend(
        centers
            .iter()
            .map(|&point| polynomial(1, -2 * point, point * point + 2 * (count - 1), 2)),
    );
    let mut candidates = branches.clone();
    candidates[0] = polynomial(0, 0, count, 1);
    candidates.push(branches[0]);
    let kept: Vec<_> = std::iter::once(candidates.len() - 1)
        .chain(1..branches.len())
        .collect();
    let message = tables.stage(&candidates, &kept, &cells);
    let joins = tables.joins(&child_joins);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: rational(count - 1, 1),
        output: NodeOutput::ToParent(message),
    });
    tables.nodes.extend_from_within(..);

    let root = tables.nodes.len();
    let mut vertices = Vec::new();
    for _ in 0..2 {
        let parent = vertices.len() + centers.len();
        vertices.extend(
            centers
                .iter()
                .map(|&point| vertex(Some(rational(point, 1)), Some(parent), ONE)),
        );
        vertices.push(vertex(None, Some(root), HALF));
    }
    vertices.push(vertex(None, None, ZERO));

    // The two child envelopes have the same cuts and attain their minima together.
    let doubled: Vec<_> = branches
        .iter()
        .map(|p| polynomial(p.quadratic, p.linear, p.constant, 1))
        .collect();
    let first = tables.ordered(&branches, &cells);
    let second = tables.ordered(&doubled, &cells);
    let joins = tables.joins(&[Join::Ordered(first), Join::Ordered(second)]);
    let minimum = rational(2 * (count - 1), 1);
    tables.nodes.push(NodeTrace {
        joins,
        minimum,
        output: NodeOutput::Root(minimum),
    });
    assert_eq!(tables.check(&vertices), Ok(minimum));

    let product: Vec<_> = branches
        .iter()
        .flat_map(|left| {
            branches.iter().map(move |right| {
                polynomial(
                    left.quadratic + right.quadratic,
                    left.linear + right.linear,
                    left.constant + right.constant,
                    2,
                )
            })
        })
        .collect();
    let diagonal: Vec<_> = (0..branches.len())
        .map(|i| i * (branches.len() + 1))
        .collect();
    tables.joins[joins.start + 1] = Join::Cartesian(tables.stage(&product, &diagonal, &cells));
    assert_eq!(tables.check(&vertices), Err(rejection(root, Fault::Budget)));
}

#[test]
fn refuses_cumulative_comparison_work_across_components() {
    let mut tables = Tables::default();
    let message = tables.stage(
        &[ZERO_POLYNOMIAL, polynomial(0, 0, 1, 1)],
        &[0; 1024],
        &[cell(None, 0)],
    );
    let mut cells: Vec<Cell> = (0..2047).map(|value| cell(cut(value), 0)).collect();
    cells.push(cell(None, 0));
    let joined = tables.stage(&[ZERO_POLYNOMIAL; 1024], &[0], &cells);
    let joins = tables.joins(&[Join::Cartesian(joined)]);
    for _ in 0..2 {
        tables.leaf(message);
        tables.nodes.push(NodeTrace {
            joins,
            minimum: ZERO,
            output: NodeOutput::Root(ZERO),
        });
    }
    let vertices = [
        vertex(None, Some(1), ONE),
        vertex(None, None, ZERO),
        vertex(None, Some(3), ONE),
        vertex(None, None, ZERO),
    ];
    assert_eq!(tables.check(&vertices), Err(rejection(3, Fault::Budget)));
}

#[test]
fn ordered_join_charges_the_remaining_work_after_cartesian_components() {
    let mut tables = Tables::default();
    let candidates = [ZERO_POLYNOMIAL, polynomial(0, 0, 1, 1)];
    let tail = [cell(None, 0)];
    let prefix_message = tables.stage(&candidates, &[0; 1024], &tail);
    // Two leaf stages charge 1,029 each. The Cartesian joins charge 2,100,225 and 2,092,005.
    for (finite_cuts, kept_count) in [(2047, 1), (2038, 1006)] {
        let mut cells: Vec<_> = (0..finite_cuts).map(|point| cell(cut(point), 0)).collect();
        cells.extend(tail);
        let joined = tables.stage(&[ZERO_POLYNOMIAL; 1024], &vec![0; kept_count], &cells);
        let joins = tables.joins(&[Join::Cartesian(joined)]);
        tables.leaf(prefix_message);
        tables.nodes.push(NodeTrace {
            joins,
            minimum: ZERO,
            output: NodeOutput::Root(ZERO),
        });
    }

    let split = [cell(cut(0), 0), cell(None, 0)];
    // Both child covers charge twelve, leaving four units for the ordered join.
    let single_message = tables.stage(&candidates, &[0; 7], &tail);
    let split_message = tables.stage(&candidates, &[0; 4], &split);
    let single_join = tables.ordered(&[ZERO_POLYNOMIAL], &tail);
    let split_join = tables.ordered(&[ZERO_POLYNOMIAL], &split);
    tables.leaf(single_message);
    let joins = tables.joins(&[Join::Ordered(single_join)]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: ZERO,
        output: NodeOutput::Root(ZERO),
    });
    let prefix = [
        vertex(None, Some(1), ONE),
        vertex(None, None, ZERO),
        vertex(None, Some(3), ONE),
        vertex(None, None, ZERO),
    ];
    let root = vertex(None, None, ZERO);
    let vertices = [prefix.as_slice(), &[vertex(None, Some(5), ONE), root]].concat();
    assert_eq!(tables.check(&vertices), Ok(ZERO));

    tables.nodes[4].output = NodeOutput::ToParent(split_message);
    tables.joins[joins.start] = Join::Ordered(split_join);
    assert_eq!(tables.check(&vertices), Err(rejection(5, Fault::Budget)));

    // Two minimal child stages also charge twelve. Only the first ordered join fits.
    let message = tables.stage(&candidates, &[0], &tail);
    tables.nodes.truncate(prefix.len());
    tables.leaf(message);
    tables.leaf(message);
    let joins = tables.joins(&[Join::Ordered(single_join); 2]);
    tables.nodes.push(NodeTrace {
        joins,
        minimum: ZERO,
        output: NodeOutput::Root(ZERO),
    });
    let leaf = vertex(None, Some(6), ONE);
    let vertices = [prefix.as_slice(), &[leaf, leaf, root]].concat();
    assert_eq!(tables.check(&vertices), Err(rejection(6, Fault::Budget)));
}

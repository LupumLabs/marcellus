//! Exact refinement of two verified covers.

use super::{
    Breakpoint, Cell, Envelope, Fault, MAX_BRANCHES, MAX_CELLS, OrderedJoin, Trace, branch,
    interval, require, sum_matches,
};

#[derive(Clone, Copy)]
enum Cut {
    Left(Breakpoint),
    Right(Breakpoint),
    Both(Breakpoint),
    Tail,
}

impl Cut {
    fn endpoint(self) -> Option<Breakpoint> {
        match self {
            Self::Left(cut) | Self::Right(cut) | Self::Both(cut) => Some(cut),
            Self::Tail => None,
        }
    }
}

#[allow(clippy::question_mark)] // Keep the extracted option branches explicit.
fn next_cut(left: Option<Breakpoint>, right: Option<Breakpoint>) -> Option<Cut> {
    match (left, right) {
        (Some(left), Some(right)) => {
            let Some(left_first) = interval::strictly_before(left, right) else {
                return None;
            };
            if left_first {
                return Some(Cut::Left(left));
            }
            let Some(right_first) = interval::strictly_before(right, left) else {
                return None;
            };
            if right_first {
                Some(Cut::Right(right))
            } else {
                Some(Cut::Both(left))
            }
        }
        (Some(left), None) => Some(Cut::Left(left)),
        (None, Some(right)) => Some(Cut::Right(right)),
        (None, None) => Some(Cut::Tail),
    }
}

// Compare the copied representation using primitive operations captured by Aeneas.
fn same_cut(left: Option<Breakpoint>, right: Option<Breakpoint>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(Breakpoint::Rational(left)), Some(Breakpoint::Rational(right))) => {
            left.numerator == right.numerator && left.denominator == right.denominator
        }
        (
            Some(Breakpoint::Quadratic {
                a: left_a,
                b: left_b,
                c: left_c,
                upper: left_upper,
            }),
            Some(Breakpoint::Quadratic {
                a: right_a,
                b: right_b,
                c: right_c,
                upper: right_upper,
            }),
        ) => {
            left_a == right_a && left_b == right_b && left_c == right_c && left_upper == right_upper
        }
        _ => false,
    }
}

fn cover_cell(trace: Trace<'_>, envelope: Envelope, offset: usize) -> Cell {
    let cells = match envelope {
        Envelope::Zero => {
            return Cell {
                upper: None,
                winner: 0,
            };
        }
        Envelope::Stage(stage) => stage.cells,
        Envelope::Ordered(join) => join.cells,
    };
    trace.cells[cells.start + offset]
}

fn admit(trace: Trace<'_>, join: OrderedJoin, fuel: usize) -> Result<usize, Fault> {
    if join.branches.len == 0
        || join.cells.len == 0
        || !join.branches.fits(trace.polynomials.len())
        || !join.cells.fits(trace.cells.len())
    {
        return Err(Fault::Shape);
    }
    if join.branches.len > MAX_BRANCHES || join.cells.len > MAX_CELLS {
        return Err(Fault::Budget);
    }
    // Charge the scan, up to two cut comparisons, and a coefficient check per cell.
    let work = 4 * join.cells.len;
    if work > fuel {
        return Err(Fault::Budget);
    }
    Ok(fuel - work)
}

#[allow(clippy::question_mark)] // Keep the extracted result branches explicit.
pub(super) fn check_add(
    trace: Trace<'_>,
    join: OrderedJoin,
    left: Envelope,
    right: Envelope,
    fuel: usize,
) -> Result<usize, Fault> {
    let fuel = match admit(trace, join, fuel) {
        Ok(fuel) => fuel,
        Err(fault) => return Err(fault),
    };
    let mut left_index = 0;
    let mut right_index = 0;
    let mut seen_branches = 0;
    let mut i = 0;
    loop {
        if i >= join.cells.len {
            break Err(Fault::Coverage);
        }
        let left_cell = cover_cell(trace, left, left_index);
        let right_cell = cover_cell(trace, right, right_index);
        let Some(cut) = next_cut(left_cell.upper, right_cell.upper) else {
            break Err(Fault::Arithmetic);
        };
        let cell = cover_cell(trace, Envelope::Ordered(join), i);
        if !same_cut(cell.upper, cut.endpoint()) {
            break Err(Fault::Coverage);
        }
        if cell.winner >= join.branches.len || cell.winner > seen_branches {
            break Err(Fault::Shape);
        }
        let sum = branch(trace, Envelope::Ordered(join), cell.winner);
        if !sum.valid() {
            break Err(Fault::Algebra);
        }
        if let Err(fault) = require(
            sum_matches(
                branch(trace, left, left_cell.winner),
                branch(trace, right, right_cell.winner),
                sum,
            ),
            Fault::Algebra,
        ) {
            break Err(fault);
        }
        if cell.winner == seen_branches {
            seen_branches += 1;
        }
        i += 1;
        // Verified inputs have a finite upper endpoint exactly when another cell follows.
        match cut {
            Cut::Left(_) => left_index += 1,
            Cut::Right(_) => right_index += 1,
            Cut::Both(_) => {
                left_index += 1;
                right_index += 1;
            }
            Cut::Tail => {
                if i != join.cells.len {
                    break Err(Fault::Coverage);
                }
                if seen_branches != join.branches.len {
                    break Err(Fault::Shape);
                }
                break Ok(fuel);
            }
        }
    }
}

//! Ordered closed-interval exclusions. An ambiguous left child blocks its right.

use super::fixed::{Capacity, Enclosure, add3, checked, maximum};
use super::kernel;
use super::{
    First, GeometryRefusal, Limits, MAX_DEPTH, MAX_NODES, Meter, Outcome, Query, Receipt,
    Statistics, UnresolvedReason, Work,
};

#[derive(Clone, Copy, Debug)]
struct Node {
    interval: Enclosure,
    depth: u8,
    // Height bounds, endpoint signs, or inherited existence after the COMPLETE
    // left sibling has been excluded. Callers cannot construct this evidence.
    existence: bool,
}

#[cfg(test)]
pub(super) const STACK_BYTES: usize = std::mem::size_of::<Node>() * (MAX_DEPTH as usize + 1);

const EMPTY: Node = Node {
    interval: Enclosure::ZERO,
    depth: 0,
    existence: false,
};

struct Initial {
    miss: bool,
    node: Node,
}

fn initial(query: &Query) -> Result<Initial, Capacity> {
    let ray = query.ray;
    let height = query.graph.height;
    let last_height = ray.origin[2].add(ray.direction[2].mul(Enclosure::point(ray.cutoff))?)?;
    let vertical_lower = ray.origin[2].lower.min(last_height.lower);
    if vertical_lower > height {
        return Ok(Initial {
            miss: true,
            node: EMPTY,
        });
    }
    let down = ray.direction[2].neg()?;
    if down.lower <= 0 {
        return Err(Capacity);
    }
    let lower_numerator = checked(ray.origin[2].lower.checked_sub(height))?;
    let upper_numerator = checked(ray.origin[2].upper.checked_add(height))?;
    let lower = Enclosure::point(lower_numerator)
        .div_positive(Enclosure::point(down.upper))?
        .lower;
    let upper = Enclosure::point(upper_numerator)
        .div_positive(Enclosure::point(down.lower))?
        .upper;
    let interval = Enclosure {
        lower: maximum(lower, 0).min(ray.cutoff),
        upper: upper.min(ray.cutoff),
    };
    if interval.lower > interval.upper {
        return Err(Capacity);
    }
    Ok(Initial {
        miss: false,
        node: Node {
            interval,
            depth: 0,
            existence: upper <= ray.cutoff,
        },
    })
}

fn unresolved(reason: UnresolvedReason, prefix: i128, existence: Option<Enclosure>) -> Outcome {
    Outcome::Unresolved {
        reason,
        excluded_before_q48: prefix,
        existence,
    }
}

pub(super) fn check<'q>(query: &'q Query, limits: Limits, work: &mut Work<'_>) -> Receipt<'q> {
    let before = work.meter.statistics;
    let outcome = run(query, limits, work);
    let after = work.meter.statistics;
    Receipt {
        query,
        outcome,
        statistics: Statistics {
            batches: after.batches - before.batches,
            nodes: after.nodes - before.nodes,
            point_bundles: after.point_bundles - before.point_bundles,
            phase_calls: after.phase_calls - before.phase_calls,
        },
    }
}

struct Search {
    current: Node,
    prefix: i128,
    existence: Option<Enclosure>,
    // One pending right sibling for each depth. A sibling can inherit existence
    // only because reaching it means its complete left subtree was excluded.
    stack: [Node; MAX_DEPTH as usize + 1],
    pending: usize,
    inspected: u16,
}

fn run(query: &Query, limits: Limits, work: &mut Work<'_>) -> Outcome {
    if let Err(reason) = work.charge() {
        return unresolved(UnresolvedReason::Refused(reason), 0, None);
    }
    let start = match initial(query) {
        Ok(start) => start,
        Err(_) => {
            return unresolved(
                UnresolvedReason::Refused(GeometryRefusal::Capacity),
                0,
                None,
            );
        }
    };
    if start.miss {
        return Outcome::Miss;
    }
    let rates = match kernel::rates(&query.graph, &query.ray) {
        Ok(rates) => rates,
        Err(_) => {
            return unresolved(
                UnresolvedReason::Refused(GeometryRefusal::Capacity),
                0,
                None,
            );
        }
    };
    let mut search = Search {
        current: start.node,
        prefix: start.node.interval.lower,
        existence: if start.node.existence {
            Some(start.node.interval)
        } else {
            None
        },
        stack: [EMPTY; MAX_DEPTH as usize + 1],
        pending: 0,
        inspected: 0,
    };
    let mut outcome = None;
    // Fixed128 possible nodes plus the final exhaustion transition. The
    // remaining iterations after a result are bounded no-ops. No recursive
    // search, fallible loop return, allocation, or input-sized work occurs.
    for _ in 0..=MAX_NODES {
        if outcome.is_none() {
            let cancelled = work.observe();
            outcome = match advance(
                query,
                limits,
                rates,
                &mut search,
                &mut work.meter,
                cancelled,
            ) {
                Ok(outcome) => outcome,
                Err(reason) => Some(unresolved(
                    UnresolvedReason::Refused(reason),
                    search.prefix,
                    search.existence,
                )),
            };
        }
    }
    match outcome {
        Some(outcome) => outcome,
        None => unresolved(
            UnresolvedReason::Refused(GeometryRefusal::Capacity),
            search.prefix,
            search.existence,
        ),
    }
}

fn advance(
    query: &Query,
    limits: Limits,
    rates: kernel::Rates,
    search: &mut Search,
    work: &mut Meter,
    cancelled: bool,
) -> Result<Option<Outcome>, GeometryRefusal> {
    if search.inspected >= limits.nodes {
        return Ok(Some(unresolved(
            UnresolvedReason::Nodes,
            search.prefix,
            search.existence,
        )));
    }
    work.node(cancelled)?;
    search.inspected += 1;
    let mut current = search.current;
    let middle = current.interval.midpoint()?;
    let point = kernel::point(&query.graph, &query.ray, middle, work)?;
    let radius = maximum(
        middle - current.interval.lower,
        current.interval.upper - middle,
    );
    let (range, derivative, gradient) = kernel::over_interval(point, radius, rates)?;
    if range.lower > 0 || range.upper < 0 {
        if current.existence {
            return Err(GeometryRefusal::Capacity);
        }
        search.prefix = current.interval.upper;
        if search.pending == 0 {
            return Ok(Some(Outcome::Miss));
        }
        search.pending -= 1;
        search.current = search.stack[search.pending];
        if search.current.interval.lower != search.prefix {
            return Err(GeometryRefusal::Capacity);
        }
        return Ok(None);
    }
    if !current.existence {
        let first = kernel::point(&query.graph, &query.ray, current.interval.lower, work)?;
        let last = kernel::point(&query.graph, &query.ray, current.interval.upper, work)?;
        let first_zero = first.clearance.lower == 0 && first.clearance.upper == 0;
        let last_zero = last.clearance.lower == 0 && last.clearance.upper == 0;
        let middle_zero = point.clearance.lower == 0 && point.clearance.upper == 0;
        let crossed = (first.clearance.lower > 0 && last.clearance.upper <= 0)
            || (first.clearance.upper < 0 && last.clearance.lower >= 0);
        current.existence = first_zero || last_zero || middle_zero || crossed;
    }
    if current.existence {
        search.existence = Some(current.interval);
    }
    let (first, width) = qualify(query, current, gradient)?;
    if let Some(first) = first {
        return Ok(Some(Outcome::First(first)));
    }
    refine(
        query,
        limits,
        current,
        (middle, width),
        point,
        derivative,
        search,
    )
}

fn qualify(
    query: &Query,
    current: Node,
    gradient: [Enclosure; 2],
) -> Result<(Option<First>, i128), Capacity> {
    let width = current.interval.width()?;
    let first_width = gradient[0].width()?;
    let second_width = gradient[1].width()?;
    let gradient_chord = checked(first_width.checked_add(second_width))?;
    let gradient_good = gradient_chord <= query.requirements.normal;
    if current.existence && width <= query.requirements.parameter && gradient_good {
        let normal = kernel::normals(gradient)?;
        let normal_chord = add3(normal[0].width()?, normal[1].width()?, normal[2].width()?)?;
        if normal_chord <= query.requirements.normal {
            return Ok((
                Some(First {
                    parameter: current.interval,
                    normal,
                    normal_chord,
                }),
                width,
            ));
        }
    }
    Ok((None, width))
}

fn refine(
    query: &Query,
    limits: Limits,
    mut current: Node,
    parameters: (i128, i128),
    point: kernel::Point,
    derivative: Enclosure,
    search: &mut Search,
) -> Result<Option<Outcome>, GeometryRefusal> {
    let (middle, width) = parameters;
    if current.depth >= limits.depth {
        let reason = if current.existence && width <= query.requirements.parameter {
            UnresolvedReason::NormalQuality
        } else {
            UnresolvedReason::Depth
        };
        return Ok(Some(unresolved(reason, search.prefix, search.existence)));
    }
    if middle == current.interval.lower || middle == current.interval.upper {
        return Ok(Some(unresolved(
            UnresolvedReason::Precision,
            search.prefix,
            search.existence,
        )));
    }
    if current.existence && derivative.upper < 0 {
        if point.clearance.lower > 0 {
            // Strict decrease and positive midpoint exclude the complete left
            // closed half. The existing root must remain in the right half.
            search.prefix = middle;
            current.interval.lower = middle;
            current.depth += 1;
            search.current = current;
            return Ok(None);
        }
        if point.clearance.upper <= 0 {
            // Existing root + strict decrease retain a root at/before midpoint.
            current.interval.upper = middle;
            current.depth += 1;
            search.current = current;
            return Ok(None);
        }
    }
    if search.pending >= search.stack.len() {
        return Err(GeometryRefusal::Capacity);
    }
    search.stack[search.pending] = Node {
        interval: Enclosure {
            lower: middle,
            upper: current.interval.upper,
        },
        depth: current.depth + 1,
        existence: current.existence,
    };
    search.pending += 1;
    search.current = Node {
        interval: Enclosure {
            lower: current.interval.lower,
            upper: middle,
        },
        depth: current.depth + 1,
        existence: false,
    };
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::free_surface::geometry::{Graph, GraphWords, RayWords, Requirements};

    #[test]
    fn arbitrary_node_cancellation_observations_stop_before_bounded_work() {
        let graph = Graph::from_words(
            GraphWords {
                height: [[0.06_f64.to_bits(), 0], [0; 2], [0; 2]],
                k0: (std::f64::consts::TAU / 32.0).to_bits(),
            },
            &mut Work::new(1),
        )
        .unwrap();
        let query = Query::new(
            graph,
            RayWords {
                origin: [0.0, 0.0, 2.0].map(f64::to_bits),
                direction: [0.2, 0.1, -0.05].map(f64::to_bits),
                cutoff: 512.0_f64.to_bits(),
            },
            Requirements::from_bits(0.001_f64.to_bits(), 0.001_f64.to_bits()).unwrap(),
            &mut Work::new(1),
        )
        .unwrap();
        for stop in 0..20 {
            let start = initial(&query).unwrap();
            assert!(!start.miss);
            let mut search = Search {
                current: start.node,
                prefix: start.node.interval.lower,
                existence: Some(start.node.interval),
                stack: [EMPTY; MAX_DEPTH as usize + 1],
                pending: 0,
                inspected: 0,
            };
            assert!(start.node.existence);
            let rates = kernel::rates(&query.graph, &query.ray).unwrap();
            let mut meter = Meter::new(1_000);
            for position in 0..=stop {
                let before = meter.statistics;
                let prefix = search.prefix;
                let inspected = search.inspected;
                let result = advance(
                    &query,
                    Limits::default(),
                    rates,
                    &mut search,
                    &mut meter,
                    position == stop,
                );
                let after = meter.statistics;
                assert!(after.batches - before.batches <= 4);
                assert!(after.point_bundles - before.point_bundles <= 3);
                assert!(after.phase_calls - before.phase_calls <= 9);
                if position == stop {
                    assert!(matches!(result, Err(GeometryRefusal::Cancelled)));
                    assert_eq!(before, after);
                    assert_eq!(search.prefix, prefix);
                    assert_eq!(search.inspected, inspected);
                } else if result.unwrap().is_some() {
                    // A completed earlier transition issued its result before
                    // this later observation. Cancellation does not revoke it.
                    break;
                }
            }
        }
    }
}

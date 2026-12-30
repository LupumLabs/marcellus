//! Preorder replay for the seven-variable terminal decision through cost 220.

/// Inclusive integer threshold supported by the common search domain.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CostCap {
    units: i128,
}

const fn cost_cap(units: u8) -> Option<CostCap> {
    if units == 0 || units > 220 {
        None
    } else {
        Some(CostCap {
            units: units as i128,
        })
    }
}

impl CostCap {
    /// Accept exactly 1 through 220.
    pub const fn new(units: u8) -> Option<Self> {
        cost_cap(units)
    }

    /// Objective bound in whole units.
    pub const fn value(self) -> i128 {
        self.units
    }
}

#[derive(Clone, Copy)]
struct Rules {
    cap: i128,
    coupled: bool,
}

/// Closed interval in units of 1/10,000. Singleton faces are admissible.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Span {
    /// Inclusive lower endpoint.
    pub lo: i16,
    /// Inclusive upper endpoint.
    pub hi: i16,
}

/// A requested domain in frequency-scaled coordinates, in units of 1/10,000.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cell {
    /// Left rotation.
    pub a: Span,
    /// Right rotation.
    pub b: Span,
    /// Frequency ratio.
    pub rho: Span,
    /// Scaled storage entry 12.
    pub x: Span,
    /// Scaled storage entry 13.
    pub z: Span,
    /// Scaled storage entry 24, of either sign.
    pub v: Span,
    /// Scaled storage entry 34.
    pub t: Span,
}

/// Coordinate to subdivide.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Axis {
    /// Left rotation.
    A,
    /// Right rotation.
    B,
    /// Frequency ratio.
    Ratio,
    /// Storage entry 12.
    X,
    /// Storage entry 13.
    Z,
    /// Storage entry 24.
    V,
    /// Storage entry 34.
    T,
}

/// Frequency multiplier at which to evaluate a block.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Endpoint {
    /// Multiplier one.
    Lower,
    /// Multiplier rho.
    Upper,
}

/// One instruction in a preorder exclusion tree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Node {
    /// Strictly interior cut followed by the lower and then the upper subtree.
    Split(Axis, i16),
    /// Check the two diagonal signs and determinant of block 14.
    Block14(Endpoint),
    /// Check the two diagonal signs and determinant of block 23.
    Block23(Endpoint),
    /// Test the transverse cost lower bound, including the ratio weights.
    Budget,
    /// Fixed dual on the archived square, through ratio 1.03 and cost 201.
    Dual,
    /// An unresolved region. It can never discharge a proof obligation.
    Open,
}

/// A refusal gives no evidence of feasibility. Node offsets are zero-based.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoverError {
    /// Reversed interval or ratio outside [1, 1.4].
    InvalidRoot,
    /// More than 1,048,575 instructions.
    NodeLimit,
    /// More than 48 nested cuts.
    DepthLimit(usize),
    /// A subtree is missing at the indicated offset.
    Missing(usize),
    /// A cut failed to shrink both children.
    InvalidCut(usize),
    /// An open leaf or a test without a strict exclusion.
    Inconclusive(usize),
    /// First unused instruction following the complete root.
    Trailing(usize),
}

// In units of 5 D⁴, each unpenalized entry has magnitude below
// 1.1 * (4 * 1.4 * (3.28² + 3.28) + 1.4). The penalty adds at most
// 1.68 * 3.28². Thus the determinant difference fits signed i128.
// A negative diagonal ceiling exits before multiplication.
#[derive(Clone, Copy)]
struct Interval {
    lo: i128,
    hi: i128,
}

fn point(n: i128) -> Interval {
    Interval { lo: n, hi: n }
}

fn wide(s: Span) -> Interval {
    Interval {
        lo: s.lo as i128,
        hi: s.hi as i128,
    }
}

fn min(x: i128, y: i128) -> i128 {
    if x < y { x } else { y }
}

fn max(x: i128, y: i128) -> i128 {
    if x > y { x } else { y }
}

fn add(x: Interval, y: Interval) -> Interval {
    Interval {
        lo: x.lo + y.lo,
        hi: x.hi + y.hi,
    }
}

fn sub(x: Interval, y: Interval) -> Interval {
    Interval {
        lo: x.lo - y.hi,
        hi: x.hi - y.lo,
    }
}

fn mul(x: Interval, y: Interval) -> Interval {
    let ll = x.lo * y.lo;
    let lh = x.lo * y.hi;
    let hl = x.hi * y.lo;
    let hh = x.hi * y.hi;
    Interval {
        lo: min(min(ll, lh), min(hl, hh)),
        hi: max(max(ll, lh), max(hl, hh)),
    }
}

fn scale(n: i128, x: Interval) -> Interval {
    mul(point(n), x)
}

// Clear entries by C D⁴ / 40, D = 10,000. This cancels C in the
// penalty 120 rho (7 - 5 rho) / C without rounding or division.
fn penalty(rho: Interval) -> Interval {
    scale(3, mul(rho, sub(point(70_000), scale(5, rho))))
}

fn multiplier(endpoint: Endpoint, rho: Interval) -> Interval {
    match endpoint {
        Endpoint::Lower => point(10_000),
        Endpoint::Upper => rho,
    }
}

#[derive(Clone, Copy)]
struct Block {
    top: Interval,
    bottom: Interval,
    cross: Interval,
}

fn negative_minor(block: Block) -> bool {
    if block.top.hi < 0 || block.bottom.hi < 0 {
        return true;
    }
    sub(mul(block.top, block.bottom), mul(block.cross, block.cross)).hi < 0
}

fn limit(entry: Interval, sum: Interval) -> Interval {
    Interval {
        lo: max(0, entry.lo),
        hi: min(entry.hi, sum.hi),
    }
}

// Adding corresponding diagonals cancels both rotations. A feasible
// companion has nonnegative diagonals, so each sum bounds either entry.
fn excluded(c: Cell, rules: Rules, r: Interval, g: Interval, block: Block) -> bool {
    if !rules.coupled {
        return negative_minor(block);
    }
    let z = wide(c.z);
    let v = wide(c.v);
    let t = wide(c.t);
    let rz = scale(10_000_000 * rules.cap, mul(r, z));
    let top = sub(
        sub(rz, point(500_000_000_000_000 * rules.cap)),
        mul(g, add(mul(z, z), mul(v, v))),
    );
    let bottom = sub(
        sub(point(700_000_000_000_000 * rules.cap), rz),
        scale(2, mul(g, mul(t, t))),
    );
    let top = limit(block.top, top);
    let bottom = limit(block.bottom, bottom);
    // An empty range leaves no feasible diagonal.
    if top.hi < top.lo || bottom.hi < bottom.lo {
        return true;
    }
    negative_minor(Block {
        top,
        bottom,
        cross: block.cross,
    })
}

fn block14(c: Cell, endpoint: Endpoint, rules: Rules) -> bool {
    let a = wide(c.a);
    let b = wide(c.b);
    let x = wide(c.x);
    let z = wide(c.z);
    let v = wide(c.v);
    let t = wide(c.t);
    let rho = wide(c.rho);
    let r = multiplier(endpoint, rho);
    let g = penalty(rho);
    let top = sub(
        scale(1000 * rules.cap, mul(r, sub(scale(10_000, z), mul(a, x)))),
        point(250_000_000_000_000 * rules.cap),
    );
    let bottom = add(
        scale(1000 * rules.cap, mul(r, mul(b, t))),
        point(350_000_000_000_000 * rules.cap),
    );
    let cross = scale(
        500 * rules.cap,
        mul(r, add(sub(mul(b, z), mul(a, v)), scale(10_000, t))),
    );
    excluded(
        c,
        rules,
        r,
        g,
        Block {
            top: sub(top, mul(g, mul(z, z))),
            bottom: sub(bottom, mul(g, mul(t, t))),
            cross: sub(cross, mul(g, mul(z, t))),
        },
    )
}

fn block23(c: Cell, endpoint: Endpoint, rules: Rules) -> bool {
    let a = wide(c.a);
    let b = wide(c.b);
    let x = wide(c.x);
    let z = wide(c.z);
    let v = wide(c.v);
    let t = wide(c.t);
    let rho = wide(c.rho);
    let r = multiplier(endpoint, rho);
    let g = penalty(rho);
    let top = sub(
        scale(1000 * rules.cap, mul(r, mul(a, x))),
        point(250_000_000_000_000 * rules.cap),
    );
    let bottom = sub(
        point(350_000_000_000_000 * rules.cap),
        scale(1000 * rules.cap, mul(r, add(scale(10_000, z), mul(b, t)))),
    );
    let cross = scale(
        500 * rules.cap,
        mul(r, sub(sub(mul(a, z), mul(b, v)), scale(10_000, x))),
    );
    excluded(
        c,
        rules,
        r,
        g,
        Block {
            top: sub(top, mul(g, mul(v, v))),
            bottom: sub(bottom, mul(g, mul(t, t))),
            cross: sub(cross, mul(g, mul(v, t))),
        },
    )
}

// 3 rho (rho (Z² + V²) + 2 T²) > C / 100, cleared by D⁴.
fn budget(c: Cell, cap: i128) -> bool {
    let r = wide(c.rho);
    let z = wide(c.z);
    let v = wide(c.v);
    let t = wide(c.t);
    let transverse = mul(r, add(mul(z, z), mul(v, v)));
    let cost = scale(3, mul(r, add(transverse, scale(20_000, mul(t, t)))));
    cost.lo > 100_000_000_000_000 * cap
}

fn dual(c: Cell, cap: i128) -> bool {
    cap <= 201
        && c.a.lo >= 7400
        && c.a.hi <= 7600
        && c.b.lo >= 7400
        && c.b.hi <= 7600
        && c.rho.hi <= 10300
}

fn axis(c: Cell, at: Axis) -> Span {
    match at {
        Axis::A => c.a,
        Axis::B => c.b,
        Axis::Ratio => c.rho,
        Axis::X => c.x,
        Axis::Z => c.z,
        Axis::V => c.v,
        Axis::T => c.t,
    }
}

fn replace(c: Cell, at: Axis, s: Span) -> Cell {
    match at {
        Axis::A => Cell { a: s, ..c },
        Axis::B => Cell { b: s, ..c },
        Axis::Ratio => Cell { rho: s, ..c },
        Axis::X => Cell { x: s, ..c },
        Axis::Z => Cell { z: s, ..c },
        Axis::V => Cell { v: s, ..c },
        Axis::T => Cell { t: s, ..c },
    }
}

fn visit(
    c: Cell,
    nodes: &[Node],
    pos: usize,
    depth: u8,
    rules: Rules,
) -> Result<usize, CoverError> {
    if pos >= nodes.len() {
        return Err(CoverError::Missing(pos));
    }
    let next = pos + 1;
    let node = nodes[pos];
    let excluded = match node {
        Node::Split(at, cut) => {
            if depth == 0 {
                return Err(CoverError::DepthLimit(pos));
            }
            let s = axis(c, at);
            if cut <= s.lo || cut >= s.hi {
                return Err(CoverError::InvalidCut(pos));
            }
            let low = replace(c, at, Span { lo: s.lo, hi: cut });
            let high = replace(c, at, Span { lo: cut, hi: s.hi });
            let remaining = depth - 1;
            return match visit(low, nodes, next, remaining, rules) {
                Ok(index) => visit(high, nodes, index, remaining, rules),
                Err(error) => Err(error),
            };
        }
        Node::Block14(endpoint) => block14(c, endpoint, rules),
        Node::Block23(endpoint) => block23(c, endpoint, rules),
        Node::Budget => budget(c, rules.cap),
        Node::Dual => dual(c, rules.cap),
        Node::Open => false,
    };
    if excluded {
        Ok(next)
    } else {
        Err(CoverError::Inconclusive(pos))
    }
}

fn ordered(c: Cell) -> bool {
    c.a.lo <= c.a.hi
        && c.b.lo <= c.b.hi
        && c.rho.lo <= c.rho.hi
        && c.x.lo <= c.x.hi
        && c.z.lo <= c.z.hi
        && c.v.lo <= c.v.hi
        && c.t.lo <= c.t.hi
}

fn check(root: Cell, nodes: &[Node], rules: Rules) -> Result<(), CoverError> {
    if root.rho.lo < 10_000 || root.rho.hi > 14_000 || !ordered(root) {
        return Err(CoverError::InvalidRoot);
    }
    if nodes.len() > 1_048_575 {
        return Err(CoverError::NodeLimit);
    }
    match visit(root, nodes, 0, 48, rules) {
        Ok(end) => {
            if end == nodes.len() {
                Ok(())
            } else {
                Err(CoverError::Trailing(end))
            }
        }
        Err(error) => Err(error),
    }
}

/// Exclude terminal and strict points of cost at most 200 in `root`.
/// Bounds refer to the actual rotations and frequency-scaled storage entries.
/// The ratio interval must lie in [1, 1.4]. Both children include the cut.
/// The verifier uses no heap space and stops at the first failed obligation.
pub fn verify_cell(root: Cell, nodes: &[Node]) -> Result<(), CoverError> {
    check(
        root,
        nodes,
        Rules {
            cap: 200,
            coupled: false,
        },
    )
}

/// Conservative grid enclosure of the sign-folded cost-200 search box.
pub const SEARCH: Cell = Cell {
    a: Span {
        lo: 2777,
        hi: 20000,
    },
    b: Span {
        lo: 3000,
        hi: 20000,
    },
    rho: Span {
        lo: 10000,
        hi: 14000,
    },
    x: Span { lo: 1250, hi: 9000 },
    z: Span { lo: 5000, hi: 7000 },
    v: Span {
        lo: -4375,
        hi: 4375,
    },
    t: Span {
        lo: -5000,
        hi: -750,
    },
};

/// Replay the original cost-200 obligations over the fixed root.
pub fn verify_global(nodes: &[Node]) -> Result<(), CoverError> {
    verify_cell(SEARCH, nodes)
}

/// Common sign-folded enclosure for every supported cap.
pub const CAP_SEARCH: Cell = Cell {
    a: Span {
        lo: 2500,
        hi: 22500,
    },
    b: Span {
        lo: 3000,
        hi: 22500,
    },
    rho: Span {
        lo: 10000,
        hi: 14000,
    },
    x: Span {
        lo: 1000,
        hi: 10000,
    },
    z: Span { lo: 5000, hi: 7000 },
    v: Span {
        lo: -5000,
        hi: 5000,
    },
    t: Span {
        lo: -5000,
        hi: -600,
    },
};

/// Exclude costs up to and including `cap` on `root`. Block tests also use
/// diagonal bounds from the other block at the same endpoint.
pub fn verify_cell_at(cap: CostCap, root: Cell, nodes: &[Node]) -> Result<(), CoverError> {
    check(
        root,
        nodes,
        Rules {
            cap: cap.units,
            coupled: true,
        },
    )
}

/// Replay the coupled tests on the full sign-folded domain for `cap`.
pub fn verify_global_at(cap: CostCap, nodes: &[Node]) -> Result<(), CoverError> {
    verify_cell_at(cap, CAP_SEARCH, nodes)
}

//! A mixed roll at the linear peak. In the translated sine basis
//! B_z = −2(A e^(−s) sin y + B e^(−4s) sin 2y), g = 2 sin(y+z).
//! A in [1.65,1.95], B in [−0.68,−0.38]. The same two trial paths
//! are used at all four vertices. Affine transport makes the density
//! convex. Subtract the tangent to the launch penalty at the center.
//! The proposed nodes are disposable. Only the full-cell inequalities
//! for their interpolants enter the price in Galerkin.Band.Grid.bound.

#[path = "galerkin/interval.rs"]
mod interval;
pub(super) mod modulus;
pub(super) mod neighborhood;
use super::{FINE, Margin};
use interval::{Interval as I, SCALE};
use navier_arith::hom_poly::HomStatus;

const RADIUS: usize = 6;
const JUMP: usize = 2;
const CENTER: usize = RADIUS + JUMP;
const LEN: usize = 2 * CENTER + 1;
type Field = [I; LEN];

#[derive(Clone, Copy)]
struct Roll {
    first: I,
    second: I,
}

const ANCHOR: Roll = Roll {
    first: I::point(180_000_000_000_000),
    second: I::point(-53_000_000_000_000),
};
const HALF_WIDTH: I = I::point(15_000_000_000_000);
const BETA: I = I::point(19_200_000_000_000);

fn damping(i: usize) -> I {
    I::integer(i.abs_diff(CENTER).pow(2) as i64)
}

fn sum(f: impl Fn(usize) -> I) -> I {
    (0..LEN).map(f).fold(I::ZERO, |x, y| x + y)
}

#[derive(Clone, Copy)]
struct Coefficients {
    first: I,
    second: I,
    source: I,
}

impl Coefficients {
    fn new(roll: Roll, reverse: I, forward: I) -> Self {
        let heat = forward.decay();
        Self {
            first: roll.first * heat,
            second: roll.second * heat.square().square(),
            source: I::integer(3) * reverse.decay(),
        }
    }

    fn transport(self, x: &Field, i: usize) -> I {
        let jump = |n| {
            let right = x.get(i + n).copied().unwrap_or(I::ZERO);
            let left = i.checked_sub(n).map_or(I::ZERO, |j| x[j]);
            right - left
        };
        self.first * jump(1) + self.second * jump(2)
    }

    fn source(self, i: usize) -> I {
        if i == CENTER { self.source } else { I::ZERO }
    }
}

fn step(x: &Field, dt: I, rhs: impl Fn(usize) -> I) -> Field {
    std::array::from_fn(|i| {
        if i.abs_diff(CENTER) <= RADIUS {
            (x[i] + dt * rhs(i)).midpoint()
        } else {
            I::ZERO
        }
    })
}

struct Cell {
    width: I,
    reverse: I,
    flow: Coefficients,
}

impl Cell {
    fn density(&self, x0: &Field, x1: &Field, p0: &Field, p1: &Field) -> I {
        let x: Field = std::array::from_fn(|i| x0[i].hull(x1[i]));
        let p: Field = std::array::from_fn(|i| p0[i].hull(p1[i]));
        // Both signs of vertical frequency are present. The guard rows
        // carry defects even though both trials vanish identically there.
        let two = I::integer(2);
        sum(|i| {
            let r = (x1[i] - x0[i]) / self.width + damping(i) * x[i] - self.flow.transport(&x, i);
            let s = (p1[i] - p0[i]) / self.width - damping(i) * p[i] - self.flow.transport(&p, i)
                + self.flow.source(i);
            two * (self.flow.source(i) * x[i] - p[i] * r)
                + (r - two * self.reverse * s).square() / two
        })
    }
}

fn vertices() -> [Roll; 4] {
    std::array::from_fn(|i| {
        let offset = |bit| {
            if i & bit == 0 {
                I::ZERO - HALF_WIDTH
            } else {
                HALF_WIDTH
            }
        };
        Roll {
            first: ANCHOR.first + offset(1),
            second: ANCHOR.second + offset(2),
        }
    })
}

// Propose each node only once. The four density evaluations must use
// identical piecewise linear paths, including their terminal mismatch.
fn corners(cells: usize) -> [i64; 4] {
    assert_eq!(u64::try_from(SCALE).unwrap(), FINE.scale);
    let [lo, hi] = FINE.time.map(|t| I::point(t.try_into().unwrap()));
    let horizon = lo.hull(hi);
    let count = I::integer(cells.try_into().unwrap());
    let width = horizon / count;
    let at = |i: usize| horizon * I::integer(i.try_into().unwrap()) / count;
    let coefficients = |i: usize| Coefficients::new(ANCHOR, at(i), at(cells - i));
    let mut x = vec![[I::ZERO; LEN]; cells + 1];
    x[0][CENTER + 1] = I::ONE;
    for i in 0..cells {
        let flow = coefficients(i);
        let q = &x[i];
        x[i + 1] = step(q, width, |j| flow.transport(q, j) - damping(j) * q[j]);
    }
    let a = coefficients(cells);
    let c = horizon.decay().square() / (I::integer(8) * BETA);
    let two = I::integer(2);
    let last = x[cells];
    let target = |j: usize| a.source(j) + two * c * last[j];
    let mut p: Field = std::array::from_fn(|j| target(j).midpoint());
    let endpoint = sum(|j| {
        two * (a.source(j) * last[j]
            + c * last[j].square()
            + two * horizon * (target(j) - p[j]).square())
    });
    let corners = vertices();
    let mut totals = [endpoint; 4];
    for i in (0..cells).rev() {
        let end = coefficients(i + 1);
        let prev = step(&p, width, |j| {
            end.source(j) - damping(j) * p[j] - end.transport(&p, j)
        });
        let reverse = at(i).hull(at(i + 1));
        let forward = at(cells - i - 1).hull(at(cells - i));
        for (total, corner) in totals.iter_mut().zip(corners) {
            let cell = Cell {
                width,
                reverse,
                flow: Coefficients::new(corner, reverse, forward),
            };
            *total = *total + width * cell.density(&x[i], &x[i + 1], &prev, &p);
        }
        p = prev;
    }
    std::array::from_fn(|i| {
        let corner = corners[i];
        let tangent = two * (ANCHOR.first * corner.first + ANCHOR.second * corner.second)
            - ANCHOR.first.square()
            - ANCHOR.second.square();
        (totals[i] - BETA * tangent).upper()
    })
}

fn margin(ticks: i64, units: u128) -> Margin {
    Margin {
        num: ticks.try_into().unwrap(),
        den: SCALE.try_into().unwrap(),
        units,
        scale: 100,
    }
}

pub(super) fn margins() -> [Margin; 4] {
    corners(1024).map(|ticks| margin(ticks, 167))
}

#[test]
fn mixed_roll_box_earns_a_strict_intercept() {
    let rows = margins();
    let upper = rows.map(|row| row.num);
    assert_eq!(
        upper,
        [
            166_681_050_867_313,
            163_595_492_215_849,
            166_913_262_258_821,
            162_450_782_662_985,
        ]
    );
    for row in rows {
        assert_eq!(row.check(), HomStatus::Ok);
    }
    let worst = rows.into_iter().max_by_key(|m| m.num).unwrap();
    assert_ne!(
        Margin {
            units: 166,
            ..worst
        }
        .check(),
        HomStatus::Ok
    );
}

#[test]
fn coarse_enclosures_cannot_certify_the_box() {
    assert!(
        corners(64)
            .iter()
            .any(|&value| margin(value, 168).check() != HomStatus::Ok)
    );
}

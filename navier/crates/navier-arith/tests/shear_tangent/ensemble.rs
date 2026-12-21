//! Independent integer construction of a nonphysical moment path.
//! The two signed atoms share a sine pair and a cosine magnitude.
//! Their cosine direction switches at half time.
use super::{HomStatus, Margin};

const SCALE: i128 = 10_000_000_000_000_000;
const TIMES: [i128; 2] = [64_829_497_290, 64_829_497_291];
const CLOCK: i128 = 200_000_000_000;
const TERMS: usize = 20;
type State = [i128; 3];

#[derive(Clone, Copy)]
enum Direction {
    Before,
    After,
}

impl Direction {
    fn pair(self) -> (i128, i128) {
        match self {
            Self::Before => (-60, 25),
            Self::After => (-39, 52),
        }
    }

    // Multiply the vector field by 5·65². Only the constant term
    // sees the source. Keep the signed mean coupling skew.
    fn rate(self, [s, r, a]: State, constant: bool) -> State {
        let (c, d) = self.pair();
        let source = if constant { 6 * SCALE } else { 0 };
        [
            DEN * (source - s) + 18 * 65 * c * a,
            -2 * DEN * r + 18 * 65 * d * a,
            -5 * (c * c + 2 * d * d) * a - 18 * 65 * (c * s + d * r),
        ]
    }
}

const DEN: i128 = 5 * 65 * 65;

struct Trial {
    direction: Direction,
    terms: [State; TERMS],
}

impl Trial {
    fn propose(direction: Direction, launch: State) -> Self {
        let mut terms = [[0; 3]; TERMS];
        terms[0] = launch;
        for i in 1..TERMS {
            let rhs = direction.rate(terms[i - 1], i == 1);
            let divisor = 2 * CLOCK * DEN * i as i128;
            terms[i] = rhs.map(|x| {
                let n = x * (TIMES[0] + TIMES[1]);
                n.signum() * ((n.abs() + divisor / 2) / divisor)
            });
        }
        Self { direction, terms }
    }

    fn end(&self) -> State {
        std::array::from_fn(|i| self.terms.iter().map(|p| p[i]).sum())
    }

    fn charges(&self) -> [Margin; 3] {
        let mut costs = [0_u128; 3];
        for (i, &x) in self.terms.iter().enumerate() {
            let f = self.direction.rate(x, i == 0);
            let next = self.terms.get(i + 1).copied().unwrap_or_default();
            for j in 0..3 {
                let z = (i + 1) as i128 * next[j] * DEN * CLOCK;
                let [a, b] = TIMES.map(|t| (z - t * f[j]).unsigned_abs());
                costs[j] += a.max(b);
            }
        }
        costs.map(|num| Margin {
            num,
            den: (DEN * CLOCK * SCALE) as u128,
            units: 2,
            scale: 10_000_000_000,
        })
    }
}

fn witness() -> [Trial; 2] {
    let launch = [693, 19, 17].map(|v| v * SCALE / 100);
    let early = Trial::propose(Direction::Before, launch);
    let late = Trial::propose(Direction::After, early.end());
    [early, late]
}

pub(super) fn compare_export<'a>(lines: &mut impl Iterator<Item = &'a str>) {
    for piece in witness() {
        let (c, d) = piece.direction.pair();
        assert_eq!(lines.next(), Some(format!("direction {c} {d}").as_str()));
        for [s, r, a] in piece.terms {
            assert_eq!(lines.next(), Some(format!("moments {s} {r} {a}").as_str()));
        }
        for Margin {
            num,
            den,
            units,
            scale,
        } in piece.charges()
        {
            let row = format!("moment.cost {num} {den} {units} {scale}");
            assert_eq!(lines.next(), Some(row.as_str()));
        }
    }
}

#[test]
fn residuals_reject_a_misplaced_direction_switch() {
    let mut slabs = witness();
    for slab in &slabs {
        let (c, d) = slab.direction.pair();
        assert_eq!(c * c + d * d, 65 * 65);
        for row in slab.charges() {
            assert_eq!(row.check(), HomStatus::Ok);
        }
    }
    slabs[0].direction = Direction::After;
    assert!(
        slabs[0]
            .charges()
            .iter()
            .all(|row| row.check() != HomStatus::Ok)
    );
}

#[test]
fn invisible_switch_changes_sensor_variance() {
    let [left, right] = witness();
    let middle = left.end();
    assert_eq!(middle, right.terms[0]);
    let a = middle[2];
    let (_, d) = left.direction.pair();
    let (_, e) = right.direction.pair();
    assert!(a * a * (e * e - d * d) > 11 * 65 * 65 * SCALE * SCALE);
}

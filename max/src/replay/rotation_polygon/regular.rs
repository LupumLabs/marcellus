use crate::replay::whitney::{
    PolygonInteger, PolygonLimits, PolygonRotationRow, PolygonWeight, PolygonWitness, PolygonWord,
    RotationResetPolygon,
};

use super::{registration, vertex};

type Point = [i128; 2];

const STEP_SCALE: i128 = 1 << 61;
pub(super) const GRID: u64 = 1 << 42;
const RADIUS: i128 = (GRID / 4) as i128;

fn round_step(value: i128) -> i128 {
    value.signum() * ((value.abs() + STEP_SCALE / 2) / STEP_SCALE)
}

pub(super) fn regular_points(count: usize, [cosine, sine]: Point) -> Vec<Point> {
    let mut points = Vec::with_capacity(count);
    points.push([RADIUS, 0]);
    let mut direction = [STEP_SCALE, 0];
    for _ in 1..count {
        let [x, y] = direction;
        direction = [
            round_step(x * cosine - y * sine),
            round_step(x * sine + y * cosine),
        ];
        // Leave eight grid units for rounding while keeping vertex zero at the exact anchor.
        points.push(direction.map(|component| round_step(component * (RADIUS - 8))));
    }
    points
}

fn cross([a, b]: Point, [c, d]: Point) -> i128 {
    a * d - b * c
}

fn weight_word(value: i128) -> PolygonWord {
    let mut value = u128::try_from(value).expect("fan weights must be nonnegative");
    let mut limbs = [0; 10];
    // Scale every numerator and its denominator by the same six-limb shift.
    for limb in &mut limbs[6..] {
        *limb = value as u32;
        value >>= 32;
    }
    PolygonWord { limbs }
}

fn rotation_row(points: &[Point], [x, y]: Point, precision: u8) -> PolygonRotationRow {
    let m = 1i128 << precision;
    let scale = 5 * m;
    let ray = |index: usize| [points[index][0] - RADIUS, points[index][1]];
    let target = [
        (m - 1) * (3 * x + 4 * y) - scale * RADIUS,
        (m - 1) * (-4 * x + 3 * y),
    ];

    // Search the counterclockwise fan at the anchor. Only the target ray is scaled by 5m.
    let mut lower = 1;
    let mut upper = points.len() - 1;
    while upper - lower > 1 {
        let mid = lower.midpoint(upper);
        if cross(ray(mid), target) >= 0 {
            lower = mid;
        } else {
            upper = mid;
        }
    }
    let denominator = scale * cross(ray(lower), ray(upper));
    assert!(denominator > 0, "fan triangle must be counterclockwise");
    let lower_weight = cross(target, ray(upper));
    let upper_weight = cross(ray(lower), target);
    let terms = [
        (0, denominator - lower_weight - upper_weight),
        (lower, lower_weight),
        (upper, upper_weight),
    ];
    PolygonRotationRow {
        denominator: weight_word(denominator),
        term_count: 3,
        terms: terms.map(|(vertex, weight)| PolygonWeight {
            vertex,
            numerator: PolygonInteger {
                negative: false,
                magnitude: weight_word(weight),
            },
        }),
    }
}

#[test]
fn replays_near_neutral_polygons_through_precision_32() {
    // Each seed gives the precision, count q and 2^61-scaled cosine and sine of 2π/q,
    // rounded to integers. The recurrence and all witness checks use integer arithmetic.
    let seeds = [
        (16, 61, [2_293_621_754_451_631_082, 237_089_077_449_563_724]),
        (24, 393, [2_305_548_319_399_445_278, 36_863_668_483_439_760]),
        (32, 2690, [2_305_836_719_154_693_877, 5_385_883_175_569_921]),
    ];
    for (precision, count, step) in seeds {
        let limits = PolygonLimits {
            max_precision: precision,
            max_vertices: count,
            coordinate_words: 4,
            weight_words: 10,
        };
        let checker = RotationResetPolygon::register(registration(precision), limits).unwrap();
        let points = regular_points(count, step);
        let vertices: Vec<_> = points
            .iter()
            .map(|&[x, y]| {
                let mut v = vertex(x.try_into().unwrap(), y.try_into().unwrap(), GRID);
                for word in [&mut v.x.magnitude, &mut v.y.magnitude, &mut v.denominator] {
                    word.limbs.copy_within(..2, 2);
                    word.limbs[..2].fill(0);
                }
                v
            })
            .collect();
        let rotation: Vec<_> = points
            .iter()
            .map(|&point| rotation_row(&points, point, precision))
            .collect();
        if precision == 32 {
            assert_ne!(vertices[0].denominator.limbs[3], 0);
            assert!(rotation.iter().any(|row| row.denominator.limbs[9] != 0));
        }
        let witness = PolygonWitness {
            precision,
            vertices: &vertices,
            rotation: &rotation,
        };
        assert_eq!(checker.verify(&witness), Ok(()), "b={precision}, q={count}");
    }
}

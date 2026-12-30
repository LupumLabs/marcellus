//! Exact controls from the Whitney fan and refusal certificates.

use std::num::NonZeroU64;

use crate::replay::curl::RationalValue;
use crate::replay::whitney::{PlanarWhitneySplit, PlanarWhitneyTriangle, PlanarWriteWitness};

pub const fn rational(numerator: i64, denominator: u64) -> RationalValue {
    RationalValue {
        numerator,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

pub const ZERO: RationalValue = rational(0, 1);
const ONE: RationalValue = rational(1, 1);
pub const IDENTITY: [RationalValue; 3] = [ONE, ZERO, ONE];

pub const fn triangle(vertices: [usize; 3], electric: [RationalValue; 3]) -> PlanarWhitneyTriangle {
    PlanarWhitneyTriangle {
        vertices,
        electric,
        magnetic: rational(1, 2),
    }
}

// In fan_exact.json, coarse vertex 6 and midpoint 5 are labelled here as 5
// and 6, respectively. Canonical edge row order and signs are unchanged.
// The split midpoint (1/2, 1/2) exercises exact half-tick assembly.
const FAN_VERTICES: [[i16; 2]; 6] = [[0, 0], [1, 0], [0, 1], [-1, 0], [0, -1], [-1, -1]];
pub const FAN_CELLS: [PlanarWhitneyTriangle; 5] = [
    triangle([0, 1, 2], IDENTITY),
    triangle([0, 2, 3], [rational(3, 1), rational(-2, 1), rational(3, 2)]),
    triangle([0, 3, 4], IDENTITY),
    triangle([0, 4, 1], [rational(3, 2), rational(-2, 1), rational(3, 1)]),
    triangle([3, 5, 4], IDENTITY),
];
pub const FAN: PlanarWhitneySplit<'static> = PlanarWhitneySplit {
    vertices: &FAN_VERTICES,
    cells: &FAN_CELLS,
    split_edge: [1, 2],
};

pub const FAN_COARSE_EDGES: [[usize; 2]; 10] = [
    [0, 1],
    [0, 2],
    [0, 3],
    [0, 4],
    [1, 2],
    [1, 4],
    [2, 3],
    [3, 4],
    [3, 5],
    [4, 5],
];
pub const FAN_FINE_EDGES: [[usize; 2]; 12] = [
    [0, 1],
    [0, 2],
    [0, 3],
    [0, 4],
    [0, 6],
    [1, 4],
    [1, 6],
    [2, 3],
    [2, 6],
    [3, 4],
    [3, 5],
    [4, 5],
];
pub const FAN_FINE_CELLS: [[usize; 3]; 6] = [
    [0, 1, 6],
    [0, 2, 3],
    [0, 3, 4],
    [0, 4, 1],
    [3, 5, 4],
    [0, 6, 2],
];

// Q from fan_exact.json and Q + L at radius one from the same report.
// The detail columns are (0, 6) and the sum of (1, 6) and (2, 6).
pub const FAN_PROJECTION: [[RationalValue; 2]; 10] = [
    [rational(4, 9), rational(2, 9)],
    [rational(4, 9), rational(2, 9)],
    [rational(-2, 9), rational(-1, 9)],
    [rational(-2, 9), rational(-1, 9)],
    [ZERO; 2],
    [rational(-2, 3), rational(-1, 3)],
    [rational(-2, 3), rational(-1, 3)],
    [ZERO; 2],
    [ZERO; 2],
    [ZERO; 2],
];
pub const FAN_CORRECTION: [[RationalValue; 2]; 10] = [
    [rational(4, 15), rational(2, 15)],
    [rational(4, 15), rational(2, 15)],
    [ZERO; 2],
    [ZERO; 2],
    [ZERO; 2],
    [rational(-4, 15), rational(-2, 15)],
    [rational(-4, 15), rational(-2, 15)],
    [ZERO; 2],
    [ZERO; 2],
    [ZERO; 2],
];
pub const FAN_WITNESS: PlanarWriteWitness<'static> = PlanarWriteWitness {
    projected: &FAN_PROJECTION,
    correction: &FAN_CORRECTION,
};
pub const FAN_EXCESS: RationalValue = rational(8, 25);

// A mixed-detail sample, with fine coefficients over 3 and expected coarse
// coefficients over 45. The signed aggregate on the bisected edge is -2/3.
pub const SAMPLE_FINE_NUMERATORS: [i64; 12] = [-1, 2, -3, 4, 5, -6, 7, -8, 9, -10, 11, -12];
pub const SAMPLE_COARSE_NUMERATORS: [i64; 10] = [19, 64, -45, 60, -30, -124, -154, -150, 165, -180];

// The attaining field from fan_certificate.json is supported on the same
// six physical edges before and after application. The mass entries are taken
// directly from the restrictions of the two original masses in fan_exact.json.
pub const ATTAINING_FINE: [i64; 12] = [-12, -12, 11, 11, 0, 23, 0, 23, 0, 0, 0, 0];
pub const ATTAINING_COARSE: [i64; 10] = [-44, -44, 55, 55, 0, 99, 99, 0, 0, 0];
pub const FINE_SUPPORT: [usize; 6] = [0, 1, 2, 3, 5, 7];
pub const COARSE_SUPPORT: [usize; 6] = [0, 1, 2, 3, 5, 6];
pub const FINE_MASS_TIMES_48: [[i64; 6]; 6] = [
    [62, 0, 0, 42, 14, 0],
    [0, 62, 42, 0, 0, 14],
    [0, 42, 82, 8, 0, -2],
    [42, 0, 8, 82, -2, 0],
    [14, 0, 0, -2, 10, 0],
    [0, 14, -2, 0, 0, 10],
];
pub const COARSE_MASS_TIMES_48: [[i64; 6]; 6] = [
    [70, 8, 0, 42, 14, 0],
    [8, 70, 42, 0, 0, 14],
    [0, 42, 82, 8, 0, -2],
    [42, 0, 8, 82, -2, 0],
    [14, 0, 0, -2, 10, 0],
    [0, 14, -2, 0, 0, 10],
];

// In refusal_exact.json, coarse vertex 4 is relabelled 3 and midpoint 5
// is relabelled 4. Canonical edge row order and signs are unchanged.
const REFUSAL_VERTICES: [[i16; 2]; 4] = [[0, 0], [2, 0], [0, 2], [0, -2]];
const REFUSAL_MATERIAL: [RationalValue; 3] = [rational(18, 1), ZERO, rational(18, 1)];
const REFUSAL_CELLS: [PlanarWhitneyTriangle; 2] = [
    triangle([0, 1, 2], REFUSAL_MATERIAL),
    triangle([0, 3, 1], REFUSAL_MATERIAL),
];
pub const REFUSAL: PlanarWhitneySplit<'static> = PlanarWhitneySplit {
    vertices: &REFUSAL_VERTICES,
    cells: &REFUSAL_CELLS,
    split_edge: [1, 2],
};
pub const REFUSAL_PROJECTION: [[RationalValue; 2]; 5] = [
    [rational(1, 3), rational(1, 6)],
    [rational(5, 6), rational(5, 12)],
    [rational(-1, 6), rational(-1, 12)],
    [ZERO; 2],
    [ZERO; 2],
];

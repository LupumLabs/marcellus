//! Bounded evaluation of the two real Fourier phases at exact dyadic turns.
//!
//! Coordinates denote `word / 2^64` turns; physical coordinates are those
//! values times `2*pi` radians. Each result encloses the correlated pair
//! `sqrt(2)*cos(k·x), sqrt(2)*sin(k·x)`. Converting external coordinates or
//! coefficients into this representation requires a separate error bound.

const PERIOD: u128 = 18_446_744_073_709_551_616;
const QUARTER: u128 = 4_611_686_018_427_387_904;
const EIGHTH: u128 = 2_305_843_009_213_693_952;
const HALF: u128 = 9_223_372_036_854_775_808;
const SCALE: u128 = 281_474_976_710_656;
const PI_Q48: u128 = 884_279_719_003_555;
const SQRT_TWO_Q48: u128 = 398_065_729_532_860;
const RADIUS: i64 = 64;

/// An exact coordinate in turns, with denominator `2^64` and period one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TurnCoordinate {
    word: u64,
}

impl TurnCoordinate {
    pub const fn from_word(word: u64) -> Self {
        Self { word }
    }

    pub const fn word(self) -> u64 {
        self.word
    }
}

/// Closed endpoints in signed Q48 units. Only the evaluator constructs one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q48Interval {
    lower: i64,
    upper: i64,
}

impl Q48Interval {
    pub const fn lower_q48(self) -> i64 {
        self.lower
    }

    pub const fn upper_q48(self) -> i64 {
        self.upper
    }
}

/// Simultaneous enclosures of the normalized cosine and sine of one phase.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PhaseEnclosure {
    cosine: Q48Interval,
    sine: Q48Interval,
}

impl PhaseEnclosure {
    pub const fn cosine(self) -> Q48Interval {
        self.cosine
    }

    pub const fn sine(self) -> Q48Interval {
        self.sine
    }
}

/// A Euclidean modular product. Widen before negating, including `i32::MIN`.
fn modular_product(mode: i32, coordinate: u64) -> u128 {
    let widened = i64::from(mode);
    let magnitude = if widened < 0 {
        (-widened) as u128
    } else {
        widened as u128
    };
    let remainder = magnitude * u128::from(coordinate) % PERIOD;
    if widened < 0 && remainder != 0 {
        PERIOD - remainder
    } else {
        remainder
    }
}

fn reduced_phase(mode: [i32; 2], coordinates: [TurnCoordinate; 2]) -> u128 {
    let first = modular_product(mode[0], coordinates[0].word);
    let second = modular_product(mode[1], coordinates[1].word);
    (first + second) % PERIOD
}

/// Callers supply one of the sixteen positive, fixed Taylor denominators.
fn next_term(term: u128, square: u128, denominator: u128) -> u128 {
    term * square / denominator
}

/// Nine rounded terms per component. Work and storage are independent of input.
fn octant_series(angle: u128, square: u128) -> [i64; 2] {
    let c0 = SCALE;
    let c1 = next_term(c0, square, 2 * SCALE);
    let c2 = next_term(c1, square, 12 * SCALE);
    let c3 = next_term(c2, square, 30 * SCALE);
    let c4 = next_term(c3, square, 56 * SCALE);
    let c5 = next_term(c4, square, 90 * SCALE);
    let c6 = next_term(c5, square, 132 * SCALE);
    let c7 = next_term(c6, square, 182 * SCALE);
    let c8 = next_term(c7, square, 240 * SCALE);
    let s0 = angle;
    let s1 = next_term(s0, square, 6 * SCALE);
    let s2 = next_term(s1, square, 20 * SCALE);
    let s3 = next_term(s2, square, 42 * SCALE);
    let s4 = next_term(s3, square, 72 * SCALE);
    let s5 = next_term(s4, square, 110 * SCALE);
    let s6 = next_term(s5, square, 156 * SCALE);
    let s7 = next_term(s6, square, 210 * SCALE);
    let s8 = next_term(s7, square, 272 * SCALE);
    let cosine = c0 as i64 - c1 as i64 + c2 as i64 - c3 as i64 + c4 as i64 - c5 as i64 + c6 as i64
        - c7 as i64
        + c8 as i64;
    let sine = s0 as i64 - s1 as i64 + s2 as i64 - s3 as i64 + s4 as i64 - s5 as i64 + s6 as i64
        - s7 as i64
        + s8 as i64;
    [cosine, sine]
}

/// Sign-preserving rounding toward zero after the fixed sqrt(2) multiplier.
fn normalize(value: i64) -> i64 {
    let magnitude = if value < 0 {
        (-value) as u128
    } else {
        value as u128
    };
    let scaled = (SQRT_TWO_Q48 * magnitude / SCALE) as i64;
    if value < 0 { -scaled } else { scaled }
}

fn interval(center: i64) -> Q48Interval {
    Q48Interval {
        lower: center - RADIUS,
        upper: center + RADIUS,
    }
}

/// Evaluate any signed 32-bit wavevector, including the zero mode.
///
/// Each interval has radius `2^-42` and width `2^-41` in real phase units.
/// The centers are independent rounded polynomials and need not lie exactly
/// on the circle. No floating arithmetic, allocation, or input-sized loop runs.
pub fn evaluate(mode: [i32; 2], coordinates: [TurnCoordinate; 2]) -> PhaseEnclosure {
    let phase = reduced_phase(mode, coordinates);
    let quadrant = phase / QUARTER;
    let within = phase % QUARTER;
    let swapped = within > EIGHTH;
    let folded = if swapped { QUARTER - within } else { within };
    let angle = PI_Q48 * folded / HALF;
    let square = angle * angle / SCALE;
    let series = octant_series(angle, square);
    let first = normalize(series[0]);
    let second = normalize(series[1]);
    let cosine = if swapped { second } else { first };
    let sine = if swapped { first } else { second };
    let pair = if quadrant == 0 {
        [cosine, sine]
    } else if quadrant == 1 {
        [-sine, cosine]
    } else if quadrant == 2 {
        [-cosine, -sine]
    } else {
        [sine, -cosine]
    };
    PhaseEnclosure {
        cosine: interval(pair[0]),
        sine: interval(pair[1]),
    }
}

//! Mask-free time tables of one lineage and shutter.
//!
//! The slope amplitude of basis `b = 2 i + p` in cell `c` is
//! `b(theta) = sum_alpha a_alpha l_alpha(theta)` with node values
//! `a_alpha = k0 (d . WAVES[i]) h_alpha`, the source and stage heights, and
//! the Lagrange basis `l_alpha` of the cell's method: Euler through
//! `0, 1`, Radau IIA through `0, 1/3, 1` (Lean `euler`, `radau`). Cells mix
//! with exact masses `m_c = dur_c Delta_c / sum dur Delta` over the clipped
//! local times (`Shutter.mean_eq_cells`), so
//!
//! * `mean[b] = sum_c m_c sum_alpha g_alpha a_alpha`, `g = cell mean of l`;
//! * `pair[a][b] = sum_c m_c sum_alpha,beta a_alpha G_alpha,beta a'_beta`,
//!   `G = cell mean of l_alpha l_beta`.
//!
//! `G` and `g` sum the coefficients of the basis polynomials and of their
//! products against the cell means of powers
//! `M_l = sum_(j+k=l) theta1^j theta0^k / (l + 1)`, Lean's `powerIntegral`
//! divided by the clipped length `theta1 - theta0`. This regroups Lean's
//! `productCoefficients(u, v)` against `powerIntegral` by node values: the
//! monomial coefficients of a Radau amplitude reach nine times its node
//! values, and a short or empty cell loses no precision.
//!
//! Inputs decode exactly or are refused: local times are multiples of
//! `2^-62`, and durations integers below `2^57` on the largest power-of-two
//! step that divides every one of them. Amplitudes enclose `k0 (d . n) h` at Q50 below `2^12`.

use super::ExposureMomentRefusal;
use super::outward::{
    Interval, ceil_div, clamp, floor_div, outward, product, product_words, scaled, sum,
};
use super::space::BASIS;
use crate::free_surface::response::exposure_covariance::{
    EXPOSURE_COVARIANCE_MAX_CELLS, ExposureCellWords, ExposureIdentity,
};
use crate::free_surface::response::{MODES, WAVES};

/// Local times, power means, Gram entries and the accumulated tables.
pub(super) const TIME_BITS: u32 = 62;
pub(super) const TIME_ONE: i128 = 1 << TIME_BITS;
pub(super) const MASS_BITS: u32 = 53;
pub(super) const AMPLITUDE_BITS: u32 = 50;
/// Exclusive bound of an amplitude word: `|k0 (d . n) h| < 2^12`.
pub(super) const AMPLITUDE_LIMIT: i128 = 1 << 62;
/// Exclusive bit bound of one axis term word, `2^74` at Q50.
const TERM_BITS: i32 = 124;
/// Exclusive bit bound of a duration on its common grid.
pub(super) const DURATION_BITS: i32 = 57;
/// Grid of `sum_beta G a'`.
const NODE_BITS: u32 = 49;
/// Grid of one cell's mean of a product or of an amplitude.
const CELL_BITS: u32 = 46;
const NODES: usize = 3;
/// `|l_alpha| <= 9/8` on `[0, 1]`, so `|G| <= 81/64` and `|g| <= 9/8`.
const GRAM_LIMIT: i128 = 81 << 56;
const MEAN_LIMIT: i128 = 9 << 59;
/// `2 l_alpha` in powers of `theta`: Euler `1 - theta, theta`.
const EULER: [[i128; NODES]; NODES] = [[2, -2, 0], [0, 2, 0], [0, 0, 0]];
/// Radau IIA through `0, 1/3, 1`: `(1 - theta)(1 - 3 theta)`,
/// `9/2 theta (1 - theta)`, `1/2 theta (3 theta - 1)`.
const RADAU: [[i128; NODES]; NODES] = [[2, -8, 6], [0, 9, -9], [0, -1, 3]];

/// Mask-free time tables at Q62.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct TimeTables {
    pub(super) mean: [Interval; BASIS],
    pub(super) pair: [[Interval; BASIS]; BASIS],
}

/// The exact value `(-1)^negative mantissa 2^exponent` of a finite binary64.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Binary64 {
    pub(super) negative: bool,
    pub(super) mantissa: u64,
    pub(super) exponent: i32,
}

/// `None` for NaN and the infinities.
pub(super) fn decode(bits: u64) -> Option<Binary64> {
    let biased = (bits >> 52) & 0x7ff;
    let fraction = bits & ((1 << 52) - 1);
    if biased == 0x7ff {
        None
    } else if biased == 0 {
        Some(Binary64 {
            negative: bits >> 63 != 0,
            mantissa: fraction,
            exponent: -1074,
        })
    } else {
        Some(Binary64 {
            negative: bits >> 63 != 0,
            mantissa: fraction | (1 << 52),
            exponent: biased as i32 - 1075,
        })
    }
}

/// Significant bits of `x`, zero for zero.
fn bit_length(x: u128) -> i32 {
    let mut length = 0;
    let mut index = 0;
    while index < 128 {
        if (x >> index) & 1 == 1 {
            length = index + 1;
        }
        index += 1;
    }
    length
}

/// Trailing zero bits of a nonzero `x`.
fn trailing_zeros(x: u64) -> i32 {
    let mut count = 64;
    let mut index = 64;
    while index > 0 {
        index -= 1;
        if (x >> index) & 1 == 1 {
            count = index;
        }
    }
    count
}

/// A local time in `[0, 1]` as an exact Q62 word.
#[allow(clippy::question_mark)] // `?` on an `Option` is extracted as two `Try` axioms.
fn local_time(bits: u64) -> Option<i128> {
    let Some(value) = decode(bits) else {
        return None;
    };
    if value.mantissa == 0 {
        Some(0)
    } else if value.negative {
        None
    } else {
        let shift = value.exponent + TIME_BITS as i32;
        // mantissa < 2^53: a left shift above 62 exceeds one.
        let word = if shift > 62 {
            None
        } else if shift >= 0 {
            Some((value.mantissa as i128) << shift)
        } else if -shift < 64 && value.mantissa & ((1 << -shift) - 1) == 0 {
            Some((value.mantissa >> -shift) as i128)
        } else {
            None
        };
        match word {
            Some(x) if x <= TIME_ONE => Some(x),
            _ => None,
        }
    }
}

/// `[open, close]` of the shutter at Q62.
fn shutter_words(identity: &ExposureIdentity) -> Result<[i128; 2], ExposureMomentRefusal> {
    let open = local_time(identity.shutter[0].bits());
    let close = local_time(identity.shutter[1].bits());
    match (open, close) {
        (Some(open), Some(close)) => {
            if identity.lineage.cells.len() == 1 && open > close {
                Err(ExposureMomentRefusal::LocalTime)
            } else {
                Ok([open, close])
            }
        }
        _ => Err(ExposureMomentRefusal::LocalTime),
    }
}

/// Clipped local times of cell `index` of `count`.
fn clipped(index: usize, count: usize, shutter: [i128; 2]) -> [i128; 2] {
    let start = if index == 0 { shutter[0] } else { 0 };
    let stop = if index + 1 == count {
        shutter[1]
    } else {
        TIME_ONE
    };
    [start, stop]
}

/// Exact durations `dur_c / 2^g` for the largest `g` that makes every one an
/// integer, refused unless all stay below `2^57`.
fn durations(
    cells: &[ExposureCellWords],
) -> Result<[i128; EXPOSURE_COVARIANCE_MAX_CELLS], ExposureMomentRefusal> {
    let mut parts = [Binary64 {
        negative: false,
        mantissa: 0,
        exponent: 0,
    }; EXPOSURE_COVARIANCE_MAX_CELLS];
    let mut grid = i32::MAX;
    let mut top = i32::MIN;
    let mut failure = None;
    let mut index = 0;
    while index < cells.len() && failure.is_none() {
        match decode(cells[index].duration) {
            Some(value) if !value.negative && value.mantissa != 0 => {
                let low = value.exponent + trailing_zeros(value.mantissa);
                let high = value.exponent + bit_length(value.mantissa as u128);
                grid = if low < grid { low } else { grid };
                top = if high > top { high } else { top };
                parts[index] = value;
            }
            _ => failure = Some(ExposureMomentRefusal::Duration { cell: index }),
        }
        index += 1;
    }
    if let Some(refusal) = failure {
        return Err(refusal);
    }
    if top - grid > DURATION_BITS {
        return Err(ExposureMomentRefusal::DurationGrid);
    }
    let mut words = [0; EXPOSURE_COVARIANCE_MAX_CELLS];
    let mut index = 0;
    while index < cells.len() {
        let value = parts[index];
        let shift = value.exponent - grid;
        // Bits below the grid are zero, so a right shift is exact.
        words[index] = if shift >= 0 {
            (value.mantissa as i128) << shift
        } else {
            (value.mantissa >> -shift) as i128
        };
        index += 1;
    }
    Ok(words)
}

/// `[floor(w 2^bits / total), ceil(w 2^bits / total)]` for `0 <= w <= total`
/// and `0 < total < 2^127`, by restoring division: the remainder stays below
/// `total` and is doubled only when that keeps it there.
pub(super) fn ratio(w: i128, total: i128, bits: u32) -> Interval {
    let mut quotient = w / total;
    let mut remainder = w - quotient * total;
    let mut index = 0;
    while index < bits {
        if remainder >= total - remainder {
            quotient = 2 * quotient + 1;
            remainder -= total - remainder;
        } else {
            quotient *= 2;
            remainder += remainder;
        }
        index += 1;
    }
    [
        quotient,
        if remainder == 0 {
            quotient
        } else {
            quotient + 1
        },
    ]
}

/// `theta^0..=theta^4` at Q62 for `0 <= theta <= 1`; products below `2^124`.
fn powers(theta: i128) -> [Interval; 5] {
    let mut out = [[TIME_ONE, TIME_ONE]; 5];
    let mut index = 1;
    while index < 5 {
        out[index] = product_words(out[index - 1], [theta, theta], TIME_BITS);
        index += 1;
    }
    out
}

/// `M_l = sum_(j+k=l) theta1^j theta0^k / (l + 1)` at Q62, in `[0, 1]`.
pub(super) fn power_means(times: [i128; 2]) -> [Interval; 5] {
    let start = powers(times[0]);
    let stop = powers(times[1]);
    let mut means = [[0; 2]; 5];
    let mut degree = 0;
    while degree < 5 {
        let mut total = [0, 0];
        let mut j = 0;
        while j <= degree {
            total = sum(total, product_words(stop[j], start[degree - j], TIME_BITS));
            j += 1;
        }
        let divisor = degree as i128 + 1;
        means[degree] = clamp(
            [floor_div(total[0], divisor), ceil_div(total[1], divisor)],
            TIME_ONE,
        );
        degree += 1;
    }
    means
}

/// Cell means of `l_alpha` and `l_alpha l_beta` at Q62, cut at their proved
/// bounds. Coefficients of `4 l_alpha l_beta` stay below 97 in magnitude.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Gram {
    pub(super) mean: [Interval; NODES],
    pub(super) pair: [[Interval; NODES]; NODES],
}

pub(super) fn gram(stages: u8, means: &[Interval; 5]) -> Gram {
    let basis = if stages == 1 { EULER } else { RADAU };
    let mut out = Gram {
        mean: [[0; 2]; NODES],
        pair: [[[0; 2]; NODES]; NODES],
    };
    let mut alpha = 0;
    while alpha < NODES {
        let mut single = [0, 0];
        let mut degree = 0;
        while degree < NODES {
            single = sum(single, scaled(means[degree], basis[alpha][degree]));
            degree += 1;
        }
        out.mean[alpha] = clamp(outward(single, 1), MEAN_LIMIT);
        let mut beta = 0;
        while beta < NODES {
            let mut total = [0, 0];
            let mut j = 0;
            while j < NODES {
                let mut k = 0;
                while k < NODES {
                    let coefficient = basis[alpha][j] * basis[beta][k];
                    total = sum(total, scaled(means[j + k], coefficient));
                    k += 1;
                }
                j += 1;
            }
            out.pair[alpha][beta] = clamp(outward(total, 2), GRAM_LIMIT);
            beta += 1;
        }
        alpha += 1;
    }
    out
}

/// The decoded `k0` and direction words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Factors {
    k0: Binary64,
    direction: [Binary64; 2],
}

fn factors(identity: &ExposureIdentity) -> Result<Factors, ExposureMomentRefusal> {
    let k0 = match decode(identity.lineage.parameters.bits()[5]) {
        Some(value) if !value.negative && value.mantissa != 0 => value,
        _ => return Err(ExposureMomentRefusal::Wavenumber),
    };
    match (decode(identity.direction[0]), decode(identity.direction[1])) {
        (Some(first), Some(second)) => Ok(Factors {
            k0,
            direction: [first, second],
        }),
        _ => Err(ExposureMomentRefusal::Direction),
    }
}

fn ceil_shift_unsigned(x: u128, s: i32) -> u128 {
    let floor = x >> s;
    if floor << s == x { floor } else { floor + 1 }
}

/// Outward Q50 words of `n x y z` for finite words and `n <= 16`, or `None`
/// when the enclosure reaches `2^74`, beyond any admitted amplitude. The
/// first two significands multiply exactly below `2^106` and are cut outward
/// to 64 bits, so the product with `n` and the third stays below `2^121`.
fn triple(x: Binary64, y: Binary64, z: Binary64, n: u32) -> Option<Interval> {
    if n == 0 || x.mantissa == 0 || y.mantissa == 0 || z.mantissa == 0 {
        return Some([0, 0]);
    }
    let pair = x.mantissa as u128 * y.mantissa as u128;
    let excess = if bit_length(pair) > 64 {
        bit_length(pair) - 64
    } else {
        0
    };
    let low = pair >> excess;
    let high = if low << excess == pair { low } else { low + 1 };
    let bottom = n as u128 * low * z.mantissa as u128;
    let top = n as u128 * high * z.mantissa as u128;
    let exponent = x.exponent + y.exponent + z.exponent + excess + AMPLITUDE_BITS as i32;
    let magnitude = if exponent >= 0 {
        if bit_length(top) + exponent > TERM_BITS {
            None
        } else {
            Some([(bottom << exponent) as i128, (top << exponent) as i128])
        }
    } else if -exponent >= 121 {
        // 0 < n x y z 2^50 < 1.
        Some([0, 1])
    } else {
        // top < 2^121 < 2^TERM_BITS.
        Some([
            (bottom >> -exponent) as i128,
            ceil_shift_unsigned(top, -exponent) as i128,
        ])
    };
    match magnitude {
        Some(words) if x.negative ^ y.negative ^ z.negative => Some([-words[1], -words[0]]),
        other => other,
    }
}

/// `k0 (d . WAVES[mode]) h` at Q50, as the sum of its two axis terms. Terms
/// below `2^124` sum inside `i128`; cancelling terms are kept, and only the
/// sum is cut at `2^12`.
fn amplitude(factors: Factors, mode: usize, height: Binary64) -> Option<Interval> {
    let mut total = [0, 0];
    let mut admitted = true;
    let mut axis = 0;
    while axis < 2 {
        let component = WAVES[mode][axis];
        let size = if component < 0 {
            (-component) as u32
        } else {
            component as u32
        };
        match triple(factors.k0, factors.direction[axis], height, size) {
            Some(term) => {
                let term = if component < 0 {
                    scaled(term, -1)
                } else {
                    term
                };
                total = sum(total, term);
            }
            None => admitted = false,
        }
        axis += 1;
    }
    if admitted && -AMPLITUDE_LIMIT < total[0] && total[1] < AMPLITUDE_LIMIT {
        Some(total)
    } else {
        None
    }
}

/// Node amplitudes `a[alpha][b]` of one cell; an Euler cell has two nodes.
fn amplitudes(
    cell: &ExposureCellWords,
    factors: Factors,
    index: usize,
) -> Result<[[Interval; BASIS]; NODES], ExposureMomentRefusal> {
    let mut out = [[[0; 2]; BASIS]; NODES];
    let mut failure = None;
    let nodes = cell.stages as usize + 1;
    let mut node = 0;
    while node < nodes && failure.is_none() {
        let heights = if node == 0 {
            cell.source_height
        } else {
            cell.stage_height[node - 1]
        };
        let mut b = 0;
        while b < BASIS && failure.is_none() {
            match decode(heights[b / 2][b % 2]) {
                Some(height) => match amplitude(factors, b / 2, height) {
                    Some(words) => out[node][b] = words,
                    None => failure = Some(ExposureMomentRefusal::Amplitude { cell: index }),
                },
                None => failure = Some(ExposureMomentRefusal::Height { cell: index }),
            }
            b += 1;
        }
        node += 1;
    }
    match failure {
        Some(refusal) => Err(refusal),
        None => Ok(out),
    }
}

/// Adds one cell at mass `m` (Q53). Bounds: `|a| < 2^62`, `|G| <= 81 2^56`,
/// so each `G a` is below `2^124.4` and `v` below `2^62.93` at Q49; each
/// `a v` is below `2^124.93` and three below `2^126.6`, so a cell mean is
/// below `2^73.6` at Q46 and `m` times it below `2^126.6`.
fn accumulate(
    tables: &mut TimeTables,
    mass: Interval,
    gram: &Gram,
    amplitude: &[[Interval; BASIS]; NODES],
) {
    let mut node = [[[0; 2]; BASIS]; NODES];
    let mut alpha = 0;
    while alpha < NODES {
        let mut b = 0;
        while b < BASIS {
            let mut total = [0, 0];
            let mut beta = 0;
            while beta < NODES {
                total = sum(total, product(gram.pair[alpha][beta], amplitude[beta][b]));
                beta += 1;
            }
            node[alpha][b] = outward(total, TIME_BITS + AMPLITUDE_BITS - NODE_BITS);
            b += 1;
        }
        alpha += 1;
    }
    let mut first = 0;
    while first < BASIS {
        let mut single = [0, 0];
        let mut alpha = 0;
        while alpha < NODES {
            // |g| <= 9 2^59: below 2^124.2, three below 2^125.8.
            single = sum(single, product(gram.mean[alpha], amplitude[alpha][first]));
            alpha += 1;
        }
        let single = outward(single, TIME_BITS + AMPLITUDE_BITS - CELL_BITS);
        tables.mean[first] = sum(
            tables.mean[first],
            product_words(mass, single, MASS_BITS + CELL_BITS - TIME_BITS),
        );
        let mut second = first;
        while second < BASIS {
            let mut total = [0, 0];
            let mut alpha = 0;
            while alpha < NODES {
                total = sum(total, product(amplitude[alpha][first], node[alpha][second]));
                alpha += 1;
            }
            let cell = outward(total, AMPLITUDE_BITS + NODE_BITS - CELL_BITS);
            tables.pair[first][second] = sum(
                tables.pair[first][second],
                product_words(mass, cell, MASS_BITS + CELL_BITS - TIME_BITS),
            );
            second += 1;
        }
        first += 1;
    }
}

/// The mask-free time tables of `identity`. Refusals, in order: lineage
/// shape, `k0` and direction words, shutter times, durations, zero weight,
/// then the first cell whose heights are not finite or whose amplitudes
/// reach `2^12`.
pub(super) fn time_tables(
    identity: &ExposureIdentity,
) -> Result<TimeTables, ExposureMomentRefusal> {
    let cells: &[ExposureCellWords] = &identity.lineage.cells;
    let count = cells.len();
    let mut shaped = 0 < count && count <= EXPOSURE_COVARIANCE_MAX_CELLS;
    let mut index = 0;
    while shaped && index < count {
        // Not `==` joined by `||`: that can be elaborated as a `Prop` in the
        // captured Lean, where a `match` stays a `bool`.
        shaped = matches!(cells[index].stages, 1 | 2);
        index += 1;
    }
    if !shaped {
        return Err(ExposureMomentRefusal::Lineage);
    }
    let factors = factors(identity)?;
    let shutter = shutter_words(identity)?;
    let durations = durations(cells)?;
    // durations < 2^57 and clipped lengths <= 2^62: weights below 2^119,
    // 256 of them below 2^127.
    let mut weights = [0; EXPOSURE_COVARIANCE_MAX_CELLS];
    let mut total = 0;
    let mut index = 0;
    while index < count {
        let times = clipped(index, count, shutter);
        weights[index] = durations[index] * (times[1] - times[0]);
        total += weights[index];
        index += 1;
    }
    if total == 0 {
        return Err(ExposureMomentRefusal::Weight);
    }
    let mut tables = TimeTables {
        mean: [[0; 2]; BASIS],
        pair: [[[0; 2]; BASIS]; BASIS],
    };
    let mut failure = None;
    let mut index = 0;
    while index < count && failure.is_none() {
        let cell = &cells[index];
        match amplitudes(cell, factors, index) {
            Ok(amplitude) => {
                let means = power_means(clipped(index, count, shutter));
                let gram = gram(cell.stages, &means);
                let mass = ratio(weights[index], total, MASS_BITS);
                accumulate(&mut tables, mass, &gram, &amplitude);
            }
            Err(refusal) => failure = Some(refusal),
        }
        index += 1;
    }
    if let Some(refusal) = failure {
        return Err(refusal);
    }
    let mut first = 0;
    while first < BASIS {
        let mut second = first + 1;
        while second < BASIS {
            tables.pair[second][first] = tables.pair[first][second];
            second += 1;
        }
        first += 1;
    }
    Ok(tables)
}

// Checked at compile time only: the extraction does not carry it, so the
// Lean side re-proves it.
const _: () = assert!(MODES * 2 == BASIS);

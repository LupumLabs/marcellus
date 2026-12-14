//! Binary word interpolation followed by an exact integrated Gram form.

use super::super::residual::{
    Parts,
    arithmetic::{self, Capacity, Integer},
    bit_length, parts,
};
use super::super::{CellLocalTime, MAX_VERTICAL, MODES, RowWords, transverse_coefficient};
use super::{Numerator, VERTICAL_ENSTROPHY_LIMBS, VerticalEnstrophyWords};
use crate::reference::Register;

type Calc<T> = Result<T, Capacity>;

// The shape denominators divide lcm(1..=8); monomial products integrate
// with denominators dividing lcm(1..=17).
const SHAPE_DENOMINATOR: i64 = 840;
const MOMENT_DENOMINATOR: i64 = 12_252_240;
const GRAM_DENOMINATOR: u64 = (SHAPE_DENOMINATOR * SHAPE_DENOMINATOR * MOMENT_DENOMINATOR) as u64;
const GRAM_BINARY_SHIFT: i32 = GRAM_DENOMINATOR.trailing_zeros() as i32;
pub(super) const ODD_DENOMINATOR: u64 = GRAM_DENOMINATOR >> GRAM_BINARY_SHIFT;

// A common scale at least 2^-1074 keeps a finite word below 2^2098
// in magnitude. With theta=t/2^f, f<=1074, weights and their intermediates
// are below 2^2153. Three products then give a coordinate below 2^4253.
const COEFFICIENT_LIMBS: usize = 33;
const WEIGHT_LIMBS: usize = 34;
const COORDINATE_LIMBS: usize = 67;
type Weight = Integer<WEIGHT_LIMBS>;
type Coordinate = Integer<COORDINATE_LIMBS>;
type Form = Integer<VERTICAL_ENSTROPHY_LIMBS>;
type Gram = [[i64; MAX_VERTICAL]; MAX_VERTICAL];

// The 128 signed products per mode are below 2^(2*4253+64) each.
// The two physical mantissas add at most 5*53 bits, the wave factor
// adds five, and summing three modes adds two. The result is below 2^8849.
const _: () = assert!(64 * VERTICAL_ENSTROPHY_LIMBS >= 8849);
const _: () = assert!(MAX_VERTICAL == 8 && MODES == 3);

#[derive(Debug)]
pub(super) struct Components {
    pub(super) modes: [Numerator; MODES],
    pub(super) total: Numerator,
    pub(super) binary_exponent: i32,
}

fn shifted_word<const N: usize>(word: u64, shift: usize) -> Calc<Register<N>> {
    let significant = bit_length(word) as usize;
    if shift + significant > 64 * N {
        return Err(Capacity);
    }
    let single = Register::from_limbs([word]);
    let mut limbs = [0; N];
    let mut index = shift / 64;
    while index < N {
        limbs[index] = single.shifted_limb(shift, index);
        index += 1;
    }
    Ok(Register::from_limbs(limbs))
}

struct TimeWeights {
    values: [Weight; 3],
    fractional_bits: i32,
}
#[allow(clippy::manual_range_contains)] // Keep the scalar admission branches in the extracted graph.
fn time_weights(time: CellLocalTime, stages: usize) -> Calc<TimeWeights> {
    let theta = parts(time.bits()).ok_or(Capacity)?;
    let fraction = if theta.mantissa == 0 {
        0
    } else {
        -theta.exponent
    };
    if fraction < 0 || fraction > 1074 {
        return Err(Capacity);
    }
    if stages == 1 {
        let unit = Weight::signed(shifted_word(1, fraction as usize)?, false);
        let t = Weight::signed(arithmetic::natural(theta.mantissa)?, false);
        return Ok(TimeWeights {
            values: [unit.subtract(&t)?, t, Weight::ZERO],
            fractional_bits: fraction,
        });
    }
    if stages != 2 {
        return Err(Capacity);
    }
    // The Radau polynomial uses vertices at the exact rationals 0, 1/3, 1.
    // On the 2*u^2 denominator, the products below use u=2^fraction.
    let u2 = Weight::signed(shifted_word(1, (2 * fraction) as usize)?, false);
    let tu = Weight::signed(shifted_word(theta.mantissa, fraction as usize)?, false);
    let t = Register::from_limbs([theta.mantissa]);
    let t2 = Weight::signed(arithmetic::multiply(&t, &t)?, false);
    let first = u2
        .subtract(&tu.scale_word(4)?)?
        .add(&t2.scale_word(3)?)?
        .scale_word(2)?;
    let middle = tu.subtract(&t2)?.scale_word(9)?;
    let last = t2.scale_word(3)?.subtract(&tu)?;
    Ok(TimeWeights {
        values: [first, middle, last],
        fractional_bits: 2 * fraction + 1,
    })
}

fn vertices(row: &RowWords, index: usize) -> [u64; 3] {
    [
        row.source_transverse[index],
        row.stage_transverse[0][index],
        row.stage_transverse[1][index],
    ]
}

fn min_exponent(word: u64, current: i32) -> Calc<i32> {
    let value = parts(word).ok_or(Capacity)?;
    if value.mantissa != 0 && value.exponent < current {
        Ok(value.exponent)
    } else {
        Ok(current)
    }
}

fn row_coefficient_exponent(row: &RowWords, order: usize, mut exponent: i32) -> Calc<i32> {
    let mut index = 0;
    while index < order {
        let [old, first, last] = vertices(row, index);
        exponent = min_exponent(old, exponent)?;
        exponent = min_exponent(first, exponent)?;
        exponent = min_exponent(last, exponent)?;
        index += 1;
    }
    Ok(exponent)
}

fn coefficient_exponent(words: &VerticalEnstrophyWords, order: usize) -> Calc<i32> {
    let mut exponent = i32::MAX;
    let mut row = 0;
    while row < 2 * MODES {
        exponent = row_coefficient_exponent(&words.rows[row / 2][row % 2], order, exponent)?;
        row += 1;
    }
    if exponent == i32::MAX {
        exponent = 0;
    }
    Ok(exponent)
}

fn scaled_coefficient(word: u64, exponent: i32) -> Calc<Integer<COEFFICIENT_LIMBS>> {
    let value = parts(word).ok_or(Capacity)?;
    if value.mantissa == 0 {
        return Ok(Integer::ZERO);
    }
    if value.exponent < exponent {
        return Err(Capacity);
    }
    let shift = (value.exponent - exponent) as usize;
    let magnitude = shifted_word(value.mantissa, shift)?;
    Ok(Integer::signed(magnitude, value.negative))
}

fn interpolate(words: [u64; 3], exponent: i32, weights: &TimeWeights) -> Calc<Coordinate> {
    let mut coefficient = Coordinate::ZERO;
    let mut vertex = 0;
    while vertex < words.len() {
        let value = scaled_coefficient(words[vertex], exponent)?;
        coefficient = coefficient.add(&value.multiply(&weights.values[vertex])?)?;
        vertex += 1;
    }
    Ok(coefficient)
}

const POWERS: usize = MAX_VERTICAL + 1;
type Polynomial = [i64; POWERS];

fn shape(index: usize) -> Calc<Polynomial> {
    let mut coefficients = [0; POWERS];
    let mut power = 0;
    while power < coefficients.len() {
        let value = transverse_coefficient(index, power).ok_or(Capacity)?;
        let denominator = i64::from(value.denominator);
        if denominator == 0 || SHAPE_DENOMINATOR % denominator != 0 {
            return Err(Capacity);
        }
        coefficients[power] = value
            .numerator
            .checked_mul(SHAPE_DENOMINATOR / denominator)
            .ok_or(Capacity)?;
        power += 1;
    }
    Ok(coefficients)
}

fn narrow_gram_entry(integral: i128) -> Calc<i64> {
    if integral < i64::MIN as i128 || integral > i64::MAX as i128 {
        return Err(Capacity);
    }
    Ok(integral as i64)
}

fn integrate_product(left: &Polynomial, right: &Polynomial) -> Calc<i64> {
    let mut integral = 0_i128;
    let mut pair = 0;
    while pair < POWERS * POWERS {
        let i = pair / POWERS;
        let j = pair % POWERS;
        let weight = i128::from(MOMENT_DENOMINATOR / (i + j + 1) as i64);
        let term = i128::from(left[i]) * i128::from(right[j]);
        let term = term.checked_mul(weight).ok_or(Capacity)?;
        integral = integral.checked_add(term).ok_or(Capacity)?;
        pair += 1;
    }
    narrow_gram_entry(integral)
}

fn gram_matrix(order: usize) -> Calc<Gram> {
    let mut shapes = [[0; POWERS]; MAX_VERTICAL];
    let mut gram = [[0; MAX_VERTICAL]; MAX_VERTICAL];
    let mut i = 0;
    let mut j = 0;
    while i < order {
        if j == 0 {
            shapes[i] = shape(i)?;
        }
        let entry = integrate_product(&shapes[i], &shapes[j])?;
        gram[i][j] = entry;
        gram[j][i] = entry;
        if j == i {
            i += 1;
            j = 0;
        } else {
            j += 1;
        }
    }
    Ok(gram)
}

fn interpolate_row(
    row: &RowWords,
    order: usize,
    exponent: i32,
    weights: &TimeWeights,
) -> Calc<[Coordinate; MAX_VERTICAL]> {
    let mut coefficients = [const { Coordinate::ZERO }; MAX_VERTICAL];
    let mut index = 0;
    while index < order {
        coefficients[index] = interpolate(vertices(row, index), exponent, weights)?;
        index += 1;
    }
    Ok(coefficients)
}

fn accumulate_gram_row(
    mut sum: Form,
    coordinate: &Coordinate,
    coefficients: &[Coordinate; MAX_VERTICAL],
    gram_row: &[i64; MAX_VERTICAL],
    order: usize,
) -> Calc<Form> {
    let mut j = 0;
    while j < order {
        let factor = gram_row[j];
        if factor != 0 {
            let product: Form = coordinate.multiply(&coefficients[j])?;
            let term = product.scale_word(factor.unsigned_abs())?;
            sum = if factor < 0 {
                sum.subtract(&term)?
            } else {
                sum.add(&term)?
            };
        }
        j += 1;
    }
    Ok(sum)
}

fn phase_form(
    row: &RowWords,
    order: usize,
    exponent: i32,
    weights: &TimeWeights,
    gram: &Gram,
) -> Calc<Form> {
    let coefficients = interpolate_row(row, order, exponent, weights)?;
    let mut sum = Form::ZERO;
    let mut i = 0;
    while i < order {
        sum = accumulate_gram_row(sum, &coefficients[i], &coefficients, &gram[i], order)?;
        i += 1;
    }
    Ok(sum)
}

fn positive_parts(word: u64) -> Calc<Parts> {
    let value = parts(word).ok_or(Capacity)?;
    if value.negative || value.mantissa == 0 {
        return Err(Capacity);
    }
    Ok(value)
}

struct PhysicalScale {
    mantissa: Register<5>,
    exponent: i32,
}

fn physical_scale(parameters: [u64; 6]) -> Calc<PhysicalScale> {
    let h = positive_parts(parameters[0])?;
    let k0 = positive_parts(parameters[5])?;
    let k = Register::from_limbs([k0.mantissa]);
    let k2: Register<2> = arithmetic::multiply(&k, &k)?;
    let k4: Register<4> = arithmetic::multiply(&k2, &k2)?;
    let mantissa = arithmetic::multiply(&k4, &Register::from_limbs([h.mantissa]))?;
    Ok(PhysicalScale {
        mantissa,
        exponent: h.exponent + 4 * k0.exponent,
    })
}

fn wave_factor(wave: [i32; 2]) -> Calc<u64> {
    let x = u64::from(wave[0].unsigned_abs());
    let y = u64::from(wave[1].unsigned_abs());
    let squared = x * x + y * y;
    squared.checked_mul(squared).ok_or(Capacity)
}

fn modal_enstrophy(
    rows: &[RowWords; 2],
    order: usize,
    exponent: i32,
    weights: &TimeWeights,
    gram: &Gram,
    physical: &PhysicalScale,
) -> Calc<Numerator> {
    let cosine = phase_form(&rows[0], order, exponent, weights, gram)?;
    let sine = phase_form(&rows[1], order, exponent, weights, gram)?;
    let form = cosine.add(&sine)?;
    if form.negative {
        return Err(Capacity);
    }
    let factor = wave_factor(rows[0].integer_wave)?;
    let weighted = arithmetic::mul_word(&form.magnitude, factor)?;
    arithmetic::multiply(&weighted, &physical.mantissa)
}

pub(super) fn evaluate(words: &VerticalEnstrophyWords) -> Calc<Components> {
    let base = &words.rows[0][0];
    let order = base.order[1];
    if order == 0 || order > MAX_VERTICAL {
        return Err(Capacity);
    }
    let weights = time_weights(words.time, base.temporal.stages)?;
    let exponent = coefficient_exponent(words, order)?;
    let gram = gram_matrix(order)?;
    let physical = physical_scale(base.parameters)?;
    let first = modal_enstrophy(&words.rows[0], order, exponent, &weights, &gram, &physical)?;
    let second = modal_enstrophy(&words.rows[1], order, exponent, &weights, &gram, &physical)?;
    let third = modal_enstrophy(&words.rows[2], order, exponent, &weights, &gram, &physical)?;
    let total = arithmetic::add(&arithmetic::add(&first, &second)?, &third)?;
    Ok(Components {
        modes: [first, second, third],
        total,
        binary_exponent: 2 * (exponent - weights.fractional_bits) + physical.exponent
            - GRAM_BINARY_SHIFT
            - 1,
    })
}

pub(super) mod endpoint;

/// Shared exact interpolation of finite receipt words in cell-local time.
pub(in crate::free_surface::response) struct CellInterpolation(TimeWeights);

impl CellInterpolation {
    pub(in crate::free_surface::response) fn new(time: CellLocalTime, stages: usize) -> Calc<Self> {
        Ok(Self(time_weights(time, stages)?))
    }

    pub(in crate::free_surface::response) const fn denominator_exponent(&self) -> i32 {
        self.0.fractional_bits
    }

    pub(in crate::free_surface::response) fn at(
        &self,
        words: [u64; 3],
        exponent: i32,
    ) -> Calc<Coordinate> {
        interpolate(words, exponent, &self.0)
    }
}

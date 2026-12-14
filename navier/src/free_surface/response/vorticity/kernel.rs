//! Denominator-cleared evaluation of the original space and time polynomials.

use super::super::residual::{
    Parts,
    arithmetic::{self, Capacity, Integer},
    parts,
};
use super::super::vertical_enstrophy::CellInterpolation;
use super::super::{MAX_VERTICAL, poloidal_coefficient, transverse_coefficient};
use super::{
    Denominator, MODES, RowWords, VORTICITY_NUMERATOR_LIMBS, VorticityCoefficient, VorticityDepth,
    VorticityInterval, VorticityMode, VorticityWords,
};
use crate::free_surface::phase::{self, PhaseEnclosure, Q48Interval, TurnCoordinate};
use crate::reference::Register;

type Calc<T> = Result<T, Capacity>;

// At the common dyadic exponent -1074 a finite binary64 word needs at
// most 2098 magnitude bits. The exact Radau weights need at most 2153 bits,
// so each signed interpolant (three weighted words) fits in 67 limbs.
const COEFFICIENT_EXPONENT: i32 = -1074;
const COORDINATE_LIMBS: usize = 67;
const POLYNOMIAL_LIMBS: usize = 68;
const JET_LIMBS: usize = 220;
const DEGREE: usize = MAX_VERTICAL + 1;
const POWERS: usize = DEGREE + 1;
// Divisible by every beta denominator j*(j-1) (2<=j<=9) and every chi
// denominator j (1<=j<=8).
const SHAPE_DENOMINATOR: u64 = 2520;
// The normalized Q48 phase words are composed over lcm(1, 4, 5).
const POINT_WAVE_DENOMINATOR: u64 = 20;

// Each polynomial place gets fewer than 37 additional bits for basis scaling
// and summation. Depth Horner needs at most 9*1074+4 more bits, including
// aligned derivatives. Physical multiplication adds at most 212 mantissa
// bits and aligning adds at most 4296 bits, the greatest possible distance
// between 0, 2*e_k+2*e_h and 2*e_k+e_h. Wave factors, signed sums and the
// Q48 point enclosure use fewer than 70 additional bits together.
const _: () = assert!(64 * JET_LIMBS >= 4253 + 37 + 9 * 1074 + 4);
const _: () = assert!(64 * VORTICITY_NUMERATOR_LIMBS >= 4253 + 37 + 9 * 1074 + 4 + 212 + 4296 + 70);
const _: () = assert!(MAX_VERTICAL == 8 && MODES == 3);

type Coordinate = Integer<COORDINATE_LIMBS>;
type Place = Integer<POLYNOMIAL_LIMBS>;
type Polynomial = [Place; POWERS];
type Jet = Integer<JET_LIMBS>;
type Wide = Integer<VORTICITY_NUMERATOR_LIMBS>;

fn vertices(row: &RowWords, index: usize, transverse: bool) -> [u64; 3] {
    if transverse {
        [
            row.source_transverse[index],
            row.stage_transverse[0][index],
            row.stage_transverse[1][index],
        ]
    } else {
        [
            row.source_poloidal[index],
            row.stage_poloidal[0][index],
            row.stage_poloidal[1][index],
        ]
    }
}

fn signed_scale<const N: usize>(value: &Integer<N>, factor: i64) -> Calc<Integer<N>> {
    let scaled = value.scale_word(factor.unsigned_abs())?;
    if factor < 0 {
        Ok(scaled.negate())
    } else {
        Ok(scaled)
    }
}

#[allow(clippy::manual_is_multiple_of)] // Extract the checked scalar division directly.
fn shape_factor(index: usize, power: usize, transverse: bool) -> Calc<i64> {
    if transverse && power == DEGREE {
        return Ok(0);
    }
    let coefficient = if transverse {
        transverse_coefficient(index, power)
    } else {
        poloidal_coefficient(index, power)
    }
    .ok_or(Capacity)?;
    let denominator = u64::from(coefficient.denominator);
    if denominator == 0 || SHAPE_DENOMINATOR % denominator != 0 {
        return Err(Capacity);
    }
    coefficient
        .numerator
        .checked_mul((SHAPE_DENOMINATOR / denominator) as i64)
        .ok_or(Capacity)
}

fn add_shape(
    polynomial: &Polynomial,
    coordinate: &Place,
    index: usize,
    transverse: bool,
) -> Calc<Polynomial> {
    let mut result = [const { Place::ZERO }; POWERS];
    let mut power = 0;
    while power < POWERS {
        let factor = shape_factor(index, power, transverse)?;
        let term = signed_scale(coordinate, factor)?;
        result[power] = polynomial[power].add(&term)?;
        power += 1;
    }
    Ok(result)
}

fn phase_polynomial(
    row: &RowWords,
    time: &CellInterpolation,
    transverse: bool,
) -> Calc<Polynomial> {
    let order = row.order[if transverse { 1 } else { 0 }];
    let mut polynomial = [const { Place::ZERO }; POWERS];
    let mut index = 0;
    while index < order {
        let coordinate: Coordinate =
            time.at(vertices(row, index, transverse), COEFFICIENT_EXPONENT)?;
        let coordinate: Place = coordinate.widen()?;
        polynomial = add_shape(&polynomial, &coordinate, index, transverse)?;
        index += 1;
    }
    Ok(polynomial)
}

fn shifted<const L: usize, const O: usize>(value: &Integer<L>, shift: usize) -> Calc<Integer<O>> {
    let mut limbs = [0; O];
    let mut index = shift / 64;
    let end = index + L + 1; // The shifted register can have one extra limb.
    let mut spill = 0;
    while index < end {
        let word = value.magnitude.shifted_limb(shift, index);
        if index < O {
            limbs[index] = word;
        } else {
            spill |= word;
        }
        index += 1;
    }
    if spill != 0 {
        return Err(Capacity);
    }
    Ok(Integer::signed(Register::from_limbs(limbs), value.negative))
}

struct Depth {
    mantissa: u64,
    fraction: usize,
}

#[allow(clippy::manual_range_contains)] // Keep scalar admission in the extracted graph.
fn depth_parts(depth: VorticityDepth) -> Calc<Depth> {
    let value = parts(depth.bits()).ok_or(Capacity)?;
    let fraction = if value.mantissa == 0 {
        0
    } else {
        -value.exponent
    };
    if fraction < 0 || fraction > 1074 {
        return Err(Capacity);
    }
    Ok(Depth {
        mantissa: value.mantissa,
        fraction: fraction as usize,
    })
}

// Each result, even a derivative, is aligned to the same -9*f depth exponent.
fn depth_jet(polynomial: &Polynomial, depth: &Depth, derivative: usize) -> Calc<Jet> {
    let mut power = POWERS;
    let mut shift = 0;
    let mut value = Jet::ZERO;
    while power > derivative {
        power -= 1;
        let factor = if derivative == 0 {
            1
        } else if derivative == 1 {
            power
        } else {
            power * (power - 1)
        };
        let coefficient = polynomial[power].scale_word(factor as u64)?;
        let term = shifted(&coefficient, shift)?;
        value = value.scale_word(depth.mantissa)?.add(&term)?;
        shift += depth.fraction;
    }
    shifted(&value, derivative * depth.fraction)
}

struct Jets {
    w: Jet,
    w_rr: Jet,
    b: Jet,
    b_r: Jet,
}

fn phase_jets(row: &RowWords, time: &CellInterpolation, depth: &Depth) -> Calc<Jets> {
    if row.order[0] > MAX_VERTICAL || row.order[1] > MAX_VERTICAL {
        return Err(Capacity);
    }
    let poloidal = phase_polynomial(row, time, false)?;
    let transverse = phase_polynomial(row, time, true)?;
    Ok(Jets {
        w: depth_jet(&poloidal, depth, 0)?,
        w_rr: depth_jet(&poloidal, depth, 2)?,
        b: depth_jet(&transverse, depth, 0)?,
        b_r: depth_jet(&transverse, depth, 1)?,
    })
}

fn positive_parts(word: u64) -> Calc<Parts> {
    let value = parts(word).ok_or(Capacity)?;
    if value.negative || value.mantissa == 0 {
        return Err(Capacity);
    }
    Ok(value)
}

struct PhysicalScale {
    h: u64,
    k0: u64,
    w_shift: usize,
    w_rr_shift: usize,
    b_r_shift: usize,
    horizontal_exponent: i32,
    vertical_exponent: i32,
}

fn physical_scale(parameters: [u64; 6], field_exponent: i32) -> Calc<PhysicalScale> {
    let h = positive_parts(parameters[0])?;
    let k0 = positive_parts(parameters[5])?;
    let w_power = 2 * (k0.exponent + h.exponent);
    let b_r_power = 2 * k0.exponent + h.exponent;
    let base = w_power.min(b_r_power).min(0);
    Ok(PhysicalScale {
        h: h.mantissa,
        k0: k0.mantissa,
        w_shift: (w_power - base) as usize,
        w_rr_shift: (-base) as usize,
        b_r_shift: (b_r_power - base) as usize,
        horizontal_exponent: field_exponent + base - k0.exponent - 2 * h.exponent,
        vertical_exponent: field_exponent + 2 * k0.exponent,
    })
}

fn wave_square(wave: [i32; 2]) -> u64 {
    let x = u64::from(wave[0].unsigned_abs());
    let y = u64::from(wave[1].unsigned_abs());
    x * x + y * y
}

fn with_wave_square(value: &Jet, scale: &PhysicalScale, norm: u64) -> Calc<Wide> {
    let value: Wide = value.widen()?;
    value
        .scale_word(scale.k0)?
        .scale_word(scale.k0)?
        .scale_word(norm)
}

fn horizontal_denominator(scale: &PhysicalScale, norm: u64) -> Calc<Denominator> {
    let shape = arithmetic::natural(SHAPE_DENOMINATOR)?;
    let mode = arithmetic::mul_word(&shape, norm)?;
    let kh = arithmetic::mul_word(&arithmetic::mul_word(&mode, scale.k0)?, scale.h)?;
    arithmetic::mul_word(&kh, scale.h)
}

fn assemble_phase(
    same: &Jets,
    other: &Jets,
    phase: usize,
    wave: [i32; 2],
    scale: &PhysicalScale,
) -> Calc<[VorticityCoefficient; 3]> {
    // With n the integer wave and s = n·n, put the two horizontal terms
    // over s*k0*h^2. The opposite real phase supplies T(c,s) = (s,-c).
    let norm = wave_square(wave);
    if norm == 0 {
        return Err(Capacity);
    }
    let w = with_wave_square(&other.w, scale, norm)?
        .scale_word(scale.h)?
        .scale_word(scale.h)?;
    let w: Wide = shifted(&w, scale.w_shift)?;
    let w_rr: Wide = shifted(&other.w_rr, scale.w_rr_shift)?;
    let poloidal = w_rr.subtract(&w)?;
    let b_r = with_wave_square(&same.b_r, scale, norm)?.scale_word(scale.h)?;
    let b_r: Wide = shifted(&b_r, scale.b_r_shift)?;
    let b = with_wave_square(&other.b, scale, norm)?;
    let (poloidal, z) = if phase == 0 {
        (poloidal, b)
    } else {
        (poloidal.negate(), b.negate())
    };
    let nx = i64::from(wave[0]);
    let ny = i64::from(wave[1]);
    let x = signed_scale(&poloidal, -ny)?.subtract(&signed_scale(&b_r, nx)?)?;
    let y = signed_scale(&poloidal, nx)?.subtract(&signed_scale(&b_r, ny)?)?;
    let denominator = horizontal_denominator(scale, norm)?;
    Ok([
        VorticityCoefficient {
            signed_numerator: x,
            denominator: denominator.clone(),
            binary_exponent: scale.horizontal_exponent,
        },
        VorticityCoefficient {
            signed_numerator: y,
            denominator,
            binary_exponent: scale.horizontal_exponent,
        },
        VorticityCoefficient {
            signed_numerator: z,
            denominator: arithmetic::natural(SHAPE_DENOMINATOR)?,
            binary_exponent: scale.vertical_exponent,
        },
    ])
}

fn mode(
    rows: &[RowWords; 2],
    time: &CellInterpolation,
    depth: &Depth,
    scale: &PhysicalScale,
) -> Calc<VorticityMode> {
    let cosine = phase_jets(&rows[0], time, depth)?;
    let sine = phase_jets(&rows[1], time, depth)?;
    let wave = rows[0].integer_wave;
    Ok(VorticityMode {
        wave,
        cosine: assemble_phase(&cosine, &sine, 0, wave, scale)?,
        sine: assemble_phase(&sine, &cosine, 1, wave, scale)?,
    })
}

pub(super) fn evaluate(words: &VorticityWords) -> Calc<[VorticityMode; MODES]> {
    let row = &words.rows[0][0];
    let time = CellInterpolation::new(words.time, row.temporal.stages)?;
    let depth = depth_parts(words.depth)?;
    let field_exponent =
        COEFFICIENT_EXPONENT - time.denominator_exponent() - (DEGREE * depth.fraction) as i32;
    let scale = physical_scale(row.parameters, field_exponent)?;
    Ok([
        mode(&words.rows[0], &time, &depth, &scale)?,
        mode(&words.rows[1], &time, &depth, &scale)?,
        mode(&words.rows[2], &time, &depth, &scale)?,
    ])
}

#[allow(clippy::manual_is_multiple_of)] // Extract the checked scalar division directly.
fn point_factor(wave: [i32; 2], axis: usize) -> Calc<u64> {
    if axis == 2 {
        return Ok(1);
    }
    let norm = wave_square(wave);
    if norm == 0 || POINT_WAVE_DENOMINATOR % norm != 0 {
        return Err(Capacity);
    }
    Ok(POINT_WAVE_DENOMINATOR / norm)
}

fn interval_terms(
    coefficient: &VorticityCoefficient,
    interval: Q48Interval,
    factor: u64,
) -> Calc<(Wide, Wide)> {
    let numerator = coefficient.signed_numerator.scale_word(factor)?;
    let first = signed_scale(&numerator, interval.lower_q48())?;
    let second = signed_scale(&numerator, interval.upper_q48())?;
    if numerator.negative {
        Ok((second, first))
    } else {
        Ok((first, second))
    }
}

fn point_mode(
    mode: &VorticityMode,
    phase: PhaseEnclosure,
    axis: usize,
    lower: &Wide,
    upper: &Wide,
) -> Calc<(Wide, Wide)> {
    let factor = point_factor(mode.wave, axis)?;
    let (cosine_lower, cosine_upper) = interval_terms(&mode.cosine[axis], phase.cosine(), factor)?;
    let (sine_lower, sine_upper) = interval_terms(&mode.sine[axis], phase.sine(), factor)?;
    Ok((
        lower.add(&cosine_lower)?.add(&sine_lower)?,
        upper.add(&cosine_upper)?.add(&sine_upper)?,
    ))
}

fn point_axis(
    modes: &[VorticityMode; MODES],
    phases: &[PhaseEnclosure; MODES],
    axis: usize,
) -> Calc<VorticityInterval> {
    let (lower, upper) = point_mode(&modes[0], phases[0], axis, &Wide::ZERO, &Wide::ZERO)?;
    let (lower, upper) = point_mode(&modes[1], phases[1], axis, &lower, &upper)?;
    let (lower, upper) = point_mode(&modes[2], phases[2], axis, &lower, &upper)?;
    let base_coefficient = &modes[0].cosine[axis];
    let denominator = arithmetic::mul_word(
        &base_coefficient.denominator,
        point_factor(modes[0].wave, axis)?,
    )?;
    let binary_exponent = base_coefficient.binary_exponent - 48;
    Ok(VorticityInterval {
        lower: VorticityCoefficient {
            signed_numerator: lower,
            denominator: denominator.clone(),
            binary_exponent,
        },
        upper: VorticityCoefficient {
            signed_numerator: upper,
            denominator,
            binary_exponent,
        },
    })
}

pub(super) fn evaluate_point(
    modes: &[VorticityMode; MODES],
    point: [TurnCoordinate; 2],
) -> Calc<[VorticityInterval; 3]> {
    let phases = [
        phase::evaluate(modes[0].wave, point),
        phase::evaluate(modes[1].wave, point),
        phase::evaluate(modes[2].wave, point),
    ];
    Ok([
        point_axis(modes, &phases, 0)?,
        point_axis(modes, &phases, 1)?,
        point_axis(modes, &phases, 2)?,
    ])
}

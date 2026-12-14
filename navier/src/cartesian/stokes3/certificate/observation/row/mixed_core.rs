//! Directed mixed-pressure costs for the fixed core and X-normal patch.

use super::kernel::root_ceil;

const PI_DENOMINATOR: i128 = 100_000;
const PI_LOWER: i128 = 314_159;
const PI_UPPER: i128 = 314_160;
const CUTOFF: i128 = 300 * PI_DENOMINATOR; // 15 times the physical cutoff 20.
const CUTOFF_SQ: i128 = CUTOFF * CUTOFF;
const Q16: i128 = 1 << 16;
const Q40: i128 = 1 << 40;
const HALF_WIDTHS: [i32; 3] = [6, 9, 15];
const Y_COUNT: i32 = 2 * HALF_WIDTHS[1] + 1;
const Z_COUNT: i32 = 2 * HALF_WIDTHS[2] + 1;
const BOX_POINTS: i32 = (2 * HALF_WIDTHS[0] + 1) * Y_COUNT * Z_COUNT;
const CANDIDATE_COUNT: u16 = 584;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Refusal {
    OutsideBox,
    Arithmetic,
    TraversalCount,
    Price,
}

#[derive(Clone, Copy)]
struct Core {
    mode: [i32; 3],
    // Sine amplitudes have denominator 200. The two Fourier magnitudes use 400.
    amplitude: [i128; 3],
}

const CORE: [Core; 3] = [
    Core {
        mode: [1, 1, 1],
        amplitude: [20, -60, 50],
    },
    Core {
        mode: [1, -1, 2],
        amplitude: [10, 45, 25],
    },
    Core {
        mode: [2, 1, -1],
        amplitude: [8, -12, 20],
    },
];

impl Core {
    fn reflected(self) -> Self {
        let [x, y, z] = self.mode;
        // Only the three fixed mode words reach this branch. Conjugation changes
        // the coefficient phase and preserves the absolute dot used below.
        Self {
            mode: [-x, -y, -z],
            ..self
        }
    }
}

fn add(left: i128, right: i128) -> Result<i128, Refusal> {
    left.checked_add(right).ok_or(Refusal::Arithmetic)
}

fn mul(left: i128, right: i128) -> Result<i128, Refusal> {
    left.checked_mul(right).ok_or(Refusal::Arithmetic)
}

fn wave([x, y, z]: [i32; 3]) -> [i128; 3] {
    [15 * i128::from(x), 10 * i128::from(y), 6 * i128::from(z)]
}

fn dot([x, y, z]: [i128; 3], [a, b, c]: [i128; 3]) -> Result<i128, Refusal> {
    add(add(mul(x, a)?, mul(y, b)?)?, mul(z, c)?)
}

#[derive(Clone, Copy)]
struct Input {
    mode: [i32; 3],
    wave: [i128; 3],
    square: i128,
}

fn screen(mode: [i32; 3]) -> Result<Option<Input>, Refusal> {
    let [x, y, z] = mode;
    let [nx, ny, nz] = HALF_WIDTHS;
    if x < -nx || x > nx || y < -ny || y > ny || z < -nz || z > nz {
        return Err(Refusal::OutsideBox);
    }
    // The box check bounds each adjugate row between -96 and 96.
    if mode == [0, 0, 0]
        || (-x + 5 * y + 3 * z) % 7 != 0
        || (2 * x - 3 * y + z) % 7 != 0
        || (3 * x - y - 2 * z) % 7 != 0
    {
        return Ok(None);
    }

    let wave = wave(mode);
    let square = dot(wave, wave)?;
    let upper = mul(PI_UPPER * PI_UPPER, square)?;
    if upper > CUTOFF_SQ && mul(PI_LOWER * PI_LOWER, square)? > CUTOFF_SQ {
        return Ok(None);
    }
    // Equality and any straddler of the two outward comparisons are retained.
    Ok(Some(Input { mode, wave, square }))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Ratio {
    numerator: i128,
    denominator: i128,
}

impl Ratio {
    fn lifted_numerator(self) -> Result<i128, Refusal> {
        if self.numerator < 0 || self.denominator <= 0 {
            return Err(Refusal::Arithmetic);
        }
        add(self.numerator, self.denominator - 1)
    }

    fn ceil(self) -> Result<i128, Refusal> {
        Ok(self.lifted_numerator()? / self.denominator)
    }
}

fn sinc_upper(coordinate: i32, span_num: i128, span_den: i128) -> Result<Ratio, Refusal> {
    let numerator = mul(span_den, PI_DENOMINATOR)?;
    let denominator = mul(
        mul(i128::from(coordinate.unsigned_abs()), span_num)?,
        PI_LOWER,
    )?;
    Ok(if denominator <= numerator {
        Ratio {
            numerator: 1,
            denominator: 1,
        }
    } else {
        Ratio {
            numerator,
            denominator,
        }
    })
}

fn projected_q16(input: Input, source: [i128; 3]) -> Result<i128, Refusal> {
    let source_square = dot(source, source)?;
    let pairing = dot(source, input.wave)?;
    let gram = mul(source_square, input.square)?
        .checked_sub(mul(pairing, pairing)?)
        .ok_or(Refusal::Arithmetic)?;
    let lifted = Ratio {
        numerator: mul(gram, Q16 * Q16)?,
        denominator: input.square,
    }
    .ceil()?;
    if lifted >= 1_i128 << 126 {
        return Err(Refusal::Arithmetic);
    }
    Ok(root_ceil(lifted))
}

/// Unrounded, nonnegative Q40 operands of one active signed shifted term.
fn term_ratio(input: Input, core: Core) -> Result<Option<Ratio>, Refusal> {
    let [x, y, z] = input.mode;
    let [mx, my, mz] = core.mode;
    // The screened input is within HALF_WIDTHS and each source coordinate is
    // at most two in magnitude. The shifted coordinates fit i32.
    let shifted = [x + mx, y + my, z + mz];
    let output = wave(shifted);
    let output_square = dot(output, output)?;
    if output_square == 0 {
        return Ok(None);
    }

    let projected = projected_q16(input, wave(core.mode))?;
    let y_sinc = sinc_upper(shifted[1], 4, 15)?;
    let z_sinc = sinc_upper(shifted[2], 6, 25)?;
    let magnitude = dot(output, core.amplitude)?
        .checked_abs()
        .ok_or(Refusal::Arithmetic)?;
    // Two mixed pressure orders times the physical area 24/25, the two sinc
    // factors, and the projected norm. The common pi/15 scale cancels.
    let numerator = mul(
        mul(
            mul(mul(48, y_sinc.numerator)?, z_sinc.numerator)?,
            magnitude,
        )?,
        mul(projected, Q40)?,
    )?;
    let denominator = mul(
        mul(mul(mul(25, y_sinc.denominator)?, z_sinc.denominator)?, 400)?,
        mul(output_square, Q16)?,
    )?;
    Ok(Some(Ratio {
        numerator,
        denominator,
    }))
}

fn term_q40(input: Input, core: Core) -> Result<i128, Refusal> {
    match term_ratio(input, core)? {
        Some(ratio) => ratio.ceil(),
        None => Ok(0),
    }
}

fn pair_q40(input: Input, core: Core) -> Result<i128, Refusal> {
    add(term_q40(input, core.reflected())?, term_q40(input, core)?)
}

/// Selected arithmetic boundary. A skipped mode has no cost.
fn mixed_core_q40(mode: [i32; 3]) -> Result<Option<i128>, Refusal> {
    let Some(input) = screen(mode)? else {
        return Ok(None);
    };
    let [first, second, third] = CORE;
    let total = add(
        add(pair_q40(input, first)?, pair_q40(input, second)?)?,
        pair_q40(input, third)?,
    )?;
    Ok(Some(total))
}

fn input_at(index: i32) -> [i32; 3] {
    let [nx, ny, nz] = HALF_WIDTHS;
    [
        index / (Y_COUNT * Z_COUNT) - nx,
        (index / Z_COUNT) % Y_COUNT - ny,
        index % Z_COUNT - nz,
    ]
}

#[derive(Debug, Eq, PartialEq)]
struct Maximum {
    count: u16,
    q40: i128,
}

/// At most 7,657 screens and six term probes per screen. Each admitted
/// projection uses the existing 63-step integer square root. The traversal
/// has no allocation, external state, or caller-provided geometry.
fn fixture_maximum() -> Result<Maximum, Refusal> {
    let mut count = 0_u16;
    let mut peak = 0;
    for index in 0..BOX_POINTS {
        if let Some(cost) = mixed_core_q40(input_at(index))? {
            count = count.checked_add(1).ok_or(Refusal::TraversalCount)?;
            if cost > peak {
                peak = cost;
            }
        }
    }
    if count != CANDIDATE_COUNT {
        return Err(Refusal::TraversalCount);
    }
    if mul(100, peak)? >= 46 * Q40 {
        return Err(Refusal::Price);
    }
    Ok(Maximum { count, q40: peak })
}

#[cfg(test)]
mod tests;

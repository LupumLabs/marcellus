//! Complete original-word endpoint reconstruction and denominator-cleared balance.
use super::*;
use residual::{arithmetic, bit_length, parts, scaled_small};

type Calc<T> = Result<T, arithmetic::Capacity>;
type Signed = Integer<160>;
type Natural = Register<160>;

const INPUT_WORDS: usize = 9 + 3 * MAX_VERTICAL;

#[derive(Debug)]
pub(super) struct Inputs {
    /// h,rho,mu,g,gamma,k0,dt,S, with each original word equal to its integer/S.
    pub(super) values: [Register<4>; 8],
    pub(super) fractional_bits: u32,
}

#[derive(Debug)]
pub(super) struct Jets {
    /// N*S, eta_ref*S, W_ref'(1)*S, W_ref'''(1)*S, and 2*dt_int*W_ref,t'(1).
    pub(super) normal: Signed,
    pub(super) height: Signed,
    pub(super) slope: Signed,
    pub(super) third: Signed,
    pub(super) rate_slope: Signed,
}

#[derive(Debug)]
pub(super) struct Factors {
    pub(super) normal: Natural,
    pub(super) restoring: Natural,
    pub(super) slope: Natural,
    pub(super) third: Natural,
    pub(super) rate: Natural,
    pub(super) denominator: Natural,
}

fn right(side: SurfaceNormalSide) -> bool {
    match side {
        SurfaceNormalSide::StartRight => false,
        SurfaceNormalSide::EndLeft => true,
    }
}

fn endpoint_word(row: &RowWords, index: usize, end: bool) -> u64 {
    if end {
        row.stage_poloidal[row.temporal.stages - 1][index]
    } else {
        row.source_poloidal[index]
    }
}

fn selected_word(words: &SurfaceNormalWords, index: usize) -> u64 {
    let row = &words.row;
    if index < 6 {
        row.parameters[index]
    } else if index == 6 {
        row.duration
    } else if index == 7 {
        row.original_load[usize::from(right(words.side))][0][words.phase]
    } else if index == 8 {
        if right(words.side) {
            row.stage_height[row.temporal.stages - 1]
        } else {
            row.source_height
        }
    } else {
        let index = index - 9;
        if index < MAX_VERTICAL {
            row.source_poloidal[index]
        } else if index < 2 * MAX_VERTICAL {
            row.stage_poloidal[0][index - MAX_VERTICAL]
        } else {
            row.stage_poloidal[1][index - 2 * MAX_VERTICAL]
        }
    }
}

fn valid_context(words: &SurfaceNormalWords) -> bool {
    let row = &words.row;
    if words.mode >= MODES || words.phase >= 2 {
        return false;
    }
    row.phase == words.phase
        && row.integer_wave == WAVES[words.mode]
        && row.stage == 0
        && matches!(row.equation, Equation::Kinematic)
        && row.order[0] >= 2
        && row.order[0] <= MAX_VERTICAL
        && row.order[1] >= 1
        && row.order[1] <= MAX_VERTICAL
        && (row.temporal == Method::BackwardEuler.descriptor()
            || row.temporal == Method::RadauIIA.descriptor())
}

pub(super) fn admit_words(words: &SurfaceNormalWords) -> Result<Inputs, SurfaceNormalRefusal> {
    if !valid_context(words) {
        return Err(SurfaceNormalRefusal::Context);
    }
    let mut minimum_exponent = 0;
    let mut maximum_top = 0;
    let mut index = 0;
    while index < INPUT_WORDS {
        let word = selected_word(words, index);
        let value = parts(word).ok_or(SurfaceNormalRefusal::Nonfinite { word: index })?;
        if index < 7 && (value.negative || value.mantissa == 0) {
            return Err(SurfaceNormalRefusal::Nonpositive { word: index });
        }
        if value.mantissa != 0 {
            minimum_exponent = minimum_exponent.min(value.exponent);
            maximum_top = maximum_top.max(value.exponent + bit_length(value.mantissa));
        }
        index += 1;
    }
    let fractional_bits = (-minimum_exponent) as u32;
    let integer_bits = (maximum_top + fractional_bits as i32) as u32;
    if fractional_bits >= SURFACE_NORMAL_INPUT_BITS || integer_bits > SURFACE_NORMAL_INPUT_BITS {
        return Err(SurfaceNormalRefusal::InputCapacity {
            fractional_bits,
            integer_bits,
        });
    }
    let values = scaled_inputs(words, fractional_bits)
        .map_err(|_| SurfaceNormalRefusal::ArithmeticCapacity)?;
    Ok(Inputs {
        values,
        fractional_bits,
    })
}

fn scaled_inputs(words: &SurfaceNormalWords, fractional_bits: u32) -> Calc<[Register<4>; 8]> {
    if fractional_bits >= SURFACE_NORMAL_INPUT_BITS {
        return Err(arithmetic::Capacity);
    }
    let mut values = [const { Register::ZERO }; 8];
    let mut index = 0;
    while index < 7 {
        values[index] = scaled_small(selected_word(words, index), fractional_bits)?.magnitude;
        index += 1;
    }
    let mut scale = [0; 4];
    scale[fractional_bits as usize / 64] = 1_u64 << (fractional_bits % 64);
    values[7] = Register::from_limbs(scale);
    Ok(values)
}

/// The same original-duration endpoint-rate numerator used by the detail kernel.
/// This integer divided by 2*dt_int is the physical-time coefficient rate.
pub(super) fn rate_numerator(
    row: &RowWords,
    index: usize,
    right: bool,
    bits: u32,
) -> Calc<Integer<64>> {
    if index >= MAX_VERTICAL {
        return Err(arithmetic::Capacity);
    }
    let source: Integer<64> = scaled_small(row.source_poloidal[index], bits)?.widen()?;
    let first: Integer<64> = scaled_small(row.stage_poloidal[0][index], bits)?.widen()?;
    if row.temporal.stages == 1 {
        return first.subtract(&source)?.scale_word(2);
    }
    if row.temporal.stages != 2 {
        return Err(arithmetic::Capacity);
    }
    let last: Integer<64> = scaled_small(row.stage_poloidal[1][index], bits)?.widen()?;
    if right {
        source
            .scale_word(4)?
            .subtract(&first.scale_word(9)?)?
            .add(&last.scale_word(5)?)
    } else {
        first
            .scale_word(9)?
            .subtract(&source.scale_word(8)?)?
            .subtract(&last)
    }
}

/// Exact top traces of the current integrated-Legendre poloidal basis.
fn top_weights(index: usize) -> (u64, u64) {
    match index {
        0 => (2, 0),
        1 => (1, 6),
        _ => (0, (index * (index + 1)) as u64),
    }
}

pub(super) fn reconstruct(words: &SurfaceNormalWords, inputs: &Inputs) -> Calc<Jets> {
    let normal = scaled_small(selected_word(words, 7), inputs.fractional_bits)?.widen()?;
    let height = scaled_small(selected_word(words, 8), inputs.fractional_bits)?.widen()?;
    reconstruct_terms(words, inputs, normal, height)
}

// Separate fallible preparation from the loop's final return for source translation.
fn reconstruct_terms(
    words: &SurfaceNormalWords,
    inputs: &Inputs,
    normal: Signed,
    height: Signed,
) -> Calc<Jets> {
    let mut jets = Jets {
        normal,
        height,
        slope: Signed::ZERO,
        third: Signed::ZERO,
        rate_slope: Signed::ZERO,
    };
    let mut index = 0;
    while index < words.row.order[0] {
        let (slope, third) = top_weights(index);
        let coefficient: Signed = scaled_small(
            endpoint_word(&words.row, index, right(words.side)),
            inputs.fractional_bits,
        )?
        .widen()?;
        jets.slope = jets.slope.add(&coefficient.scale_word(slope)?)?;
        jets.third = jets.third.add(&coefficient.scale_word(third)?)?;
        let rate: Signed =
            rate_numerator(&words.row, index, right(words.side), inputs.fractional_bits)?
                .widen()?;
        jets.rate_slope = jets.rate_slope.add(&rate.scale_word(slope)?)?;
        index += 1;
    }
    Ok(jets)
}

fn power(value: &Register<4>, count: usize) -> Calc<Natural> {
    if count > 7 {
        return Err(arithmetic::Capacity);
    }
    let mut result = arithmetic::natural(1)?;
    let mut index = 0;
    while index < count {
        result = arithmetic::multiply(&result, value)?;
        index += 1;
    }
    Ok(result)
}

pub(super) fn factors(inputs: &Inputs, m: u64) -> Calc<Factors> {
    if m != 1 && m != 4 && m != 5 {
        return Err(arithmetic::Capacity);
    }
    factors_admitted(inputs, m)
}

// Keep the checked arithmetic outside the mode guard's symbolic continuations.
fn factors_admitted(inputs: &Inputs, m: u64) -> Calc<Factors> {
    let [h, rho, mu, g, gamma, k0, duration, scale] = &inputs.values;
    let h2: Natural = arithmetic::multiply(h, h)?;
    let h3: Natural = arithmetic::multiply(&h2, h)?;
    let k2: Natural = arithmetic::mul_word(&arithmetic::multiply(k0, k0)?, m)?;
    let base: Natural = arithmetic::multiply(&k2, &h3)?;
    let base: Natural = arithmetic::mul_word(&arithmetic::multiply(&base, duration)?, 2)?;
    let normal = arithmetic::multiply(&base, &power(scale, 3)?)?;
    let mass_restoring: Natural = arithmetic::multiply(rho, g)?;
    let mass_restoring = arithmetic::multiply(&mass_restoring, scale)?;
    let capillary_restoring: Natural = arithmetic::multiply(gamma, &k2)?;
    let restoring: Natural = arithmetic::add(&mass_restoring, &capillary_restoring)?;
    let restoring = arithmetic::multiply(&base, &restoring)?;
    let slope: Natural = arithmetic::multiply(&k2, &h2)?;
    let slope: Natural = arithmetic::multiply(&slope, duration)?;
    let slope: Natural = arithmetic::multiply(&slope, mu)?;
    let slope = arithmetic::mul_word(&arithmetic::multiply(&slope, &power(scale, 3)?)?, 6)?;
    let third: Natural = arithmetic::multiply(mu, duration)?;
    let third = arithmetic::mul_word(&arithmetic::multiply(&third, &power(scale, 7)?)?, 2)?;
    let rate: Natural = arithmetic::multiply(rho, &h2)?;
    let rate = arithmetic::multiply(&rate, &power(scale, 6)?)?;
    let denominator = arithmetic::multiply(&base, &power(scale, 4)?)?;
    Ok(Factors {
        normal,
        restoring,
        slope,
        third,
        rate,
        denominator,
    })
}

/// D=2*m*k0_int²*h_int³*dt_int*S⁴; no rounded clock subtraction enters the rate.
pub(super) fn assemble(inputs: &Inputs, m: u64, jets: &Jets) -> Calc<Components> {
    let factors = factors(inputs, m)?;
    let applied_normal = jets.normal.scale::<160, 160>(&factors.normal)?;
    let restoring_normal = jets.height.scale::<160, 160>(&factors.restoring)?;
    let slope = jets.slope.scale::<160, 160>(&factors.slope)?;
    let third = jets.third.scale::<160, 160>(&factors.third)?;
    let rate = jets.rate_slope.scale::<160, 160>(&factors.rate)?;
    let reference_stress = slope.subtract(&third)?.add(&rate)?;
    let balance_center = applied_normal.subtract(&restoring_normal)?;
    let normal_defect = balance_center.subtract(&reference_stress)?;
    let denominator = NonZeroRegister::new(factors.denominator).ok_or(arithmetic::Capacity)?;
    Ok(Components {
        applied_normal,
        restoring_normal,
        reference_stress,
        balance_center,
        normal_defect,
        denominator,
    })
}

pub(super) fn evaluate(words: &SurfaceNormalWords) -> Result<Components, SurfaceNormalRefusal> {
    let inputs = admit_words(words)?;
    let jets = reconstruct(words, &inputs).map_err(|_| SurfaceNormalRefusal::ArithmeticCapacity)?;
    let m = match words.mode {
        0 => 1,
        1 => 4,
        2 => 5,
        _ => return Err(SurfaceNormalRefusal::Mode),
    };
    assemble(&inputs, m, &jets).map_err(|_| SurfaceNormalRefusal::ArithmeticCapacity)
}

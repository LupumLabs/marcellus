//! Denominator-cleared assembly. Every dyadic input is X/S, S=2^bits.

use super::*;
use residual::{arithmetic, bit_length, parts, scaled_small};

type Calc<T> = Result<T, arithmetic::Capacity>;
type Signed = Integer<160>;
type Natural = Register<160>;

pub(super) const BASIS_DENOMINATOR: u64 = 5_040;
const INPUT_WORDS: usize = 7 + 7 * MAX_VERTICAL;

#[derive(Debug)]
pub(super) struct Inputs {
    /// h,rho,mu,k0,old H,new H,r, followed by S.
    pub(super) values: [Register<4>; 8],
    pub(super) fractional_bits: u32,
}

#[derive(Debug)]
pub(super) struct Jets {
    pub(super) discarded_slope: Signed,
    pub(super) discarded_third: Signed,
    pub(super) discarded_rate: Signed,
    pub(super) retained_rate: Signed,
    pub(super) successor_rate: Signed,
}

#[derive(Debug)]
pub(super) struct Factors {
    pub(super) h3: Natural,
    pub(super) k2: Natural,
    pub(super) ab: Natural,
    pub(super) third_factor: Natural,
    pub(super) slope_factor: Natural,
    pub(super) rate_factor: Natural,
    pub(super) old_rate_factor: Natural,
}

#[derive(Debug)]
pub(super) struct Numerators {
    pub(super) discarded_pressure: Signed,
    pub(super) discarded_normal_stress: Signed,
    pub(super) signed_rate_jump: Signed,
    pub(super) pressure_jump: Signed,
    pub(super) normal_stress_jump: Signed,
    pub(super) pressure_jump_radius: Natural,
    pub(super) normal_stress_jump_radius: Natural,
}

fn selected_word(words: &DetailPressureWords, index: usize) -> u64 {
    if index < 7 {
        match index {
            0 => words.transfer.previous.parameters[0],
            1 => words.transfer.previous.parameters[1],
            2 => words.transfer.previous.parameters[2],
            3 => words.transfer.previous.parameters[5],
            4 => words.transfer.previous.duration,
            5 => words.successor.duration,
            _ => words.depth.bits,
        }
    } else {
        let index = index - 7;
        let i = index % MAX_VERTICAL;
        match index / MAX_VERTICAL {
            0 => words.transfer.previous.source_poloidal[i],
            1 => words.transfer.previous.stage_poloidal[0][i],
            2 => words.transfer.previous.stage_poloidal[1][i],
            3 => words.successor.source_poloidal[i],
            4 => words.successor.stage_poloidal[0][i],
            5 => words.successor.stage_poloidal[1][i],
            _ => words.transfer.discarded_poloidal[i],
        }
    }
}

fn valid_order(order: [usize; 2]) -> bool {
    order[0] >= 2 && order[0] <= MAX_VERTICAL && order[1] >= 1 && order[1] <= MAX_VERTICAL
}

fn valid_temporal(descriptor: TemporalDescriptor) -> bool {
    descriptor == Method::BackwardEuler.descriptor() || descriptor == Method::RadauIIA.descriptor()
}

/// The public wrapper captures these values; checks keep the arithmetic root
/// closed even when considered independently by source extraction.
fn valid_context(words: &DetailPressureWords) -> bool {
    let transfer = &words.transfer;
    let old = &transfer.previous;
    let next = &words.successor;
    if words.mode >= MODES || words.phase >= 2 {
        return false;
    }
    if old.parameters != next.parameters
        || old.integer_wave != WAVES[words.mode]
        || next.integer_wave != old.integer_wave
        || old.phase != words.phase
        || next.phase != words.phase
        || !valid_temporal(old.temporal)
        || !valid_temporal(next.temporal)
        || !valid_order(old.order)
        || !valid_order(transfer.source_order)
        || !valid_order(transfer.target_order)
        || !valid_order(transfer.source_surviving)
        || !valid_order(transfer.target_surviving)
        || next.order != transfer.target_order
        || next.start != transfer.endpoint_time
        || next.source_poloidal != transfer.retained_poloidal
        || next.source_transverse != transfer.retained_transverse
        || next.source_height != transfer.retained_height
    {
        return false;
    }
    if !valid_survivors(transfer) || !positive_parameters(old.parameters) {
        return false;
    }
    DetailDepth::from_bits(words.depth.bits).is_ok()
}

// Separate early-refusal loops keep their final boolean returns visible to the
// structured translation, without changing the context checks or their order.
fn valid_survivors(transfer: &DetailTransferWords) -> bool {
    let mut sector = 0;
    while sector < 2 {
        if transfer.source_surviving[sector] > transfer.previous.order[sector]
            || transfer.source_surviving[sector] > transfer.source_order[sector]
            || transfer.target_surviving[sector]
                != transfer.source_surviving[sector].min(transfer.target_order[sector])
        {
            return false;
        }
        sector += 1;
    }
    true
}

fn positive_parameters(parameters: [u64; 6]) -> bool {
    let mut parameter = 0;
    while parameter < 6 {
        let word = parameters[parameter];
        if word >> 63 != 0 || word == 0 || (word >> 52) & 2047 == 2047 {
            return false;
        }
        parameter += 1;
    }
    true
}

/// Exact common dyadic chart for only the words that enter the pressure formula.
/// Stored times, loads, transverse coefficients and height remain opaque context.
pub(super) fn admit_words(words: &DetailPressureWords) -> Result<Inputs, DetailPressureRefusal> {
    if !valid_context(words) {
        return Err(DetailPressureRefusal::Context);
    }
    let mut minimum_exponent = 0;
    let mut maximum_top = 0;
    let mut index = 0;
    while index < INPUT_WORDS {
        let word = selected_word(words, index);
        let value = parts(word).ok_or(DetailPressureRefusal::Nonfinite { word: index })?;
        if index < 6 && (value.negative || value.mantissa == 0) {
            return Err(DetailPressureRefusal::Nonpositive { word: index });
        }
        if value.mantissa != 0 {
            minimum_exponent = minimum_exponent.min(value.exponent);
            maximum_top = maximum_top.max(value.exponent + bit_length(value.mantissa));
        }
        index += 1;
    }
    let fractional_bits = (-minimum_exponent) as u32;
    let integer_bits = (maximum_top + fractional_bits as i32) as u32;
    if fractional_bits >= DETAIL_PRESSURE_INPUT_BITS || integer_bits > DETAIL_PRESSURE_INPUT_BITS {
        return Err(DetailPressureRefusal::InputCapacity {
            fractional_bits,
            integer_bits,
        });
    }
    let values = scaled_inputs(words, fractional_bits)
        .map_err(|_| DetailPressureRefusal::ArithmeticCapacity)?;
    Ok(Inputs {
        values,
        fractional_bits,
    })
}

// Keep this fallible fill in a separate loop scope from admission. Charon's
// structured continuation otherwise needs an unsupported outer-loop break.
fn scaled_inputs(words: &DetailPressureWords, fractional_bits: u32) -> Calc<[Register<4>; 8]> {
    if fractional_bits >= DETAIL_PRESSURE_INPUT_BITS {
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

/// Twice the original-duration rate, expressed using scaled coefficient words.
/// The quotient is this integer divided by 2*H_int; timestamps never enter it.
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

fn power(value: &Register<4>, count: usize) -> Calc<Natural> {
    if count > 9 {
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

fn monomials(inputs: &Inputs) -> Calc<[Natural; 9]> {
    let mut values = [const { Register::ZERO }; 9];
    let mut index = 0;
    while index < 9 {
        values[index] = arithmetic::multiply(
            &power(&inputs.values[6], index)?,
            &power(&inputs.values[7], 8 - index)?,
        )?;
        index += 1;
    }
    Ok(values)
}

/// The derivative numerator has common denominator L*S^8 for every shape.
pub(super) fn shape_jets(index: usize, monomials: &[Natural; 9]) -> Calc<[Signed; 2]> {
    Ok([
        shape_jet(index, 1, monomials)?,
        shape_jet(index, 3, monomials)?,
    ])
}

// One derivative per loop scope avoids an unsupported outer-loop continuation
// in the structured Charon input consumed by Aeneas.
#[allow(clippy::manual_is_multiple_of)] // Keep divisibility explicit in extracted arithmetic.
fn shape_jet(index: usize, derivative: usize, monomials: &[Natural; 9]) -> Calc<Signed> {
    if derivative != 1 && derivative != 3 {
        return Err(arithmetic::Capacity);
    }
    let mut jet = Signed::ZERO;
    let mut power = derivative;
    while power <= 9 {
        let coefficient = basis::poloidal_coefficient(index, power).ok_or(arithmetic::Capacity)?;
        let denominator = u64::from(coefficient.denominator);
        if denominator == 0 || BASIS_DENOMINATOR % denominator != 0 {
            return Err(arithmetic::Capacity);
        }
        let mut factor = BASIS_DENOMINATOR / denominator;
        let mut j = 0;
        while j < derivative {
            factor *= (power - j) as u64;
            j += 1;
        }
        let negative = coefficient.numerator < 0;
        let numerator = if negative {
            (-coefficient.numerator) as u64
        } else {
            coefficient.numerator as u64
        };
        let magnitude = arithmetic::mul_word(&monomials[power - derivative], factor)?;
        let magnitude = arithmetic::mul_word(&magnitude, numerator)?;
        jet = jet.add(&Signed::signed(magnitude, negative))?;
        power += 1;
    }
    Ok(jet)
}

pub(super) fn reconstruct(words: &DetailPressureWords, inputs: &Inputs) -> Calc<Jets> {
    let monomials = monomials(inputs)?;
    reconstruct_monomials(words, inputs, &monomials)
}

// Separate fallible monomial preparation from the loop's final return so the
// Aeneas prepass can retain the checked per-index early-return paths.
fn reconstruct_monomials(
    words: &DetailPressureWords,
    inputs: &Inputs,
    monomials: &[Natural; 9],
) -> Calc<Jets> {
    let mut jets = Jets {
        discarded_slope: Signed::ZERO,
        discarded_third: Signed::ZERO,
        discarded_rate: Signed::ZERO,
        retained_rate: Signed::ZERO,
        successor_rate: Signed::ZERO,
    };
    let old = &words.transfer.previous;
    let mut index = 0;
    while index < MAX_VERTICAL {
        let shape = shape_jets(index, monomials)?;
        let coefficient = scaled_small(
            words.transfer.discarded_poloidal[index],
            inputs.fractional_bits,
        )?;
        jets.discarded_slope = jets
            .discarded_slope
            .add(&shape[0].multiply(&coefficient)?)?;
        jets.discarded_third = jets
            .discarded_third
            .add(&shape[1].multiply(&coefficient)?)?;
        let old_rate = rate_numerator(old, index, true, inputs.fractional_bits)?;
        if index < words.transfer.source_surviving[0] {
            if index < words.transfer.target_surviving[0] {
                jets.retained_rate = jets.retained_rate.add(&shape[0].multiply(&old_rate)?)?;
            } else {
                jets.discarded_rate = jets.discarded_rate.add(&shape[0].multiply(&old_rate)?)?;
            }
        }
        if index < words.successor.order[0] {
            let new_rate = rate_numerator(&words.successor, index, false, inputs.fractional_bits)?;
            jets.successor_rate = jets.successor_rate.add(&shape[0].multiply(&new_rate)?)?;
        }
        index += 1;
    }
    Ok(jets)
}

// Keep each shared-loan/intermediate scope local for bounded source translation.
// These helpers preserve the original factor, numerator, denominator order.
pub(super) fn factors(inputs: &Inputs, m: u64) -> Calc<Factors> {
    if m != 1 && m != 4 && m != 5 {
        return Err(arithmetic::Capacity);
    }
    let [h, rho, mu, k0, old_duration, new_duration, _, scale] = &inputs.values;
    let h2: Natural = arithmetic::multiply(h, h)?;
    let h3: Natural = arithmetic::multiply(&h2, h)?;
    let k2: Natural = arithmetic::mul_word(&arithmetic::multiply(k0, k0)?, m)?;
    let ab: Natural = arithmetic::multiply(old_duration, new_duration)?;
    let viscosity: Natural = arithmetic::multiply(&arithmetic::mul_word(&ab, 2)?, mu)?;
    let third_factor: Natural = arithmetic::multiply(&viscosity, &power(scale, 4)?)?;
    let slope_factor: Natural = arithmetic::multiply(&viscosity, &k2)?;
    let slope_factor: Natural = arithmetic::multiply(&slope_factor, &h2)?;
    let rate_factor: Natural = arithmetic::multiply(rho, &h2)?;
    let rate_factor: Natural = arithmetic::multiply(&rate_factor, &power(scale, 3)?)?;
    let old_rate_factor: Natural = arithmetic::multiply(&rate_factor, new_duration)?;
    Ok(Factors {
        h3,
        k2,
        ab,
        third_factor,
        slope_factor,
        rate_factor,
        old_rate_factor,
    })
}

pub(super) fn numerators(inputs: &Inputs, jets: &Jets, factors: &Factors) -> Calc<Numerators> {
    let old_duration = &inputs.values[4];
    let new_duration = &inputs.values[5];
    let third = jets
        .discarded_third
        .scale::<160, 160>(&factors.third_factor)?;
    let slope = jets
        .discarded_slope
        .scale::<160, 160>(&factors.slope_factor)?;
    let old_rate = jets
        .discarded_rate
        .scale::<160, 160>(&factors.old_rate_factor)?;
    let discarded_pressure = third.subtract(&slope)?.subtract(&old_rate)?;
    let discarded_normal_stress = slope.scale_word(3)?.subtract(&third)?.add(&old_rate)?;
    let difference: Signed = jets.successor_rate.scale(old_duration)?;
    let difference = difference.subtract(&jets.retained_rate.scale(new_duration)?)?;
    let signed_rate_jump = difference.scale::<160, 160>(&factors.rate_factor)?;
    let pressure_jump = discarded_pressure.negate().subtract(&signed_rate_jump)?;
    let normal_stress_jump = discarded_normal_stress.negate().add(&signed_rate_jump)?;
    let pressure_jump_radius =
        arithmetic::add(&discarded_pressure.magnitude, &signed_rate_jump.magnitude)?;
    let normal_stress_jump_radius = arithmetic::add(
        &discarded_normal_stress.magnitude,
        &signed_rate_jump.magnitude,
    )?;
    Ok(Numerators {
        discarded_pressure,
        discarded_normal_stress,
        signed_rate_jump,
        pressure_jump,
        normal_stress_jump,
        pressure_jump_radius,
        normal_stress_jump_radius,
    })
}

pub(super) fn denominator(inputs: &Inputs, factors: &Factors) -> Calc<NonZeroRegister<160>> {
    let denominator: Natural = arithmetic::mul_word(&factors.ab, 2 * BASIS_DENOMINATOR)?;
    let denominator: Natural = arithmetic::multiply(&denominator, &factors.k2)?;
    let denominator: Natural = arithmetic::multiply(&denominator, &factors.h3)?;
    let denominator = arithmetic::multiply(&denominator, &power(&inputs.values[7], 9)?)?;
    NonZeroRegister::new(denominator).ok_or(arithmetic::Capacity)
}

/// D=2*A*B*L*m*K²*H³*S^9. No rational division or rounded matrices enter this root.
pub(super) fn assemble(inputs: &Inputs, m: u64, jets: &Jets) -> Calc<Components> {
    let factors = factors(inputs, m)?;
    let numerators = numerators(inputs, jets, &factors)?;
    let denominator = denominator(inputs, &factors)?;
    Ok(Components {
        discarded_pressure: numerators.discarded_pressure,
        discarded_normal_stress: numerators.discarded_normal_stress,
        signed_rate_jump: numerators.signed_rate_jump,
        pressure_jump: numerators.pressure_jump,
        normal_stress_jump: numerators.normal_stress_jump,
        denominator,
        pressure_jump_radius: numerators.pressure_jump_radius,
        normal_stress_jump_radius: numerators.normal_stress_jump_radius,
    })
}

pub(super) fn evaluate(words: &DetailPressureWords) -> Result<Components, DetailPressureRefusal> {
    let inputs = admit_words(words)?;
    let jets =
        reconstruct(words, &inputs).map_err(|_| DetailPressureRefusal::ArithmeticCapacity)?;
    let m = match words.mode {
        0 => 1,
        1 => 4,
        2 => 5,
        _ => return Err(DetailPressureRefusal::Mode),
    };
    assemble(&inputs, m, &jets).map_err(|_| DetailPressureRefusal::ArithmeticCapacity)
}

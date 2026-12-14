//! Complete original-word temporal reconstruction, Parseval partition and Q64 roots.
use super::*;
use residual::{arithmetic, bit_length, parts, scaled_small};
use std::cmp::Ordering;

type Natural = Register<96>;
type Signed = Integer<96>;
type Calc<T> = Result<T, arithmetic::Capacity>;
const INPUT_WORDS: usize = 19;

#[derive(Debug)]
pub(super) struct Inputs {
    k0: Register<4>,
    scale: Register<4>,
    fractional_bits: u32,
}
#[derive(Debug)]
pub(super) struct TimeChart {
    numerator: Register<17>,
    denominator: Register<17>,
}
#[derive(Debug)]
pub(super) struct EnergyTerms {
    full: Natural,
    retained: Natural,
    omitted: Natural,
    denominator: NonZeroRegister<96>,
}

fn positive(word: u64) -> bool {
    word >> 63 == 0 && word != 0 && (word >> 52) & 2047 != 2047
}

fn valid_base(words: &CatalogueObservationWords) -> bool {
    let row = &words.rows[0][0];
    if !(row.temporal == Method::BackwardEuler.descriptor()
        || row.temporal == Method::RadauIIA.descriptor())
    {
        return false;
    }
    if !positive(row.duration) {
        return false;
    }
    let mut index = 0;
    while index < 6 {
        if !positive(row.parameters[index]) {
            return false;
        }
        index += 1;
    }
    true
}

fn valid_row(words: &CatalogueObservationWords, mode: usize, phase: usize) -> bool {
    let base = &words.rows[0][0];
    let row = &words.rows[mode][phase];
    row.phase == phase
        && row.integer_wave == WAVES[mode]
        && row.stage == 0
        && matches!(row.equation, Equation::Kinematic)
        && row.order[0] >= 2
        && row.order[0] <= MAX_VERTICAL
        && row.order[1] >= 1
        && row.order[1] <= MAX_VERTICAL
        && row.parameters == base.parameters
        && row.order == base.order
        && row.temporal == base.temporal
        && row.start == base.start
        && row.duration == base.duration
        && row.stage_times == base.stage_times
        && row.original_load == words.rows[mode][0].original_load
}

fn valid_rows(words: &CatalogueObservationWords) -> bool {
    let mut index = 0;
    while index < 6 {
        if !valid_row(words, index / 2, index % 2) {
            return false;
        }
        index += 1;
    }
    true
}

fn selected_word(words: &CatalogueObservationWords, index: usize) -> u64 {
    if index == 0 {
        return words.rows[0][0].parameters[5];
    }
    let index = index - 1;
    let row = &words.rows[index / 6][(index / 3) % 2];
    match index % 3 {
        0 => row.source_height,
        1 => row.stage_height[0],
        _ => row.stage_height[1],
    }
}

pub(super) fn admit_words(
    words: &CatalogueObservationWords,
) -> Result<Inputs, CatalogueObservationRefusal> {
    if !valid_base(words) || !valid_rows(words) {
        return Err(CatalogueObservationRefusal::Context);
    }
    admit_scalars(words)
}

fn admit_scalars(words: &CatalogueObservationWords) -> Result<Inputs, CatalogueObservationRefusal> {
    let mut minimum_exponent = 0;
    let mut maximum_top = 0;
    let mut index = 0;
    while index < INPUT_WORDS {
        let value = parts(selected_word(words, index))
            .ok_or(CatalogueObservationRefusal::Nonfinite { word: index })?;
        if index == 0 && (value.negative || value.mantissa == 0) {
            return Err(CatalogueObservationRefusal::Nonpositive { word: index });
        }
        if value.mantissa != 0 {
            minimum_exponent = minimum_exponent.min(value.exponent);
            maximum_top = maximum_top.max(value.exponent + bit_length(value.mantissa));
        }
        index += 1;
    }
    let fractional_bits = (-minimum_exponent) as u32;
    let integer_bits = (maximum_top + fractional_bits as i32) as u32;
    if fractional_bits >= CATALOGUE_OBSERVATION_INPUT_BITS
        || integer_bits > CATALOGUE_OBSERVATION_INPUT_BITS
    {
        return Err(CatalogueObservationRefusal::InputCapacity {
            fractional_bits,
            integer_bits,
        });
    }
    scaled_inputs(words, fractional_bits)
        .map_err(|_| CatalogueObservationRefusal::ArithmeticCapacity)
}

fn scaled_inputs(words: &CatalogueObservationWords, fractional_bits: u32) -> Calc<Inputs> {
    if fractional_bits >= CATALOGUE_OBSERVATION_INPUT_BITS {
        return Err(arithmetic::Capacity);
    }
    let k0 = scaled_small(selected_word(words, 0), fractional_bits)?.magnitude;
    let mut scale = [0; 4];
    scale[fractional_bits as usize / 64] = 1_u64 << (fractional_bits % 64);
    Ok(Inputs {
        k0,
        scale: Register::from_limbs(scale),
        fractional_bits,
    })
}

pub(super) fn time_chart(time: CellLocalTime) -> Result<TimeChart, CatalogueObservationRefusal> {
    let magnitude = time.bits & 0x7fff_ffff_ffff_ffff;
    if magnitude > 0x3ff0_0000_0000_0000 || (time.bits >> 63 != 0 && magnitude != 0) {
        return Err(CatalogueObservationRefusal::Time);
    }
    let value = parts(time.bits).ok_or(CatalogueObservationRefusal::Time)?;
    let fractional_bits = if value.mantissa == 0 {
        0
    } else {
        (-value.exponent) as u32
    };
    let mut denominator = [0; 17];
    denominator[fractional_bits as usize / 64] = 1_u64 << (fractional_bits % 64);
    let numerator = arithmetic::natural(value.mantissa)
        .map_err(|_| CatalogueObservationRefusal::ArithmeticCapacity)?;
    Ok(TimeChart {
        numerator,
        denominator: Register::from_limbs(denominator),
    })
}

pub(super) fn temporal_weights(time: &TimeChart, stages: usize) -> Calc<[Signed; 3]> {
    if stages != 1 && stages != 2 {
        return Err(arithmetic::Capacity);
    }
    temporal_weights_admitted(time, stages)
}

fn temporal_weights_admitted(time: &TimeChart, stages: usize) -> Calc<[Signed; 3]> {
    let u2: Natural = arithmetic::multiply(&time.denominator, &time.denominator)?;
    let tu: Natural = arithmetic::multiply(&time.numerator, &time.denominator)?;
    let t2: Natural = arithmetic::multiply(&time.numerator, &time.numerator)?;
    let u2 = Signed::signed(u2, false);
    let tu = Signed::signed(tu, false);
    let t2 = Signed::signed(t2, false);
    if stages == 1 {
        Ok([
            u2.subtract(&tu)?.scale_word(2)?,
            tu.scale_word(2)?,
            Signed::ZERO,
        ])
    } else {
        let first = u2
            .subtract(&tu.scale_word(4)?)?
            .add(&t2.scale_word(3)?)?
            .scale_word(2)?;
        let middle = tu.subtract(&t2)?.scale_word(9)?;
        let last = t2.scale_word(3)?.subtract(&tu)?;
        Ok([first, middle, last])
    }
}

pub(super) fn height_denominator(inputs: &Inputs, time: &TimeChart) -> Calc<NonZeroRegister<96>> {
    let u2: Natural = arithmetic::multiply(&time.denominator, &time.denominator)?;
    let denominator = arithmetic::mul_word(&arithmetic::multiply(&inputs.scale, &u2)?, 2)?;
    NonZeroRegister::new(denominator).ok_or(arithmetic::Capacity)
}

fn height_numerator(row: &RowWords, bits: u32, weights: &[Signed; 3]) -> Calc<Signed> {
    let source = scaled_small(row.source_height, bits)?;
    let first = scaled_small(row.stage_height[0], bits)?;
    let last = scaled_small(row.stage_height[1], bits)?;
    let source: Signed = weights[0].multiply(&source)?;
    let first: Signed = weights[1].multiply(&first)?;
    let last: Signed = weights[2].multiply(&last)?;
    source.add(&first)?.add(&last)
}

pub(super) fn reconstruct(
    words: &CatalogueObservationWords,
    inputs: &Inputs,
    weights: &[Signed; 3],
) -> Calc<[Signed; 6]> {
    let mut heights = [const { Signed::ZERO }; 6];
    let mut index = 0;
    while index < 6 {
        heights[index] = height_numerator(
            &words.rows[index / 2][index % 2],
            inputs.fractional_bits,
            weights,
        )?;
        index += 1;
    }
    Ok(heights)
}

fn mode_factor(mode: usize) -> u64 {
    match mode {
        0 => 1,
        1 => 4,
        _ => 5,
    }
}

fn modal_energy(heights: &[Signed; 6], mode: usize, k2: &Natural) -> Calc<Natural> {
    let cosine: Natural =
        arithmetic::multiply(&heights[2 * mode].magnitude, &heights[2 * mode].magnitude)?;
    let sine: Natural = arithmetic::multiply(
        &heights[2 * mode + 1].magnitude,
        &heights[2 * mode + 1].magnitude,
    )?;
    let squares = arithmetic::add(&cosine, &sine)?;
    let weighted = arithmetic::mul_word(&squares, mode_factor(mode))?;
    arithmetic::multiply(&weighted, k2)
}

pub(super) fn energies(
    inputs: &Inputs,
    heights: &[Signed; 6],
    height_denominator: &NonZeroRegister<96>,
    mask: HorizontalObservationMask,
) -> Calc<EnergyTerms> {
    let k2: Natural = arithmetic::multiply(&inputs.k0, &inputs.k0)?;
    let denominator: Natural = arithmetic::multiply(&inputs.scale, height_denominator.register())?;
    let denominator = arithmetic::multiply(&denominator, &denominator)?;
    let denominator = NonZeroRegister::new(denominator).ok_or(arithmetic::Capacity)?;
    energy_partition(heights, mask, &k2, denominator)
}

fn energy_partition(
    heights: &[Signed; 6],
    mask: HorizontalObservationMask,
    k2: &Natural,
    denominator: NonZeroRegister<96>,
) -> Calc<EnergyTerms> {
    let mut full = Natural::ZERO;
    let mut retained = Natural::ZERO;
    let mut omitted = Natural::ZERO;
    let mut mode = 0;
    while mode < MODES {
        let value = modal_energy(heights, mode, k2)?;
        full = arithmetic::add(&full, &value)?;
        if mask.retained[mode] {
            retained = arithmetic::add(&retained, &value)?;
        } else {
            omitted = arithmetic::add(&omitted, &value)?;
        }
        mode += 1;
    }
    Ok(EnergyTerms {
        full,
        retained,
        omitted,
        denominator,
    })
}

fn q64_register(value: u128) -> Register<3> {
    Register::from_limbs([value as u64, (value >> 64) as u64, 0])
}
fn times_q128(value: &Natural) -> Calc<Natural> {
    arithmetic::multiply(value, &Register::from_limbs([0, 0, 1]))
}

pub(super) fn lower_predicate(value: u128, total: &Natural, target: &Natural) -> Calc<bool> {
    let value = q64_register(value);
    let square: Natural = arithmetic::multiply(&value, &value)?;
    let left: Natural = arithmetic::multiply(&square, total)?;
    Ok(matches!(
        arithmetic::compare(&left, target),
        Ordering::Less | Ordering::Equal
    ))
}
pub(super) fn upper_predicate(value: u128, denominator: &Natural, target: &Natural) -> Calc<bool> {
    let value = q64_register(value);
    let square: Natural = arithmetic::multiply(&value, &value)?;
    let left: Natural = arithmetic::multiply(&square, denominator)?;
    Ok(matches!(
        arithmetic::compare(&left, target),
        Ordering::Greater | Ordering::Equal
    ))
}

pub(super) fn inverse_root(numerator: &Natural, denominator: &NonZeroRegister<96>) -> Calc<u128> {
    if numerator.is_zero() {
        return Ok(CATALOGUE_OBSERVATION_UNIT_Q64);
    }
    let total = arithmetic::add(numerator, denominator.register())?;
    let target = times_q128(denominator.register())?;
    lower_search(&total, &target)
}

fn lower_search(total: &Natural, target: &Natural) -> Calc<u128> {
    let mut lower = 0;
    let mut upper = CATALOGUE_OBSERVATION_UNIT_Q64 + 1;
    let mut index = 0;
    while index < 65 {
        let midpoint = lower + (upper - lower) / 2;
        if lower_predicate(midpoint, total, target)? {
            lower = midpoint;
        } else {
            upper = midpoint;
        }
        index += 1;
    }
    Ok(lower)
}

pub(super) fn difference_root(
    numerator: &Natural,
    denominator: &NonZeroRegister<96>,
) -> Calc<u128> {
    if numerator.is_zero() {
        return Ok(0);
    }
    let effective = match arithmetic::compare(numerator, denominator.register()) {
        Ordering::Less => numerator,
        _ => denominator.register(),
    };
    let target = times_q128(effective)?;
    upper_search(denominator.register(), &target)
}

fn upper_search(denominator: &Natural, target: &Natural) -> Calc<u128> {
    let mut lower = 0;
    let mut upper = CATALOGUE_OBSERVATION_UNIT_Q64;
    let mut index = 0;
    while index < 65 {
        let midpoint = lower + (upper - lower) / 2;
        if upper_predicate(midpoint, denominator, target)? {
            upper = midpoint;
        } else {
            lower = midpoint + 1;
        }
        index += 1;
    }
    Ok(upper)
}

pub(super) fn evaluate(
    words: &CatalogueObservationWords,
) -> Result<Components, CatalogueObservationRefusal> {
    let inputs = admit_words(words)?;
    let time = time_chart(words.time)?;
    evaluate_admitted(words, &inputs, &time)
        .map_err(|_| CatalogueObservationRefusal::ArithmeticCapacity)
}

fn evaluate_admitted(
    words: &CatalogueObservationWords,
    inputs: &Inputs,
    time: &TimeChart,
) -> Calc<Components> {
    let weights = temporal_weights(time, words.rows[0][0].temporal.stages)?;
    let height_denominator = height_denominator(inputs, time)?;
    let heights = reconstruct(words, inputs, &weights)?;
    let energies = energies(inputs, &heights, &height_denominator, words.mask)?;
    let full_nz = CatalogueNzInterval {
        lower_q64: inverse_root(&energies.full, &energies.denominator)?,
    };
    let retained_nz = CatalogueNzInterval {
        lower_q64: inverse_root(&energies.retained, &energies.denominator)?,
    };
    let difference_q64 = difference_root(&energies.omitted, &energies.denominator)?;
    Ok(Components {
        heights,
        height_denominator,
        full: energies.full,
        retained: energies.retained,
        omitted: energies.omitted,
        energy_denominator: energies.denominator,
        full_nz,
        retained_nz,
        difference_q64,
    })
}

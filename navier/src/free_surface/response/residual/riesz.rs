//! Full-space momentum Riesz bracket from a separate primitive witness.
//!
//! Raw proposals carry no bound authority. Only a completed assessment publishes
//! an interval, after all six visits, signed contractions and final checks.
//! Original physical words and witness words have independent exact dyadic
//! scales. Recorded clocks do not enter either scale or the duration account.
//! The refinement uses pure stiffness, with no witness mass or rate term.
use super::*;
use std::cmp::Ordering;

mod assembly;
#[cfg(test)]
mod tests;

/// Mode, real phase, normalized-time power, normalized-depth power.
pub type RieszPrimitiveWords = [[[[u64; 8]; 3]; 2]; 3];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Primitive coefficients f and g, not velocity or stage coefficients.
/// Both use normalized time and depth. Construction grants no validation.
pub struct RieszWitnessProposal {
    f: RieszPrimitiveWords,
    g: RieszPrimitiveWords,
}
impl RieszWitnessProposal {
    /// Retain all 288 original binary64 words, including signs and signed zero.
    pub const fn from_bits(f: RieszPrimitiveWords, g: RieszPrimitiveWords) -> Self {
        Self { f, g }
    }
    pub const fn f_bits(&self) -> &RieszPrimitiveWords {
        &self.f
    }
    pub const fn g_bits(&self) -> &RieszPrimitiveWords {
        &self.g
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RieszInputDomain {
    Original,
    Witness,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RieszStage {
    OriginalAdmission,
    WitnessAdmission,
    Setup,
    ModeFactors,
    WitnessDecode,
    Reconstruction,
    Poloidal,
    Transverse,
    ChannelFactors,
    Remainder,
    Mixed,
    Moments,
    ScaleB,
    ScaleRemainder,
    Combine,
    Complete,
}
impl RieszStage {
    const fn cost(self) -> u64 {
        match self {
            Self::OriginalAdmission | Self::WitnessAdmission => 128,
            Self::Setup | Self::ModeFactors | Self::ChannelFactors => SETUP_WORK,
            Self::WitnessDecode => 1_024,
            Self::Reconstruction => RECONSTRUCT_WORK,
            Self::Poloidal => POLOIDAL_WORK,
            Self::Transverse => TRANSVERSE_WORK,
            Self::Remainder => POLOIDAL_WORK + PAIR_WORK,
            Self::Mixed | Self::Moments => PAIR_WORK,
            Self::ScaleB | Self::ScaleRemainder | Self::Combine => SCALE_WORK,
            Self::Complete => 0,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RieszTerminal {
    Order,
    Nonfinite {
        domain: RieszInputDomain,
        word: usize,
    },
    Nonpositive {
        word: usize,
    },
    InputCapacity {
        domain: RieszInputDomain,
        fractional_bits: u32,
        integer_bits: u32,
    },
    ArithmeticCapacity(RieszStage),
    ArithmeticInvariant(RieszStage),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RieszRefusal {
    Budget,
    Cancelled,
    Terminal(RieszTerminal),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RieszProgress {
    pub stage: RieszStage,
    pub mode: usize,
    pub phase: usize,
    pub channel: usize,
    pub index: usize,
    pub first: usize,
    pub second: usize,
    pub completed_batches: u64,
}

const VISIT_BATCHES: u64 = 48 + 60 + 36 + 30 + 66 + 1_584 + 1_131 + 4;
const VISIT_WORK: u64 = 48 * 1_024
    + 60 * RECONSTRUCT_WORK
    + 36 * POLOIDAL_WORK
    + 30 * TRANSVERSE_WORK
    + 66 * (POLOIDAL_WORK + PAIR_WORK)
    + (1_584 + 1_131) * PAIR_WORK
    + 4 * SCALE_WORK;
/// Successful uninterrupted schedule; cancelled retries can incur new debits.
pub const RIESZ_BATCH_BOUND: u64 = 637 + 1 + 3 + 12 + 6 * VISIT_BATCHES + 1;
pub const RIESZ_WORK_BOUND: u64 = 637 * 128 + 16 * SETUP_WORK + 6 * VISIT_WORK + SCALE_WORK;
const _: () = assert!(RIESZ_BATCH_BOUND == 18_408 && RIESZ_WORK_BOUND == 334_200_448);

/// Distinct authority from the old State: replay arrays hold F then S; p/t
/// moments and charges hold remainder Grams and NS. Kinematic slots stay zero.
#[derive(Debug)]
struct RieszState {
    workspace: Workspace,
    witness_values: [Integer<4>; 48],
    g_factors: [Register<64>; 3],
    nb: Large,
    b_moment: Medium,
    current_c: Small,
    witness_scale: Register<4>,
    witness_fractional_bits: u32,
    checked_denominator: Option<NonZeroRegister<160>>,
    upper: Register<160>,
    stage: RieszStage,
    terminal: Option<RieszTerminal>,
    original_minimum: i32,
    original_maximum: i32,
    witness_minimum: i32,
    witness_maximum: i32,
    mode_phase: usize,
    channel: usize,
    index: usize,
    first: usize,
    second: usize,
    completed_batches: u64,
}
impl RieszState {
    fn zero() -> Self {
        Self {
            workspace: Workspace::zero(),
            witness_values: [const { Integer::ZERO }; 48],
            g_factors: [const { Register::ZERO }; 3],
            nb: Large::ZERO,
            b_moment: Medium::ZERO,
            current_c: Small::ZERO,
            witness_scale: Register::ZERO,
            witness_fractional_bits: 0,
            checked_denominator: None,
            upper: Register::ZERO,
            stage: RieszStage::OriginalAdmission,
            terminal: None,
            original_minimum: 0,
            original_maximum: 0,
            witness_minimum: 0,
            witness_maximum: 0,
            mode_phase: 0,
            channel: 0,
            index: 0,
            first: 0,
            second: 0,
            completed_batches: 0,
        }
    }
}

#[derive(Debug)]
#[must_use = "finish retains both loans until a complete interval is available"]
pub struct RieszAssessment<'q, 'w, 'r, 'o> {
    charge: &'q SquaredResidualCharge<'r, 'o>,
    witness: &'w RieszWitnessProposal,
    state: RieszState,
}
#[derive(Debug)]
pub enum RieszOutcome<'q, 'w, 'r, 'o> {
    Pending(RieszAssessment<'q, 'w, 'r, 'o>),
    Refused {
        assessment: RieszAssessment<'q, 'w, 'r, 'o>,
        reason: RieszTerminal,
    },
    Complete(MomentumRieszInterval<'q, 'w, 'r, 'o>),
}

/// Both endpoints share Dstar and borrow the actual old charge and witness.
/// The intended account brackets the integrated full-space momentum dual
/// square by max(0,B) and min(Qp+Qt,B+QS). Negative B is valid. Capacity or an
/// inconsistent final order refuses, preserving both originating loans.
/// Bound interpretation additionally requires source-derived successful-call
/// qualification and the full-space Riesz theorem; no partial getter exists.
#[derive(Debug)]
pub struct MomentumRieszInterval<'q, 'w, 'r, 'o> {
    charge: &'q SquaredResidualCharge<'r, 'o>,
    witness: &'w RieszWitnessProposal,
    lower: Register<160>,
    upper: Register<160>,
    denominator: NonZeroRegister<160>,
}
impl<'q, 'w, 'r, 'o> MomentumRieszInterval<'q, 'w, 'r, 'o> {
    pub const fn charge(&self) -> &'q SquaredResidualCharge<'r, 'o> {
        self.charge
    }
    pub const fn witness(&self) -> &'w RieszWitnessProposal {
        self.witness
    }
    pub const fn lower(&self) -> SquaredRatio<'_> {
        SquaredRatio {
            numerator: &self.lower,
            denominator: &self.denominator,
        }
    }
    pub const fn upper(&self) -> SquaredRatio<'_> {
        SquaredRatio {
            numerator: &self.upper,
            denominator: &self.denominator,
        }
    }
}

/// Largest assessment/outcome source value plus 32 KiB of bounded initializer
/// and arithmetic values. Witness storage (2304 bytes) is separate. This is
/// not a compiler/ABI stack-allocation guarantee.
pub const RIESZ_WORKSPACE_BYTES: usize =
    std::mem::size_of::<RieszOutcome<'static, 'static, 'static, 'static>>() + 32 * 1024;
const _: () = assert!(RIESZ_WORKSPACE_BYTES <= 128 * 1024);

impl<'r, 'o> SquaredResidualCharge<'r, 'o> {
    /// Begin a fixed-storage assessment borrowing this charge and an independent
    /// witness. No assessment work, allocation or cancellation poll occurs here.
    pub fn riesz_assessment<'q, 'w>(
        &'q self,
        witness: &'w RieszWitnessProposal,
    ) -> RieszAssessment<'q, 'w, 'r, 'o> {
        RieszAssessment {
            charge: self,
            witness,
            state: RieszState::zero(),
        }
    }
}

fn proposal_word(witness: &RieszWitnessProposal, index: usize) -> u64 {
    let component = index / 144;
    let j = index % 144;
    let mode = j / 48;
    let phase = (j / 24) % 2;
    let time = (j / 8) % 3;
    let depth = j % 8;
    if component == 0 {
        witness.f[mode][phase][time][depth]
    } else {
        witness.g[mode][phase][time][depth]
    }
}
fn visit_word(witness: &RieszWitnessProposal, visit: usize, index: usize) -> u64 {
    let mode = visit / 2;
    let phase = visit % 2;
    let time = (index % 24) / 8;
    let depth = index % 8;
    if index < 24 {
        witness.f[mode][phase][time][depth]
    } else {
        witness.g[mode][phase][time][depth]
    }
}
fn mode_square(mode: usize) -> u64 {
    let wave = WAVES[mode];
    (i64::from(wave[0]) * i64::from(wave[0]) + i64::from(wave[1]) * i64::from(wave[1])) as u64
}
fn bounded<T>(value: Calc<T>, stage: RieszStage) -> Result<T, RieszTerminal> {
    match value {
        Ok(value) => Ok(value),
        Err(_) => Err(RieszTerminal::ArithmeticCapacity(stage)),
    }
}
fn invariant(stage: RieszStage) -> RieszTerminal {
    RieszTerminal::ArithmeticInvariant(stage)
}
fn width(channel: usize) -> usize {
    if channel == 0 { 12 } else { 10 }
}
fn coefficient_count(channel: usize) -> usize {
    3 * width(channel)
}

fn admit_original(receipt: &Receipt<'_>, state: &mut RieszState) -> Result<(), RieszTerminal> {
    let word = match owner_word(receipt, state.index) {
        Some(word) => word,
        None => return Err(invariant(state.stage)),
    };
    let value = match parts(word) {
        Some(value) => value,
        None => {
            return Err(RieszTerminal::Nonfinite {
                domain: RieszInputDomain::Original,
                word: state.index,
            });
        }
    };
    if state.index < 7 && (value.negative || value.mantissa == 0) {
        return Err(RieszTerminal::Nonpositive { word: state.index });
    }
    if value.mantissa != 0 {
        state.original_minimum = state.original_minimum.min(value.exponent);
        let top = value.exponent + bit_length(value.mantissa);
        if state.original_maximum < top {
            state.original_maximum = top;
        }
    }
    state.index += 1;
    if state.index == PHYSICAL_WORDS {
        state.index = 0;
        state.stage = RieszStage::WitnessAdmission;
    }
    Ok(())
}
fn admit_witness(
    witness: &RieszWitnessProposal,
    state: &mut RieszState,
) -> Result<(), RieszTerminal> {
    let value = match parts(proposal_word(witness, state.index)) {
        Some(value) => value,
        None => {
            return Err(RieszTerminal::Nonfinite {
                domain: RieszInputDomain::Witness,
                word: state.index,
            });
        }
    };
    if value.mantissa != 0 {
        state.witness_minimum = state.witness_minimum.min(value.exponent);
        let top = value.exponent + bit_length(value.mantissa);
        if state.witness_maximum < top {
            state.witness_maximum = top;
        }
    }
    state.index += 1;
    if state.index == 288 {
        state.index = 0;
        state.stage = RieszStage::Setup;
    }
    Ok(())
}
fn admitted_bits(
    minimum: i32,
    maximum: i32,
    domain: RieszInputDomain,
) -> Result<u32, RieszTerminal> {
    let fractional_bits = (-minimum) as u32;
    let integer_bits = (maximum + fractional_bits as i32) as u32;
    if fractional_bits >= RESIDUAL_INPUT_BITS || integer_bits > RESIDUAL_INPUT_BITS {
        Err(RieszTerminal::InputCapacity {
            domain,
            fractional_bits,
            integer_bits,
        })
    } else {
        Ok(fractional_bits)
    }
}
fn setup(
    charge: &SquaredResidualCharge<'_, '_>,
    state: &mut RieszState,
) -> Result<(), RieszTerminal> {
    let stage = state.stage;
    let order = charge.receipt.operator.order;
    if order.poloidal < 2 || order.poloidal > 8 || order.transverse < 1 || order.transverse > 8 {
        return Err(RieszTerminal::Order);
    }
    let original_bits = admitted_bits(
        state.original_minimum,
        state.original_maximum,
        RieszInputDomain::Original,
    )?;
    let witness_bits = admitted_bits(
        state.witness_minimum,
        state.witness_maximum,
        RieszInputDomain::Witness,
    )?;
    let original_inputs = bounded(inputs(charge.receipt, original_bits), stage)?;
    let d0 = bounded(super::assembly::denominator(&original_inputs), stage)?;
    if arithmetic::compare(&d0, charge.denominator.register()) != Ordering::Equal {
        return Err(invariant(stage));
    }
    let mut scale = [0_u64; 4];
    scale[witness_bits as usize / 64] = 1_u64 << (witness_bits % 64);
    let witness_scale = Register::from_limbs(scale);
    let dstar: Register<160> = bounded(arithmetic::multiply(&d0, &witness_scale), stage)?;
    let dstar: Register<160> = bounded(arithmetic::multiply(&dstar, &witness_scale), stage)?;
    let dstar = bounded(arithmetic::mul_word(&dstar, 8), stage)?;
    let checked = match NonZeroRegister::new(dstar) {
        Some(value) => value,
        None => return Err(invariant(stage)),
    };
    state.workspace.inputs = original_inputs;
    state.witness_scale = witness_scale;
    state.witness_fractional_bits = witness_bits;
    state.checked_denominator = Some(checked);
    state.stage = RieszStage::ModeFactors;
    Ok(())
}
fn original_factors(state: &mut RieszState) -> Result<(), RieszTerminal> {
    let value = bounded(
        super::assembly::factors(&state.workspace.inputs, mode_square(state.mode_phase / 2)),
        state.stage,
    )?;
    state.workspace.factors = value;
    state.stage = RieszStage::WitnessDecode;
    state.index = 0;
    Ok(())
}
fn decode(witness: &RieszWitnessProposal, state: &mut RieszState) -> Result<(), RieszTerminal> {
    let value = bounded(
        scaled_small(
            visit_word(witness, state.mode_phase, state.index),
            state.witness_fractional_bits,
        ),
        state.stage,
    )?;
    state.witness_values[state.index] = value;
    state.index += 1;
    if state.index == 48 {
        state.index = 0;
        state.stage = RieszStage::Reconstruction;
    }
    Ok(())
}
fn reconstruction(receipt: &Receipt<'_>, state: &mut RieszState) -> Result<(), RieszTerminal> {
    let i = state.index;
    let (component, time, depth) = if i < 30 {
        (0, i / 10, i % 10)
    } else if i < 57 {
        (1, (i - 30) / 9, (i - 30) % 9)
    } else {
        (2, i - 57, 0)
    };
    let value = bounded(
        super::assembly::reconstruct(
            receipt,
            &state.workspace.inputs,
            state.mode_phase / 2,
            state.mode_phase % 2,
            component,
            time,
            depth,
        ),
        state.stage,
    )?;
    if component == 0 {
        state.workspace.w[time][depth] = value;
    } else if component == 1 {
        state.workspace.chi[time][depth] = value;
    } else {
        state.workspace.eta[time] = value;
    }
    state.index += 1;
    if state.index == 60 {
        state.index = 0;
        state.stage = RieszStage::Poloidal;
    }
    Ok(())
}
fn poloidal(receipt: &Receipt<'_>, state: &mut RieszState) -> Result<(), RieszTerminal> {
    let value = bounded(
        super::assembly::poloidal(
            receipt,
            &state.workspace.inputs,
            &state.workspace,
            state.mode_phase / 2,
            state.mode_phase % 2,
            state.index / 12,
            state.index % 12,
        ),
        state.stage,
    )?;
    state.workspace.fp[state.index / 12][state.index % 12] = value;
    state.index += 1;
    if state.index == 36 {
        state.index = 0;
        state.stage = RieszStage::Transverse;
    }
    Ok(())
}
fn transverse(receipt: &Receipt<'_>, state: &mut RieszState) -> Result<(), RieszTerminal> {
    let value = bounded(
        super::assembly::transverse(
            receipt,
            &state.workspace.inputs,
            &state.workspace,
            state.mode_phase / 2,
            state.mode_phase % 2,
            state.index / 10,
            state.index % 10,
        ),
        state.stage,
    )?;
    state.workspace.ft[state.index / 10][state.index % 10] = value;
    state.index += 1;
    if state.index == 30 {
        state.index = 0;
        state.channel = 0;
        state.stage = RieszStage::ChannelFactors;
    }
    Ok(())
}
fn channel_factors(state: &mut RieszState) -> Result<(), RieszTerminal> {
    let values = bounded(
        assembly::channel_factors(
            &state.workspace.inputs,
            mode_square(state.mode_phase / 2),
            state.channel,
        ),
        state.stage,
    )?;
    state.g_factors = values;
    state.index = 0;
    state.stage = RieszStage::Remainder;
    Ok(())
}
fn remainder(state: &mut RieszState) -> Result<(), RieszTerminal> {
    let time = state.index / width(state.channel);
    let depth = state.index % width(state.channel);
    let g = bounded(
        assembly::stiffness_coefficient(
            &state.witness_values,
            &state.g_factors,
            state.channel,
            time,
            depth,
        ),
        state.stage,
    )?;
    let original = residual_coefficient(&state.workspace, state.channel, state.index);
    let tf: Small = bounded(original.scale(&state.witness_scale), state.stage)?;
    let s = bounded(tf.subtract(&g), state.stage)?;
    let twice = bounded(tf.scale_word(2), state.stage)?;
    let c = bounded(twice.subtract(&g), state.stage)?;
    if state.channel == 0 {
        state.workspace.fp[time][depth] = s;
    } else {
        state.workspace.ft[time][depth] = s;
    }
    state.current_c = c;
    state.first = 0;
    state.stage = RieszStage::Mixed;
    Ok(())
}
fn mixed(state: &mut RieszState) -> Result<(), RieszTerminal> {
    let term = bounded(
        assembly::mixed_pair(
            &state.current_c,
            &state.witness_values[state.channel * 24 + state.first],
            state.channel,
            state.index,
            state.first,
        ),
        state.stage,
    )?;
    let next = bounded(state.b_moment.add(&term), state.stage)?;
    state.b_moment = next;
    state.first += 1;
    if state.first == 24 {
        state.first = 0;
        state.index += 1;
        state.stage = if state.index == coefficient_count(state.channel) {
            RieszStage::ScaleB
        } else {
            RieszStage::Remainder
        };
    }
    Ok(())
}
fn scale_b(state: &mut RieszState) -> Result<(), RieszTerminal> {
    let factor = bounded(
        assembly::b_factor(
            &state.workspace.inputs,
            mode_square(state.mode_phase / 2),
            state.channel,
        ),
        state.stage,
    )?;
    let contribution: Large = bounded(state.b_moment.scale(&factor), state.stage)?;
    let next = bounded(state.nb.add(&contribution), state.stage)?;
    state.nb = next;
    state.b_moment = Medium::ZERO;
    state.current_c = Small::ZERO;
    state.first = 0;
    state.second = 0;
    state.stage = RieszStage::Moments;
    Ok(())
}
fn gram(state: &mut RieszState) -> Result<(), RieszTerminal> {
    let term = bounded(
        contract_pair(&state.workspace, state.channel, state.first, state.second),
        state.stage,
    )?;
    let next = bounded(
        state.workspace.moments[state.channel].add(&term),
        state.stage,
    )?;
    state.workspace.moments[state.channel] = next;
    state.second += 1;
    if state.second == coefficient_count(state.channel) {
        state.first += 1;
        state.second = state.first;
    }
    if state.first == coefficient_count(state.channel) {
        state.stage = RieszStage::ScaleRemainder;
    }
    Ok(())
}
fn scale_remainder(state: &mut RieszState) -> Result<(), RieszTerminal> {
    if state.workspace.moments[state.channel].negative {
        return Err(invariant(state.stage));
    }
    let factor = bounded(
        assembly::remainder_factor(
            &state.workspace.inputs,
            mode_square(state.mode_phase / 2),
            state.channel,
        ),
        state.stage,
    )?;
    let contribution: Large = bounded(
        state.workspace.moments[state.channel].scale(&factor),
        state.stage,
    )?;
    let next = bounded(
        state.workspace.charges[state.channel].add(&contribution),
        state.stage,
    )?;
    state.workspace.charges[state.channel] = next;
    state.workspace.moments[state.channel] = Medium::ZERO;
    state.first = 0;
    state.second = 0;
    state.index = 0;
    if state.channel == 0 {
        state.channel = 1;
        state.stage = RieszStage::ChannelFactors;
    } else {
        state.channel = 0;
        state.mode_phase += 1;
        state.stage = if state.mode_phase == 6 {
            RieszStage::Combine
        } else if state.mode_phase.is_multiple_of(2) {
            RieszStage::ModeFactors
        } else {
            RieszStage::WitnessDecode
        };
    }
    Ok(())
}
fn combine(
    charge: &SquaredResidualCharge<'_, '_>,
    state: &mut RieszState,
) -> Result<(), RieszTerminal> {
    let stage = state.stage;
    if state.workspace.charges[0].negative || state.workspace.charges[1].negative {
        return Err(invariant(stage));
    }
    match &state.checked_denominator {
        Some(_) => (),
        None => return Err(invariant(stage)),
    }
    let ns = bounded(
        state.workspace.charges[0].add(&state.workspace.charges[1]),
        stage,
    )?;
    let upper_signed = bounded(state.nb.add(&ns), stage)?;
    if ns.negative || upper_signed.negative {
        return Err(invariant(stage));
    }
    let old = bounded(
        arithmetic::add(&charge.components[0], &charge.components[1]),
        stage,
    )?;
    let n0: Register<160> = bounded(arithmetic::multiply(&old, &state.witness_scale), stage)?;
    let n0: Register<160> = bounded(arithmetic::multiply(&n0, &state.witness_scale), stage)?;
    let n0 = bounded(arithmetic::mul_word(&n0, 8), stage)?;
    let upper = if arithmetic::compare(&n0, &upper_signed.magnitude) == Ordering::Less {
        n0
    } else {
        upper_signed.magnitude
    };
    let lower = if state.nb.negative {
        Register::ZERO
    } else {
        state.nb.magnitude.clone()
    };
    if arithmetic::compare(&lower, &upper) == Ordering::Greater {
        return Err(invariant(stage));
    }
    state.upper = upper;
    state.stage = RieszStage::Complete;
    Ok(())
}
fn step(
    charge: &SquaredResidualCharge<'_, '_>,
    witness: &RieszWitnessProposal,
    state: &mut RieszState,
) -> Result<(), RieszTerminal> {
    match state.stage {
        RieszStage::OriginalAdmission => admit_original(charge.receipt, state)?,
        RieszStage::WitnessAdmission => admit_witness(witness, state)?,
        RieszStage::Setup => setup(charge, state)?,
        RieszStage::ModeFactors => original_factors(state)?,
        RieszStage::WitnessDecode => decode(witness, state)?,
        RieszStage::Reconstruction => reconstruction(charge.receipt, state)?,
        RieszStage::Poloidal => poloidal(charge.receipt, state)?,
        RieszStage::Transverse => transverse(charge.receipt, state)?,
        RieszStage::ChannelFactors => channel_factors(state)?,
        RieszStage::Remainder => remainder(state)?,
        RieszStage::Mixed => mixed(state)?,
        RieszStage::Moments => gram(state)?,
        RieszStage::ScaleB => scale_b(state)?,
        RieszStage::ScaleRemainder => scale_remainder(state)?,
        RieszStage::Combine => combine(charge, state)?,
        RieszStage::Complete => (),
    }
    state.completed_batches += 1;
    Ok(())
}
impl<'q, 'w, 'r, 'o> RieszAssessment<'q, 'w, 'r, 'o> {
    pub const fn charge(&self) -> &'q SquaredResidualCharge<'r, 'o> {
        self.charge
    }
    pub const fn witness(&self) -> &'w RieszWitnessProposal {
        self.witness
    }
    pub const fn progress(&self) -> RieszProgress {
        RieszProgress {
            stage: self.state.stage,
            mode: self.state.mode_phase / 2,
            phase: self.state.mode_phase % 2,
            channel: self.state.channel,
            index: self.state.index,
            first: self.state.first,
            second: self.state.second,
            completed_batches: self.state.completed_batches,
        }
    }
    pub const fn refusal(&self) -> Option<RieszTerminal> {
        self.state.terminal
    }
    /// Precharge each bounded batch before polling cancellation. Work/cancel
    /// refusals are resumable; terminal refusals latch. A zero quota or complete
    /// stage performs no batch and no cancellation poll. Fit is not guaranteed.
    pub fn advance(&mut self, max_batches: usize, budget: &mut Budget) -> Result<(), RieszRefusal> {
        if let Some(reason) = self.state.terminal {
            return Err(RieszRefusal::Terminal(reason));
        }
        let mut visited = 0;
        while visited < max_batches && self.state.stage != RieszStage::Complete {
            match budget.charge_core(self.state.stage.cost()) {
                Ok(()) => (),
                Err(BudgetCoreFailure::Work) => return Err(RieszRefusal::Budget),
                Err(BudgetCoreFailure::Cancelled) => return Err(RieszRefusal::Cancelled),
            }
            match step(self.charge, self.witness, &mut self.state) {
                Ok(()) => visited += 1,
                Err(reason) => {
                    self.state.terminal = Some(reason);
                    return Err(RieszRefusal::Terminal(reason));
                }
            }
        }
        Ok(())
    }
    /// Publish endpoints only after every visit and the final checked ordering.
    /// Pending and refused outcomes retain the assessment and both loans.
    pub fn finish(mut self) -> RieszOutcome<'q, 'w, 'r, 'o> {
        if let Some(reason) = self.state.terminal {
            return RieszOutcome::Refused {
                assessment: self,
                reason,
            };
        }
        if self.state.stage != RieszStage::Complete {
            return RieszOutcome::Pending(self);
        }
        let denominator = match self.state.checked_denominator.take() {
            Some(value) => value,
            None => {
                let reason = invariant(RieszStage::Complete);
                self.state.terminal = Some(reason);
                return RieszOutcome::Refused {
                    assessment: self,
                    reason,
                };
            }
        };
        let lower = if self.state.nb.negative {
            Register::ZERO
        } else {
            self.state.nb.magnitude
        };
        RieszOutcome::Complete(MomentumRieszInterval {
            charge: self.charge,
            witness: self.witness,
            lower,
            upper: self.state.upper,
            denominator,
        })
    }
}

//! One original-duration cell's squared full-modal residual charge.
//!
//! Arithmetic is integer-exact in a capacity-limited assessment domain. The
//! declared modal W metric is A(v,v)+K|xi|² in fixed reference units. This is
//! neither SI energy/error nor installation or whole-history clock authority.
pub(super) mod arithmetic;
mod assembly;
#[cfg(test)]
mod tests;

use super::*;
use crate::reference::{NonZeroRegister, Register};
use arithmetic::Integer;

type Small = Integer<64>;
type Medium = Integer<128>;
type Large = Integer<160>;
type Calc<T> = Result<T, arithmetic::Capacity>;

pub const RESIDUAL_INPUT_BITS: u32 = 256;
pub const RESIDUAL_FINAL_BITS: usize = 10_240;
const ADMISSION_WORDS: usize = 352;
const PHYSICAL_WORDS: usize = 349;
const RECONSTRUCT_WORK: u64 = 32_768;
const POLOIDAL_WORK: u64 = 131_072;
const TRANSVERSE_WORK: u64 = 65_536;
const KINEMATIC_WORK: u64 = 32_768;
const PAIR_WORK: u64 = 8_192;
const SCALE_WORK: u64 = 1_048_576;
const SETUP_WORK: u64 = 4_194_304;
const CLOCK_WORK: u64 = 32_768;

/// Conservative precharged limb-work credits; independent of coefficient zeros.
pub const RESIDUAL_WORK_BOUND: u64 = ADMISSION_WORDS as u64
    + SETUP_WORK
    + 2 * CLOCK_WORK
    + 3 * SETUP_WORK
    + 6 * (60 * RECONSTRUCT_WORK
        + 36 * POLOIDAL_WORK
        + 30 * TRANSVERSE_WORK
        + 3 * KINEMATIC_WORK
        + 1_137 * PAIR_WORK
        + 3 * SCALE_WORK)
    + SCALE_WORK;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResidualStage {
    Admission,
    Setup,
    Clocks,
    ModeFactors,
    Reconstruction,
    Poloidal,
    Transverse,
    Kinematic,
    Moments,
    Scale,
    Combine,
    Complete,
}
impl ResidualStage {
    const fn cost(self) -> u64 {
        match self {
            Self::Admission => 1,
            Self::Setup | Self::ModeFactors => SETUP_WORK,
            Self::Clocks => CLOCK_WORK,
            Self::Reconstruction => RECONSTRUCT_WORK,
            Self::Poloidal => POLOIDAL_WORK,
            Self::Transverse => TRANSVERSE_WORK,
            Self::Kinematic => KINEMATIC_WORK,
            Self::Moments => PAIR_WORK,
            Self::Scale | Self::Combine => SCALE_WORK,
            Self::Complete => 0,
        }
    }
}

/// Capacity refusals constrain this assessment, never the physical parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResidualTerminal {
    Order,
    Nonfinite {
        word: usize,
    },
    Nonpositive {
        word: usize,
    },
    InputCapacity {
        fractional_bits: u32,
        integer_bits: u32,
    },
    ArithmeticCapacity(ResidualStage),
    ArithmeticInvariant(ResidualStage),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResidualRefusal {
    Budget,
    Cancelled,
    Terminal(ResidualTerminal),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResidualProgress {
    pub stage: ResidualStage,
    pub mode: usize,
    pub phase: usize,
    pub index: usize,
    pub completed_batches: u64,
}

/// Stored clocks are observations; Q uses the exact stored duration chart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResidualChart {
    pub start_bits: u64,
    pub duration_bits: u64,
    pub stage_time_bits: [u64; 2],
    pub active_stages: usize,
    pub clock_defect_nonzero: [bool; 2],
    /// Meaningful only for active slots; tests recorded times against predecessors.
    pub strict_recorded_order: [bool; 2],
}

#[derive(Debug)]
struct Workspace {
    inputs: assembly::Inputs,
    factors: assembly::Factors,
    w: [[Small; 10]; 3],
    chi: [[Small; 9]; 3],
    eta: [Small; 3],
    fp: [[Small; 12]; 3],
    ft: [[Small; 10]; 3],
    kappa: [Small; 3],
    moments: [Medium; 3],
    charges: [Large; 3],
    denominator: Register<160>,
    checked_denominator: Option<NonZeroRegister<160>>,
    total: Register<160>,
}

fn zero_small_row<const N: usize>() -> [Small; N] {
    [const { Small::ZERO }; N]
}

fn zero_small_rows<const N: usize>() -> [[Small; N]; 3] {
    [zero_small_row(), zero_small_row(), zero_small_row()]
}

impl Workspace {
    fn zero() -> Self {
        Self {
            inputs: assembly::Inputs {
                values: [const { Register::ZERO }; 8],
                fractional_bits: 0,
            },
            factors: assembly::Factors::ZERO,
            w: zero_small_rows(),
            chi: zero_small_rows(),
            eta: zero_small_row(),
            fp: zero_small_rows(),
            ft: zero_small_rows(),
            kappa: zero_small_row(),
            moments: [const { Medium::ZERO }; 3],
            charges: [const { Large::ZERO }; 3],
            denominator: Register::ZERO,
            checked_denominator: None,
            total: Register::ZERO,
        }
    }
}

#[derive(Debug)]
struct State {
    workspace: Workspace,
    stage: ResidualStage,
    terminal: Option<ResidualTerminal>,
    mode_phase: usize,
    index: usize,
    channel: usize,
    first: usize,
    second: usize,
    minimum_exponent: i32,
    maximum_top: i32,
    completed_batches: u64,
    chart: ResidualChart,
}

/// State values plus32KiB for bounded initializer/arithmetic values.
/// This source-level accounting does not bound compiler/ABI stack allocation.
pub const RESIDUAL_WORKSPACE_BYTES: usize = std::mem::size_of::<State>() + 32 * 1024;
const _: () = assert!(RESIDUAL_WORKSPACE_BYTES <= 128 * 1024);

/// Private prefix plus an immutable borrow of the actual original owner.
#[derive(Debug)]
#[must_use = "finish returns the completed charge or the still-owned producer"]
pub struct ResidualAssessment<'r, 'o> {
    receipt: &'r Receipt<'o>,
    state: State,
}

#[derive(Debug)]
pub enum ResidualOutcome<'r, 'o> {
    Pending(ResidualAssessment<'r, 'o>),
    Refused {
        assessment: ResidualAssessment<'r, 'o>,
        reason: ResidualTerminal,
    },
    Complete(SquaredResidualCharge<'r, 'o>),
}

/// A borrowed view of an exact nonnegative quotient; no constructor is public.
#[derive(Clone, Copy, Debug)]
pub struct SquaredRatio<'a> {
    numerator: &'a Register<160>,
    denominator: &'a NonZeroRegister<160>,
}
impl SquaredRatio<'_> {
    pub const fn numerator(&self) -> &Register<160> {
        self.numerator
    }
    pub const fn denominator(&self) -> &NonZeroRegister<160> {
        self.denominator
    }
}

/// Completed original-owner evidence in the declared finite modal W* metric.
/// Source-derived successful-call qualification is required for bound authority.
#[derive(Debug)]
pub struct SquaredResidualCharge<'r, 'o> {
    receipt: &'r Receipt<'o>,
    components: [Register<160>; 3],
    denominator: NonZeroRegister<160>,
    total: Register<160>,
    chart: ResidualChart,
}
impl<'r, 'o> SquaredResidualCharge<'r, 'o> {
    pub const fn receipt(&self) -> &'r Receipt<'o> {
        self.receipt
    }
    pub const fn chart(&self) -> ResidualChart {
        self.chart
    }
    pub const fn poloidal(&self) -> SquaredRatio<'_> {
        SquaredRatio {
            numerator: &self.components[0],
            denominator: &self.denominator,
        }
    }
    pub const fn transverse(&self) -> SquaredRatio<'_> {
        SquaredRatio {
            numerator: &self.components[1],
            denominator: &self.denominator,
        }
    }
    pub const fn kinematic(&self) -> SquaredRatio<'_> {
        SquaredRatio {
            numerator: &self.components[2],
            denominator: &self.denominator,
        }
    }
    pub const fn total(&self) -> SquaredRatio<'_> {
        SquaredRatio {
            numerator: &self.total,
            denominator: &self.denominator,
        }
    }
}

pub(super) fn begin<'r, 'o>(receipt: &'r Receipt<'o>) -> ResidualAssessment<'r, 'o> {
    ResidualAssessment {
        receipt,
        state: State {
            workspace: Workspace::zero(),
            stage: ResidualStage::Admission,
            terminal: None,
            mode_phase: 0,
            index: 0,
            channel: 0,
            first: 0,
            second: 0,
            minimum_exponent: 0,
            maximum_top: 0,
            completed_batches: 0,
            chart: ResidualChart {
                start_bits: receipt.start.to_bits(),
                duration_bits: receipt.duration.to_bits(),
                stage_time_bits: [
                    receipt.stage_times[0].to_bits(),
                    receipt.stage_times[1].to_bits(),
                ],
                active_stages: receipt.method.stages(),
                clock_defect_nonzero: [false; 2],
                strict_recorded_order: [false; 2],
            },
        },
    }
}
impl<'o> Receipt<'o> {
    pub fn residual_assessment(&self) -> ResidualAssessment<'_, 'o> {
        begin(self)
    }
}
impl<'o> Prepared<'_, 'o> {
    /// The immutable loan prevents commit/cancel while assessment/evidence lives.
    pub fn residual_assessment(&self) -> ResidualAssessment<'_, 'o> {
        begin(&self.receipt)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Parts {
    pub(super) mantissa: u64,
    pub(super) exponent: i32,
    pub(super) negative: bool,
}
pub(super) fn parts(word: u64) -> Option<Parts> {
    let exponent = (word >> 52) & 2047;
    if exponent == 2047 {
        return None;
    }
    let mut mantissa = word & ((1_u64 << 52) - 1);
    let mut power = -1074;
    if exponent != 0 {
        mantissa |= 1_u64 << 52;
        power = exponent as i32 - 1075;
    }
    if mantissa != 0 {
        while mantissa & 1 == 0 {
            mantissa >>= 1;
            power += 1;
        }
    }
    Some(Parts {
        mantissa,
        exponent: power,
        negative: word >> 63 != 0,
    })
}
pub(super) fn bit_length(mut value: u64) -> i32 {
    let mut count = 0;
    while value != 0 {
        value >>= 1;
        count += 1;
    }
    count
}
pub(super) fn scaled_small(word: u64, fractional_bits: u32) -> Calc<Integer<4>> {
    let value = match parts(word) {
        Some(v) => v,
        None => return Err(arithmetic::Capacity),
    };
    if value.mantissa == 0 {
        return Ok(Integer::ZERO);
    }
    let shift = value.exponent + fractional_bits as i32;
    if shift < 0 || shift + bit_length(value.mantissa) > 256 {
        return Err(arithmetic::Capacity);
    }
    let index = shift as usize / 64;
    let offset = shift as u32 % 64;
    let mut limbs = [0; 4];
    limbs[index] = value.mantissa << offset;
    if offset != 0 && index + 1 < 4 {
        limbs[index + 1] = value.mantissa >> (64 - offset);
    }
    Ok(Integer::signed(Register::from_limbs(limbs), value.negative))
}
fn scaled_word(word: u64, fractional_bits: u32) -> Calc<Small> {
    scaled_small(word, fractional_bits)?.widen()
}

fn mode_word(value: ModeCoefficients, index: usize) -> u64 {
    if index < 16 {
        value.poloidal[index / 2][index % 2].to_bits()
    } else if index < 32 {
        value.transverse[(index - 16) / 2][index % 2].to_bits()
    } else {
        value.height[index - 32].to_bits()
    }
}
/// Exact actual-owner selectors; clocks are finite observations, outside S.
fn owner_word(receipt: &Receipt<'_>, index: usize) -> Option<u64> {
    if index < 6 {
        Some(receipt.operator.parameters.bits()[index])
    } else if index == 6 {
        Some(receipt.duration.to_bits())
    } else if index < 109 {
        let j = index - 7;
        Some(mode_word(receipt.source[j / 34], j % 34))
    } else if index < 313 {
        let j = index - 109;
        Some(mode_word(receipt.stages[j / 102][(j % 102) / 34], j % 34))
    } else if index < 349 {
        let j = index - 313;
        let value = if j < 18 {
            receipt.start_load[(j % 18) / 6]
        } else {
            receipt.end_load[(j % 18) / 6]
        };
        let component = (j % 6) / 2;
        let phase = j % 2;
        Some(if component == 0 {
            value.normal[phase].to_bits()
        } else {
            value.shear[component - 1][phase].to_bits()
        })
    } else if index == 349 {
        Some(receipt.start.to_bits())
    } else if index < 352 {
        Some(receipt.stage_times[index - 350].to_bits())
    } else {
        None
    }
}

fn inputs(receipt: &Receipt<'_>, bits: u32) -> Calc<assembly::Inputs> {
    let mut values = [const { Register::ZERO }; 8];
    let mut i = 0;
    while i < 7 {
        let word = match owner_word(receipt, i) {
            Some(word) => word,
            None => return Err(arithmetic::Capacity),
        };
        values[i] = scaled_small(word, bits)?.magnitude;
        i += 1;
    }
    let mut scale = [0_u64; 4];
    scale[bits as usize / 64] = 1_u64 << (bits % 64);
    values[7] = Register::from_limbs(scale);
    Ok(assembly::Inputs {
        values,
        fractional_bits: bits,
    })
}

fn clock(receipt: &Receipt<'_>, stage: usize) -> Result<(bool, bool), ResidualTerminal> {
    use crate::reference::triple::{Term, evaluate};
    const ONE_BINARY64: u64 = 0x3ff0_0000_0000_0000;
    const THREE_BINARY64: u64 = 0x4008_0000_0000_0000;
    let three = if receipt.method == Method::RadauIIA && stage == 0 {
        THREE_BINARY64
    } else {
        ONE_BINARY64
    };
    let one = ONE_BINARY64;
    let terms = [
        Term {
            factors: [receipt.stage_times[stage].to_bits(), three, one],
            subtract: false,
        },
        Term {
            factors: [receipt.start.to_bits(), three, one],
            subtract: true,
        },
        Term {
            factors: [receipt.duration.to_bits(), one, one],
            subtract: true,
        },
    ];
    let defect = match evaluate(&terms) {
        Ok(row) => !row.numerator().is_zero(),
        Err(_) => return Err(ResidualTerminal::ArithmeticInvariant(ResidualStage::Clocks)),
    };
    if stage >= receipt.method.stages() {
        return Ok((defect, false));
    }
    let previous = if stage == 0 {
        receipt.start
    } else {
        receipt.stage_times[stage - 1]
    };
    let order = [
        Term {
            factors: [receipt.stage_times[stage].to_bits(), one, one],
            subtract: false,
        },
        Term {
            factors: [previous.to_bits(), one, one],
            subtract: true,
        },
    ];
    let ordered = match evaluate(&order) {
        Ok(row) => !row.negative() && !row.numerator().is_zero(),
        Err(_) => return Err(ResidualTerminal::ArithmeticInvariant(ResidualStage::Clocks)),
    };
    Ok((defect, ordered))
}

fn moment_size(channel: usize) -> usize {
    if channel == 0 {
        36
    } else if channel == 1 {
        30
    } else {
        3
    }
}
fn residual_coefficient(workspace: &Workspace, channel: usize, index: usize) -> Small {
    if channel == 0 {
        workspace.fp[index / 12][index % 12].clone()
    } else if channel == 1 {
        workspace.ft[index / 10][index % 10].clone()
    } else {
        workspace.kappa[index].clone()
    }
}
fn contract_pair(
    workspace: &Workspace,
    channel: usize,
    first: usize,
    second: usize,
) -> Calc<Medium> {
    let spatial = if channel == 0 {
        12
    } else if channel == 1 {
        10
    } else {
        1
    };
    let temporal_denominator = first / spatial + second / spatial + 1;
    let spatial_denominator = first % spatial + second % spatial + 1;
    let denominator = (temporal_denominator * spatial_denominator) as u64;
    if !assembly::MOMENT.is_multiple_of(denominator) {
        return Err(arithmetic::Capacity);
    }
    let weight = (assembly::MOMENT / denominator) * if first == second { 1 } else { 2 };
    residual_coefficient(workspace, channel, first)
        .multiply(&residual_coefficient(workspace, channel, second))?
        .scale_word(weight)
}

fn scale_component(workspace: &Workspace, channel: usize) -> Calc<Large> {
    if channel == 0 {
        workspace.moments[0].scale(&workspace.factors.charge_p)
    } else if channel == 1 {
        workspace.moments[1].scale(&workspace.factors.charge_t)
    } else {
        workspace.moments[2].scale(&workspace.factors.charge_k)
    }
}

fn checked<T>(value: Calc<T>, refusal: ResidualTerminal) -> Result<T, ResidualTerminal> {
    match value {
        Ok(value) => Ok(value),
        Err(_) => Err(refusal),
    }
}

fn step(receipt: &Receipt<'_>, state: &mut State) -> Result<(), ResidualTerminal> {
    let stage = state.stage;
    let capacity = ResidualTerminal::ArithmeticCapacity(stage);
    let mode = state.mode_phase / 2;
    let phase = state.mode_phase % 2;
    match stage {
        ResidualStage::Admission => {
            let word = match owner_word(receipt, state.index) {
                Some(w) => w,
                None => return Err(ResidualTerminal::ArithmeticInvariant(stage)),
            };
            let value = match parts(word) {
                Some(v) => v,
                None => return Err(ResidualTerminal::Nonfinite { word: state.index }),
            };
            if state.index < 7 && (value.negative || value.mantissa == 0) {
                return Err(ResidualTerminal::Nonpositive { word: state.index });
            }
            if state.index < PHYSICAL_WORDS && value.mantissa != 0 {
                state.minimum_exponent = state.minimum_exponent.min(value.exponent);
                let top = value.exponent + bit_length(value.mantissa);
                if state.maximum_top < top {
                    state.maximum_top = top;
                }
            }
            state.index += 1;
            if state.index == ADMISSION_WORDS {
                state.stage = ResidualStage::Setup;
                state.index = 0;
            }
        }
        ResidualStage::Setup => {
            let order = receipt.operator.order;
            if order.poloidal < 2
                || order.poloidal > 8
                || order.transverse < 1
                || order.transverse > 8
            {
                return Err(ResidualTerminal::Order);
            }
            let bits = (-state.minimum_exponent) as u32;
            let integer_bits = (state.maximum_top + bits as i32) as u32;
            if bits >= RESIDUAL_INPUT_BITS || integer_bits > RESIDUAL_INPUT_BITS {
                return Err(ResidualTerminal::InputCapacity {
                    fractional_bits: bits,
                    integer_bits,
                });
            }
            let inputs = checked(inputs(receipt, bits), capacity)?;
            let denominator = checked(assembly::denominator(&inputs), capacity)?;
            state.workspace.inputs = inputs;
            state.workspace.denominator = denominator;
            state.stage = ResidualStage::Clocks;
        }
        ResidualStage::Clocks => {
            let (defect, order) = clock(receipt, state.index)?;
            state.chart.clock_defect_nonzero[state.index] = defect;
            state.chart.strict_recorded_order[state.index] = order;
            state.index += 1;
            if state.index == 2 {
                state.index = 0;
                state.stage = ResidualStage::ModeFactors;
            }
        }
        ResidualStage::ModeFactors => {
            let wave = WAVES[mode];
            let m = (i64::from(wave[0]) * i64::from(wave[0])
                + i64::from(wave[1]) * i64::from(wave[1])) as u64;
            let factors = checked(assembly::factors(&state.workspace.inputs, m), capacity)?;
            state.workspace.factors = factors;
            state.stage = ResidualStage::Reconstruction;
            state.index = 0;
        }
        ResidualStage::Reconstruction => {
            let i = state.index;
            let (component, time, depth) = if i < 30 {
                (0, i / 10, i % 10)
            } else if i < 57 {
                (1, (i - 30) / 9, (i - 30) % 9)
            } else {
                (2, i - 57, 0)
            };
            let value = checked(
                assembly::reconstruct(
                    receipt,
                    &state.workspace.inputs,
                    mode,
                    phase,
                    component,
                    time,
                    depth,
                ),
                capacity,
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
                state.stage = ResidualStage::Poloidal;
            }
        }
        ResidualStage::Poloidal => {
            let t = state.index / 12;
            let r = state.index % 12;
            let value = checked(
                assembly::poloidal(
                    receipt,
                    &state.workspace.inputs,
                    &state.workspace,
                    mode,
                    phase,
                    t,
                    r,
                ),
                capacity,
            )?;
            state.workspace.fp[t][r] = value;
            state.index += 1;
            if state.index == 36 {
                state.index = 0;
                state.stage = ResidualStage::Transverse;
            }
        }
        ResidualStage::Transverse => {
            let t = state.index / 10;
            let r = state.index % 10;
            let value = checked(
                assembly::transverse(
                    receipt,
                    &state.workspace.inputs,
                    &state.workspace,
                    mode,
                    phase,
                    t,
                    r,
                ),
                capacity,
            )?;
            state.workspace.ft[t][r] = value;
            state.index += 1;
            if state.index == 30 {
                state.index = 0;
                state.stage = ResidualStage::Kinematic;
            }
        }
        ResidualStage::Kinematic => {
            let value = checked(
                assembly::kinematic(&state.workspace.inputs, &state.workspace, state.index),
                capacity,
            )?;
            state.workspace.kappa[state.index] = value;
            state.index += 1;
            if state.index == 3 {
                state.index = 0;
                state.stage = ResidualStage::Moments;
            }
        }
        ResidualStage::Moments => {
            let term = checked(
                contract_pair(&state.workspace, state.channel, state.first, state.second),
                capacity,
            )?;
            let value = checked(state.workspace.moments[state.channel].add(&term), capacity)?;
            state.workspace.moments[state.channel] = value;
            state.second += 1;
            let size = moment_size(state.channel);
            if state.second == size {
                state.first += 1;
                state.second = state.first;
            }
            if state.first == size {
                state.channel += 1;
                state.first = 0;
                state.second = 0;
            }
            if state.channel == 3 {
                state.channel = 0;
                state.index = 0;
                state.stage = ResidualStage::Scale;
            }
        }
        ResidualStage::Scale => {
            if state.workspace.moments[state.index].negative {
                return Err(ResidualTerminal::ArithmeticInvariant(stage));
            }
            let value = checked(scale_component(&state.workspace, state.index), capacity)?;
            let next = checked(state.workspace.charges[state.index].add(&value), capacity)?;
            state.workspace.charges[state.index] = next;
            state.index += 1;
            if state.index == 3 {
                state.index = 0;
                state.mode_phase += 1;
                state.workspace.moments = [const { Medium::ZERO }; 3];
                state.stage = if state.mode_phase == 6 {
                    ResidualStage::Combine
                } else if state.mode_phase.is_multiple_of(2) {
                    ResidualStage::ModeFactors
                } else {
                    ResidualStage::Reconstruction
                };
            }
        }
        ResidualStage::Combine => {
            let first = checked(
                arithmetic::add(
                    &state.workspace.charges[0].magnitude,
                    &state.workspace.charges[1].magnitude,
                ),
                capacity,
            )?;
            let total = checked(
                arithmetic::add(&first, &state.workspace.charges[2].magnitude),
                capacity,
            )?;
            let denominator = match NonZeroRegister::new(state.workspace.denominator.clone()) {
                Some(value) => value,
                None => return Err(ResidualTerminal::ArithmeticInvariant(stage)),
            };
            state.workspace.total = total;
            state.workspace.checked_denominator = Some(denominator);
            state.stage = ResidualStage::Complete;
        }
        ResidualStage::Complete => (),
    }
    state.completed_batches += 1;
    Ok(())
}

fn advance_batches(
    receipt: &Receipt<'_>,
    state: &mut State,
    max_batches: usize,
    budget: &mut Budget,
) -> Result<(), ResidualRefusal> {
    if let Some(reason) = state.terminal {
        return Err(ResidualRefusal::Terminal(reason));
    }
    let mut visited = 0;
    while visited < max_batches && state.stage != ResidualStage::Complete {
        match budget.charge_core(state.stage.cost()) {
            Ok(()) => (),
            Err(BudgetCoreFailure::Work) => return Err(ResidualRefusal::Budget),
            Err(BudgetCoreFailure::Cancelled) => return Err(ResidualRefusal::Cancelled),
        }
        match step(receipt, state) {
            Ok(()) => visited += 1,
            Err(reason) => {
                state.terminal = Some(reason);
                return Err(ResidualRefusal::Terminal(reason));
            }
        }
    }
    Ok(())
}

impl<'r, 'o> ResidualAssessment<'r, 'o> {
    pub const fn receipt(&self) -> &'r Receipt<'o> {
        self.receipt
    }
    pub const fn progress(&self) -> ResidualProgress {
        ResidualProgress {
            stage: self.state.stage,
            mode: self.state.mode_phase / 2,
            phase: self.state.mode_phase % 2,
            index: self.state.index,
            completed_batches: self.state.completed_batches,
        }
    }
    pub const fn refusal(&self) -> Option<ResidualTerminal> {
        self.state.terminal
    }
    pub fn advance(
        &mut self,
        max_batches: usize,
        budget: &mut Budget,
    ) -> Result<(), ResidualRefusal> {
        advance_batches(self.receipt, &mut self.state, max_batches, budget)
    }
    /// Incomplete or refused producers retain their original owner and exact prefix.
    pub fn finish(mut self) -> ResidualOutcome<'r, 'o> {
        if let Some(reason) = self.state.terminal {
            return ResidualOutcome::Refused {
                assessment: self,
                reason,
            };
        }
        if self.state.stage != ResidualStage::Complete {
            return ResidualOutcome::Pending(self);
        }
        match self.state.workspace.checked_denominator.take() {
            Some(denominator) => {
                // Numeric register copies are covered by the Combine precharge.
                // Explicit shared reads avoid a non-Copy array place-move in extraction.
                let components = [
                    self.state.workspace.charges[0].magnitude.clone(),
                    self.state.workspace.charges[1].magnitude.clone(),
                    self.state.workspace.charges[2].magnitude.clone(),
                ];
                ResidualOutcome::Complete(SquaredResidualCharge {
                    receipt: self.receipt,
                    components,
                    denominator,
                    total: self.state.workspace.total,
                    chart: self.state.chart,
                })
            }
            None => {
                let reason = ResidualTerminal::ArithmeticInvariant(ResidualStage::Complete);
                self.state.terminal = Some(reason);
                ResidualOutcome::Refused {
                    assessment: self,
                    reason,
                }
            }
        }
    }
}

// Keep the qualified producer source spans stable when adding this view.
mod evolution;
pub use evolution::{
    EVOLUTION_WORK_BOUND, EVOLUTION_WORKSPACE_BYTES, EvolutionEnergyBound, EvolutionEnergyRefusal,
};

// Keep existing residual/evolution source spans stable for the Riesz extension.
mod riesz;
pub use riesz::{
    MomentumRieszInterval, RIESZ_BATCH_BOUND, RIESZ_WORK_BOUND, RIESZ_WORKSPACE_BYTES,
    RieszAssessment, RieszInputDomain, RieszOutcome, RieszPrimitiveWords, RieszProgress,
    RieszRefusal, RieszStage, RieszTerminal, RieszWitnessProposal,
};

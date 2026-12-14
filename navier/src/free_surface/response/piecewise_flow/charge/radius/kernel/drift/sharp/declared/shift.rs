//! The shift of one cell (Lean `DeclaredShift`): the direction `psi` of the
//! intake's skew shift, built exactly from the packet's words and the
//! proposer's restoring words `beta_0`, its constant packet, and the exact
//! functionals that the rows of Lean `ShiftedRadiusRows` read.
//!
//! Per shifted mode `m` and phase `p`, with `b = c.block m p` (Lean
//! `CellData.block`), `R = rho g + gamma k0^2 |n|^2` (Lean
//! `parameterScales`) and `[x]` the binary64 word nearest to the exact `x`
//! on the floor `2^-F` (nearest.rs), coordinate by coordinate:
//!
//! ```text
//! k2     = b.kappa 2 = sum_e increments (b.V 2)    the curvature of the trace of C
//! c_eta  = scalarPowers b.eta 2                    the curvature of the height
//! h      = [k2]                                    Lean hw, the height words of psi
//! beta   = [-R c_eta beta_0]                       Lean β, the velocity words of psi
//! mu     = [R k2 beta_0]                           Lean μw, the rank-one load words
//! ```
//!
//! An unshifted mode has `h = beta = mu = 0`. The functionals, exact on the
//! words of the shift, are
//!
//! ```text
//! KH  = sum_m shiftedModeK c m h = sum_m sum_p D R scalarTimeMoment (b.kappa - h (1/3, -4/3, 1))
//! Q   = sum_m R sum_p tau_p^2,  tau_p = sum_e increments (primalLocal beta_p)
//! Hh  = sum_m R sum_p h_p^2
//! ```
//!
//! The shift packet is Lean `shiftPacket c beta h dual` without its dual:
//! the cell's descriptor, parameters, waves, clocks and duration, at every
//! node the poloidal words `beta`, no transverse words and the height words
//! `h`, and no load. The load words are `mu` at every node (Lean
//! `fun p _ => μw p`); the rate words are `beta` per mode, read by
//! `evaluate_shifted_price` as `shiftWords beta`.
//!
//! Scales. `F` is the scale the declared charge admits for the cell with no
//! declared or dual words, and every word of the shift lies on `2^-F`, so the
//! cell's chart reads `h` and `beta` exactly. On it `W(1)` and `eta` are
//! `Lambda` times their values, `Lambda` the common scale; flux.rs `kappa` is
//! `Lambda P D kappa`, `P = 2^F`; and `time_square` is 540 times a time
//! integral, so
//! `shiftedModeK = R_P sum_p ts(3 kappa - Lambda P D h (1, -4, 3)) / (4860 Lambda^2 P^4 D_P)`
//! with `R_P = R P^3` and `D_P = D P`. At `h = 0` the sum over the modes is
//! the declared charge's kinematic charge, `K = sum_m modeK`. As the
//! declared charge, the contact to Lean is tested against a rational
//! transcription, not proved.
use super::super::SHARP_MODES;
use super::chart::{self, Chart};
use super::flux::add_positive;
use super::{CROSSWIND, DeclaredLoadWordsV1, DeclaredModeWordsV1};
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Context, Nat, visit,
};
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS, ChargeRefusal, ChargeStage,
    ChargeStatistics, DualNodeWords, ExactChargeRatio,
};
use crate::free_surface::response::piecewise_flow::{
    PiecewiseCellWordsV1, PiecewiseModeWords, T9_DOF,
};

mod nearest;
mod words;

use words::{mode_shift, profile};

/// The proposer's choice for one mode.
// A word record read by reference; a box would only add an allocation.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModeShiftV1 {
    /// No shift: `psi = 0`.
    Unshifted,
    /// The intake's skew shift along the restoring words `beta_0`, binary64
    /// words in the coordinates of `PiecewiseModeWords::poloidal`, per
    /// phase; `beta_0` approximates `M^-1 tr`, the kinetic representer of the
    /// normal trace. Any finite words are admitted: they choose the
    /// direction, the rows price it.
    Restoring([[u64; 2]; T9_DOF]),
}

/// The proposer's choice of the shift of a cell, per mode in catalogue
/// order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShiftChoiceV1 {
    pub modes: [ModeShiftV1; MODES],
}

impl ShiftChoiceV1 {
    /// No mode shifted.
    pub const NONE: Self = Self {
        modes: [ModeShiftV1::Unshifted; MODES],
    };
}

/// The shift of one cell: its words and its exact functionals `KH`
/// (J/(m^2 s)), `Q` (J/(m^2 s^4)) and `Hh` (J/(m^2 s^2)) of the module
/// documentation, `psi` being a rate (`U = C + D P psi`). Only
/// `evaluate_cell_shift` constructs it.
///
/// It is a value, not a bound: a shifted step checks its words above
/// these. It grants no charge of the shift packet, no price and no radius;
/// the words of `psi` are a choice, not a property of the reference.
#[derive(Clone, Debug)]
pub struct CellShift {
    packet: PiecewiseCellWordsV1,
    load: DeclaredLoadWordsV1,
    rate: [DeclaredModeWordsV1; MODES],
    kinematic: ExactChargeRatio,
    profile: ExactChargeRatio,
    readout: ExactChargeRatio,
    statistics: ChargeStatistics,
}

impl CellShift {
    /// The shift packet, Lean `shiftPacket c beta h dual` without its dual.
    pub const fn packet(&self) -> &PiecewiseCellWordsV1 {
        &self.packet
    }

    /// The load words `mu` at every node.
    pub const fn load(&self) -> &DeclaredLoadWordsV1 {
        &self.load
    }

    /// The velocity words `beta` of every mode, catalogue order.
    pub const fn rate(&self) -> &[DeclaredModeWordsV1; MODES] {
        &self.rate
    }

    /// `KH = sum_m shiftedModeK c m h`.
    pub const fn kinematic(&self) -> &ExactChargeRatio {
        &self.kinematic
    }

    /// `Q = sum_m R sum_p tau_p^2`.
    pub const fn profile(&self) -> &ExactChargeRatio {
        &self.profile
    }

    /// `Hh = sum_m R sum_p h_p^2`.
    pub const fn readout(&self) -> &ExactChargeRatio {
        &self.readout
    }

    pub const fn statistics(&self) -> ChargeStatistics {
        self.statistics
    }
}

/// Visits the restoring words of every shifted mode (`Nonfinite`).
fn visit_choice(choice: &ShiftChoiceV1, fractional: &mut u32, integer: &mut u32) -> Calc<()> {
    let mut slot = 0;
    while slot < MODES * T9_DOF {
        let (mode, coordinate) = (slot / T9_DOF, slot % T9_DOF);
        if let ModeShiftV1::Restoring(words) = &choice.modes[mode] {
            visit(words[coordinate][0], fractional, integer)?;
            visit(words[coordinate][1], fractional, integer)?;
        }
        slot += 1;
    }
    Ok(())
}

/// The restoring words of every shifted mode: finite (`Nonfinite`) and
/// within the input capacity (`InputCapacity`).
fn admit_choice(choice: &ShiftChoiceV1) -> Calc<()> {
    let mut fractional = 0;
    let mut integer = 0;
    visit_choice(choice, &mut fractional, &mut integer)?;
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(ChargeRefusal::InputCapacity);
    }
    Ok(())
}

/// The exact sums of the functionals over the modes, before their common
/// denominators.
struct Sums {
    kinematic: Nat,
    profile: Nat,
    readout: Nat,
}

/// The cell's packet with the given state words at every node and no load.
fn shift_packet(
    packet: &PiecewiseCellWordsV1,
    states: [PiecewiseModeWords; MODES],
) -> PiecewiseCellWordsV1 {
    PiecewiseCellWordsV1 {
        descriptor: packet.descriptor,
        parameters: packet.parameters,
        integer_waves: packet.integer_waves,
        start: packet.start,
        duration: packet.duration,
        stage_times: packet.stage_times,
        source: states,
        stages: [states; 2],
        endpoint_load: [[[[0; 2]; 3]; MODES]; 2],
        stage_load: [[[[0; 2]; 3]; MODES]; 2],
    }
}

/// The load words `mu` of every mode at every node.
fn load_words(load: &[DeclaredModeWordsV1; MODES]) -> DeclaredLoadWordsV1 {
    let mut out = DeclaredLoadWordsV1::ZERO;
    let mut node = 0;
    while node < 3 {
        out.values[node] = [load[SHARP_MODES[0]], load[SHARP_MODES[1]]];
        out.crosswind[node] = load[CROSSWIND];
        node += 1;
    }
    out
}

/// The words of every mode and their kinematic and readout sums.
fn modes(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    chart: &Chart,
    choice: &ShiftChoiceV1,
    states: &mut [PiecewiseModeWords; MODES],
    loads: &mut [DeclaredModeWordsV1; MODES],
    sums: &mut Sums,
) -> Calc<()> {
    let mut mode = 0;
    while mode < MODES {
        let [k, r] = mode_shift(
            ctx,
            packet,
            chart,
            choice.modes[mode],
            mode,
            &mut states[mode],
            &mut loads[mode],
        )?;
        sums.kinematic = add_positive(ctx, &sums.kinematic, &k)?;
        sums.readout = add_positive(ctx, &sums.readout, &r)?;
        mode += 1;
    }
    Ok(())
}

/// The profile sum over the shifted modes, on the shift packet.
fn profiles(
    ctx: &mut Context,
    shift: &PiecewiseCellWordsV1,
    chart: &Chart,
    choice: &ShiftChoiceV1,
    sums: &mut Sums,
) -> Calc<()> {
    let mut mode = 0;
    while mode < MODES {
        if let ModeShiftV1::Restoring(_) = choice.modes[mode] {
            let q = profile(ctx, shift, chart, mode)?;
            sums.profile = add_positive(ctx, &sums.profile, &q)?;
        }
        mode += 1;
    }
    Ok(())
}

/// `x P^k` as a register.
fn power(ctx: &mut Context, value: Nat, chart: &Chart, k: usize) -> Calc<Nat> {
    ctx.shift(&value, k * chart.fractional as usize)
}

/// Builds the shift of `packet` for `choice`. Refusals: the packet's words
/// as the declared charge admits them with no declared or dual words
/// (`Descriptor`, `Nonpositive`, `Nonfinite`, `InputCapacity`), a restoring
/// word nonfinite or beyond the input capacity, a word of the shift at or
/// beyond `2^1024` and an intermediate beyond its register
/// (`ArithmeticCapacity`). All words are borrowed and unchanged.
///
/// Success grants the words and the exact values of `CellShift`. With
/// `ShiftChoiceV1::NONE` every word of the shift is zero, `Q = Hh = 0` and
/// `KH` is the cell's kinematic charge `K`.
pub fn evaluate_cell_shift(
    packet: &PiecewiseCellWordsV1,
    choice: &ShiftChoiceV1,
) -> Result<CellShift, ChargeRefusal> {
    let mut ctx = Context::new();
    let none = DeclaredLoadWordsV1::ZERO;
    let fractional = chart::admission(&mut ctx, packet, &DualNodeWords::ZERO, &none)?;
    admit_choice(choice)?;
    ctx.stage = ChargeStage::Factors;
    let chart = chart::chart(&mut ctx, packet, fractional)?;
    ctx.stage = ChargeStage::Shapes;
    let zero = PiecewiseModeWords {
        poloidal: [[0; 2]; T9_DOF],
        transverse: [[0; 2]; T9_DOF],
        height: [0; 2],
    };
    let mut states = [zero; MODES];
    let mut loads = [DeclaredModeWordsV1 {
        poloidal: [[0; 2]; T9_DOF],
    }; MODES];
    let mut sums = Sums {
        kinematic: Nat::ZERO,
        profile: Nat::ZERO,
        readout: Nat::ZERO,
    };
    modes(
        &mut ctx,
        packet,
        &chart,
        choice,
        &mut states,
        &mut loads,
        &mut sums,
    )?;
    let shift = shift_packet(packet, states);
    profiles(&mut ctx, &shift, &chart, choice, &mut sums)?;
    ctx.stage = ChargeStage::Combine;
    let common: Nat = ctx.mul_nat(&chart.common, &chart.common)?;
    let k_den: Nat = ctx.mul_nat(&common, &chart.parameters[6].magnitude)?;
    let k_den = power(&mut ctx, k_den, &chart, 4)?;
    let k_den = ctx.word_nat(&k_den, 4860)?;
    let q_den = power(&mut ctx, common, &chart, 3)?;
    let one = ctx.natural::<160>(1)?;
    let h_den = power(&mut ctx, one, &chart, 5)?;
    let kinematic = ctx.positive_ratio(sums.kinematic, k_den)?;
    let profile = ctx.positive_ratio(sums.profile, q_den)?;
    let readout = ctx.positive_ratio(sums.readout, h_den)?;
    Ok(CellShift {
        packet: shift,
        load: load_words(&loads),
        rate: rate_words(&states),
        kinematic,
        profile,
        readout,
        statistics: ctx.stats,
    })
}

/// The velocity words `beta` of every mode.
fn rate_words(states: &[PiecewiseModeWords; MODES]) -> [DeclaredModeWordsV1; MODES] {
    let mut out = [DeclaredModeWordsV1 {
        poloidal: [[0; 2]; T9_DOF],
    }; MODES];
    let mut mode = 0;
    while mode < MODES {
        out[mode].poloidal = states[mode].poloidal;
        mode += 1;
    }
    out
}

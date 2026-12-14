//! The exact residual charge of a cell against its load plus a declared
//! kinetic load, per mode (Lean `DeclaredCharge`).
//!
//! The reference's stepper declares, per mode `m` and phase `p`, a kinetic
//! load `Lambda` in the slope space of the state's poloidal words, valued at
//! the time nodes `theta = 0, 1/3, 1` and quadratic in `theta` as the state
//! is (Lean `primalPowers Lambda`). The reference is measured
//! against the cell load plus `massDual (declaredLoad Lambda)`. In the flux
//! `alpha` the rate enters only as `-(rho h / Q) V_t - rho h tail (forward
//! V_t)`, so (Lean `declaredAlpha`)
//!
//! ```text
//! alpha_Lambda = alpha + (rho h / Q) Lambda + rho h tail (forward Lambda)
//! I_m = sum_p D ((h / mu) (T(alpha_Lambda, alpha_Lambda) / 4 + Q T(beta, beta))
//!               + h / (mu q^2) (T(fluxA, fluxA) + T(fluxB, fluxB) / Q))
//! ```
//!
//! with `T` the time product moment, `beta`, `fluxA`, `fluxB` and the dual
//! words as in `evaluate_cell`: `I_m` is Lean `modeDeclaredI c m (words m)`,
//! the sum over phases of `declaredI`, on every mode. The kinematic charge
//! `K` is the cell's, unchanged.
//!
//! Lean. `declared_full_charge` bounds the time integral over the cell of
//! the squared residual of mode `m` against `load + massDual (declaredLoad
//! c hc m start Lambda)` by `I_m`; a word above `I_m` is the `charge`
//! hypothesis of `declaredCells_of_words`. Zero words give `I_m = modeI`
//! (`modeDeclaredI_zero`), and the sum over the modes is the momentum of
//! `evaluate_cell`, numerator for numerator over the same denominator.
//!
//! Arithmetic. The charge kernel (kernel.rs) is pinned and keeps its chart,
//! factors and element shapes private, so chart.rs and shapes.rs re-derive
//! them on the public arithmetic of `arithmetic.rs` and `polynomial.rs`:
//! values are those of kernel.rs at the same scale, the declared slope is
//! read by `poly::field` from a carrier packet, and flux.rs adds the two
//! declared terms. Every value is an exact rational in the 10240-bit
//! registers of the charge kernel; a capacity overflow is a refusal. No
//! proof lane extracts this code: its contact to Lean `modeDeclaredI` is
//! tested against a rational transcription, not proved, and the charge
//! lanes' contact of `evaluate_cell` does not extend to it.
use super::SHARP_MODES;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{Calc, Context, Nat};
use crate::free_surface::response::piecewise_flow::charge::{
    ChargeRefusal, ChargeStage, ChargeStatistics, DualNodeWords, ExactChargeRatio,
};
use crate::free_surface::response::piecewise_flow::{
    PiecewiseCellWordsV1, PiecewiseModeWords, T9_DOF,
};
use crate::free_surface::response::{MODES, WAVES};
use crate::reference::Register;

mod chart;
mod flux;
mod price;
mod shapes;
mod shift;

pub use price::{DeclaredPrice, evaluate_declared_price, evaluate_shifted_price};
pub use shift::{CellShift, ModeShiftV1, ShiftChoiceV1, evaluate_cell_shift};

/// The declared kinetic load of one mode at one time node: per coordinate
/// and phase the binary64 word of the exact value of `Lambda`,
/// in the coordinates of `PiecewiseModeWords::poloidal` (free nodes 1..9,
/// then element-major bubbles; the bed value is zero), per second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeclaredModeWordsV1 {
    pub poloidal: [[u64; 2]; T9_DOF],
}

/// The declared kinetic load of one radius cell, Lean `words n m` of
/// `declaredCells_of_words`: `values[node][position]` is the load of mode
/// `SHARP_MODES[position]` and `crosswind[node]` that of the crosswind mode
/// `CROSSWIND`, at `theta = 0, 1/3, 1` for `node = 0, 1, 2`. Zero crosswind
/// words declare no crosswind load and leave every charge as without them.
///
/// Normalisation. The words are values, not coefficients: `Lambda(theta) =
/// (3 theta^2 - 4 theta + 1) L0 + (9/2) (theta - theta^2) L1 + (3 theta^2
/// / 2 - theta / 2) L2`, the interpolation of the state's words. A reference
/// that carries the drift solves its poloidal equation with the kinetic load
/// `M Lambda(t)` added, `M` the poloidal mass form `rho h (<W, W'> + <V, V'>
/// / Q)` in these coordinates (the stepper's `PiecewiseModeMatrices::mass`):
/// the charge measures the rate `V_t - Lambda` in place of `V_t`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredLoadWordsV1 {
    pub values: [[DeclaredModeWordsV1; 2]; 3],
    pub crosswind: [DeclaredModeWordsV1; 3],
}

impl DeclaredLoadWordsV1 {
    /// No declared load.
    pub const ZERO: Self = Self {
        values: [[DeclaredModeWordsV1 {
            poloidal: [[0; 2]; T9_DOF],
        }; 2]; 3],
        crosswind: [DeclaredModeWordsV1 {
            poloidal: [[0; 2]; T9_DOF],
        }; 3],
    };

    /// The words of catalogue mode `mode` at time node `node`.
    pub(super) const fn mode(&self, node: usize, mode: usize) -> &DeclaredModeWordsV1 {
        if mode == CROSSWIND {
            &self.crosswind[node]
        } else if mode == SHARP_MODES[0] {
            &self.values[node][0]
        } else {
            &self.values[node][1]
        }
    }

    /// Whether `other` declares the same words, word for word.
    pub(super) fn same(&self, other: &Self) -> bool {
        let mut same = true;
        let mut slot = 0;
        while slot < 3 * MODES * T9_DOF {
            let (node, mode) = (slot / (MODES * T9_DOF), (slot / T9_DOF) % MODES);
            let left = self.mode(node, mode).poloidal[slot % T9_DOF];
            let right = other.mode(node, mode).poloidal[slot % T9_DOF];
            if left[0] != right[0] || left[1] != right[1] {
                same = false;
            }
            slot += 1;
        }
        same
    }
}

/// Catalogue index of the crosswind mode `(0, 2)`.
pub const CROSSWIND: usize = 1;

const _: () = assert!(WAVES[CROSSWIND][0] == 0 && CROSSWIND != SHARP_MODES[0]);
const _: () = assert!(CROSSWIND != SHARP_MODES[1]);

/// The exact declared charges of a cell: per mode Lean `modeDeclaredI`
/// (J/m^2) and the cell's kinematic charge Lean `CellData.K` (J/(m^2 s)).
/// Only `evaluate_declared_charge` constructs it.
///
/// It is a value, not a bound: the declared step checks its charge words
/// above it. It grants nothing about the declared words: neither that they
/// represent the drift on the reference (the mismatch is the declared
/// allowance's) nor any other packet or load.
#[derive(Clone, Debug)]
pub struct DeclaredCellCharge {
    modes: [ExactChargeRatio; MODES],
    kinematic: ExactChargeRatio,
    statistics: ChargeStatistics,
}

impl DeclaredCellCharge {
    /// `I_m` of every mode, in catalogue order.
    pub const fn modes(&self) -> &[ExactChargeRatio; MODES] {
        &self.modes
    }

    /// `K`, equal to `evaluate_cell`'s as a rational; numerator and
    /// denominator are its own word for word when no declared word is finer
    /// than the finest word of the packet and its dual.
    pub const fn kinematic(&self) -> &ExactChargeRatio {
        &self.kinematic
    }

    pub const fn statistics(&self) -> ChargeStatistics {
        self.statistics
    }
}

/// A packet whose poloidal words of mode `m` at node `node` are the
/// declared words of `m` at `node` and whose state, height and load words
/// are otherwise zero: the words `poly::field` reads for `Lambda`.
fn carrier(packet: &PiecewiseCellWordsV1, declared: &DeclaredLoadWordsV1) -> PiecewiseCellWordsV1 {
    let zero = PiecewiseModeWords {
        poloidal: [[0; 2]; T9_DOF],
        transverse: [[0; 2]; T9_DOF],
        height: [0; 2],
    };
    let mut out = PiecewiseCellWordsV1 {
        descriptor: packet.descriptor,
        parameters: packet.parameters,
        integer_waves: packet.integer_waves,
        start: packet.start,
        duration: packet.duration,
        stage_times: packet.stage_times,
        source: [zero; MODES],
        stages: [[zero; MODES]; 2],
        endpoint_load: [[[[0; 2]; 3]; MODES]; 2],
        stage_load: [[[[0; 2]; 3]; MODES]; 2],
    };
    let mut slot = 0;
    while slot < 3 * MODES {
        let (node, mode) = (slot / MODES, slot % MODES);
        let words = declared.mode(node, mode).poloidal;
        if node == 0 {
            out.source[mode].poloidal = words;
        } else {
            out.stages[node - 1][mode].poloidal = words;
        }
        slot += 1;
    }
    out
}

/// `momentum D / denominator`.
fn mode_ratio(
    ctx: &mut Context,
    momentum: &Nat,
    duration: &Register<16>,
    denominator: &Nat,
) -> Calc<ExactChargeRatio> {
    let numerator: Nat = ctx.mul_nat(momentum, duration)?;
    ctx.positive_ratio(numerator, denominator.clone())
}

/// The exact declared charges of `packet` with its dual against `declared`.
/// Refusals, as `evaluate_cell`'s: the catalogue waves (`Descriptor`), a
/// nonpositive or nonfinite parameter or duration, any other word nonfinite
/// (`Nonfinite`), a word, declared ones included, beyond the input capacity
/// (`InputCapacity`), and an intermediate beyond its register
/// (`ArithmeticCapacity`). All words are borrowed and unchanged.
///
/// Success grants the values of `DeclaredCellCharge`. Zero declared words
/// give the momentum and kinematic charges of `evaluate_cell` exactly, the
/// registers word for word: the per-mode numerators add up to its momentum
/// numerator over the same denominator.
pub fn evaluate_declared_charge(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    declared: &DeclaredLoadWordsV1,
) -> Result<DeclaredCellCharge, ChargeRefusal> {
    let mut ctx = Context::new();
    let fractional = chart::admission(&mut ctx, packet, dual, declared)?;
    ctx.stage = ChargeStage::Factors;
    let chart = chart::chart(&mut ctx, packet, fractional)?;
    let carrier = carrier(packet, declared);
    let sums = flux::sums(&mut ctx, packet, dual, &carrier, &chart)?;
    ctx.stage = ChargeStage::Combine;
    let c2: Nat = ctx.mul_nat(&chart.common, &chart.common)?;
    let a2: Nat = ctx.mul_nat(&chart.physical, &chart.physical)?;
    let i_den: Nat = ctx.mul_nat(&c2, &a2)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.norm)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.weight_denominator)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.p)?;
    let duration = &chart.parameters[6].magnitude;
    let first = mode_ratio(&mut ctx, &sums.momentum[0], duration, &i_den)?;
    let second = mode_ratio(&mut ctx, &sums.momentum[1], duration, &i_den)?;
    let third = mode_ratio(&mut ctx, &sums.momentum[2], duration, &i_den)?;
    let one = ctx.natural::<160>(1)?;
    let p4 = ctx.shift(&one, 4 * fractional as usize)?;
    let k_den: Nat = ctx.mul_nat(&c2, duration)?;
    let k_den: Nat = ctx.mul_nat(&k_den, &p4)?;
    let k_den = ctx.word_nat(&k_den, 540)?;
    let kinematic = ctx.positive_ratio(sums.kinematic, k_den)?;
    Ok(DeclaredCellCharge {
        modes: [first, second, third],
        kinematic,
        statistics: ctx.stats,
    })
}

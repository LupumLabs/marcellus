//! The exact price of a declared kinetic load: per mode `m` the square
//! `D int ||lambda_m||^2` of the Cauchy Schwarz bound
//! `int ||lambda_m|| <= sqrt(D int ||lambda_m||^2)` over the cell (Lean
//! `declaredLoad_integral_le`), where (Lean `declaredKinetic`,
//! `declaredLoad_kinetic`)
//!
//! ```text
//! int ||lambda_m||^2 = D sum_p rho h (T(W_Lambda, W_Lambda) + T(Lambda, Lambda) / Q)
//! ```
//!
//! with `W_Lambda = forward Lambda`, `T` the time product moment over the
//! depth and `theta in [0, 1]`, and `Q = q^2 h^2`. The slopes are read as in
//! the declared charge, by `poly::field` from the carrier packet of the
//! declared words, and squared by `poly::square`: on the chart's common
//! scale `c` a square is `c^2 norm` times its value. With the parameters as
//! integers `x P`, `P = 2^F` the finest scale of the parameters, the
//! duration and the declared words,
//!
//! ```text
//! D int ||lambda||^2 = D_P^2 rho_P (n k0_P^2 h_P^2 S_W + P^4 S_V) / (P^4 n k0_P^2 h_P c^2 norm)
//! ```
//!
//! `n = |n|^2`, `S_W` and `S_V` the squares summed over phases and elements.
//! Every value is an exact rational in the 10240-bit registers of the charge
//! kernel; a capacity overflow is a refusal. As the declared charge, its
//! contact to Lean `declaredKinetic` is tested against a rational
//! transcription, not proved.
//!
//! The shifted price is the price of the words `Lambda + (beta / 3, 0, 0)`
//! (Lean `words + shiftWords beta`), which are not binary64 words: the slope
//! is read as `3 Lambda + (beta, 0, 0)`, the field of two carriers, and its
//! squares are divided by 9. The interpolation of `(beta, 0, 0)` is
//! `(3 theta^2 - 4 theta + 1) beta = 3 p(theta) beta`.
use super::super::SHARP_MODES;
use super::chart::{self, Chart, monomial};
use super::{CROSSWIND, DeclaredLoadWordsV1, DeclaredModeWordsV1, carrier};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Context, Large, Nat, Small, visit,
};
use crate::free_surface::response::piecewise_flow::charge::polynomial::{self as poly, Raw};
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS, ChargeRefusal, ChargeStage,
    ChargeStatistics, DualNodeWords, ExactChargeRatio,
};
use crate::free_surface::response::piecewise_flow::{PiecewiseCellWordsV1, T9_ELEMENTS};
use crate::free_surface::response::{MODES, WAVES};

/// The exact prices of a cell's declared words: per mode Lean
/// `D * declaredKinetic c m (words m)`, in J/m^2. Only
/// `evaluate_declared_price` constructs it.
///
/// It is a value, not a bound: a remainder or mismatch row checks a word
/// whose square is above it. It grants nothing about the declared load
/// itself: neither that it represents the reference's defect nor any charge.
#[derive(Clone, Debug)]
pub struct DeclaredPrice {
    modes: [ExactChargeRatio; MODES],
    statistics: ChargeStatistics,
}

impl DeclaredPrice {
    /// `D int ||lambda_m||^2` of every mode, in catalogue order.
    pub const fn modes(&self) -> &[ExactChargeRatio; MODES] {
        &self.modes
    }

    pub const fn statistics(&self) -> ChargeStatistics {
        self.statistics
    }
}

/// Admits the parameters, the duration, the declared words and the shift
/// words and returns their finest scale `F`. Refusals, in order: the
/// catalogue waves (`Descriptor`), a parameter or the duration nonpositive or
/// nonfinite, a declared or shift word nonfinite (`Nonfinite`), and `F` or
/// the integer bits beyond the input capacity (`InputCapacity`).
fn admission(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    declared: &DeclaredLoadWordsV1,
    shift: &DeclaredLoadWordsV1,
) -> Calc<u32> {
    chart::waves(packet)?;
    let mut fractional = 0;
    let mut integer = 0;
    chart::parameters(packet, &mut fractional, &mut integer)?;
    chart::positive_word(packet.duration)?;
    visit(packet.duration, &mut fractional, &mut integer)?;
    chart::declaration(declared, &mut fractional, &mut integer)?;
    chart::declaration(shift, &mut fractional, &mut integer)?;
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(ChargeRefusal::InputCapacity);
    }
    ctx.stats.fractional_bits = fractional;
    ctx.stats.integer_bits = integer;
    Ok(fractional)
}

fn add_positive(ctx: &mut Context, sum: &Nat, value: &Nat) -> Calc<Nat> {
    let total = ctx.add(
        &Large::signed(sum.clone(), false),
        &Large::signed(value.clone(), false),
    )?;
    Ok(total.magnitude)
}

/// The declared words read by the price: their carrier and, for a shifted
/// price, the carrier of `(beta, 0, 0)`.
struct Carriers {
    declared: PiecewiseCellWordsV1,
    shift: Option<PiecewiseCellWordsV1>,
}

/// `3 value + shift`, coefficient by coefficient.
fn tripled(ctx: &mut Context, value: &Raw, shift: &Raw) -> Calc<Raw> {
    let mut out = poly::raw_zero();
    let mut slot = 0;
    while slot < 30 {
        let (t, i) = (slot / 10, slot % 10);
        let three = ctx.scale(&value[t][i], 3)?;
        out[t][i] = ctx.add(&three, &shift[t][i])?;
        slot += 1;
    }
    Ok(out)
}

/// The squares of `W_Lambda` and `Lambda` on element `e`, advancing the
/// prefix `W(bed of e)`; for a shifted price, of `3 W_Lambda + W_s` and
/// `3 Lambda + s`, `s` the slope of `(beta, 0, 0)`.
fn element_squares(
    ctx: &mut Context,
    carriers: &Carriers,
    at: [usize; 3],
    fractional: u32,
    prefix: &mut [Small; 3],
) -> Calc<[Nat; 2]> {
    let [mode, phase, e] = at;
    let selected = poly::selection(mode, phase, e, false, false);
    let declared = &carriers.declared;
    let value = poly::field(ctx, declared, &DualNodeWords::ZERO, selected, fractional)?;
    let value = match &carriers.shift {
        Some(shift) => {
            let rate = poly::field(ctx, shift, &DualNodeWords::ZERO, selected, fractional)?;
            tripled(ctx, &value, &rate)?
        }
        None => value,
    };
    let forward = poly::primitive(ctx, &value, e, prefix)?;
    *prefix = poly::top(ctx, &forward)?;
    let forward = poly::promote(ctx, &forward)?;
    let value = poly::promote(ctx, &value)?;
    Ok([
        poly::square(ctx, &forward, e)?,
        poly::square(ctx, &value, e)?,
    ])
}

/// `S_W` and `S_V` of one phase, summed over the elements bed to top.
fn phase_squares(
    ctx: &mut Context,
    carriers: &Carriers,
    mode: usize,
    phase: usize,
    fractional: u32,
) -> Calc<[Nat; 2]> {
    let mut prefix = poly::row_zero();
    let mut sums = [Nat::ZERO, Nat::ZERO];
    let mut e = 0;
    while e < T9_ELEMENTS {
        let [w, v] = element_squares(ctx, carriers, [mode, phase, e], fractional, &mut prefix)?;
        sums[0] = add_positive(ctx, &sums[0], &w)?;
        sums[1] = add_positive(ctx, &sums[1], &v)?;
        e += 1;
    }
    Ok(sums)
}

/// `D int ||lambda_m||^2` of mode `mode`.
fn mode_price(
    ctx: &mut Context,
    chart: &Chart,
    carriers: &Carriers,
    mode: usize,
) -> Calc<ExactChargeRatio> {
    let n = (WAVES[mode][0] * WAVES[mode][0] + WAVES[mode][1] * WAVES[mode][1]) as u64;
    ctx.stage = ChargeStage::Shapes;
    let [w0, v0] = phase_squares(ctx, carriers, mode, 0, chart.fractional)?;
    let [w1, v1] = phase_squares(ctx, carriers, mode, 1, chart.fractional)?;
    ctx.stage = ChargeStage::Combine;
    let w = add_positive(ctx, &w0, &w1)?;
    let v = add_positive(ctx, &v0, &v1)?;
    // `n h_P^2 rho_P k0_P^2 D_P^2` and `rho_P D_P^2 P^4`.
    let lead = monomial(ctx, chart, [2, 1, 0, 0, 0, 2, 2], 0, n)?;
    let rest = monomial(ctx, chart, [0, 1, 0, 0, 0, 0, 2], 4, 1)?;
    let lead: Nat = ctx.mul_nat(&lead, &w)?;
    let rest: Nat = ctx.mul_nat(&rest, &v)?;
    let numerator = add_positive(ctx, &lead, &rest)?;
    // `n h_P k0_P^2 P^4 c^2 norm`.
    let denominator = monomial(ctx, chart, [1, 0, 0, 0, 0, 2, 0], 4, n)?;
    let denominator: Nat = ctx.mul_nat(&denominator, &chart.common)?;
    let denominator: Nat = ctx.mul_nat(&denominator, &chart.common)?;
    let denominator: Nat = ctx.mul_nat(&denominator, &chart.norm)?;
    let denominator = if carriers.shift.is_some() {
        ctx.word_nat(&denominator, 9)?
    } else {
        denominator
    };
    ctx.positive_ratio(numerator, denominator)
}

/// The prices of every mode on `carriers` at the parameters and duration of
/// `packet`, after admitting `declared` and `shift`.
fn prices(
    packet: &PiecewiseCellWordsV1,
    declared: &DeclaredLoadWordsV1,
    shift: &DeclaredLoadWordsV1,
    carriers: &Carriers,
) -> Result<DeclaredPrice, ChargeRefusal> {
    let mut ctx = Context::new();
    let fractional = admission(&mut ctx, packet, declared, shift)?;
    ctx.stage = ChargeStage::Factors;
    let chart = chart::chart(&mut ctx, packet, fractional)?;
    let first = mode_price(&mut ctx, &chart, carriers, 0)?;
    let second = mode_price(&mut ctx, &chart, carriers, 1)?;
    let third = mode_price(&mut ctx, &chart, carriers, 2)?;
    Ok(DeclaredPrice {
        modes: [first, second, third],
        statistics: ctx.stats,
    })
}

/// The exact prices of `declared` at the parameters and duration of
/// `packet`. Refusals as `admission`, and an intermediate beyond its
/// register (`ArithmeticCapacity`). No other packet word is read; all words
/// are borrowed and unchanged.
///
/// Success grants the values of `DeclaredPrice`; zero words of a mode give
/// it the exact price zero.
pub fn evaluate_declared_price(
    packet: &PiecewiseCellWordsV1,
    declared: &DeclaredLoadWordsV1,
) -> Result<DeclaredPrice, ChargeRefusal> {
    let carriers = Carriers {
        declared: carrier(packet, declared),
        shift: None,
    };
    prices(packet, declared, &DeclaredLoadWordsV1::ZERO, &carriers)
}

/// The exact prices of `declared` plus the rate words of a shift along the
/// velocity words `rate` (catalogue order): per mode Lean `D * declaredKinetic
/// c m (words m + shiftWords (beta m))`, `shiftWords beta = (beta / 3, 0, 0)`
/// at the nodes `0, 1/3, 1`, the price row of `shiftedLoad_words_integral_le`
/// (`declaredLoad_shift`). Refusals and reads as `evaluate_declared_price`,
/// the rate words admitted with the declared words.
///
/// Success grants the values of `DeclaredPrice` for the summed words; zero
/// rate words give `evaluate_declared_price` of `declared` as a rational. It
/// grants nothing about the shift itself.
pub fn evaluate_shifted_price(
    packet: &PiecewiseCellWordsV1,
    declared: &DeclaredLoadWordsV1,
    rate: &[DeclaredModeWordsV1; MODES],
) -> Result<DeclaredPrice, ChargeRefusal> {
    let mut shift = DeclaredLoadWordsV1::ZERO;
    shift.values[0] = [rate[SHARP_MODES[0]], rate[SHARP_MODES[1]]];
    shift.crosswind[0] = rate[CROSSWIND];
    let carriers = Carriers {
        declared: carrier(packet, declared),
        shift: Some(carrier(packet, &shift)),
    };
    prices(packet, declared, &shift, &carriers)
}

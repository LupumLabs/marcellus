//! Admission and the exact parameter chart of the declared charge. The charge
//! kernel (kernel.rs, pinned by the charge lanes) keeps these private, so they
//! are re-derived here on the public arithmetic of `arithmetic.rs` and
//! `polynomial.rs`, word for word in value: the same refusals, the same
//! finest scale `F` when no declared word is finer, and the multipliers
//! `0..=13` of kernel.rs `factor` and `weight`. Two multipliers are new: the
//! declared slope and the declared tail, `D` times multipliers 2 and 4.
use super::DeclaredLoadWordsV1;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Context, Large, Nat, Small, decoded, parts, visit,
};
use crate::free_surface::response::piecewise_flow::charge::polynomial as poly;
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS, ChargeRefusal, ChargeStage, DUAL_DOF,
    DualModeWords, DualNodeWords,
};
use crate::free_surface::response::piecewise_flow::{
    PiecewiseCellWordsV1, PiecewiseModeWords, T9_DOF,
};
use crate::free_surface::response::{MODES, WAVES};

/// The declared multipliers' indices in `ModeChart::factors`.
pub(super) const DECLARED_SLOPE: usize = 14;
pub(super) const DECLARED_TAIL: usize = 15;

/// The exact scales of one cell at the finest scale `P = 2^F` of its words:
/// the parameters `h, rho, mu, g, gamma, k0, D` as integers `x P`, the
/// common scale `2 SHAPE_ODD 2^SHAPE_SHIFT P` of every polynomial, the flux
/// scale `A = 20 P^6 k0^2 h^3 D`, and the denominators of the norm and of
/// the weights.
pub(super) struct Chart {
    pub(super) fractional: u32,
    pub(super) parameters: [Small; 7],
    pub(super) p: Nat,
    pub(super) common: Nat,
    pub(super) physical: Nat,
    pub(super) norm: Nat,
    pub(super) weight_denominator: Nat,
}

/// The multipliers of one mode: the sixteen flux factors, the four weights
/// and the restoring numerator.
pub(super) struct ModeChart {
    pub(super) factors: [Nat; 16],
    pub(super) weights: [Nat; 4],
    pub(super) restoring: Nat,
}

pub(super) fn positive_word(word: u64) -> Calc<()> {
    let (mantissa, _, negative) = parts(word)?;
    if mantissa == 0 || negative {
        Err(ChargeRefusal::Nonpositive)
    } else {
        Ok(())
    }
}

pub(super) fn waves(packet: &PiecewiseCellWordsV1) -> Calc<()> {
    let mut same = true;
    let mut mode = 0;
    while mode < MODES {
        if packet.integer_waves[mode][0] != WAVES[mode][0]
            || packet.integer_waves[mode][1] != WAVES[mode][1]
        {
            same = false;
        }
        mode += 1;
    }
    if same {
        Ok(())
    } else {
        Err(ChargeRefusal::Descriptor)
    }
}

pub(super) fn parameters(
    packet: &PiecewiseCellWordsV1,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut i = 0;
    while i < 6 {
        positive_word(packet.parameters[i])?;
        visit(packet.parameters[i], fractional, integer)?;
        i += 1;
    }
    Ok(())
}

fn pair(left: &[u64; 2], right: &[u64; 2], fractional: &mut u32, integer: &mut u32) -> Calc<()> {
    visit(left[0], fractional, integer)?;
    visit(right[0], fractional, integer)?;
    visit(left[1], fractional, integer)?;
    visit(right[1], fractional, integer)
}

fn primal(words: &PiecewiseModeWords, fractional: &mut u32, integer: &mut u32) -> Calc<()> {
    let mut coordinate = 0;
    while coordinate < T9_DOF {
        pair(
            &words.poloidal[coordinate],
            &words.transverse[coordinate],
            fractional,
            integer,
        )?;
        coordinate += 1;
    }
    Ok(())
}

fn correction(words: &DualModeWords, fractional: &mut u32, integer: &mut u32) -> Calc<()> {
    let mut coordinate = 0;
    while coordinate < DUAL_DOF {
        pair(
            &words.poloidal[coordinate],
            &words.transverse[coordinate],
            fractional,
            integer,
        )?;
        coordinate += 1;
    }
    Ok(())
}

fn at_node(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    mode: usize,
    node: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let state = if node == 0 {
        &packet.source[mode]
    } else {
        &packet.stages[node - 1][mode]
    };
    primal(state, fractional, integer)?;
    visit(state.height[0], fractional, integer)?;
    visit(state.height[1], fractional, integer)?;
    correction(&dual.values[node][mode], fractional, integer)
}

/// The endpoint loads of one mode, and the finiteness of its rounded stage
/// loads, which are provenance only.
fn loads(
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut slot = 0;
    while slot < 12 {
        let (endpoint, component, phase) = (slot / 6, (slot / 2) % 3, slot % 2);
        visit(
            packet.endpoint_load[endpoint][mode][component][phase],
            fractional,
            integer,
        )?;
        parts(packet.stage_load[endpoint][mode][component][phase])?;
        slot += 1;
    }
    Ok(())
}

fn modes(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut slot = 0;
    while slot < 3 * MODES {
        at_node(packet, dual, slot / 3, slot % 3, fractional, integer)?;
        if slot % 3 == 2 {
            loads(packet, slot / 3, fractional, integer)?;
        }
        slot += 1;
    }
    Ok(())
}

pub(super) fn declaration(
    declared: &DeclaredLoadWordsV1,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut slot = 0;
    while slot < 3 * MODES * T9_DOF {
        let coordinate = slot % T9_DOF;
        let words = &declared
            .mode(slot / (MODES * T9_DOF), (slot / T9_DOF) % MODES)
            .poloidal;
        visit(words[coordinate][0], fractional, integer)?;
        visit(words[coordinate][1], fractional, integer)?;
        slot += 1;
    }
    Ok(())
}

/// Admits the words and returns the finest scale `F`. Refusals, in order:
/// the catalogue waves (`Descriptor`), a parameter or the duration
/// nonpositive or nonfinite, any other word nonfinite (`Nonfinite`), and
/// `F` or the integer bits beyond the input capacity (`InputCapacity`).
/// The declared words enter only the scale and the last two refusals.
pub(super) fn admission(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    declared: &DeclaredLoadWordsV1,
) -> Calc<u32> {
    waves(packet)?;
    let mut fractional = 0;
    let mut integer = 0;
    parameters(packet, &mut fractional, &mut integer)?;
    positive_word(packet.duration)?;
    visit(packet.duration, &mut fractional, &mut integer)?;
    parts(packet.start)?;
    parts(packet.stage_times[0])?;
    parts(packet.stage_times[1])?;
    modes(packet, dual, &mut fractional, &mut integer)?;
    declaration(declared, &mut fractional, &mut integer)?;
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(ChargeRefusal::InputCapacity);
    }
    ctx.stats.fractional_bits = fractional;
    ctx.stats.integer_bits = integer;
    Ok(fractional)
}

fn power(ctx: &mut Context, value: Nat, parameter: &Small, exponent: u8) -> Calc<Nat> {
    let mut out = value;
    let mut j = 0;
    while j < exponent {
        out = ctx.mul_nat(&out, &parameter.magnitude)?;
        j += 1;
    }
    Ok(out)
}

fn powers(ctx: &mut Context, value: Nat, parameters: &[Small; 7], exponents: [u8; 7]) -> Calc<Nat> {
    let mut out = value;
    let mut i = 0;
    while i < 7 {
        out = power(ctx, out, &parameters[i], exponents[i])?;
        i += 1;
    }
    Ok(out)
}

/// `multiplier P^p_power prod_i parameters[i]^exponents[i]`, the integers in
/// the order `h, rho, mu, g, gamma, k0, D`.
pub(super) fn monomial(
    ctx: &mut Context,
    chart: &Chart,
    exponents: [u8; 7],
    p_power: u32,
    multiplier: u64,
) -> Calc<Nat> {
    let out = ctx.natural::<160>(multiplier)?;
    let out = powers(ctx, out, &chart.parameters, exponents)?;
    ctx.shift(&out, chart.fractional as usize * p_power as usize)
}

fn decoded_parameters(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    fractional: u32,
) -> Calc<[Small; 7]> {
    let mut out = [const { Small::ZERO }; 7];
    let mut i = 0;
    while i < 7 {
        let word = if i < 6 {
            packet.parameters[i]
        } else {
            packet.duration
        };
        out[i] = decoded(ctx, word, fractional)?;
        i += 1;
    }
    Ok(out)
}

pub(super) fn chart(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    fractional: u32,
) -> Calc<Chart> {
    let parameters = decoded_parameters(ctx, packet, fractional)?;
    let one = ctx.natural::<160>(1)?;
    let p = ctx.shift(&one, fractional as usize)?;
    let shape = ctx.natural::<160>(poly::SHAPE_ODD)?;
    let shape = ctx.shift(&shape, poly::SHAPE_SHIFT)?;
    let common = ctx.mul_nat(&p, &shape)?;
    let common = ctx.word_nat(&common, 2)?;
    let norm = poly::norm_denominator(ctx)?;
    let mut chart = Chart {
        fractional,
        parameters,
        p,
        common,
        physical: Nat::ZERO,
        norm,
        weight_denominator: Nat::ZERO,
    };
    chart.physical = monomial(ctx, &chart, [3, 0, 0, 0, 0, 2, 1], 6, 20)?;
    chart.weight_denominator = monomial(ctx, &chart, [1, 0, 1, 0, 0, 4, 0], 4, 1600)?;
    Ok(chart)
}

/// `R = (rho g P + gamma k0^2 n) / P^3` as its numerator.
pub(super) fn restoring(ctx: &mut Context, chart: &Chart, n: u64) -> Calc<Nat> {
    let first = monomial(ctx, chart, [0, 1, 0, 1, 0, 0, 0], 1, 1)?;
    let second = monomial(ctx, chart, [0, 0, 0, 0, 1, 2, 0], 0, n)?;
    let sum = ctx.add(&Large::signed(first, false), &Large::signed(second, false))?;
    Ok(sum.magnitude)
}

fn factor(ctx: &mut Context, chart: &Chart, n: u64, index: usize) -> Calc<Nat> {
    let (exponents, p, multiplier) = match index {
        0 => ([3, 0, 0, 0, 0, 2, 1], 6, 20),
        1 => ([3, 0, 0, 0, 0, 2, 1], 3, 20),
        2 => ([2, 1, 0, 0, 0, 0, 0], 9, 20 / n),
        3 => ([2, 0, 1, 0, 0, 2, 1], 6, 80),
        4 => ([4, 1, 0, 0, 0, 2, 0], 5, 20),
        5 => ([4, 0, 0, 0, 0, 3, 1], 4, 20),
        6 => ([5, 0, 0, 0, 0, 4, 1], 2, 20 * n),
        7 => ([2, 0, 0, 0, 0, 1, 1], 8, 20 / n),
        8 => ([0, 0, 1, 0, 0, 0, 1], 10, 20 / n),
        9 => ([2, 0, 1, 0, 0, 2, 1], 6, 20),
        10 => ([3, 0, 0, 0, 0, 3, 1], 5, 20),
        11 => ([2, 0, 1, 0, 0, 4, 1], 4, 20 * n),
        12 => ([4, 1, 0, 0, 0, 4, 0], 3, 20 * n),
        13 => ([4, 0, 1, 0, 0, 6, 1], 0, 20 * n * n),
        // `A rho h / Q`, against `A rho h / (Q D)` of the rate in factor 2.
        DECLARED_SLOPE => ([2, 1, 0, 0, 0, 0, 1], 8, 20 / n),
        // `A rho h`, against `A rho h / D` of the tail rate in factor 4.
        DECLARED_TAIL => ([4, 1, 0, 0, 0, 2, 1], 4, 20),
        _ => return Err(ChargeRefusal::ArithmeticInvariant(ChargeStage::Factors)),
    };
    let out = monomial(ctx, chart, exponents, p, multiplier)?;
    if index == 1 {
        let r = restoring(ctx, chart, n)?;
        ctx.mul_nat(&out, &r)
    } else {
        Ok(out)
    }
}

fn weight(ctx: &mut Context, chart: &Chart, n: u64, index: usize) -> Calc<Nat> {
    let (exponents, p, multiplier) = match index {
        0 => ([2, 0, 0, 0, 0, 4, 0], 4, 400),
        1 => ([4, 0, 0, 0, 0, 6, 0], 0, 1600 * n),
        2 => ([2, 0, 0, 0, 0, 2, 0], 6, 1600 / n),
        3 => ([0, 0, 0, 0, 0, 0, 0], 10, 1600 / (n * n)),
        _ => return Err(ChargeRefusal::ArithmeticInvariant(ChargeStage::Factors)),
    };
    monomial(ctx, chart, exponents, p, multiplier)
}

fn factors(ctx: &mut Context, chart: &Chart, n: u64) -> Calc<[Nat; 16]> {
    let mut out = [const { Nat::ZERO }; 16];
    let mut j = 0;
    while j < 16 {
        out[j] = factor(ctx, chart, n, j)?;
        j += 1;
    }
    Ok(out)
}

fn weights(ctx: &mut Context, chart: &Chart, n: u64) -> Calc<[Nat; 4]> {
    let mut out = [const { Nat::ZERO }; 4];
    let mut j = 0;
    while j < 4 {
        out[j] = weight(ctx, chart, n, j)?;
        j += 1;
    }
    Ok(out)
}

/// The multipliers of `mode`, with `n = |n|^2`.
pub(super) fn mode_chart(ctx: &mut Context, chart: &Chart, mode: usize) -> Calc<ModeChart> {
    let n = (WAVES[mode][0] * WAVES[mode][0] + WAVES[mode][1] * WAVES[mode][1]) as u64;
    ctx.stage = ChargeStage::Factors;
    let factors = factors(ctx, chart, n)?;
    let weights = weights(ctx, chart, n)?;
    let restoring = restoring(ctx, chart, n)?;
    Ok(ModeChart {
        factors,
        weights,
        restoring,
    })
}

//! The words and the functional sums of one mode of the shift (shift.rs):
//! the curves of the cell's blocks on its chart, the rounding of `h`,
//! `beta` and `mu`, the square of the shifted kinematic curve and the
//! profile of the shift packet.
use super::super::DeclaredModeWordsV1;
use super::super::chart::{Chart, restoring};
use super::super::flux::{add_positive, kappa};
use super::super::shapes::{self, Position};
use super::ModeShiftV1;
use super::nearest::nearest;
use crate::free_surface::response::WAVES;
use crate::free_surface::response::piecewise_flow::charge::DualNodeWords;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Context, Nat, Small, decoded, parts,
};
use crate::free_surface::response::piecewise_flow::charge::polynomial as poly;
use crate::free_surface::response::piecewise_flow::{
    PiecewiseCellWordsV1, PiecewiseModeWords, T9_DOF,
};

/// The block `(mode, phase)` on the chart.
fn position(chart: &Chart, mode: usize, phase: usize) -> Position {
    Position {
        mode,
        phase,
        element: 0,
        fractional: chart.fractional,
        declared: false,
    }
}

/// `W(1)` of the poloidal words of `packet` on the block, `Lambda` times its
/// time powers.
fn top(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    chart: &Chart,
    mode: usize,
    phase: usize,
) -> Calc<[Small; 3]> {
    let at = position(chart, mode, phase);
    let totals = shapes::totals(ctx, packet, &DualNodeWords::ZERO, packet, at)?;
    Ok(totals.w_top)
}

/// The height curve of the block, `Lambda` times its time powers.
fn height(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    chart: &Chart,
    mode: usize,
    phase: usize,
) -> Calc<[Small; 3]> {
    let words = [
        packet.source[mode].height[phase],
        packet.stages[0][mode].height[phase],
        packet.stages[1][mode].height[phase],
    ];
    poly::temporal(ctx, words, chart.fractional)
}

/// `[(-1)^negative magnitude beta_0 / base]` for one restoring word.
fn scaled_word(
    ctx: &mut Context,
    negative: bool,
    magnitude: &Nat,
    base: &Nat,
    word: u64,
    floor: u32,
) -> Calc<u64> {
    let (mantissa, power, sign) = parts(word)?;
    if mantissa == 0 {
        return Ok(0);
    }
    let numerator = ctx.word_nat(magnitude, mantissa)?;
    let (numerator, denominator) = if power >= 0 {
        (ctx.shift(&numerator, power as usize)?, base.clone())
    } else {
        (numerator, ctx.shift(base, (-power) as usize)?)
    };
    nearest(ctx, negative != sign, &numerator, &denominator, floor)
}

/// The words of one shifted block: the velocity words `beta`, the load
/// words `mu` and the height word `h`.
struct BlockWords {
    beta: [u64; T9_DOF],
    mu: [u64; T9_DOF],
    height: u64,
}

/// Every coordinate of `beta` and `mu` of one block, from `R_P |c_eta|
/// Lambda` (sign `eta`) and `R_P |k2| Lambda` (sign `top`) over `base =
/// P^3 Lambda`.
fn coordinates(
    ctx: &mut Context,
    out: &mut BlockWords,
    scales: [&Nat; 3],
    signs: [bool; 2],
    restoring_words: &[[u64; 2]; T9_DOF],
    phase: usize,
    floor: u32,
) -> Calc<()> {
    let [velocity, load, base] = scales;
    let mut i = 0;
    while i < T9_DOF {
        let word = restoring_words[i][phase];
        out.beta[i] = scaled_word(ctx, !signs[0], velocity, base, word, floor)?;
        out.mu[i] = scaled_word(ctx, signs[1], load, base, word, floor)?;
        i += 1;
    }
    Ok(())
}

/// The words of the shifted block `(mode, phase)` of the cell.
fn block_words(
    ctx: &mut Context,
    chart: &Chart,
    restoring_p: &Nat,
    curves: [&[Small; 3]; 2],
    restoring_words: &[[u64; 2]; T9_DOF],
    phase: usize,
) -> Calc<BlockWords> {
    let [top, eta] = curves;
    let floor = chart.fractional;
    let curvature = ctx.widen(&top[2])?;
    let rise = ctx.widen(&eta[2])?;
    let height = nearest(
        ctx,
        curvature.negative,
        &curvature.magnitude,
        &chart.common,
        floor,
    )?;
    let one = ctx.natural::<160>(1)?;
    let cube = ctx.shift(&one, 3 * floor as usize)?;
    let base: Nat = ctx.mul_nat(&cube, &chart.common)?;
    let velocity: Nat = ctx.mul_nat(restoring_p, &rise.magnitude)?;
    let load: Nat = ctx.mul_nat(restoring_p, &curvature.magnitude)?;
    let mut out = BlockWords {
        beta: [0; T9_DOF],
        mu: [0; T9_DOF],
        height,
    };
    let scales = [&velocity, &load, &base];
    let signs = [rise.negative, curvature.negative];
    coordinates(ctx, &mut out, scales, signs, restoring_words, phase, floor)?;
    Ok(out)
}

/// `3 kappa - lift (1, -4, 3)`, `lift = Lambda P D h`.
fn shifted_curve(ctx: &mut Context, curve: &[Small; 3], lift: &Small) -> Calc<[Small; 3]> {
    let profile = [1_i64, -4, 3];
    let mut shifted = poly::row_zero();
    let mut t = 0;
    while t < 3 {
        let three = ctx.scale(&curve[t], 3)?;
        let part = ctx.signed_scale(lift, profile[t])?;
        shifted[t] = ctx.subtract(&three, &part)?;
        t += 1;
    }
    Ok(shifted)
}

/// `ts(3 kappa - Lambda P D h (1, -4, 3))` of one block, `kappa` the curve
/// of flux.rs on the cell's chart.
fn shifted_square(ctx: &mut Context, chart: &Chart, curve: &[Small; 3], h: u64) -> Calc<Nat> {
    let h = decoded(ctx, h, chart.fractional)?;
    let lift: Small = ctx.mul(&h, &chart.parameters[6])?;
    let lift = ctx.scale(&lift, 2 * poly::SHAPE_ODD)?;
    let lift = Small::signed(
        ctx.shift(&lift.magnitude, poly::SHAPE_SHIFT)?,
        lift.negative,
    );
    let shifted = shifted_curve(ctx, curve, &lift)?;
    poly::time_square(ctx, &shifted)
}

/// The kinematic squares `sum_p ts(..)` and the height squares
/// `sum_p (h_p P)^2` of mode `mode`, writing the words of a shifted mode.
fn phase_sums(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    chart: &Chart,
    choice: &ModeShiftV1,
    restoring_p: &Nat,
    mode: usize,
    out: (&mut PiecewiseModeWords, &mut DeclaredModeWordsV1),
) -> Calc<[Nat; 2]> {
    let (state, load) = out;
    let mut squares = Nat::ZERO;
    let mut heights = Nat::ZERO;
    let mut phase = 0;
    while phase < 2 {
        let w = top(ctx, packet, chart, mode, phase)?;
        let eta = height(ctx, packet, chart, mode, phase)?;
        let curve = kappa(ctx, chart, &w, &eta)?;
        let h = match choice {
            ModeShiftV1::Unshifted => 0,
            ModeShiftV1::Restoring(words) => {
                let block = block_words(ctx, chart, restoring_p, [&w, &eta], words, phase)?;
                place(state, load, &block, phase);
                block.height
            }
        };
        let square = shifted_square(ctx, chart, &curve, h)?;
        squares = add_positive(ctx, &squares, &square)?;
        let hp = decoded(ctx, h, chart.fractional)?;
        let hp: Nat = ctx.mul_nat(&hp.magnitude, &hp.magnitude)?;
        heights = add_positive(ctx, &heights, &hp)?;
        phase += 1;
    }
    Ok([squares, heights])
}

/// The words and the functional sums `R_P sum_p ts(..)` and `R_P sum_p (h_p
/// P)^2` of mode `mode`.
pub(super) fn mode_shift(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    chart: &Chart,
    choice: ModeShiftV1,
    mode: usize,
    state: &mut PiecewiseModeWords,
    load: &mut DeclaredModeWordsV1,
) -> Calc<[Nat; 2]> {
    let n = (WAVES[mode][0] * WAVES[mode][0] + WAVES[mode][1] * WAVES[mode][1]) as u64;
    let restoring_p = restoring(ctx, chart, n)?;
    let out = (state, load);
    let [squares, heights] = phase_sums(ctx, packet, chart, &choice, &restoring_p, mode, out)?;
    let kinematic: Nat = ctx.mul_nat(&restoring_p, &squares)?;
    let readout: Nat = ctx.mul_nat(&restoring_p, &heights)?;
    Ok([kinematic, readout])
}

/// Writes the words of one block into the state and load words of its mode.
fn place(
    state: &mut PiecewiseModeWords,
    load: &mut DeclaredModeWordsV1,
    block: &BlockWords,
    phase: usize,
) {
    state.height[phase] = block.height;
    let mut i = 0;
    while i < T9_DOF {
        state.poloidal[i][phase] = block.beta[i];
        load.poloidal[i][phase] = block.mu[i];
        i += 1;
    }
}

/// `R_P sum_p (Lambda tau_p)^2` of mode `mode` on the shift packet.
pub(super) fn profile(
    ctx: &mut Context,
    shift: &PiecewiseCellWordsV1,
    chart: &Chart,
    mode: usize,
) -> Calc<Nat> {
    let n = (WAVES[mode][0] * WAVES[mode][0] + WAVES[mode][1] * WAVES[mode][1]) as u64;
    let restoring_p = restoring(ctx, chart, n)?;
    let first = top(ctx, shift, chart, mode, 0)?;
    let second = top(ctx, shift, chart, mode, 1)?;
    let first: Nat = ctx.mul_nat(&first[0].magnitude, &first[0].magnitude)?;
    let second: Nat = ctx.mul_nat(&second[0].magnitude, &second[0].magnitude)?;
    let sum = add_positive(ctx, &first, &second)?;
    ctx.mul_nat(&restoring_p, &sum)
}

//! Scalar rows of one cell: the shear norm, the interpolation (TAIL) and
//! remote tails tied to the checked `lambda`, the layer root, and the rate
//! rows in either form. Subtractions are moved across each inequality, so
//! every check compares two sums of nonnegative exact quotients.
use super::setting::{Instant, Setting, exceeds, named, positive, reciprocal};
use super::{SHARP_MODES, Sharp, SharpRateForm, SharpRateWordsV1, SharpRefusal, SharpWord, ports};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{scaled, unit};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Ratio, add, at_least, divided, product, square,
};

/// `4 pi_hi a*^2 + 2 a1^2 >= pi_hi a1^2`, the norm row of Lean
/// `SharpCellRows`, `AtlasNodeRows` (`a1 = z`) and `NormFallback`.
pub(super) fn norm_holds(
    ctx: &mut Context,
    pi_upper: &Ratio,
    norm: &Ratio,
    scale: &Ratio,
) -> Sharp<bool> {
    let norm_square = square(ctx, norm)?;
    let weighted = product(ctx, pi_upper, &norm_square)?;
    let weighted = scaled(ctx, &weighted, 4)?;
    let scale_square = square(ctx, scale)?;
    let doubled = scaled(ctx, &scale_square, 2)?;
    let supply = add(ctx, &weighted, &doubled)?;
    let demand = product(ctx, pi_upper, &scale_square)?;
    Ok(at_least(ctx, &supply, &demand)?)
}

/// Norm, Lean `hnorm` at `C = 1 - 2 / pi_hi`: `a1^2 C <= 4 a*^2`, that is
/// `4 pi_hi a*^2 + 2 a1^2 >= pi_hi a1^2`. With `hC`,
/// `int_0^16 x erfc(x / 2)^2 dx <= 1 - 2 / pi <= C` (premise with `pi <= pi_hi`),
/// `shear_form_le` gives the paired bound `||a A0|| <= a1 sqrt(C) / 2 <= a*`.
pub(super) fn norm(ctx: &mut Context, setting: &Setting, now: &Instant, cell: usize) -> Sharp<()> {
    if !norm_holds(ctx, &setting.pi_upper, &now.norm, &now.scale)? {
        return Err(SharpRefusal::Norm { cell });
    }
    Ok(())
}

/// The words of Lean `TailRow lambda k a* (d / t1) (1/150)`.
pub(super) struct TailWords<'a> {
    /// `d`.
    pub(super) budget: &'a Ratio,
    /// `t1`.
    pub(super) end: &'a Ratio,
    /// `a*`.
    pub(super) norm: &'a Ratio,
    pub(super) lambda: &'a Ratio,
    /// `k`.
    pub(super) relaxed: &'a Ratio,
}

/// `150 d > a* t1`: Lean `TailRow.gap` times `150 t1`.
pub(super) fn margin_holds(ctx: &mut Context, words: &TailWords) -> Sharp<bool> {
    let budget = scaled(ctx, words.budget, 150)?;
    let spread = product(ctx, words.norm, words.end)?;
    exceeds(ctx, &budget, &spread)
}

/// `150 d k + lambda a* t1 >= t1 (k + a*)^2 + k a* t1 + 150 d lambda`: Lean
/// `TailRow.schur` times `150 t1`.
pub(super) fn schur_holds(ctx: &mut Context, words: &TailWords) -> Sharp<bool> {
    let budget = scaled(ctx, words.budget, 150)?;
    let spread = product(ctx, words.norm, words.end)?;
    let gain = product(ctx, &budget, words.relaxed)?;
    let offset = product(ctx, words.lambda, &spread)?;
    let supply = add(ctx, &gain, &offset)?;
    let top = add(ctx, words.relaxed, words.norm)?;
    let top = square(ctx, &top)?;
    let top = product(ctx, words.end, &top)?;
    let cross = product(ctx, words.relaxed, &spread)?;
    let floor = product(ctx, &budget, words.lambda)?;
    let demand = add(ctx, &top, &cross)?;
    let demand = add(ctx, &demand, &floor)?;
    Ok(at_least(ctx, &supply, &demand)?)
}

/// Margin and TAIL, Lean `TailRow lambda k a* b c2` at `b = d / t1` and
/// `c2 = (L / N)^2 / 6 = 1/150` (`hc2` with equality): `gap`, `a* c2 < b`, is
/// `150 d > a* t1`, and `schur`, `c2 (k + a*)^2 <= (k - lambda)(b - a* c2)`,
/// times `150 t1` is `150 d k + lambda a* t1 >= t1 (k + a*)^2 + k a* t1 + 150 d lambda`.
/// `b = d / t1` satisfies `penalty`, `b delta^2 <= d nu`, for every `t <= t1`.
fn interpolation(ctx: &mut Context, setting: &Setting, now: &Instant, cell: usize) -> Sharp<()> {
    let words = TailWords {
        budget: &setting.budget,
        end: &now.end,
        norm: &now.norm,
        lambda: &now.lambda,
        relaxed: &now.relaxed,
    };
    if !margin_holds(ctx, &words)? {
        return Err(SharpRefusal::Margin { cell });
    }
    if !schur_holds(ctx, &words)? {
        return Err(SharpRefusal::Tail { cell });
    }
    Ok(())
}

/// Remote: `64 pi_lo r^2 >= 2^-128 X`, so `r^2 >= 4 alpha^2 S^2 delta^2 e^-128 / (256 pi)`
/// for `t <= t1` (`e > 2`, `pi >= pi_lo`). That is `alpha^2` times the report's
/// bound `int_{L delta}^h y G^2 dy <= 4 S^2 delta^2 exp(-L^2 / 2) / (pi L^2)` at
/// `L = 16`, a premise; with it Lean `remote`,
/// `alpha^2 h^2 int_0^{1 - delta L / h} (1 - s) g^2 <= r^2`, holds.
fn remote(ctx: &mut Context, setting: &Setting, now: &Instant, cell: usize) -> Sharp<()> {
    let remote_square = square(ctx, &now.remote)?;
    let supply = product(ctx, &setting.pi_lower, &remote_square)?;
    let supply = scaled(ctx, &supply, 64)?;
    let shrunk = ctx.shift(&now.drive.denominator, 128)?;
    let demand = Ratio {
        numerator: now.drive.numerator.clone(),
        denominator: shrunk,
    };
    let covered = at_least(ctx, &supply, &demand)?;
    if !covered {
        return Err(SharpRefusal::Remote { cell });
    }
    Ok(())
}

/// Root: `sigma^4 >= nu t1`, so `delta(t)^(j/2) <= sigma^j` on the cell.
fn root(ctx: &mut Context, setting: &Setting, now: &Instant, cell: usize) -> Sharp<()> {
    let second = square(ctx, &now.root)?;
    let fourth = square(ctx, &second)?;
    let layer = product(ctx, &setting.kinematic, &now.end)?;
    let covered = at_least(ctx, &fourth, &layer)?;
    if !covered {
        return Err(SharpRefusal::Root { cell });
    }
    Ok(())
}

/// The remote and root rows, which every cell checks whatever supplies its
/// relaxation: Lean `LayerCellRows.remote` and `.root`.
pub(super) fn layer_rows(
    ctx: &mut Context,
    setting: &Setting,
    now: &Instant,
    cell: usize,
) -> Sharp<()> {
    remote(ctx, setting, now, cell)?;
    root(ctx, setting, now, cell)
}

/// The norm, margin, TAIL, remote and root rows, in that order.
pub(super) fn relaxation_rows(
    ctx: &mut Context,
    setting: &Setting,
    now: &Instant,
    cell: usize,
) -> Sharp<()> {
    norm(ctx, setting, now, cell)?;
    interpolation(ctx, setting, now, cell)?;
    layer_rows(ctx, setting, now, cell)
}

/// The curvature term `d (1 + theta) nu q^4 h^2` of S2.
fn curvature(ctx: &mut Context, setting: &Setting, wave_square: &Ratio) -> Sharp<Ratio> {
    let one = unit(ctx)?;
    let raised = add(ctx, &one, &setting.young)?;
    let lead = product(ctx, &setting.budget, &raised)?;
    let lead = product(ctx, &lead, &setting.kinematic)?;
    let fourth = square(ctx, wave_square)?;
    let depth_square = square(ctx, &setting.depth)?;
    let geometry = product(ctx, &fourth, &depth_square)?;
    Ok(product(ctx, &lead, &geometry)?)
}

/// Strain term of S2: `d (1 + theta) nu q^4 h^2 / (2 theta)`.
fn strain(ctx: &mut Context, setting: &Setting, wave_square: &Ratio) -> Sharp<Ratio> {
    let numerator = curvature(ctx, setting, wave_square)?;
    let numerator = divided(ctx, numerator, 2)?;
    let out = product(ctx, &numerator, &reciprocal(&setting.young))?;
    Ok(out)
}

/// The checked rate word `K` and the sum `k_J + k_C + k_s` of the checked
/// port words of one mode.
struct Ported {
    rate: Ratio,
    small: Ratio,
}

fn ported(
    ctx: &mut Context,
    setting: &Setting,
    now: &Instant,
    position: usize,
    cell: usize,
    words: &SharpRateWordsV1,
) -> Sharp<Ported> {
    let index = SHARP_MODES[position];
    let rate = positive(ctx, words.rate, named(cell, SharpWord::Rate(index)))?;
    let [jet, coupling, surface] = ports::port_rows(ctx, setting, now, position, cell, words)?;
    let small = add(ctx, &jet, &coupling)?;
    let small = add(ctx, &small, &surface)?;
    Ok(Ported { rate, small })
}

/// Ports and rate of one mode, Lean `SharpModeRows.rate`:
/// `K >= k + r + strain + k_J + k_C + k_s`.
fn rate_row(
    ctx: &mut Context,
    setting: &Setting,
    now: &Instant,
    position: usize,
    cell: usize,
    words: &SharpRateWordsV1,
) -> Sharp<()> {
    let Ported { rate, small } = ported(ctx, setting, now, position, cell, words)?;
    let mode = &setting.modes[position];
    let strain = strain(ctx, setting, &mode.wave_square)?;
    let sum = add(ctx, &now.relaxed, &now.remote)?;
    let sum = add(ctx, &sum, &strain)?;
    let sum = add(ctx, &sum, &small)?;
    let covered = at_least(ctx, &rate, &sum)?;
    if !covered {
        return Err(SharpRefusal::Rate {
            cell,
            mode: SHARP_MODES[position],
        });
    }
    Ok(())
}

/// Ports and the two kinetic rows of one mode, Lean
/// `SharpModeRowsKinetic.rate` and `.kinetic`, `s = k_J + k_C + k_s`:
///
/// ```text
/// rate     K >= k + r + s
/// kinetic  theta (2 + q^2 h^2) K >= 2 theta (k + r) + d (1 + theta) nu q^4 h^2
///                                   + theta (2 + q^2 h^2) s
/// ```
///
/// The curvature row passes both (Lean `SharpModeRows.kinetic`); the least
/// word of these rows is never larger (`kinetic_gain`).
fn kinetic_rows(
    ctx: &mut Context,
    setting: &Setting,
    now: &Instant,
    position: usize,
    cell: usize,
    words: &SharpRateWordsV1,
) -> Sharp<()> {
    let Ported { rate, small } = ported(ctx, setting, now, position, cell, words)?;
    let mode = SHARP_MODES[position];
    let wave_square = &setting.modes[position].wave_square;
    let relaxed = add(ctx, &now.relaxed, &now.remote)?;
    let sum = add(ctx, &relaxed, &small)?;
    if !at_least(ctx, &rate, &sum)? {
        return Err(SharpRefusal::KineticRate { cell, mode });
    }
    let one = unit(ctx)?;
    let two = scaled(ctx, &one, 2)?;
    let depth_square = square(ctx, &setting.depth)?;
    let reach = product(ctx, wave_square, &depth_square)?;
    let reach = add(ctx, &two, &reach)?;
    let weight = product(ctx, &setting.young, &reach)?;
    let supply = product(ctx, &weight, &rate)?;
    let slope = product(ctx, &setting.young, &relaxed)?;
    let slope = scaled(ctx, &slope, 2)?;
    let bend = curvature(ctx, setting, wave_square)?;
    let carried = product(ctx, &weight, &small)?;
    let demand = add(ctx, &slope, &bend)?;
    let demand = add(ctx, &demand, &carried)?;
    if !at_least(ctx, &supply, &demand)? {
        return Err(SharpRefusal::Kinetic { cell, mode });
    }
    Ok(())
}

/// The port and rate rows of the mode at `position` of `SHARP_MODES`, in the
/// form the caller chose.
pub(super) fn mode_rows(
    ctx: &mut Context,
    setting: &Setting,
    now: &Instant,
    position: usize,
    cell: usize,
    words: &SharpRateWordsV1,
    form: SharpRateForm,
) -> Sharp<()> {
    match form {
        SharpRateForm::Curvature => rate_row(ctx, setting, now, position, cell, words),
        SharpRateForm::Kinetic => kinetic_rows(ctx, setting, now, position, cell, words),
    }
}

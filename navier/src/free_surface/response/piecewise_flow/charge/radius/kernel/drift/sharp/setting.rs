//! Decoding of the basis and cell words, with the rows that need no more:
//! pi separation, split, window and scale.
use super::super::definite::IntervalWordsV1;
use super::{
    Sharp, SharpBasisV1, SharpCellWordsV1, SharpPiWord, SharpPremise, SharpRefusal, SharpSplitV1,
    SharpWord, ports,
};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::port::{
    PortRefusal, medium, parameter, scaled, unit,
};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Ratio, add, at_least, divided, product, square,
};
use crate::reference::Register;

/// Basis words decoded once per call.
pub(super) struct Setting {
    pub(super) depth: Ratio,
    pub(super) density: Ratio,
    pub(super) viscosity: Ratio,
    pub(super) kinematic: Ratio,
    pub(super) alpha: Ratio,
    pub(super) alpha_square: Ratio,
    pub(super) shear: Ratio,
    pub(super) pi_lower: Ratio,
    pub(super) pi_upper: Ratio,
    pub(super) budget: Ratio,
    pub(super) young: Ratio,
    pub(super) surface: Ratio,
    pub(super) constants: ports::Constants,
    pub(super) modes: [ports::Mode; 2],
}

/// The relaxation words a cell carries besides its layer words.
#[derive(Clone, Copy)]
pub(super) enum Carried {
    /// `lambda` and `a*` of the pencil: the matrix route.
    Pencil,
    /// Neither, for an atlas lookup: both words must be `+0`.
    Lookup,
    /// `a*` of the norm fallback: `lambda` must be `+0`.
    Norm,
}

/// Cell words decoded once per call.
pub(super) struct Instant {
    pub(super) end: Ratio,
    /// `a1`, the amplitude word.
    pub(super) scale: Ratio,
    /// The finite top, `0` where the cell carries none.
    pub(super) lambda: Ratio,
    /// `a*`, `0` where the cell carries none.
    pub(super) norm: Ratio,
    pub(super) relaxed: Ratio,
    pub(super) remote: Ratio,
    pub(super) root: Ratio,
    /// `X = alpha^2 S^2 nu t1`.
    pub(super) drive: Ratio,
}

pub(super) fn copied(value: &Ratio) -> Ratio {
    Ratio {
        numerator: value.numerator.clone(),
        denominator: value.denominator.clone(),
    }
}

/// `1 / value` for a positive quotient.
pub(super) fn reciprocal(value: &Ratio) -> Ratio {
    Ratio {
        numerator: value.denominator.clone(),
        denominator: value.numerator.clone(),
    }
}

/// `left > right`.
pub(super) fn exceeds(ctx: &mut Context, left: &Ratio, right: &Ratio) -> Sharp<bool> {
    let below = at_least(ctx, right, left)?;
    Ok(!below)
}

/// `value^n`, `n >= 1`.
pub(super) fn power(ctx: &mut Context, value: &Ratio, n: u32) -> Sharp<Ratio> {
    let mut out = copied(value);
    let mut i = 1;
    while i < n {
        out = product(ctx, &out, value)?;
        i += 1;
    }
    Ok(out)
}

pub(super) const fn named(cell: usize, word: SharpWord) -> SharpRefusal {
    SharpRefusal::Word { cell, word }
}

/// A positive finite binary64 word, else `refusal`.
pub(super) fn positive(ctx: &mut Context, word: u64, refusal: SharpRefusal) -> Sharp<Ratio> {
    match parameter(ctx, word) {
        Ok(value) => Ok(value),
        Err(PortRefusal::NonfiniteParameter | PortRefusal::NonpositiveParameter) => Err(refusal),
        Err(other) => Err(other.into()),
    }
}

fn nothing(ctx: &mut Context) -> Sharp<Ratio> {
    let one = unit(ctx)?;
    Ok(Ratio {
        numerator: Register::ZERO,
        denominator: one.denominator,
    })
}

/// `+0` or a positive finite word, else `refusal`.
pub(super) fn nonnegative(ctx: &mut Context, word: u64, refusal: SharpRefusal) -> Sharp<Ratio> {
    if word == 0 {
        return nothing(ctx);
    }
    positive(ctx, word, refusal)
}

/// The `+0` word of a word no row reads, else `refusal`.
fn absent(ctx: &mut Context, word: u64, refusal: SharpRefusal) -> Sharp<Ratio> {
    if word != 0 {
        return Err(refusal);
    }
    nothing(ctx)
}

/// The decimals of Lean `PiSeparated`, over `10^16`: `pi_lo <= BELOW` and
/// `ABOVE <= pi_hi`. Binary64 `pi` is below `BELOW` and its next-up above
/// `ABOVE`.
const PI_BELOW: u64 = 31_415_926_535_897_932;
const PI_ABOVE: u64 = 31_415_926_535_897_933;
const PI_SCALE: u64 = 10_000_000_000_000_000;

/// `numerator / 10^16`.
fn decimal(ctx: &mut Context, numerator: u64) -> Sharp<Ratio> {
    let one = unit(ctx)?;
    let whole = scaled(ctx, &one, numerator)?;
    Ok(divided(ctx, whole, PI_SCALE)?)
}

/// `[pi_lo, pi_hi]` after its form (positive finite words, `pi_lo <= pi_hi`,
/// refused as `Premise(Pi)`) and Lean `PiSeparated` (refused per word as
/// `PiSeparated`): the basis row that makes `pi_lo <= pi <= pi_hi` a checked
/// row (`PiSeparated.pi`) and gives the gaps `1 / pi_lo - 1 / pi >=
/// 3 10^-18` and `1 / pi - 1 / pi_hi >= 6 10^-18` that absorb the slab
/// excess of the step's layer words (`PiSeparated.lowerGap`, `upperGap`).
pub(super) fn pi_words(ctx: &mut Context, pi: &IntervalWordsV1) -> Sharp<[Ratio; 2]> {
    let inverted = SharpRefusal::Premise(SharpPremise::Pi);
    let lower = positive(ctx, pi.lower, inverted)?;
    let upper = positive(ctx, pi.upper, inverted)?;
    if !at_least(ctx, &upper, &lower)? {
        return Err(inverted);
    }
    let below = decimal(ctx, PI_BELOW)?;
    if !at_least(ctx, &below, &lower)? {
        return Err(SharpRefusal::PiSeparated {
            word: SharpPiWord::Lower,
        });
    }
    let above = decimal(ctx, PI_ABOVE)?;
    if !at_least(ctx, &upper, &above)? {
        return Err(SharpRefusal::PiSeparated {
            word: SharpPiWord::Upper,
        });
    }
    Ok([lower, upper])
}

/// `d (1 + theta) + e2 <= eps` and `2 eps <= 1`.
fn split(ctx: &mut Context, words: &SharpSplitV1) -> Sharp<[Ratio; 3]> {
    let budget = positive(ctx, words.budget, SharpRefusal::Design)?;
    let young = positive(ctx, words.young, SharpRefusal::Design)?;
    let surface = positive(ctx, words.surface, SharpRefusal::Design)?;
    let spent = positive(ctx, words.spent, SharpRefusal::Design)?;
    let one = unit(ctx)?;
    let raised = add(ctx, &one, &young)?;
    let strain = product(ctx, &budget, &raised)?;
    let total = add(ctx, &strain, &surface)?;
    let within = at_least(ctx, &spent, &total)?;
    let twice = scaled(ctx, &spent, 2)?;
    let half = at_least(ctx, &one, &twice)?;
    if !(within && half) {
        return Err(SharpRefusal::Split);
    }
    Ok([budget, young, surface])
}

pub(super) fn setting(ctx: &mut Context, basis: &SharpBasisV1) -> Sharp<Setting> {
    let premises = &basis.premises;
    let medium = medium(ctx, &premises.parameters)?;
    let depth = parameter(ctx, premises.parameters[0])?;
    let viscosity = parameter(ctx, premises.parameters[2])?;
    let alpha = parameter(ctx, premises.parameters[5])?;
    let kinematic = product(ctx, &viscosity, &reciprocal(&medium.density))?;
    let shear = positive(
        ctx,
        premises.shear,
        SharpRefusal::Premise(SharpPremise::Shear),
    )?;
    let [pi_lower, pi_upper] = pi_words(ctx, &premises.pi)?;
    let [budget, young, surface] = split(ctx, &basis.split)?;
    let constants = ports::constants(ctx, &basis.constants, &pi_lower, &pi_upper, &depth)?;
    let first = ports::mode(ctx, &medium, 0)?;
    let second = ports::mode(ctx, &medium, 1)?;
    let alpha_square = square(ctx, &alpha)?;
    Ok(Setting {
        depth,
        density: medium.density,
        viscosity,
        kinematic,
        alpha,
        alpha_square,
        shear,
        pi_lower,
        pi_upper,
        budget,
        young,
        surface,
        constants,
        modes: [first, second],
    })
}

/// Decodes the cell words with the relaxation words `carried`; `t0 < t1`,
/// the window and the scale check.
pub(super) fn instant(
    ctx: &mut Context,
    setting: &Setting,
    cell: &SharpCellWordsV1,
    carried: Carried,
) -> Sharp<Instant> {
    let index = cell.index;
    let start = nonnegative(ctx, cell.start, named(index, SharpWord::Start))?;
    let end = positive(ctx, cell.end, named(index, SharpWord::End))?;
    let top = named(index, SharpWord::Lambda);
    let lambda = match carried {
        Carried::Pencil => positive(ctx, cell.lambda, top)?,
        Carried::Lookup | Carried::Norm => absent(ctx, cell.lambda, top)?,
    };
    let scale = positive(ctx, cell.scale, named(index, SharpWord::Scale))?;
    let star = named(index, SharpWord::Norm);
    let norm = match carried {
        Carried::Pencil | Carried::Norm => positive(ctx, cell.norm, star)?,
        Carried::Lookup => absent(ctx, cell.norm, star)?,
    };
    let relaxed = positive(ctx, cell.relaxed, named(index, SharpWord::Relaxed))?;
    let remote = positive(ctx, cell.remote, named(index, SharpWord::Remote))?;
    let root = positive(ctx, cell.root, named(index, SharpWord::Root))?;
    let ordered = exceeds(ctx, &end, &start)?;
    if !ordered {
        return Err(SharpRefusal::Interval { cell: index });
    }
    let layer = product(ctx, &setting.kinematic, &end)?;
    let layer = scaled(ctx, &layer, 256)?;
    let room = square(ctx, &setting.depth)?;
    let inside = at_least(ctx, &room, &layer)?;
    if !inside {
        return Err(SharpRefusal::Window { cell: index });
    }
    let shear_square = square(ctx, &setting.shear)?;
    let stress = product(ctx, &setting.alpha_square, &shear_square)?;
    let viscous = product(ctx, &setting.kinematic, &end)?;
    let drive = product(ctx, &stress, &viscous)?;
    let scale_square = square(ctx, &scale)?;
    let covers = at_least(ctx, &scale_square, &drive)?;
    if !covers {
        return Err(SharpRefusal::Scale { cell: index });
    }
    Ok(Instant {
        end,
        scale,
        lambda,
        norm,
        relaxed,
        remote,
        root,
        drive,
    })
}

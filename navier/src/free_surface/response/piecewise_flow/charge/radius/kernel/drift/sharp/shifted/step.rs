//! The shifted step: the kernels it calls and its rows, in the order of the
//! module documentation of shifted.rs, each refused by its own variant.
use super::super::radius::{covers, root_row, same_parameters, same_state, started, statistics};
use super::super::{
    CellShift, DeclaredCellCharge, DeclaredLoadWordsV1, DeclaredPrice, ShiftChoiceV1,
    evaluate_cell_shift, evaluate_declared_charge, evaluate_declared_price, evaluate_shifted_price,
};
use super::{ShiftedRadius, ShiftedStepCandidatesV1, ShiftedStepRefusal};
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::PiecewiseCellWordsV1;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::Context;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::{
    Checked, Ratio, add, at_least, divided, duration, original_ratio, product, represented, square,
    sum_check,
};
use crate::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1, validate,
};
use crate::free_surface::response::piecewise_flow::charge::{
    ChargeStage, DualNodeWords, ExactChargeRatio,
};

type Shifted<T> = Result<T, ShiftedStepRefusal>;

fn validate_modes(words: &[RadiusWordsV1; MODES]) -> Checked<()> {
    validate(words[0])?;
    validate(words[1])?;
    validate(words[2])
}

fn validate_candidates(c: &ShiftedStepCandidatesV1) -> Checked<()> {
    validate_modes(&c.charges)?;
    validate_modes(&c.functionals)?;
    validate_modes(&c.prices)?;
    validate_modes(&c.sizes)?;
    validate_modes(&c.mismatches)?;
    validate(c.charge_root)?;
    validate(c.shift_root)?;
    validate(c.charge_sum)?;
    validate(c.combined_root)?;
    validate(c.height_root)?;
    validate(c.profile_root)?;
    validate(c.kinematic_sum)?;
    validate(c.mismatch_root)?;
    validate(c.readout_root)?;
    validate(c.next)
}

/// `value / divisor`, `divisor` positive.
fn over(ctx: &mut Context, value: &Ratio, divisor: &Ratio) -> Checked<Ratio> {
    let inverse = Ratio {
        numerator: divisor.denominator.clone(),
        denominator: divisor.numerator.clone(),
    };
    product(ctx, value, &inverse)
}

/// `word >= first + second`, refused as `short`; returns the word's value.
fn sum_row(
    ctx: &mut Context,
    first: &Ratio,
    second: &Ratio,
    word: RadiusWordsV1,
    short: ShiftedStepRefusal,
) -> Shifted<Ratio> {
    sum_check(ctx, first, second, word).map_err(|refusal| match refusal {
        RadiusRefusal::InsufficientSum => short,
        other => other.into(),
    })?;
    Ok(represented(ctx, word)?)
}

/// `sum_m words_m^2 / 2`.
fn quadrature(ctx: &mut Context, words: &[RadiusWordsV1; MODES]) -> Checked<Ratio> {
    let first = represented(ctx, words[0])?;
    let second = represented(ctx, words[1])?;
    let third = represented(ctx, words[2])?;
    let first = square(ctx, &first)?;
    let second = square(ctx, &second)?;
    let third = square(ctx, &third)?;
    let sum = add(ctx, &first, &second)?;
    let sum = add(ctx, &sum, &third)?;
    divided(ctx, sum, 2)
}

/// The kernels' values of the step, computed from its words.
struct Values {
    charge: DeclaredCellCharge,
    shift: CellShift,
    functional: DeclaredCellCharge,
    price: DeclaredPrice,
    size: DeclaredPrice,
}

fn values(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    declared: &DeclaredLoadWordsV1,
    choice: &ShiftChoiceV1,
    shift_dual: &DualNodeWords,
    step: usize,
) -> Shifted<Values> {
    use ShiftedStepRefusal as R;
    let charge = evaluate_declared_charge(packet, dual, declared)
        .map_err(|refusal| R::Charge { step, refusal })?;
    let shift =
        evaluate_cell_shift(packet, choice).map_err(|refusal| R::Shift { step, refusal })?;
    let price = evaluate_shifted_price(packet, declared, shift.rate())
        .map_err(|refusal| R::Price { step, refusal })?;
    let size = evaluate_declared_price(packet, shift.load())
        .map_err(|refusal| R::Size { step, refusal })?;
    let functional = evaluate_declared_charge(shift.packet(), shift_dual, shift.load())
        .map_err(|refusal| R::ShiftCharge { step, refusal })?;
    Ok(Values {
        charge,
        shift,
        functional,
        price,
        size,
    })
}

/// `I_m >= modeDeclaredI (C, Lambda)` of `mode`; returns `I_m`.
fn charge_row(
    ctx: &mut Context,
    charge: &DeclaredCellCharge,
    c: &ShiftedStepCandidatesV1,
    mode: usize,
    step: usize,
) -> Shifted<Ratio> {
    let exact = original_ratio(ctx, &charge.modes()[mode])?;
    if !covers(ctx, &exact, c.charges[mode])? {
        return Err(ShiftedStepRefusal::InsufficientCharge { step, mode });
    }
    Ok(represented(ctx, c.charges[mode])?)
}

/// The charge rows of every mode and `2 S1^2 >= sum_m I_m`; returns `S1`.
fn charge_rows(
    ctx: &mut Context,
    charge: &DeclaredCellCharge,
    c: &ShiftedStepCandidatesV1,
    step: usize,
) -> Shifted<Ratio> {
    let first = charge_row(ctx, charge, c, 0, step)?;
    let second = charge_row(ctx, charge, c, 1, step)?;
    let third = charge_row(ctx, charge, c, 2, step)?;
    let total = add(ctx, &first, &second)?;
    let total = add(ctx, &total, &third)?;
    let half = divided(ctx, total, 2)?;
    let short = ShiftedStepRefusal::InsufficientChargeRoot { step };
    root_row(ctx, &half, c.charge_root, short)
}

/// `D L_m^2 >= modeDeclaredI (shiftPacket, mu)` of `mode`; returns `L_m^2`.
fn functional_row(
    ctx: &mut Context,
    functional: &DeclaredCellCharge,
    elapsed: &Ratio,
    c: &ShiftedStepCandidatesV1,
    mode: usize,
    step: usize,
) -> Shifted<Ratio> {
    let exact = original_ratio(ctx, &functional.modes()[mode])?;
    let target = over(ctx, &exact, elapsed)?;
    let short = ShiftedStepRefusal::InsufficientFunctional { step, mode };
    let word = root_row(ctx, &target, c.functionals[mode], short)?;
    Ok(square(ctx, &word)?)
}

/// The functional rows of every mode and `1890 T1^2 >= D^3 sum_m L_m^2`;
/// returns `T1`.
fn shift_rows(
    ctx: &mut Context,
    functional: &DeclaredCellCharge,
    elapsed: &Ratio,
    c: &ShiftedStepCandidatesV1,
    step: usize,
) -> Shifted<Ratio> {
    let first = functional_row(ctx, functional, elapsed, c, 0, step)?;
    let second = functional_row(ctx, functional, elapsed, c, 1, step)?;
    let third = functional_row(ctx, functional, elapsed, c, 2, step)?;
    let total = add(ctx, &first, &second)?;
    let total = add(ctx, &total, &third)?;
    let d2 = square(ctx, elapsed)?;
    let d3 = product(ctx, &d2, elapsed)?;
    let target = product(ctx, &d3, &total)?;
    let target = divided(ctx, target, 1890)?;
    let short = ShiftedStepRefusal::InsufficientShiftRoot { step };
    root_row(ctx, &target, c.shift_root, short)
}

/// `2 Bl^2 >= D KH`, `2 (36 Bp)^2 >= D^4 Q` and `B >= Bl + Bp`; returns `B`.
fn kinematic_rows(
    ctx: &mut Context,
    shift: &CellShift,
    elapsed: &Ratio,
    c: &ShiftedStepCandidatesV1,
    step: usize,
) -> Shifted<Ratio> {
    use ShiftedStepRefusal as R;
    let kh = original_ratio(ctx, shift.kinematic())?;
    let dk = product(ctx, elapsed, &kh)?;
    let target = divided(ctx, dk, 2)?;
    let bl = root_row(
        ctx,
        &target,
        c.height_root,
        R::InsufficientHeightRoot { step },
    )?;
    let q = original_ratio(ctx, shift.profile())?;
    let d2 = square(ctx, elapsed)?;
    let d4 = square(ctx, &d2)?;
    let target = product(ctx, &d4, &q)?;
    let target = divided(ctx, target, 2592)?;
    let bp = root_row(
        ctx,
        &target,
        c.profile_root,
        R::InsufficientProfileRoot { step },
    )?;
    sum_row(
        ctx,
        &bl,
        &bp,
        c.kinematic_sum,
        R::InsufficientKinematicSum { step },
    )
}

/// The price, size and mismatch rows of `mode`: `rho_m^2 >= price_m`,
/// `D^2 N_m^2 >= size_m` and `Z_m >= rho_m + D^2 N_m / 36`.
fn mismatch_row(
    ctx: &mut Context,
    prices: [&ExactChargeRatio; 2],
    elapsed: &Ratio,
    c: &ShiftedStepCandidatesV1,
    mode: usize,
    step: usize,
) -> Shifted<()> {
    use ShiftedStepRefusal as R;
    let price = original_ratio(ctx, prices[0])?;
    let rho = root_row(
        ctx,
        &price,
        c.prices[mode],
        R::InsufficientPrice { step, mode },
    )?;
    let size = original_ratio(ctx, prices[1])?;
    let d2 = square(ctx, elapsed)?;
    let target = over(ctx, &size, &d2)?;
    let n = root_row(
        ctx,
        &target,
        c.sizes[mode],
        R::InsufficientSize { step, mode },
    )?;
    let rank = product(ctx, &d2, &n)?;
    let rank = divided(ctx, rank, 36)?;
    let target = add(ctx, &rho, &rank)?;
    if !covers(ctx, &target, c.mismatches[mode])? {
        return Err(R::InsufficientMismatch { step, mode });
    }
    Ok(())
}

/// The mismatch rows of every mode and `2 Za^2 >= sum_m Z_m^2`; returns
/// `Za`.
fn mismatch_rows(
    ctx: &mut Context,
    values: &Values,
    elapsed: &Ratio,
    c: &ShiftedStepCandidatesV1,
    step: usize,
) -> Shifted<Ratio> {
    let (price, size) = (values.price.modes(), values.size.modes());
    mismatch_row(ctx, [&price[0], &size[0]], elapsed, c, 0, step)?;
    mismatch_row(ctx, [&price[1], &size[1]], elapsed, c, 1, step)?;
    mismatch_row(ctx, [&price[2], &size[2]], elapsed, c, 2, step)?;
    let target = quadrature(ctx, &c.mismatches)?;
    let short = ShiftedStepRefusal::InsufficientMismatchRoot { step };
    root_row(ctx, &target, c.mismatch_root, short)
}

/// The duration and readout words of the step of largest `D Y` after this
/// step: this step's on the first step or if its `D Y` is larger.
fn peak(
    ctx: &mut Context,
    prior: &ShiftedRadius,
    elapsed: &Ratio,
    words: (u64, RadiusWordsV1),
) -> Checked<(u64, RadiusWordsV1)> {
    if prior.stepped == 0 {
        return Ok(words);
    }
    let mine = represented(ctx, words.1)?;
    let mine = product(ctx, elapsed, &mine)?;
    let theirs = duration(ctx, prior.peak.0)?;
    let size = represented(ctx, prior.peak.1)?;
    let theirs = product(ctx, &theirs, &size)?;
    let kept = at_least(ctx, &theirs, &mine)?;
    Ok(if kept { prior.peak } else { words })
}

/// Steps the shifted radius over radius cell `n = prior.stepped()` with
/// packet `n` of the reference, its dual, the declared words `Lambda` of
/// the stored quadratic, the proposer's choice of the shift and the dual of
/// the shift packet. Refusal order: the candidate words, the parameters, the
/// join, the duration word and the start row; the declared charge, the
/// shift, the shifted price, the size price and the shift packet's charge;
/// then the rows of shifted.rs in order.
///
/// The next radius is at `s(n + 1) = a(n) + D(n)`. Success is conditional on
/// the premises `ShiftedRadius` names. It grants no height bound and no
/// history installation authority, and nothing about the shift beyond its
/// rows: the direction is the proposer's choice.
pub fn evaluate_shifted_step(
    prior: &ShiftedRadius,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    declared: &DeclaredLoadWordsV1,
    choice: &ShiftChoiceV1,
    shift_dual: &DualNodeWords,
    candidates: &ShiftedStepCandidatesV1,
) -> Result<ShiftedRadius, ShiftedStepRefusal> {
    use super::super::radius::DriftRadiusRefusal as D;
    use ShiftedStepRefusal as R;
    let step = prior.stepped;
    validate_candidates(candidates)?;
    if !same_parameters(&packet.parameters, &prior.parameters) {
        return Err(D::Foreign { step }.into());
    }
    if !same_state(&packet.source, &prior.state) {
        return Err(D::Join { step }.into());
    }
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let elapsed = duration(&mut ctx, packet.duration)?;
    started(&mut ctx, prior.clock, packet, step)?;
    let values = values(packet, dual, declared, choice, shift_dual, step)?;
    let c = candidates;
    let s1 = charge_rows(&mut ctx, &values.charge, c, step)?;
    let t1 = shift_rows(&mut ctx, &values.functional, &elapsed, c, step)?;
    let s = sum_row(
        &mut ctx,
        &s1,
        &t1,
        c.charge_sum,
        R::InsufficientChargeSum { step },
    )?;
    let x = represented(&mut ctx, prior.words)?;
    let x2 = square(&mut ctx, &x)?;
    let s2 = square(&mut ctx, &s)?;
    let combined = add(&mut ctx, &x2, &s2)?;
    let short = R::InsufficientCombinedRoot { step };
    let a = root_row(&mut ctx, &combined, c.combined_root, short)?;
    let b = kinematic_rows(&mut ctx, &values.shift, &elapsed, c, step)?;
    let za = mismatch_rows(&mut ctx, &values, &elapsed, c, step)?;
    let roots = add(&mut ctx, &a, &b)?;
    sum_row(&mut ctx, &roots, &za, c.next, R::InsufficientNext { step })?;
    let hh = original_ratio(&mut ctx, values.shift.readout())?;
    let target = divided(&mut ctx, hh, 2)?;
    let short = R::InsufficientReadoutRoot { step };
    root_row(&mut ctx, &target, c.readout_root, short)?;
    let peak = peak(&mut ctx, prior, &elapsed, (packet.duration, c.readout_root))?;
    Ok(ShiftedRadius {
        words: c.next,
        stepped: step + 1,
        clock: [packet.start, packet.duration],
        state: packet.stages[1],
        parameters: prior.parameters,
        peak,
        statistics: statistics(&ctx),
    })
}

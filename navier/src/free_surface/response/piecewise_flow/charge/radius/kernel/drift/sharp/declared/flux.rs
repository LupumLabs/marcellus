//! The four fluxes of Lean `BlockData` per element, with the declared flux
//! `alpha_Lambda = alpha + (rho h / Q) Lambda + rho h tail (forward Lambda)`
//! (`declaredAlpha`) in place of `alpha` on the along-wind modes, squared
//! exactly by `poly::square` and weighted as kernel.rs weights them; and the
//! kinematic curve `kappa` of each block, as kernel.rs builds it.
//!
//! On the flux scale `A` of the chart the rate term of `alpha` is
//! `- f2 dV/dtheta` with `f2 = A rho h / (Q D)` and `dV/dtheta = D V_t`; the
//! declared term is `+ f14 Lambda` with `f14 = D f2 = A rho h / Q`. Likewise
//! `- f4 d/dtheta tail (forward V)` and `+ f15 tail (forward Lambda)` with
//! `f15 = D f4 = A rho h`. `beta`, `fluxA` and `fluxB` are unchanged.
use super::chart::{Chart, DECLARED_SLOPE, DECLARED_TAIL, ModeChart, mode_chart};
use super::shapes::{self, ElementShapes, Position, Surface, Totals};
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Context, Large, Nat, Small,
};
use crate::free_surface::response::piecewise_flow::charge::polynomial as poly;
use crate::free_surface::response::piecewise_flow::charge::{ChargeStage, DualNodeWords};
use crate::free_surface::response::piecewise_flow::{PiecewiseCellWordsV1, T9_ELEMENTS};

/// Per mode the weighted flux squares summed over both phases and every
/// element, and the cell's weighted kinematic squares.
pub(super) struct Sums {
    pub(super) momentum: [Nat; MODES],
    pub(super) kinematic: Nat,
}

/// The curves and totals of one block.
struct Block {
    surface: Surface,
    totals: Totals,
}

pub(super) fn add_positive(ctx: &mut Context, sum: &Nat, value: &Nat) -> Calc<Nat> {
    let total = ctx.add(
        &Large::signed(sum.clone(), false),
        &Large::signed(value.clone(), false),
    )?;
    Ok(total.magnitude)
}

/// `alpha_Lambda`, `alpha` itself where the shapes carry no declared slope.
fn alpha(
    ctx: &mut Context,
    shapes: &ElementShapes,
    surface: &Surface,
    mode: &ModeChart,
    e: usize,
) -> Calc<Nat> {
    let f = &mode.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    poly::add_flux(
        ctx,
        &mut flux,
        &shapes::constant(&surface.normal),
        &f[0],
        false,
    )?;
    poly::add_flux(ctx, &mut flux, &shapes::constant(&surface.eta), &f[1], true)?;
    let rate_v = poly::theta_derivative(ctx, &shapes.v.value)?;
    poly::add_flux(ctx, &mut flux, &rate_v, &f[2], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.v.value, &f[3], true)?;
    let rate_tail = poly::theta_derivative(ctx, &shapes.v.tail)?;
    poly::add_flux(ctx, &mut flux, &rate_tail, &f[4], true)?;
    let qs = shapes::times_one_minus_r(ctx, &surface.longitudinal, e)?;
    poly::add_flux(ctx, &mut flux, &qs, &f[5], true)?;
    let zprime = poly::derivative(ctx, &shapes.zeta, e)?;
    poly::add_flux(ctx, &mut flux, &zprime, &f[0], false)?;
    poly::add_flux(ctx, &mut flux, &shapes.tail_z, &f[6], true)?;
    if let Some(declared) = &shapes.declared {
        poly::add_flux(ctx, &mut flux, &declared.value, &f[DECLARED_SLOPE], false)?;
        poly::add_flux(ctx, &mut flux, &declared.tail, &f[DECLARED_TAIL], false)?;
    }
    ctx.stage = ChargeStage::Moments;
    let square = poly::square(ctx, &flux, e)?;
    ctx.mul_nat(&square, &mode.weights[0])
}

fn beta(
    ctx: &mut Context,
    shapes: &ElementShapes,
    surface: &Surface,
    mode: &ModeChart,
    e: usize,
) -> Calc<Nat> {
    let f = &mode.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    let longitudinal = shapes::constant(&surface.longitudinal);
    poly::add_flux(ctx, &mut flux, &longitudinal, &f[7], false)?;
    let vprime = poly::derivative(ctx, &shapes.v.value, e)?;
    poly::add_flux(ctx, &mut flux, &vprime, &f[8], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.v.forward, &f[9], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.zeta, &f[0], false)?;
    ctx.stage = ChargeStage::Moments;
    let square = poly::square(ctx, &flux, e)?;
    ctx.mul_nat(&square, &mode.weights[1])
}

fn transverse_a(
    ctx: &mut Context,
    shapes: &ElementShapes,
    surface: &Surface,
    mode: &ModeChart,
    e: usize,
) -> Calc<Nat> {
    let f = &mode.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    let transverse = shapes::constant(&surface.transverse);
    poly::add_flux(ctx, &mut flux, &transverse, &f[10], false)?;
    let bprime = poly::derivative(ctx, &shapes.b, e)?;
    poly::add_flux(ctx, &mut flux, &bprime, &f[11], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.zb, &f[0], false)?;
    ctx.stage = ChargeStage::Moments;
    let square = poly::square(ctx, &flux, e)?;
    ctx.mul_nat(&square, &mode.weights[2])
}

fn transverse_b(
    ctx: &mut Context,
    shapes: &ElementShapes,
    mode: &ModeChart,
    e: usize,
) -> Calc<Nat> {
    let f = &mode.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    let rate_b = poly::theta_derivative(ctx, &shapes.b)?;
    poly::add_flux(ctx, &mut flux, &rate_b, &f[12], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.b, &f[13], true)?;
    let zbprime = poly::derivative(ctx, &shapes.zb, e)?;
    poly::add_flux(ctx, &mut flux, &zbprime, &f[0], false)?;
    ctx.stage = ChargeStage::Moments;
    let square = poly::square(ctx, &flux, e)?;
    ctx.mul_nat(&square, &mode.weights[3])
}

// Flat shared loans are the explicit Aeneas boundary of the charge kernel; a
// record of references cannot be interpreted by its pinned translator.
#[allow(clippy::too_many_arguments)]
fn element(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    at: Position,
    prefixes: &mut shapes::Prefixes,
    block: &Block,
    mode: &ModeChart,
) -> Calc<Nat> {
    ctx.stage = ChargeStage::Shapes;
    let shapes = shapes::element(ctx, packet, dual, carrier, at, prefixes, &block.totals)?;
    let e = at.element;
    let first = alpha(ctx, &shapes, &block.surface, mode, e)?;
    let second = beta(ctx, &shapes, &block.surface, mode, e)?;
    let third = transverse_a(ctx, &shapes, &block.surface, mode, e)?;
    let fourth = transverse_b(ctx, &shapes, mode, e)?;
    let sum = add_positive(ctx, &first, &second)?;
    let sum = add_positive(ctx, &sum, &third)?;
    add_positive(ctx, &sum, &fourth)
}

fn elements(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    at: Position,
    block: &Block,
    mode: &ModeChart,
) -> Calc<Nat> {
    let mut prefixes = shapes::prefixes_zero();
    let mut sum = Nat::ZERO;
    let mut here = at;
    let mut e = 0;
    while e < T9_ELEMENTS {
        here.element = e;
        let value = element(ctx, packet, dual, carrier, here, &mut prefixes, block, mode)?;
        sum = add_positive(ctx, &sum, &value)?;
        e += 1;
    }
    Ok(sum)
}

/// `kappa = D W(1) - d eta / d theta` on the polynomial scale, as kernel.rs
/// `kinematic_polynomial`, from the time curves `w_top` of `W(1)` and `eta`
/// of the height: `Lambda P D kappa_t`, `Lambda` the chart's common scale.
pub(super) fn kappa(
    ctx: &mut Context,
    chart: &Chart,
    w_top: &[Small; 3],
    eta: &[Small; 3],
) -> Calc<[Small; 3]> {
    let mut out = poly::row_zero();
    let mut t = 0;
    while t < 3 {
        let first: Small = ctx.mul(&w_top[t], &chart.parameters[6])?;
        let rate = if t < 2 {
            ctx.scale(&eta[t + 1], (t + 1) as u64)?
        } else {
            Small::ZERO
        };
        let p = Small::signed(ctx.small_register(&chart.p)?, false);
        let rate: Small = ctx.mul(&rate, &p)?;
        out[t] = ctx.subtract(&first, &rate)?;
        t += 1;
    }
    Ok(out)
}

/// One block: its weighted flux squares and its weighted kinematic square.
fn phase(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    chart: &Chart,
    at: Position,
    mode: &ModeChart,
) -> Calc<[Nat; 2]> {
    ctx.stage = ChargeStage::Shapes;
    let totals = shapes::totals(ctx, packet, dual, carrier, at)?;
    let surface = shapes::surface(ctx, packet, at)?;
    let block = Block { surface, totals };
    let momentum = elements(ctx, packet, dual, carrier, at, &block, mode)?;
    ctx.stage = ChargeStage::Combine;
    let curve = kappa(ctx, chart, &block.totals.w_top, &block.surface.eta)?;
    let square = poly::time_square(ctx, &curve)?;
    let kinematic = ctx.mul_nat(&square, &mode.restoring)?;
    Ok([momentum, kinematic])
}

fn mode_sums(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    chart: &Chart,
    mode: usize,
) -> Calc<[Nat; 2]> {
    let data = mode_chart(ctx, chart, mode)?;
    let mut at = Position {
        mode,
        phase: 0,
        element: 0,
        fractional: chart.fractional,
        declared: true,
    };
    let [first, first_kinematic] = phase(ctx, packet, dual, carrier, chart, at, &data)?;
    at.phase = 1;
    let [second, second_kinematic] = phase(ctx, packet, dual, carrier, chart, at, &data)?;
    let momentum = add_positive(ctx, &first, &second)?;
    let kinematic = add_positive(ctx, &first_kinematic, &second_kinematic)?;
    Ok([momentum, kinematic])
}

/// The sums of every mode; `carrier` holds the declared words as the
/// poloidal words of every mode.
pub(super) fn sums(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    chart: &Chart,
) -> Calc<Sums> {
    let [first, first_kinematic] = mode_sums(ctx, packet, dual, carrier, chart, 0)?;
    let [second, second_kinematic] = mode_sums(ctx, packet, dual, carrier, chart, 1)?;
    let [third, third_kinematic] = mode_sums(ctx, packet, dual, carrier, chart, 2)?;
    let kinematic = add_positive(ctx, &first_kinematic, &second_kinematic)?;
    let kinematic = add_positive(ctx, &kinematic, &third_kinematic)?;
    Ok(Sums {
        momentum: [first, second, third],
        kinematic,
    })
}

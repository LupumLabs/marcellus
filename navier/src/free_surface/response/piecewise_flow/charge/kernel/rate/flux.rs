//! Element rate fluxes. Every actual defect input is differentiated in theta
//! before the parent kernel's unchanged linear flux map; exact integer scaling
//! commutes with that map, so each tensor is d/dtheta of the state flux.
use super::*;

fn add_rate(
    ctx: &mut Context,
    flux: &mut poly::Flux,
    value: &Raw,
    factor: &Nat,
    negative: bool,
) -> Calc<()> {
    let rate = poly::theta_derivative(ctx, value)?;
    poly::add_flux(ctx, flux, &rate, factor, negative)
}

fn charge(ctx: &mut Context, flux: &poly::Flux, weight: &Nat, sum: &mut Nat, e: usize) -> Calc<()> {
    ctx.stage = ChargeStage::Moments;
    let square = poly::square(ctx, flux, e)?;
    let weighted: Nat = ctx.mul_nat(&square, weight)?;
    add_positive(ctx, sum, &weighted)
}

/// d/dtheta of alpha, or of alpha-lambda when the fixed split is present.
pub(super) fn alpha(
    ctx: &mut Context,
    shapes: &ElementShapes,
    block: &BlockValues,
    lambda: Option<&[Small; 3]>,
    data: &RateMode,
    sum: &mut Nat,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    let normal = surface_polynomial(&block.normal);
    add_rate(ctx, &mut flux, &normal, &factors[0], false)?;
    let eta = surface_polynomial(&block.eta);
    add_rate(ctx, &mut flux, &eta, &factors[1], true)?;
    if let Some(lambda) = lambda {
        add_rate(
            ctx,
            &mut flux,
            &surface_polynomial(lambda),
            &factors[1],
            false,
        )?;
    }
    let rate_v = poly::theta_derivative(ctx, &shapes.v)?;
    add_rate(ctx, &mut flux, &rate_v, &factors[2], true)?;
    add_rate(ctx, &mut flux, &shapes.v, &factors[3], true)?;
    let rate_tail = poly::theta_derivative(ctx, &shapes.tail_w)?;
    add_rate(ctx, &mut flux, &rate_tail, &factors[4], true)?;
    let qs = times_one_minus_r(ctx, &block.longitudinal, e)?;
    add_rate(ctx, &mut flux, &qs, &factors[5], true)?;
    let zprime = poly::derivative(ctx, &shapes.zeta, e)?;
    add_rate(ctx, &mut flux, &zprime, &factors[0], false)?;
    add_rate(ctx, &mut flux, &shapes.tail_z, &factors[6], true)?;
    charge(ctx, &flux, &data.weights[0], sum, e)
}

pub(super) fn beta(
    ctx: &mut Context,
    shapes: &ElementShapes,
    block: &BlockValues,
    data: &RateMode,
    sum: &mut Nat,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    let longitudinal = surface_polynomial(&block.longitudinal);
    add_rate(ctx, &mut flux, &longitudinal, &factors[7], false)?;
    let vprime = poly::derivative(ctx, &shapes.v, e)?;
    add_rate(ctx, &mut flux, &vprime, &factors[8], true)?;
    add_rate(ctx, &mut flux, &shapes.w, &factors[9], true)?;
    add_rate(ctx, &mut flux, &shapes.zeta, &factors[0], false)?;
    charge(ctx, &flux, &data.weights[1], sum, e)
}

pub(super) fn transverse_a(
    ctx: &mut Context,
    shapes: &ElementShapes,
    block: &BlockValues,
    data: &RateMode,
    sum: &mut Nat,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    let transverse = surface_polynomial(&block.transverse);
    add_rate(ctx, &mut flux, &transverse, &factors[10], false)?;
    let bprime = poly::derivative(ctx, &shapes.b, e)?;
    add_rate(ctx, &mut flux, &bprime, &factors[11], true)?;
    add_rate(ctx, &mut flux, &shapes.zb, &factors[0], false)?;
    charge(ctx, &flux, &data.weights[2], sum, e)
}

pub(super) fn transverse_b(
    ctx: &mut Context,
    shapes: &ElementShapes,
    data: &RateMode,
    sum: &mut Nat,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    let rate_b = poly::theta_derivative(ctx, &shapes.b)?;
    add_rate(ctx, &mut flux, &rate_b, &factors[12], true)?;
    add_rate(ctx, &mut flux, &shapes.b, &factors[13], true)?;
    let zbprime = poly::derivative(ctx, &shapes.zb, e)?;
    add_rate(ctx, &mut flux, &zbprime, &factors[0], false)?;
    charge(ctx, &flux, &data.weights[3], sum, e)
}

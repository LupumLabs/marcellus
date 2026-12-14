//! Fixed normal-trace split of the unchanged original-word T9 trajectory.
//! Existing I/K meanings remain in the parent evaluator.
use super::*;

/// Complete mixed operands. I_mix has J/m², J has J/(m²*s), and the unchanged
/// endpoint reference energy has J/m². Only successful assessment constructs it.
#[derive(Clone, Debug)]
pub struct ExactMixedCellCharge {
    strain_dual: ExactChargeRatio,
    hilbert: ExactChargeRatio,
    endpoint_energy: ExactChargeRatio,
    statistics: ChargeStatistics,
}

impl ExactMixedCellCharge {
    pub const fn strain_dual(&self) -> &ExactChargeRatio {
        &self.strain_dual
    }
    pub const fn hilbert(&self) -> &ExactChargeRatio {
        &self.hilbert
    }
    pub const fn endpoint_energy(&self) -> &ExactChargeRatio {
        &self.endpoint_energy
    }
    pub const fn statistics(&self) -> ChargeStatistics {
        self.statistics
    }
}

struct MixedAccumulated {
    base: Accumulated,
    normal: Nat,
}

// L=C*beta_eta*pi2. Curvature has weights [6,-9,3] before shape scaling,
// so this checked division is exact for the actual original height words.
fn split_polynomial(ctx: &mut Context, block: &BlockValues) -> Calc<[Small; 3]> {
    let third = ctx.divide_word(&block.eta[2], 3)?;
    let linear = ctx.signed_scale(&third, -4)?;
    Ok([third, linear, block.eta[2].clone()])
}

fn normal_weight(ctx: &mut Context, chart: &Chart, n: u64, r: &Nat) -> Calc<Nat> {
    let k2: Nat = ctx.mul_nat(
        &chart.parameters[5].magnitude,
        &chart.parameters[5].magnitude,
    )?;
    let k2h: Nat = ctx.mul_nat(&k2, &chart.parameters[0].magnitude)?;
    let k2hn = ctx.word_nat(&k2h, n)?;
    let r2: Nat = ctx.mul_nat(r, r)?;
    ctx.mul_nat(&k2hn, &r2)
}

fn evaluate_mode(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    accumulated: &mut MixedAccumulated,
    mode: usize,
) -> Calc<()> {
    let n = (WAVES[mode][0] * WAVES[mode][0] + WAVES[mode][1] * WAVES[mode][1]) as u64;
    ctx.stage = ChargeStage::Factors;
    let factors = mode_factors(ctx, chart, n)?;
    let weights = mode_weights(ctx, chart, n)?;
    let energy_weights = mode_energy_weights(ctx, chart, n)?;
    let restoring = restoring_numerator(ctx, chart, n)?;
    let normal = normal_weight(ctx, chart, n, &restoring)?;
    let data = ModeData {
        index: mode,
        factors,
        weights,
        energy_weights,
        restoring,
    };
    let mut phase = 0;
    while phase < 2 {
        evaluate_phase(ctx, packet, dual, chart, &data, &normal, accumulated, phase)?;
        phase += 1;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn evaluate_phase(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    data: &ModeData,
    normal_weight: &Nat,
    accumulated: &mut MixedAccumulated,
    phase: usize,
) -> Calc<()> {
    let mode = data.index;
    let fractional = chart.fractional;
    ctx.stage = ChargeStage::Shapes;
    let totals = totals(ctx, packet, dual, mode, phase, fractional)?;
    let eta = height(ctx, packet, mode, phase, fractional)?;
    let normal = load(ctx, packet, mode, phase, 0, fractional)?;
    let longitudinal = vector_load(ctx, packet, mode, phase, false, fractional)?;
    let transverse = vector_load(ctx, packet, mode, phase, true, fractional)?;
    let block = BlockValues {
        phase,
        totals,
        eta,
        normal,
        longitudinal,
        transverse,
    };
    let split = split_polynomial(ctx, &block)?;
    evaluate_elements(ctx, packet, dual, chart, data, &block, &split, accumulated)?;
    ctx.stage = ChargeStage::Combine;
    let kappa = kinematic_polynomial(ctx, chart, &block)?;
    let k = poly::time_square(ctx, &kappa)?;
    let kr: Nat = ctx.mul_nat(&k, &data.restoring)?;
    add_positive(ctx, &mut accumulated.base.kinematic, &kr)?;
    let normal = poly::time_square(ctx, &split)?;
    let normal: Nat = ctx.mul_nat(&normal, normal_weight)?;
    add_positive(ctx, &mut accumulated.normal, &normal)?;
    let eta_end = ctx.add(&block.eta[0], &block.eta[1])?;
    let eta_end = ctx.add(&eta_end, &block.eta[2])?;
    let eta_squared: Nat = ctx.mul_nat(&eta_end.magnitude, &eta_end.magnitude)?;
    let eta_squared: Nat = ctx.mul_nat(&eta_squared, &chart.norm)?;
    let eta_energy: Nat = ctx.mul_nat(&eta_squared, &data.energy_weights[3])?;
    add_positive(ctx, &mut accumulated.base.energy, &eta_energy)?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn evaluate_elements(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    data: &ModeData,
    block: &BlockValues,
    split: &[Small; 3],
    accumulated: &mut MixedAccumulated,
) -> Calc<()> {
    let mut prefixes = Prefixes {
        w: poly::row_zero(),
        integral_w: poly::row_zero(),
        zeta: poly::row_zero(),
    };
    let mut e = 0;
    while e < 9 {
        evaluate_element(
            ctx,
            packet,
            dual,
            chart,
            data,
            block,
            split,
            &mut prefixes,
            accumulated,
            e,
        )?;
        e += 1;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn evaluate_element(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    data: &ModeData,
    block: &BlockValues,
    split: &[Small; 3],
    prefixes: &mut Prefixes,
    accumulated: &mut MixedAccumulated,
    e: usize,
) -> Calc<()> {
    let position = ElementPosition {
        fractional: chart.fractional,
        mode: data.index,
        phase: block.phase,
        element: e,
    };
    let shapes = reconstruct_element(ctx, packet, dual, position, &block.totals, prefixes)?;
    charge_alpha(ctx, &shapes, block, split, data, &mut accumulated.base, e)?;
    charge_beta(ctx, &shapes, block, data, &mut accumulated.base, e)?;
    charge_transverse_a(ctx, &shapes, block, data, &mut accumulated.base, e)?;
    charge_transverse_b(ctx, &shapes, data, &mut accumulated.base, e)?;
    charge_endpoint_energy(ctx, &shapes, data, &mut accumulated.base, e)
}

fn charge_alpha(
    ctx: &mut Context,
    shapes: &ElementShapes,
    block: &BlockValues,
    split: &[Small; 3],
    data: &ModeData,
    accumulated: &mut Accumulated,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    poly::add_flux(
        ctx,
        &mut flux,
        &surface_polynomial(&block.normal),
        &factors[0],
        false,
    )?;
    poly::add_flux(
        ctx,
        &mut flux,
        &surface_polynomial(&block.eta),
        &factors[1],
        true,
    )?;
    // lambda=-R*beta_eta*pi2, so alpha-lambda adds this term.
    poly::add_flux(
        ctx,
        &mut flux,
        &surface_polynomial(split),
        &factors[1],
        false,
    )?;
    let rate_v = poly::theta_derivative(ctx, &shapes.v)?;
    poly::add_flux(ctx, &mut flux, &rate_v, &factors[2], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.v, &factors[3], true)?;
    let rate_tail = poly::theta_derivative(ctx, &shapes.tail_w)?;
    poly::add_flux(ctx, &mut flux, &rate_tail, &factors[4], true)?;
    let qs = times_one_minus_r(ctx, &block.longitudinal, e)?;
    poly::add_flux(ctx, &mut flux, &qs, &factors[5], true)?;
    let zprime = poly::derivative(ctx, &shapes.zeta, e)?;
    poly::add_flux(ctx, &mut flux, &zprime, &factors[0], false)?;
    poly::add_flux(ctx, &mut flux, &shapes.tail_z, &factors[6], true)?;
    ctx.stage = ChargeStage::Moments;
    let alpha = poly::square(ctx, &flux, e)?;
    let weighted: Nat = ctx.mul_nat(&alpha, &data.weights[0])?;
    add_positive(ctx, &mut accumulated.momentum, &weighted)?;
    Ok(())
}

fn evaluate_modes(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
) -> Calc<MixedAccumulated> {
    let mut accumulated = MixedAccumulated {
        base: Accumulated {
            momentum: Nat::ZERO,
            kinematic: Nat::ZERO,
            energy: Nat::ZERO,
        },
        normal: Nat::ZERO,
    };
    let mut mode = 0;
    while mode < 3 {
        evaluate_mode(ctx, packet, dual, chart, &mut accumulated, mode)?;
        mode += 1;
    }
    Ok(accumulated)
}

/// Exact I_mix,J and unchanged endpoint energy from the actual stored words.
/// The fixed normal split changes no reference word and accepts no supplied
/// lambda, charge, clock-derived duration or collocation identity.
pub fn evaluate_cell(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
) -> Result<ExactMixedCellCharge, ChargeRefusal> {
    let mut ctx = Context::new();
    let (fractional, _) = admission(&mut ctx, packet, dual)?;
    ctx.stage = ChargeStage::Factors;
    let chart = chart(&mut ctx, packet, fractional)?;
    let accumulated = evaluate_modes(&mut ctx, packet, dual, &chart)?;
    ctx.stage = ChargeStage::Combine;
    let total_i: Nat = ctx.mul_nat(&accumulated.base.momentum, &chart.parameters[6].magnitude)?;
    let c2: Nat = ctx.mul_nat(&chart.common, &chart.common)?;
    let a2: Nat = ctx.mul_nat(&chart.physical, &chart.physical)?;
    let i_den: Nat = ctx.mul_nat(&c2, &a2)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.norm)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.weight_denominator)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.p)?;
    let one = ctx.natural::<160>(1)?;
    let p5 = ctx.shift(&one, 5 * fractional as usize)?;
    let rho_p5: Nat = ctx.mul_nat(&chart.parameters[1].magnitude, &p5)?;
    let kinematic: Nat = ctx.mul_nat(&accumulated.base.kinematic, &rho_p5)?;
    let d2: Nat = ctx.mul_nat(
        &chart.parameters[6].magnitude,
        &chart.parameters[6].magnitude,
    )?;
    let normal: Nat = ctx.mul_nat(&accumulated.normal, &d2)?;
    let mut total_j = kinematic;
    add_positive(&mut ctx, &mut total_j, &normal)?;
    let p9 = ctx.shift(&one, 9 * fractional as usize)?;
    let j_den: Nat = ctx.mul_nat(&c2, &chart.parameters[6].magnitude)?;
    let j_den: Nat = ctx.mul_nat(&j_den, &chart.parameters[1].magnitude)?;
    let j_den: Nat = ctx.mul_nat(&j_den, &p9)?;
    let j_den = ctx.word_nat(&j_den, 540)?;
    let e_den: Nat = ctx.mul_nat(&c2, &chart.norm)?;
    let e_den: Nat = ctx.mul_nat(&e_den, &chart.energy_denominator)?;
    let strain_dual = ctx.positive_ratio(total_i, i_den)?;
    let hilbert = ctx.positive_ratio(total_j, j_den)?;
    let endpoint_energy = ctx.positive_ratio(accumulated.base.energy, e_den)?;
    Ok(ExactMixedCellCharge {
        strain_dual,
        hilbert,
        endpoint_energy,
        statistics: ctx.stats,
    })
}

//! Complete pure original-word cell evaluator. No solver, optimizer, clock
//! interpretation, cancellation, allocation or state installation enters here.
use super::arithmetic::*;
use super::polynomial::{self as poly, Raw};
use super::*;
use crate::free_surface::response::WAVES;

struct Chart {
    fractional: u32,
    parameters: [Small; 7],
    p: Nat,
    common: Nat,
    physical: Nat,
    norm: Nat,
    weight_denominator: Nat,
    energy_denominator: Nat,
}

fn positive_word(word: u64) -> Calc<()> {
    let (mantissa, _, negative) = parts(word)?;
    if mantissa == 0 || negative {
        Err(ChargeRefusal::Nonpositive)
    } else {
        Ok(())
    }
}

fn admission(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
) -> Calc<(u32, u32)> {
    admission_waves(packet)?;
    // Both descriptors are sealed unit identities for their literal T9 charts.
    let _ = packet.descriptor;
    let _ = dual.descriptor;
    let mut f = 0;
    let mut integer = 0;
    admission_parameters(packet, &mut f, &mut integer)?;
    positive_word(packet.duration)?;
    visit(packet.duration, &mut f, &mut integer)?;
    parts(packet.start)?;
    parts(packet.stage_times[0])?;
    parts(packet.stage_times[1])?;
    admission_modes(packet, dual, &mut f, &mut integer)?;
    if f > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(ChargeRefusal::InputCapacity);
    }
    ctx.stats.fractional_bits = f;
    ctx.stats.integer_bits = integer;
    Ok((f, integer))
}

fn admission_waves(packet: &PiecewiseCellWordsV1) -> Calc<()> {
    let mut wave = 0;
    while wave < 3 {
        admission_wave(packet, wave)?;
        wave += 1;
    }
    Ok(())
}

fn admission_parameters(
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

fn admission_modes(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut m = 0;
    while m < 3 {
        admission_mode(packet, dual, m, fractional, integer)?;
        m += 1;
    }
    Ok(())
}

fn admission_wave(packet: &PiecewiseCellWordsV1, wave: usize) -> Calc<()> {
    let mut axis = 0;
    while axis < 2 {
        if packet.integer_waves[wave][axis] != WAVES[wave][axis] {
            return Err(ChargeRefusal::Descriptor);
        }
        axis += 1;
    }
    Ok(())
}

fn admission_mode(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    mode: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    admission_nodes(packet, dual, mode, fractional, integer)?;
    let mut endpoint = 0;
    while endpoint < 2 {
        admission_endpoint(packet, mode, endpoint, fractional, integer)?;
        endpoint += 1;
    }
    Ok(())
}

fn admission_nodes(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    mode: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut node = 0;
    while node < 3 {
        admission_node(packet, dual, mode, node, fractional, integer)?;
        node += 1;
    }
    Ok(())
}

fn admission_node(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    mode: usize,
    node: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    admission_primal(packet, mode, node, fractional, integer)?;
    admission_dual(dual, mode, node, fractional, integer)
}

fn admission_primal(
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    node: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let primal = if node == 0 {
        &packet.source[mode]
    } else {
        &packet.stages[node - 1][mode]
    };
    let mut coordinate = 0;
    while coordinate < 54 {
        admission_coordinate(
            &primal.poloidal[coordinate],
            &primal.transverse[coordinate],
            fractional,
            integer,
        )?;
        coordinate += 1;
    }
    visit(primal.height[0], fractional, integer)?;
    visit(primal.height[1], fractional, integer)?;
    Ok(())
}

fn admission_dual(
    dual: &DualNodeWords,
    mode: usize,
    node: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut coordinate = 0;
    while coordinate < 72 {
        admission_coordinate(
            &dual.values[node][mode].poloidal[coordinate],
            &dual.values[node][mode].transverse[coordinate],
            fractional,
            integer,
        )?;
        coordinate += 1;
    }
    Ok(())
}

fn admission_coordinate(
    poloidal: &[u64; 2],
    transverse: &[u64; 2],
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut phase = 0;
    while phase < 2 {
        visit(poloidal[phase], fractional, integer)?;
        visit(transverse[phase], fractional, integer)?;
        phase += 1;
    }
    Ok(())
}

fn admission_endpoint(
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    endpoint: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut component = 0;
    while component < 3 {
        admission_load(packet, mode, endpoint, component, fractional, integer)?;
        component += 1;
    }
    Ok(())
}

fn admission_load(
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    endpoint: usize,
    component: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut phase = 0;
    while phase < 2 {
        visit(
            packet.endpoint_load[endpoint][mode][component][phase],
            fractional,
            integer,
        )?;
        // Rounded stage loads are finite provenance, not physical inputs.
        parts(packet.stage_load[endpoint][mode][component][phase])?;
        phase += 1;
    }
    Ok(())
}

/// Product of exact parameter-chart integers raised to bounded exponents, then
/// a power of P=2^F and a literal multiplier. Parameter order h,rho,mu,g,gamma,k0,D.
fn monomial(
    ctx: &mut Context,
    parameters: &[Small; 7],
    fractional: u32,
    powers: [u8; 7],
    p_power: u32,
    multiplier: u64,
) -> Calc<Nat> {
    let mut out = ctx.natural::<160>(multiplier)?;
    monomial_factors(ctx, &mut out, parameters, powers)?;
    ctx.shift(&out, fractional as usize * p_power as usize)
}

fn monomial_factors(
    ctx: &mut Context,
    out: &mut Nat,
    parameters: &[Small; 7],
    powers: [u8; 7],
) -> Calc<()> {
    let mut i = 0;
    while i < 7 {
        monomial_power(ctx, out, &parameters[i], powers[i])?;
        i += 1;
    }
    Ok(())
}

fn monomial_power(ctx: &mut Context, out: &mut Nat, parameter: &Small, power: u8) -> Calc<()> {
    let mut j = 0;
    while j < power {
        *out = ctx.mul_nat(out, &parameter.magnitude)?;
        j += 1;
    }
    Ok(())
}

fn chart(ctx: &mut Context, packet: &PiecewiseCellWordsV1, fractional: u32) -> Calc<Chart> {
    let mut parameters = [const { Small::ZERO }; 7];
    let mut i = 0;
    while i < 6 {
        parameters[i] = decoded(ctx, packet.parameters[i], fractional)?;
        i += 1;
    }
    parameters[6] = decoded(ctx, packet.duration, fractional)?;
    let one = ctx.natural::<160>(1)?;
    let p = ctx.shift(&one, fractional as usize)?;
    let shape = ctx.natural::<160>(poly::SHAPE_ODD)?;
    let shape = ctx.shift(&shape, poly::SHAPE_SHIFT)?;
    let common = ctx.mul_nat(&p, &shape)?;
    let common = ctx.word_nat(&common, 2)?;
    // A=P^6*K^2*H^3*20*D_int clears every flux multiplier for n²=1,4,5.
    let physical = monomial(ctx, &parameters, fractional, [3, 0, 0, 0, 0, 2, 1], 6, 20)?;
    let weight_denominator =
        monomial(ctx, &parameters, fractional, [1, 0, 1, 0, 0, 4, 0], 4, 1600)?;
    let energy_denominator = monomial(ctx, &parameters, fractional, [1, 0, 0, 0, 0, 2, 0], 4, 40)?;
    let norm = poly::norm_denominator(ctx)?;
    Ok(Chart {
        fractional,
        parameters,
        p,
        common,
        physical,
        norm,
        weight_denominator,
        energy_denominator,
    })
}

fn restoring_numerator(ctx: &mut Context, chart: &Chart, n: u64) -> Calc<Nat> {
    // R=(rho_int*g_int*P + gamma_int*k0_int²*n)/P³.
    let first = monomial(
        ctx,
        &chart.parameters,
        chart.fractional,
        [0, 1, 0, 1, 0, 0, 0],
        1,
        1,
    )?;
    let second = monomial(
        ctx,
        &chart.parameters,
        chart.fractional,
        [0, 0, 0, 0, 1, 2, 0],
        0,
        n,
    )?;
    Ok(ctx
        .add(&Large::signed(first, false), &Large::signed(second, false))?
        .magnitude)
}

fn factor(ctx: &mut Context, chart: &Chart, n: u64, index: usize) -> Calc<Nat> {
    let (powers, p, multiplier) = match index {
        0 => ([3, 0, 0, 0, 0, 2, 1], 6, 20),
        1 => ([3, 0, 0, 0, 0, 2, 1], 3, 20), // multiply R numerator below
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
        _ => return Err(ChargeRefusal::ArithmeticInvariant(ChargeStage::Factors)),
    };
    let out = monomial(
        ctx,
        &chart.parameters,
        chart.fractional,
        powers,
        p,
        multiplier,
    )?;
    if index == 1 {
        let r = restoring_numerator(ctx, chart, n)?;
        ctx.mul_nat(&out, &r)
    } else {
        Ok(out)
    }
}

fn weight(ctx: &mut Context, chart: &Chart, n: u64, index: usize) -> Calc<Nat> {
    let (powers, p, multiplier) = match index {
        0 => ([2, 0, 0, 0, 0, 4, 0], 4, 400),
        1 => ([4, 0, 0, 0, 0, 6, 0], 0, 1600 * n),
        2 => ([2, 0, 0, 0, 0, 2, 0], 6, 1600 / n),
        3 => ([0, 0, 0, 0, 0, 0, 0], 10, 1600 / (n * n)),
        _ => return Err(ChargeRefusal::ArithmeticInvariant(ChargeStage::Factors)),
    };
    monomial(
        ctx,
        &chart.parameters,
        chart.fractional,
        powers,
        p,
        multiplier,
    )
}

fn energy_weight(ctx: &mut Context, chart: &Chart, n: u64, index: usize) -> Calc<Nat> {
    let (powers, p, multiplier) = match index {
        0 => ([2, 1, 0, 0, 0, 2, 0], 2, 20),
        1 => ([0, 1, 0, 0, 0, 0, 0], 6, 20 / n),
        2 => ([2, 1, 0, 0, 0, 4, 0], 0, 20 * n),
        3 => ([1, 0, 0, 0, 0, 2, 0], 1, 20),
        _ => return Err(ChargeRefusal::ArithmeticInvariant(ChargeStage::Factors)),
    };
    let out = monomial(
        ctx,
        &chart.parameters,
        chart.fractional,
        powers,
        p,
        multiplier,
    )?;
    if index == 3 {
        let r = restoring_numerator(ctx, chart, n)?;
        ctx.mul_nat(&out, &r)
    } else {
        Ok(out)
    }
}

fn height(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    phase: usize,
    fractional: u32,
) -> Calc<[Small; 3]> {
    poly::temporal(
        ctx,
        [
            packet.source[mode].height[phase],
            packet.stages[0][mode].height[phase],
            packet.stages[1][mode].height[phase],
        ],
        fractional,
    )
}

fn load(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    phase: usize,
    component: usize,
    fractional: u32,
) -> Calc<[Small; 3]> {
    let a = decoded(
        ctx,
        packet.endpoint_load[0][mode][component][phase],
        fractional,
    )?;
    let b = decoded(
        ctx,
        packet.endpoint_load[1][mode][component][phase],
        fractional,
    )?;
    let mut out = poly::row_zero();
    out[0] = ctx.scale(&a, 2)?;
    out[1] = ctx.subtract(&b, &a)?;
    out[1] = ctx.scale(&out[1], 2)?;
    load_scale(ctx, out)
}

fn load_scale(ctx: &mut Context, mut out: [Small; 3]) -> Calc<[Small; 3]> {
    let mut t = 0;
    while t < 3 {
        let x = ctx.scale(&out[t], poly::SHAPE_ODD)?;
        out[t] = Small::signed(ctx.shift(&x.magnitude, poly::SHAPE_SHIFT)?, x.negative);
        t += 1;
    }
    Ok(out)
}

fn surface_polynomial(values: &[Small; 3]) -> Raw {
    let mut out = poly::raw_zero();
    let mut t = 0;
    while t < 3 {
        out[t][0] = values[t].clone();
        t += 1;
    }
    out
}

fn vector_load(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    phase: usize,
    transverse: bool,
    fractional: u32,
) -> Calc<[Small; 3]> {
    let p = if transverse { phase } else { 1 - phase };
    let x = load(ctx, packet, mode, p, 1, fractional)?;
    let y = load(ctx, packet, mode, p, 2, fractional)?;
    let nx = i64::from(WAVES[mode][0]);
    let ny = i64::from(WAVES[mode][1]);
    vector_load_terms(ctx, &x, &y, nx, ny, phase, transverse)
}

fn vector_load_terms(
    ctx: &mut Context,
    x: &[Small; 3],
    y: &[Small; 3],
    nx: i64,
    ny: i64,
    phase: usize,
    transverse: bool,
) -> Calc<[Small; 3]> {
    let mut out = poly::row_zero();
    let mut t = 0;
    while t < 3 {
        let a = ctx.signed_scale(&x[t], if transverse { -ny } else { nx })?;
        let b = ctx.signed_scale(&y[t], if transverse { nx } else { ny })?;
        out[t] = ctx.add(&a, &b)?;
        if !transverse && phase == 0 {
            out[t] = out[t].negate();
        }
        t += 1;
    }
    Ok(out)
}

fn times_one_minus_r(ctx: &mut Context, values: &[Small; 3], element: usize) -> Calc<Raw> {
    let mut out = poly::raw_zero();
    let mut t = 0;
    while t < 3 {
        let base = ctx.divide_word(&values[t], 1_u64 << 32)?;
        out[t][0] = ctx.scale(&base, (1_u64 << 32) - DepthDescriptorV1::NODES_Q32[element])?;
        out[t][1] = ctx.scale(&base, poly::width(element))?.negate();
        t += 1;
    }
    Ok(out)
}

struct Totals {
    w_top: [Small; 3],
    integral_w: [Small; 3],
    integral_zeta: [Small; 3],
}

fn totals(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    mode: usize,
    phase: usize,
    fractional: u32,
) -> Calc<Totals> {
    let mut wp = poly::row_zero();
    let mut integral_w = poly::row_zero();
    let mut integral_zeta = poly::row_zero();
    let mut e = 0;
    while e < 9 {
        let v = poly::field(
            ctx,
            packet,
            dual,
            poly::selection(mode, phase, e, false, false),
            fractional,
        )?;
        let w = poly::primitive(ctx, &v, e, &wp)?;
        wp = poly::top(ctx, &w)?;
        let iw = poly::primitive(ctx, &w, e, &integral_w)?;
        integral_w = poly::top(ctx, &iw)?;
        let z = poly::field(
            ctx,
            packet,
            dual,
            poly::selection(mode, phase, e, false, true),
            fractional,
        )?;
        let iz = poly::primitive(ctx, &z, e, &integral_zeta)?;
        integral_zeta = poly::top(ctx, &iz)?;
        e += 1;
    }
    Ok(Totals {
        w_top: wp,
        integral_w,
        integral_zeta,
    })
}

fn add_positive(ctx: &mut Context, sum: &mut Nat, value: &Nat) -> Calc<()> {
    *sum = ctx
        .add(
            &Large::signed(sum.clone(), false),
            &Large::signed(value.clone(), false),
        )?
        .magnitude;
    Ok(())
}

struct Accumulated {
    momentum: Nat,
    kinematic: Nat,
    energy: Nat,
}

struct ModeData {
    index: usize,
    factors: [Nat; 14],
    weights: [Nat; 4],
    energy_weights: [Nat; 4],
    restoring: Nat,
}

struct BlockValues {
    phase: usize,
    totals: Totals,
    eta: [Small; 3],
    normal: [Small; 3],
    longitudinal: [Small; 3],
    transverse: [Small; 3],
}

struct Prefixes {
    w: [Small; 3],
    integral_w: [Small; 3],
    zeta: [Small; 3],
}

fn evaluate_mode(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    accumulated: &mut Accumulated,
    mode: usize,
) -> Calc<()> {
    let n = (WAVES[mode][0] * WAVES[mode][0] + WAVES[mode][1] * WAVES[mode][1]) as u64;
    ctx.stage = ChargeStage::Factors;
    let factors = mode_factors(ctx, chart, n)?;
    let weights = mode_weights(ctx, chart, n)?;
    let energy_weights = mode_energy_weights(ctx, chart, n)?;
    let r = restoring_numerator(ctx, chart, n)?;
    let data = ModeData {
        index: mode,
        factors,
        weights,
        energy_weights,
        restoring: r,
    };
    let mut phase = 0;
    while phase < 2 {
        evaluate_phase(ctx, packet, dual, chart, &data, accumulated, phase)?;
        phase += 1;
    }
    Ok(())
}

fn mode_factors(ctx: &mut Context, chart: &Chart, n: u64) -> Calc<[Nat; 14]> {
    let mut factors = [const { Nat::ZERO }; 14];
    let mut j = 0;
    while j < 14 {
        factors[j] = factor(ctx, chart, n, j)?;
        j += 1;
    }
    Ok(factors)
}

fn mode_weights(ctx: &mut Context, chart: &Chart, n: u64) -> Calc<[Nat; 4]> {
    let mut weights = [const { Nat::ZERO }; 4];
    let mut j = 0;
    while j < 4 {
        weights[j] = weight(ctx, chart, n, j)?;
        j += 1;
    }
    Ok(weights)
}

fn mode_energy_weights(ctx: &mut Context, chart: &Chart, n: u64) -> Calc<[Nat; 4]> {
    let mut energy_weights = [const { Nat::ZERO }; 4];
    let mut j = 0;
    while j < 4 {
        energy_weights[j] = energy_weight(ctx, chart, n, j)?;
        j += 1;
    }
    Ok(energy_weights)
}

fn evaluate_phase(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    data: &ModeData,
    accumulated: &mut Accumulated,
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
    evaluate_elements(ctx, packet, dual, chart, data, &block, accumulated)?;
    let r = &data.restoring;
    let energy_weights = &data.energy_weights;
    ctx.stage = ChargeStage::Combine;
    let kappa = kinematic_polynomial(ctx, chart, &block)?;
    let k = poly::time_square(ctx, &kappa)?;
    let kr: Nat = ctx.mul_nat(&k, r)?;
    add_positive(ctx, &mut accumulated.kinematic, &kr)?;
    let eta_end = ctx.add(&block.eta[0], &block.eta[1])?;
    let eta_end = ctx.add(&eta_end, &block.eta[2])?;
    let eta_squared: Nat = ctx.mul_nat(&eta_end.magnitude, &eta_end.magnitude)?;
    let eta_squared: Nat = ctx.mul_nat(&eta_squared, &chart.norm)?;
    let eta_energy: Nat = ctx.mul_nat(&eta_squared, &energy_weights[3])?;
    add_positive(ctx, &mut accumulated.energy, &eta_energy)?;
    Ok(())
}

fn kinematic_polynomial(ctx: &mut Context, chart: &Chart, block: &BlockValues) -> Calc<[Small; 3]> {
    let mut kappa = poly::row_zero();
    let mut t = 0;
    while t < 3 {
        let first: Small = ctx.mul(&block.totals.w_top[t], &chart.parameters[6])?;
        let rate = if t < 2 {
            ctx.scale(&block.eta[t + 1], (t + 1) as u64)?
        } else {
            Small::ZERO
        };
        let p_small = Small::signed(ctx.small_register(&chart.p)?, false);
        let rate: Small = ctx.mul(&rate, &p_small)?;
        kappa[t] = ctx.subtract(&first, &rate)?;
        t += 1;
    }
    Ok(kappa)
}

fn evaluate_elements(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    data: &ModeData,
    block: &BlockValues,
    accumulated: &mut Accumulated,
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
            &mut prefixes,
            accumulated,
            e,
        )?;
        e += 1;
    }
    Ok(())
}

struct ElementPosition {
    fractional: u32,
    mode: usize,
    phase: usize,
    element: usize,
}

struct ElementShapes {
    v: Raw,
    w: Raw,
    tail_w: Raw,
    zeta: Raw,
    tail_z: Raw,
    b: Raw,
    zb: Raw,
}

// Flat shared loans are the explicit Aeneas boundary; a record of references
// cannot be interpreted by the pinned translator.
#[allow(clippy::too_many_arguments)]
fn evaluate_element(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    data: &ModeData,
    block: &BlockValues,
    prefixes: &mut Prefixes,
    accumulated: &mut Accumulated,
    e: usize,
) -> Calc<()> {
    let position = ElementPosition {
        fractional: chart.fractional,
        mode: data.index,
        phase: block.phase,
        element: e,
    };
    let shapes = reconstruct_element(ctx, packet, dual, position, &block.totals, prefixes)?;
    charge_alpha(ctx, &shapes, block, data, accumulated, e)?;
    charge_beta(ctx, &shapes, block, data, accumulated, e)?;
    charge_transverse_a(ctx, &shapes, block, data, accumulated, e)?;
    charge_transverse_b(ctx, &shapes, data, accumulated, e)?;
    charge_endpoint_energy(ctx, &shapes, data, accumulated, e)
}

fn reconstruct_element(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    position: ElementPosition,
    totals: &Totals,
    prefixes: &mut Prefixes,
) -> Calc<ElementShapes> {
    let fractional = position.fractional;
    let mode = position.mode;
    let phase = position.phase;
    let e = position.element;
    ctx.stage = ChargeStage::Shapes;
    let v = poly::field(
        ctx,
        packet,
        dual,
        poly::selection(mode, phase, e, false, false),
        fractional,
    )?;
    let w = poly::primitive(ctx, &v, e, &prefixes.w)?;
    prefixes.w = poly::top(ctx, &w)?;
    let iw = poly::primitive(ctx, &w, e, &prefixes.integral_w)?;
    prefixes.integral_w = poly::top(ctx, &iw)?;
    let tail_w = poly::tail(ctx, &iw, &totals.integral_w)?;
    let zeta = poly::field(
        ctx,
        packet,
        dual,
        poly::selection(mode, phase, e, false, true),
        fractional,
    )?;
    let iz = poly::primitive(ctx, &zeta, e, &prefixes.zeta)?;
    prefixes.zeta = poly::top(ctx, &iz)?;
    let tail_z = poly::tail(ctx, &iz, &totals.integral_zeta)?;
    let b = poly::field(
        ctx,
        packet,
        dual,
        poly::selection(mode, phase, e, true, false),
        fractional,
    )?;
    let zb = poly::field(
        ctx,
        packet,
        dual,
        poly::selection(mode, phase, e, true, true),
        fractional,
    )?;
    Ok(ElementShapes {
        v,
        w,
        tail_w,
        zeta,
        tail_z,
        b,
        zb,
    })
}

fn charge_alpha(
    ctx: &mut Context,
    shapes: &ElementShapes,
    block: &BlockValues,
    data: &ModeData,
    accumulated: &mut Accumulated,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    let weights = &data.weights;
    let normal = &block.normal;
    let eta = &block.eta;
    let longitudinal = &block.longitudinal;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    poly::add_flux(
        ctx,
        &mut flux,
        &surface_polynomial(normal),
        &factors[0],
        false,
    )?;
    poly::add_flux(ctx, &mut flux, &surface_polynomial(eta), &factors[1], true)?;
    let rate_v = poly::theta_derivative(ctx, &shapes.v)?;
    poly::add_flux(ctx, &mut flux, &rate_v, &factors[2], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.v, &factors[3], true)?;
    let rate_tail = poly::theta_derivative(ctx, &shapes.tail_w)?;
    poly::add_flux(ctx, &mut flux, &rate_tail, &factors[4], true)?;
    let qs = times_one_minus_r(ctx, longitudinal, e)?;
    poly::add_flux(ctx, &mut flux, &qs, &factors[5], true)?;
    let zprime = poly::derivative(ctx, &shapes.zeta, e)?;
    poly::add_flux(ctx, &mut flux, &zprime, &factors[0], false)?;
    poly::add_flux(ctx, &mut flux, &shapes.tail_z, &factors[6], true)?;
    ctx.stage = ChargeStage::Moments;
    let alpha = poly::square(ctx, &flux, e)?;
    let weighted: Nat = ctx.mul_nat(&alpha, &weights[0])?;
    add_positive(ctx, &mut accumulated.momentum, &weighted)?;
    Ok(())
}

fn charge_beta(
    ctx: &mut Context,
    shapes: &ElementShapes,
    block: &BlockValues,
    data: &ModeData,
    accumulated: &mut Accumulated,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    let weights = &data.weights;
    let longitudinal = &block.longitudinal;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    poly::add_flux(
        ctx,
        &mut flux,
        &surface_polynomial(longitudinal),
        &factors[7],
        false,
    )?;
    let vprime = poly::derivative(ctx, &shapes.v, e)?;
    poly::add_flux(ctx, &mut flux, &vprime, &factors[8], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.w, &factors[9], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.zeta, &factors[0], false)?;
    ctx.stage = ChargeStage::Moments;
    let beta = poly::square(ctx, &flux, e)?;
    let weighted: Nat = ctx.mul_nat(&beta, &weights[1])?;
    add_positive(ctx, &mut accumulated.momentum, &weighted)?;
    Ok(())
}

fn charge_transverse_a(
    ctx: &mut Context,
    shapes: &ElementShapes,
    block: &BlockValues,
    data: &ModeData,
    accumulated: &mut Accumulated,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    let weights = &data.weights;
    let transverse = &block.transverse;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    poly::add_flux(
        ctx,
        &mut flux,
        &surface_polynomial(transverse),
        &factors[10],
        false,
    )?;
    let bprime = poly::derivative(ctx, &shapes.b, e)?;
    poly::add_flux(ctx, &mut flux, &bprime, &factors[11], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.zb, &factors[0], false)?;
    ctx.stage = ChargeStage::Moments;
    let a = poly::square(ctx, &flux, e)?;
    let weighted: Nat = ctx.mul_nat(&a, &weights[2])?;
    add_positive(ctx, &mut accumulated.momentum, &weighted)?;
    Ok(())
}

fn charge_transverse_b(
    ctx: &mut Context,
    shapes: &ElementShapes,
    data: &ModeData,
    accumulated: &mut Accumulated,
    e: usize,
) -> Calc<()> {
    let factors = &data.factors;
    let weights = &data.weights;
    ctx.stage = ChargeStage::Flux;
    let mut flux = poly::flux_zero();
    let rate_b = poly::theta_derivative(ctx, &shapes.b)?;
    poly::add_flux(ctx, &mut flux, &rate_b, &factors[12], true)?;
    poly::add_flux(ctx, &mut flux, &shapes.b, &factors[13], true)?;
    let zbprime = poly::derivative(ctx, &shapes.zb, e)?;
    poly::add_flux(ctx, &mut flux, &zbprime, &factors[0], false)?;
    ctx.stage = ChargeStage::Moments;
    let bnorm = poly::square(ctx, &flux, e)?;
    let weighted: Nat = ctx.mul_nat(&bnorm, &weights[3])?;
    add_positive(ctx, &mut accumulated.momentum, &weighted)?;
    Ok(())
}

fn charge_endpoint_energy(
    ctx: &mut Context,
    shapes: &ElementShapes,
    data: &ModeData,
    accumulated: &mut Accumulated,
    e: usize,
) -> Calc<()> {
    let energy_weights = &data.energy_weights;
    ctx.stage = ChargeStage::Energy;
    let endpoint_w = poly::endpoint(ctx, &shapes.w)?;
    let endpoint_v = poly::endpoint(ctx, &shapes.v)?;
    let endpoint_b = poly::endpoint(ctx, &shapes.b)?;
    let wflux = poly::promote(ctx, &endpoint_w)?;
    let vflux = poly::promote(ctx, &endpoint_v)?;
    let bflux = poly::promote(ctx, &endpoint_b)?;
    let en_w = poly::square(ctx, &wflux, e)?;
    let en_v = poly::square(ctx, &vflux, e)?;
    let en_b = poly::square(ctx, &bflux, e)?;
    let ew: Nat = ctx.mul_nat(&en_w, &energy_weights[0])?;
    let ev: Nat = ctx.mul_nat(&en_v, &energy_weights[1])?;
    let eb: Nat = ctx.mul_nat(&en_b, &energy_weights[2])?;
    add_positive(ctx, &mut accumulated.energy, &ew)?;
    add_positive(ctx, &mut accumulated.energy, &ev)?;
    add_positive(ctx, &mut accumulated.energy, &eb)?;
    Ok(())
}

fn evaluate_modes(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
) -> Calc<Accumulated> {
    let mut accumulated = Accumulated {
        momentum: Nat::ZERO,
        kinematic: Nat::ZERO,
        energy: Nat::ZERO,
    };
    let mut mode = 0;
    while mode < 3 {
        evaluate_mode(ctx, packet, dual, chart, &mut accumulated, mode)?;
        mode += 1;
    }
    Ok(accumulated)
}

/// Returns exact rational I,K and endpoint reference energy from actual words.
/// All original words are borrowed and unchanged on every refusal.
pub fn evaluate_cell(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
) -> Result<ExactCellCharge, ChargeRefusal> {
    let mut ctx = Context::new();
    let (fractional, _) = admission(&mut ctx, packet, dual)?;
    ctx.stage = ChargeStage::Factors;
    let chart = chart(&mut ctx, packet, fractional)?;
    let accumulated = evaluate_modes(&mut ctx, packet, dual, &chart)?;
    ctx.stage = ChargeStage::Combine;
    let total_i: Nat = ctx.mul_nat(&accumulated.momentum, &chart.parameters[6].magnitude)?;
    let c2: Nat = ctx.mul_nat(&chart.common, &chart.common)?;
    let a2: Nat = ctx.mul_nat(&chart.physical, &chart.physical)?;
    let i_den: Nat = ctx.mul_nat(&c2, &a2)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.norm)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.weight_denominator)?;
    let i_den: Nat = ctx.mul_nat(&i_den, &chart.p)?;
    let one = ctx.natural::<160>(1)?;
    let p4 = ctx.shift(&one, 4 * fractional as usize)?;
    let k_den: Nat = ctx.mul_nat(&c2, &chart.parameters[6].magnitude)?;
    let k_den: Nat = ctx.mul_nat(&k_den, &p4)?;
    let k_den = ctx.word_nat(&k_den, 540)?;
    let e_den: Nat = ctx.mul_nat(&c2, &chart.norm)?;
    let e_den: Nat = ctx.mul_nat(&e_den, &chart.energy_denominator)?;
    let momentum = ctx.positive_ratio(total_i, i_den)?;
    let kinematic = ctx.positive_ratio(accumulated.kinematic, k_den)?;
    let endpoint_energy = ctx.positive_ratio(accumulated.energy, e_den)?;
    Ok(ExactCellCharge {
        momentum,
        kinematic,
        endpoint_energy,
        statistics: ctx.stats,
    })
}

pub mod mixed;
pub mod rate;

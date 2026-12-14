//! The depth polynomials of one block (mode `m`, phase `p`) at the scale of
//! the chart: the time curves of the height and the loads, the depth totals,
//! and per element the slope `V`, its forward primitive `W`, the tail
//! `int_s^1 W`, the dual `zeta` with its tail, `B` and `zeta_B`, as the
//! charge kernel (kernel.rs, private there) builds them; and the same slope
//! shapes of the declared load `Lambda`, read by `poly::field` from a carrier
//! packet whose poloidal words are the declared words.
use crate::free_surface::response::WAVES;
use crate::free_surface::response::piecewise_flow::charge::DualNodeWords;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Context, Small, decoded,
};
use crate::free_surface::response::piecewise_flow::charge::polynomial::{self as poly, Raw};
use crate::free_surface::response::piecewise_flow::{
    DepthDescriptorV1, PiecewiseCellWordsV1, T9_ELEMENTS,
};

/// Where a polynomial is read: mode, phase, element, the finest scale, and
/// whether the declared slope is read (every mode of the declared charge).
#[derive(Clone, Copy)]
pub(super) struct Position {
    pub(super) mode: usize,
    pub(super) phase: usize,
    pub(super) element: usize,
    pub(super) fractional: u32,
    pub(super) declared: bool,
}

/// A primal slope `V` on one element with `W = int_0^s V` and the tail
/// `int_s^1 W`: Lean `b.V i`, `forwardPieces` and `tailPieces` of it.
pub(super) struct Slope {
    pub(super) value: Raw,
    pub(super) forward: Raw,
    pub(super) tail: Raw,
}

/// The tops below an element of `W` and of `int_0^s W`.
pub(super) struct Prefix {
    forward: [Small; 3],
    integral: [Small; 3],
}

/// The prefixes of one pass: the state's slope, the declared slope and the
/// primitive of the dual.
pub(super) struct Prefixes {
    state: Prefix,
    declared: Prefix,
    zeta: [Small; 3],
}

fn prefix_zero() -> Prefix {
    Prefix {
        forward: poly::row_zero(),
        integral: poly::row_zero(),
    }
}

pub(super) fn prefixes_zero() -> Prefixes {
    Prefixes {
        state: prefix_zero(),
        declared: prefix_zero(),
        zeta: poly::row_zero(),
    }
}

/// The depth totals of one block: `W(1)`, `int_0^1 W`, `int_0^1 zeta` and
/// `int_0^1 W_Lambda`.
pub(super) struct Totals {
    pub(super) w_top: [Small; 3],
    integral_w: [Small; 3],
    integral_zeta: [Small; 3],
    integral_declared: [Small; 3],
}

/// `V` of the poloidal words of `words` at `at`, `W = int_0^s V` and
/// `int_0^s W`, advancing `prefix`.
fn primitives(
    ctx: &mut Context,
    words: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    at: Position,
    prefix: &mut Prefix,
) -> Calc<[Raw; 3]> {
    let e = at.element;
    let selected = poly::selection(at.mode, at.phase, e, false, false);
    let value = poly::field(ctx, words, dual, selected, at.fractional)?;
    let forward = poly::primitive(ctx, &value, e, &prefix.forward)?;
    prefix.forward = poly::top(ctx, &forward)?;
    let integral = poly::primitive(ctx, &forward, e, &prefix.integral)?;
    prefix.integral = poly::top(ctx, &integral)?;
    Ok([value, forward, integral])
}

/// The slope of `words` at `at`, advancing `prefix`; the tail reads
/// `total`, the integral of `W` over the depth.
fn slope(
    ctx: &mut Context,
    words: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    at: Position,
    prefix: &mut Prefix,
    total: &[Small; 3],
) -> Calc<Slope> {
    let [value, forward, integral] = primitives(ctx, words, dual, at, prefix)?;
    let tail = poly::tail(ctx, &integral, total)?;
    Ok(Slope {
        value,
        forward,
        tail,
    })
}

/// `int_0^s zeta` at `at`, advancing `prefix`; returns `zeta` and the
/// primitive.
fn correction(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    at: Position,
    prefix: &mut [Small; 3],
) -> Calc<[Raw; 2]> {
    let e = at.element;
    let selected = poly::selection(at.mode, at.phase, e, false, true);
    let zeta = poly::field(ctx, packet, dual, selected, at.fractional)?;
    let integral = poly::primitive(ctx, &zeta, e, prefix)?;
    *prefix = poly::top(ctx, &integral)?;
    Ok([zeta, integral])
}

fn total_element(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    at: Position,
    prefixes: &mut Prefixes,
) -> Calc<()> {
    primitives(ctx, packet, dual, at, &mut prefixes.state)?;
    correction(ctx, packet, dual, at, &mut prefixes.zeta)?;
    if at.declared {
        primitives(ctx, carrier, dual, at, &mut prefixes.declared)?;
    }
    Ok(())
}

fn total_elements(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    at: Position,
    prefixes: &mut Prefixes,
) -> Calc<()> {
    let mut here = at;
    let mut e = 0;
    while e < T9_ELEMENTS {
        here.element = e;
        total_element(ctx, packet, dual, carrier, here, prefixes)?;
        e += 1;
    }
    Ok(())
}

/// The depth totals of the block at `at` (its element is not read).
pub(super) fn totals(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    at: Position,
) -> Calc<Totals> {
    let mut prefixes = prefixes_zero();
    total_elements(ctx, packet, dual, carrier, at, &mut prefixes)?;
    Ok(Totals {
        w_top: prefixes.state.forward,
        integral_w: prefixes.state.integral,
        integral_zeta: prefixes.zeta,
        integral_declared: prefixes.declared.integral,
    })
}

/// The shapes of one element: the state's slope, `zeta` and its tail, `B`,
/// `zeta_B`, and the declared slope if the mode declares a load.
pub(super) struct ElementShapes {
    pub(super) v: Slope,
    pub(super) zeta: Raw,
    pub(super) tail_z: Raw,
    pub(super) b: Raw,
    pub(super) zb: Raw,
    pub(super) declared: Option<Slope>,
}

/// The shapes of the element at `at`, bed to top, advancing `prefixes`.
pub(super) fn element(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    carrier: &PiecewiseCellWordsV1,
    at: Position,
    prefixes: &mut Prefixes,
    totals: &Totals,
) -> Calc<ElementShapes> {
    let e = at.element;
    let v = slope(
        ctx,
        packet,
        dual,
        at,
        &mut prefixes.state,
        &totals.integral_w,
    )?;
    let [zeta, integral] = correction(ctx, packet, dual, at, &mut prefixes.zeta)?;
    let tail_z = poly::tail(ctx, &integral, &totals.integral_zeta)?;
    let selected = poly::selection(at.mode, at.phase, e, true, false);
    let b = poly::field(ctx, packet, dual, selected, at.fractional)?;
    let selected = poly::selection(at.mode, at.phase, e, true, true);
    let zb = poly::field(ctx, packet, dual, selected, at.fractional)?;
    let declared = if at.declared {
        let total = &totals.integral_declared;
        Some(slope(
            ctx,
            carrier,
            dual,
            at,
            &mut prefixes.declared,
            total,
        )?)
    } else {
        None
    };
    Ok(ElementShapes {
        v,
        zeta,
        tail_z,
        b,
        zb,
        declared,
    })
}

/// The time curves of the height and of the normal, longitudinal and
/// transverse loads of one block, on the polynomial scale.
pub(super) struct Surface {
    pub(super) eta: [Small; 3],
    pub(super) normal: [Small; 3],
    pub(super) longitudinal: [Small; 3],
    pub(super) transverse: [Small; 3],
}

fn shape_scale(ctx: &mut Context, values: [Small; 3]) -> Calc<[Small; 3]> {
    let mut out = values;
    let mut t = 0;
    while t < 3 {
        let x = ctx.scale(&out[t], poly::SHAPE_ODD)?;
        out[t] = Small::signed(ctx.shift(&x.magnitude, poly::SHAPE_SHIFT)?, x.negative);
        t += 1;
    }
    Ok(out)
}

/// The affine endpoint load of `component` and `phase`, Lean
/// `affinePowers`.
fn load(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    at: Position,
    phase: usize,
    component: usize,
) -> Calc<[Small; 3]> {
    let a = decoded(
        ctx,
        packet.endpoint_load[0][at.mode][component][phase],
        at.fractional,
    )?;
    let b = decoded(
        ctx,
        packet.endpoint_load[1][at.mode][component][phase],
        at.fractional,
    )?;
    let mut out = poly::row_zero();
    out[0] = ctx.scale(&a, 2)?;
    out[1] = ctx.subtract(&b, &a)?;
    out[1] = ctx.scale(&out[1], 2)?;
    shape_scale(ctx, out)
}

fn vector_terms(
    ctx: &mut Context,
    x: &[Small; 3],
    y: &[Small; 3],
    weights: [i64; 2],
    negate: bool,
) -> Calc<[Small; 3]> {
    let mut out = poly::row_zero();
    let mut t = 0;
    while t < 3 {
        let a = ctx.signed_scale(&x[t], weights[0])?;
        let b = ctx.signed_scale(&y[t], weights[1])?;
        out[t] = ctx.add(&a, &b)?;
        if negate {
            out[t] = out[t].negate();
        }
        t += 1;
    }
    Ok(out)
}

/// Lean `CellData.longitudinal` (`transverse = false`, the other phase's
/// shear, `-` on phase 0) or `CellData.transverseLoad` (this phase's), times
/// `q^2 h / k0` and `1 / k0` respectively, as kernel.rs `vector_load`.
fn vector_load(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    at: Position,
    transverse: bool,
) -> Calc<[Small; 3]> {
    let phase = if transverse { at.phase } else { 1 - at.phase };
    let x = load(ctx, packet, at, phase, 1)?;
    let y = load(ctx, packet, at, phase, 2)?;
    let nx = i64::from(WAVES[at.mode][0]);
    let ny = i64::from(WAVES[at.mode][1]);
    let weights = if transverse { [-ny, nx] } else { [nx, ny] };
    vector_terms(ctx, &x, &y, weights, !transverse && at.phase == 0)
}

/// The surface curves of the block at `at`.
pub(super) fn surface(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    at: Position,
) -> Calc<Surface> {
    let heights = [
        packet.source[at.mode].height[at.phase],
        packet.stages[0][at.mode].height[at.phase],
        packet.stages[1][at.mode].height[at.phase],
    ];
    Ok(Surface {
        eta: poly::temporal(ctx, heights, at.fractional)?,
        normal: load(ctx, packet, at, at.phase, 0)?,
        longitudinal: vector_load(ctx, packet, at, false)?,
        transverse: vector_load(ctx, packet, at, true)?,
    })
}

/// A time curve as a polynomial constant in depth.
pub(super) fn constant(values: &[Small; 3]) -> Raw {
    let mut out = poly::raw_zero();
    let mut t = 0;
    while t < 3 {
        out[t][0] = values[t].clone();
        t += 1;
    }
    out
}

/// `values (1 - r)` on element `e`, `r` the native depth: Lean
/// `tailPieces (constants 1)` times the curve.
pub(super) fn times_one_minus_r(
    ctx: &mut Context,
    values: &[Small; 3],
    element: usize,
) -> Calc<Raw> {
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

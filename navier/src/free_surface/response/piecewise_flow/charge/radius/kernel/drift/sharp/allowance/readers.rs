//! Exact reader moments of the decoded reference of one cell, Lean
//! `ReadersBelow` (`DriftAllowanceRows`) at equality.
//!
//! Let `c` be the cell data of the packet (Lean `OriginalWords.cellData`), `a`
//! its start, `D = c.duration`, `b = c.block m p` for mode `m` and phase `p`,
//! `theta = (t - a) / D`, so `form c hc m a t = powerValue (coefficient c hc m)
//! theta`. Then (`velocity_form`, `curvature_apply`, `V_canonical`,
//! `height_form`) the readers of phase `p` at `t` are `curvature = powerValue
//! b.c theta` with `b.c i = denote (derivativePieces (b.V i))`, `formSlopes =
//! powerValue (denote b.V) theta`, `topSlope = sum_i theta^i trace (b.c i)`,
//! `topValue = sum_i theta^i trace (denote (b.V i))` and `formPhysicalHeight =
//! scalarCurve (scalarPowers b.eta) theta`; `upperCurvature s0` is
//! `curvature` times the indicator of `[s0, 1]`. With `dt = D dtheta` on
//! `[a, a + D]` and `int_0^1 theta^(i + j) = 1 / (i + j + 1)`, the moments
//! are, exactly,
//!
//! ```text
//! slope      M_a   = int_a^(a+D) ||topSlope (form c hc m a t)||^2 dt
//!                  = D sum_p sum_{i,j} trace (b.c i) trace (b.c j) / (i + j + 1)
//! value      M_z   = int_a^(a+D) ||topValue (form c hc m a t)||^2 dt
//!                  = D sum_p sum_{i,j} trace (denote (b.V i)) trace (denote (b.V j))
//!                    / (i + j + 1)
//! upper      M_t   = int_a^(a+D) ||upperCurvature s0 (form c hc m a t)||^2 dt
//!                  = D sum_p sum_{i,j} int_s0^1 b.c i * b.c j / (i + j + 1)
//! curvature  M_N   = int_a^(a+D) ||curvature (form c hc m a t)||^2 dt
//!                  = D sum_p timeProductMoment (derivativePieces b.V) (derivativePieces b.V)
//! slopes     M_S   = int_a^(a+D) ||formSlopes (form c hc m a t)||^2 dt
//!                  = D sum_p timeProductMoment b.V b.V
//! height     M_eta = int_a^(a+D) ||formPhysicalHeight (form c hc m a t)||^2 dt
//!                  = D sum_p scalarTimeMoment (scalarPowers b.eta)
//! ```
//!
//! In the words: `b.V` is the slope `V = phi'` of the decoded poloidal words
//! (`0` at the bed), interpolated in `theta` through the nodes `0, 1/3, 1`, in
//! native depth `s`; `V'` is the curvature, `V(1)` the top slope and
//! `int_0^1 V` the top value. The phases are summed as the Lean `PhasePair`
//! and `PhaseVector` norms sum them, and the depth measure is the unit
//! measure on `[0, 1]`. Each moment is an exact rational of the words: the
//! charge polynomials rebuild every element at the scale
//! `Lambda = 2 SHAPE_ODD 2^(SHAPE_SHIFT + F)`, `F` the finest fractional bit
//! of the words read; `square` returns `norm_denominator Lambda^2` times an
//! element's space-time integral and `time_square` returns `540 Lambda^2`
//! times a time integral. The split level `s0` is a mesh node, so `M_t` sums
//! whole elements.
use super::{DriftAllowanceRefusal, DriftReaderMoments};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Context, Large, Nat, Small, parts, visit,
};
use crate::free_surface::response::piecewise_flow::charge::polynomial::{self as poly, Raw};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::Ratio;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::SHARP_MODES;
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS, ChargeRefusal, DualNodeWords,
    ExactChargeRatio,
};
use crate::free_surface::response::piecewise_flow::{
    DepthDescriptorV1, PiecewiseCellWordsV1, PiecewiseModeWords, T9_DOF, T9_ELEMENTS,
};

/// The moments of one mode as exact quotients, in the order of
/// `DriftReaderMoments`.
pub(super) struct Moments {
    pub(super) slope: Ratio,
    pub(super) value: Ratio,
    pub(super) upper: Ratio,
    pub(super) curvature: Ratio,
    pub(super) slopes: Ratio,
    pub(super) height: Ratio,
}

/// The node `j` of the depth mesh with `NODES_Q32[j] = s0 2^32`, if the exact
/// value `s0` of `word` is a node.
pub(in super::super) fn level_node(word: u64) -> Option<usize> {
    let Ok((mantissa, power, negative)) = parts(word) else {
        return None;
    };
    if mantissa == 0 {
        return Some(0);
    }
    if negative {
        return None;
    }
    // The mantissa is odd: s0 2^32 is an integer only for power >= -32, and
    // above 2^32 for power > 0.
    if power < -32 {
        return None;
    }
    if power > 0 {
        return None;
    }
    let scaled = u128::from(mantissa) << (power + 32) as u32;
    let mut found = None;
    let mut j = 0;
    while j <= T9_ELEMENTS {
        if scaled == u128::from(DepthDescriptorV1::NODES_Q32[j]) {
            found = Some(j);
        }
        j += 1;
    }
    found
}

/// The state words at node `node` of the cell: the source, then the stages.
fn state(packet: &PiecewiseCellWordsV1, node: usize, mode: usize) -> &PiecewiseModeWords {
    if node == 0 {
        &packet.source[mode]
    } else {
        &packet.stages[node - 1][mode]
    }
}

fn visit_poloidal(words: &PiecewiseModeWords, fractional: &mut u32, integer: &mut u32) -> Calc<()> {
    let mut coordinate = 0;
    while coordinate < T9_DOF {
        visit(words.poloidal[coordinate][0], fractional, integer)?;
        visit(words.poloidal[coordinate][1], fractional, integer)?;
        coordinate += 1;
    }
    Ok(())
}

fn visit_state(words: &PiecewiseModeWords, fractional: &mut u32, integer: &mut u32) -> Calc<()> {
    visit_poloidal(words, fractional, integer)?;
    visit(words.height[0], fractional, integer)?;
    visit(words.height[1], fractional, integer)
}

fn visit_mode(
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut node = 0;
    while node < 3 {
        visit_state(state(packet, node, mode), fractional, integer)?;
        node += 1;
    }
    Ok(())
}

fn visit_modes(packet: &PiecewiseCellWordsV1, fractional: &mut u32, integer: &mut u32) -> Calc<()> {
    let mut position = 0;
    while position < 2 {
        visit_mode(packet, SHARP_MODES[position], fractional, integer)?;
        position += 1;
    }
    Ok(())
}

/// The finest fractional bit `F` of the poloidal and height words of the
/// along-wind modes, within the charge kernel's input capacity.
fn common_scale(packet: &PiecewiseCellWordsV1) -> Calc<u32> {
    let mut fractional = 0;
    let mut integer = 0;
    visit_modes(packet, &mut fractional, &mut integer)?;
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(ChargeRefusal::InputCapacity);
    }
    Ok(fractional)
}

/// One phase of one mode: the mode, the phase, the node of the split level
/// and the common scale.
#[derive(Clone, Copy)]
struct Block {
    mode: usize,
    phase: usize,
    node: usize,
    fractional: u32,
}

/// Space-time squares on the scale `norm_denominator Lambda^2`.
struct Sums {
    curvature: Large,
    upper: Large,
    slopes: Large,
}

fn accumulate(ctx: &mut Context, sum: &Large, value: Nat) -> Calc<Large> {
    ctx.add(sum, &Large::signed(value, false))
}

fn square_of(ctx: &mut Context, value: &Raw, element: usize) -> Calc<Nat> {
    let flux = poly::promote(ctx, value)?;
    poly::square(ctx, &flux, element)
}

/// Element `e`: adds the squares of `V'` and `V`, the former to `upper` above
/// the split node, carries `int_0^s V` in `value` to the element's top, and
/// returns `V` at its top.
fn element(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    block: Block,
    e: usize,
    sums: &mut Sums,
    value: &mut [Small; 3],
) -> Calc<[Small; 3]> {
    let selected = poly::selection(block.mode, block.phase, e, false, false);
    let v = poly::field(
        ctx,
        packet,
        &DualNodeWords::ZERO,
        selected,
        block.fractional,
    )?;
    let c = poly::derivative(ctx, &v, e)?;
    let slopes = square_of(ctx, &v, e)?;
    let curvature = square_of(ctx, &c, e)?;
    sums.slopes = accumulate(ctx, &sums.slopes, slopes)?;
    if e >= block.node {
        sums.upper = accumulate(ctx, &sums.upper, curvature.clone())?;
    }
    sums.curvature = accumulate(ctx, &sums.curvature, curvature)?;
    let w = poly::primitive(ctx, &v, e, value)?;
    *value = poly::top(ctx, &w)?;
    poly::top(ctx, &v)
}

/// Every element of one phase, bed to top: the time curves of the top slope
/// `V(1)` and the top value `int_0^1 V`.
fn elements(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    block: Block,
    sums: &mut Sums,
) -> Calc<[[Small; 3]; 2]> {
    let mut value = poly::row_zero();
    let mut slope = poly::row_zero();
    let mut e = 0;
    while e < T9_ELEMENTS {
        slope = element(ctx, packet, block, e, sums, &mut value)?;
        e += 1;
    }
    Ok([slope, value])
}

/// Time squares on the scale `540 Lambda^2`.
struct Tops {
    slope: Large,
    value: Large,
    height: Large,
}

fn phase(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    block: Block,
    sums: &mut Sums,
    tops: &mut Tops,
) -> Calc<()> {
    let [slope, value] = elements(ctx, packet, block, sums)?;
    let words = [
        packet.source[block.mode].height[block.phase],
        packet.stages[0][block.mode].height[block.phase],
        packet.stages[1][block.mode].height[block.phase],
    ];
    let eta = poly::temporal(ctx, words, block.fractional)?;
    let slope = poly::time_square(ctx, &slope)?;
    let value = poly::time_square(ctx, &value)?;
    let height = poly::time_square(ctx, &eta)?;
    tops.slope = accumulate(ctx, &tops.slope, slope)?;
    tops.value = accumulate(ctx, &tops.value, value)?;
    tops.height = accumulate(ctx, &tops.height, height)?;
    Ok(())
}

/// The denominators of the two scales, the duration's included.
struct Scales {
    duration: Ratio,
    space: Nat,
    time: Nat,
}

fn scales(ctx: &mut Context, duration: Ratio, fractional: u32) -> Calc<Scales> {
    let shape = ctx.natural::<160>(poly::SHAPE_ODD)?;
    let shape: Nat = ctx.mul_nat(&shape, &shape)?;
    let lambda = ctx.shift(&shape, 2 * poly::SHAPE_SHIFT + 2 + 2 * fractional as usize)?;
    let norm = poly::norm_denominator(ctx)?;
    let space: Nat = ctx.mul_nat(&norm, &lambda)?;
    let space: Nat = ctx.mul_nat(&space, &duration.denominator)?;
    let time = ctx.word_nat(&lambda, 540)?;
    let time: Nat = ctx.mul_nat(&time, &duration.denominator)?;
    Ok(Scales {
        duration,
        space,
        time,
    })
}

/// `D sum / scale`.
fn moment(ctx: &mut Context, sum: Large, scale: &Nat, duration: &Ratio) -> Calc<Ratio> {
    let numerator = ctx.mul_nat(&sum.magnitude, &duration.numerator)?;
    Ok(Ratio {
        numerator,
        denominator: scale.clone(),
    })
}

/// The six moments of the mode at position `position` of `SHARP_MODES`,
/// with `M_t` above the mesh node `node`.
fn mode_moments(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    position: usize,
    node: usize,
    fractional: u32,
    scales: &Scales,
) -> Calc<Moments> {
    let mut sums = Sums {
        curvature: Large::ZERO,
        upper: Large::ZERO,
        slopes: Large::ZERO,
    };
    let mut tops = Tops {
        slope: Large::ZERO,
        value: Large::ZERO,
        height: Large::ZERO,
    };
    let mut block = Block {
        mode: SHARP_MODES[position],
        phase: 0,
        node,
        fractional,
    };
    phase(ctx, packet, block, &mut sums, &mut tops)?;
    block.phase = 1;
    phase(ctx, packet, block, &mut sums, &mut tops)?;
    let d = &scales.duration;
    Ok(Moments {
        slope: moment(ctx, tops.slope, &scales.time, d)?,
        value: moment(ctx, tops.value, &scales.time, d)?,
        upper: moment(ctx, sums.upper, &scales.space, d)?,
        curvature: moment(ctx, sums.curvature, &scales.space, d)?,
        slopes: moment(ctx, sums.slopes, &scales.space, d)?,
        height: moment(ctx, tops.height, &scales.time, d)?,
    })
}

/// The moments of both along-wind modes over the packet's cell of duration
/// `duration`, `M_t` of mode `SHARP_MODES[i]` above the node `nodes[i]`.
pub(super) fn moments(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    duration: Ratio,
    nodes: [usize; 2],
) -> Calc<[Moments; 2]> {
    let fractional = common_scale(packet)?;
    let scales = scales(ctx, duration, fractional)?;
    let first = mode_moments(ctx, packet, 0, nodes[0], fractional, &scales)?;
    let second = mode_moments(ctx, packet, 1, nodes[1], fractional, &scales)?;
    Ok([first, second])
}

/// The sealed form of one mode's moments.
pub(super) fn sealed(ctx: &mut Context, moments: &Moments) -> Calc<DriftReaderMoments> {
    Ok(DriftReaderMoments {
        slope: exact(ctx, &moments.slope)?,
        value: exact(ctx, &moments.value)?,
        upper: exact(ctx, &moments.upper)?,
        curvature: exact(ctx, &moments.curvature)?,
        slopes: exact(ctx, &moments.slopes)?,
        height: exact(ctx, &moments.height)?,
    })
}

fn exact(ctx: &mut Context, value: &Ratio) -> Calc<ExactChargeRatio> {
    ctx.positive_ratio(value.numerator.clone(), value.denominator.clone())
}

/// Maps a reader refusal to the allowance's.
pub(super) fn refused(refusal: ChargeRefusal) -> DriftAllowanceRefusal {
    DriftAllowanceRefusal::Reference(refusal)
}

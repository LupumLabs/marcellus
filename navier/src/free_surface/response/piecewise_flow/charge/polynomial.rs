use super::arithmetic::*;
use super::*;

pub(super) type Raw = [[Small; 10]; 3];
pub(super) type Flux = [[Large; 10]; 3];
pub(super) const SPACE_SCALE: u64 = 6_126_120;
pub(super) const ODD_SCALE: u64 = 218_243_025;
pub(super) const SHAPE_ODD: u64 = 2520 * 2520 * 93;
pub(super) const SHAPE_SHIFT: usize = 91;
pub(super) const SPACE: [[u64; 10]; 10] = [
    [
        6126120, 3063060, 2042040, 1531530, 1225224, 1021020, 875160, 765765, 680680, 612612,
    ],
    [
        0, 3063060, 3063060, 2756754, 2450448, 2187900, 1969110, 1786785, 1633632, 1503684,
    ],
    [
        0, 0, 1021020, 1531530, 1750320, 1823250, 1823250, 1786785, 1732640, 1670760,
    ],
    [
        0, 0, 0, 306306, 612612, 850850, 1021020, 1137045, 1212848, 1259496,
    ],
    [0, 0, 0, 0, 87516, 218790, 358020, 487305, 599760, 694008],
    [0, 0, 0, 0, 0, 24310, 72930, 137445, 209440, 282744],
    [0, 0, 0, 0, 0, 0, 6630, 23205, 49504, 83538],
    [0, 0, 0, 0, 0, 0, 0, 1785, 7140, 17010],
    [0, 0, 0, 0, 0, 0, 0, 0, 476, 2142],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 126],
];
pub(super) const TIME: [[u64; 3]; 3] = [[6, 3, 2], [0, 3, 3], [0, 0, 1]];
const TEMPORAL: [[i64; 3]; 3] = [[2, -8, 6], [0, 9, -9], [0, -1, 3]];
const BUBBLES: [[i64; 9]; 7] = [
    [0, -1, 1, 0, 0, 0, 0, 0, 0],
    [0, 1, -3, 2, 0, 0, 0, 0, 0],
    [0, -1, 6, -10, 5, 0, 0, 0, 0],
    [0, 1, -10, 30, -35, 14, 0, 0, 0],
    [0, -1, 15, -70, 140, -126, 42, 0, 0],
    [0, 1, -21, 140, -420, 630, -462, 132, 0],
    [0, -1, 28, -252, 1050, -2310, 2772, -1716, 429],
];

pub(super) fn raw_zero() -> Raw {
    [const { [const { Small::ZERO }; 10] }; 3]
}
pub(super) fn flux_zero() -> Flux {
    [const { [const { Large::ZERO }; 10] }; 3]
}
pub(super) fn row_zero() -> [Small; 3] {
    [const { Small::ZERO }; 3]
}
pub(super) fn width(e: usize) -> u64 {
    DepthDescriptorV1::NODES_Q32[e + 1] - DepthDescriptorV1::NODES_Q32[e]
}

pub(super) fn temporal(ctx: &mut Context, words: [u64; 3], fractional: u32) -> Calc<[Small; 3]> {
    let out = temporal_nodes(ctx, words, fractional)?;
    temporal_scale(ctx, out)
}

fn temporal_nodes(ctx: &mut Context, words: [u64; 3], fractional: u32) -> Calc<[Small; 3]> {
    let mut out = row_zero();
    let mut node = 0;
    while node < 3 {
        temporal_node(ctx, &mut out, words[node], node, fractional)?;
        node += 1;
    }
    Ok(out)
}

fn temporal_scale(ctx: &mut Context, mut out: [Small; 3]) -> Calc<[Small; 3]> {
    let mut t = 0;
    while t < 3 {
        let value = ctx.scale(&out[t], SHAPE_ODD)?;
        out[t] = Small::signed(ctx.shift(&value.magnitude, SHAPE_SHIFT)?, value.negative);
        t += 1;
    }
    Ok(out)
}

fn temporal_node(
    ctx: &mut Context,
    out: &mut [Small; 3],
    word: u64,
    node: usize,
    fractional: u32,
) -> Calc<()> {
    let value = decoded(ctx, word, fractional)?;
    temporal_terms(ctx, out, &value, node)
}

fn temporal_terms(ctx: &mut Context, out: &mut [Small; 3], value: &Small, node: usize) -> Calc<()> {
    let mut t = 0;
    while t < 3 {
        let term = ctx.signed_scale(value, TEMPORAL[node][t])?;
        out[t] = ctx.add(&out[t], &term)?;
        t += 1;
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct FieldSelection {
    mode: usize,
    phase: usize,
    element: usize,
    transverse: bool,
    correction: bool,
}

pub(super) fn selection(
    mode: usize,
    phase: usize,
    element: usize,
    transverse: bool,
    correction: bool,
) -> FieldSelection {
    FieldSelection {
        mode,
        phase,
        element,
        transverse,
        correction,
    }
}

fn field_word(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    node: usize,
    coordinate: usize,
    selected: FieldSelection,
) -> u64 {
    let FieldSelection {
        mode,
        phase,
        transverse,
        correction,
        ..
    } = selected;
    if correction {
        if transverse {
            dual.values[node][mode].transverse[coordinate][phase]
        } else {
            dual.values[node][mode].poloidal[coordinate][phase]
        }
    } else {
        let value = if node == 0 {
            &packet.source[mode]
        } else {
            &packet.stages[node - 1][mode]
        };
        if transverse {
            value.transverse[coordinate][phase]
        } else {
            value.poloidal[coordinate][phase]
        }
    }
}

pub(super) fn field(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    selected: FieldSelection,
    fractional: u32,
) -> Calc<Raw> {
    let correction = selected.correction;
    let mut out = raw_zero();
    field_sides(ctx, &mut out, packet, dual, selected, fractional)?;
    let bubbles = if correction { 7 } else { 5 };
    let mut j = 0;
    while j < bubbles {
        field_bubble(ctx, &mut out, packet, dual, selected, fractional, j)?;
        j += 1;
    }
    Ok(out)
}

fn field_sides(
    ctx: &mut Context,
    out: &mut Raw,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    selected: FieldSelection,
    fractional: u32,
) -> Calc<()> {
    let mut side = 0;
    while side < 2 {
        field_side(ctx, out, packet, dual, selected, fractional, side)?;
        side += 1;
    }
    Ok(())
}

fn field_side(
    ctx: &mut Context,
    out: &mut Raw,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    selected: FieldSelection,
    fractional: u32,
    side: usize,
) -> Calc<()> {
    let physical_node = selected.element + side;
    let active = if selected.correction {
        physical_node < 9
    } else {
        physical_node != 0
    };
    if active {
        let coordinate = if selected.correction {
            physical_node
        } else {
            physical_node - 1
        };
        let words = [
            field_word(packet, dual, 0, coordinate, selected),
            field_word(packet, dual, 1, coordinate, selected),
            field_word(packet, dual, 2, coordinate, selected),
        ];
        let values = temporal(ctx, words, fractional)?;
        let mut t = 0;
        while t < 3 {
            if side == 0 {
                out[t][0] = ctx.add(&out[t][0], &values[t])?;
                out[t][1] = ctx.subtract(&out[t][1], &values[t])?;
            } else {
                out[t][1] = ctx.add(&out[t][1], &values[t])?;
            }
            t += 1;
        }
    }
    Ok(())
}

fn field_bubble(
    ctx: &mut Context,
    out: &mut Raw,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    selected: FieldSelection,
    fractional: u32,
    j: usize,
) -> Calc<()> {
    let bubbles = if selected.correction { 7 } else { 5 };
    let coordinate = 9 + selected.element * bubbles + j;
    let words = [
        field_word(packet, dual, 0, coordinate, selected),
        field_word(packet, dual, 1, coordinate, selected),
        field_word(packet, dual, 2, coordinate, selected),
    ];
    let values = temporal(ctx, words, fractional)?;
    let mut t = 0;
    while t < 3 {
        field_bubble_row(ctx, &mut out[t], &values[t], j)?;
        t += 1;
    }
    Ok(())
}

fn field_bubble_row(ctx: &mut Context, out: &mut [Small; 10], value: &Small, j: usize) -> Calc<()> {
    let mut i = 1;
    while i < 9 {
        let term = ctx.signed_scale(value, BUBBLES[j][i])?;
        out[i] = ctx.add(&out[i], &term)?;
        i += 1;
    }
    Ok(())
}

pub(super) fn primitive(
    ctx: &mut Context,
    value: &Raw,
    element: usize,
    prefix: &[Small; 3],
) -> Calc<Raw> {
    let mut out = raw_zero();
    let mut t = 0;
    while t < 3 {
        primitive_row(ctx, &mut out[t], &value[t], element, &prefix[t])?;
        t += 1;
    }
    Ok(out)
}

fn primitive_row(
    ctx: &mut Context,
    out: &mut [Small; 10],
    value: &[Small; 10],
    element: usize,
    prefix: &Small,
) -> Calc<()> {
    if !value[9].magnitude.is_zero() {
        return Err(ChargeRefusal::ArithmeticInvariant(ctx.stage));
    }
    out[0] = prefix.clone();
    let mut i = 0;
    while i < 9 {
        let divided = ctx.divide_word(&value[i], (1_u64 << 32) * (i as u64 + 1))?;
        out[i + 1] = ctx.scale(&divided, width(element))?;
        i += 1;
    }
    Ok(())
}

pub(super) fn top(ctx: &mut Context, value: &Raw) -> Calc<[Small; 3]> {
    let mut out = row_zero();
    let mut t = 0;
    while t < 3 {
        top_row(ctx, &mut out[t], &value[t])?;
        t += 1;
    }
    Ok(out)
}
fn top_row(ctx: &mut Context, out: &mut Small, value: &[Small; 10]) -> Calc<()> {
    let mut i = 0;
    while i < 10 {
        *out = ctx.add(out, &value[i])?;
        i += 1;
    }
    Ok(())
}
pub(super) fn tail(ctx: &mut Context, primitive: &Raw, total: &[Small; 3]) -> Calc<Raw> {
    let mut out = raw_zero();
    let mut t = 0;
    while t < 3 {
        out[t][0] = ctx.subtract(&total[t], &primitive[t][0])?;
        let mut i = 1;
        while i < 10 {
            out[t][i] = primitive[t][i].negate();
            i += 1;
        }
        t += 1;
    }
    Ok(out)
}
pub(super) fn derivative(ctx: &mut Context, value: &Raw, element: usize) -> Calc<Raw> {
    let mut out = raw_zero();
    let mut t = 0;
    while t < 3 {
        derivative_row(ctx, &mut out[t], &value[t], element)?;
        t += 1;
    }
    Ok(out)
}
fn derivative_row(
    ctx: &mut Context,
    out: &mut [Small; 10],
    value: &[Small; 10],
    element: usize,
) -> Calc<()> {
    let mut i = 1;
    while i < 10 {
        let divided = ctx.divide_word(&value[i], width(element))?;
        out[i - 1] = ctx.scale(&divided, (i as u64) * (1_u64 << 32))?;
        i += 1;
    }
    Ok(())
}
pub(super) fn theta_derivative(ctx: &mut Context, value: &Raw) -> Calc<Raw> {
    let mut out = raw_zero();
    let mut t = 0;
    while t < 2 {
        theta_derivative_row(ctx, &mut out[t], &value[t + 1], (t + 1) as u64)?;
        t += 1;
    }
    Ok(out)
}
fn theta_derivative_row(
    ctx: &mut Context,
    out: &mut [Small; 10],
    value: &[Small; 10],
    multiplier: u64,
) -> Calc<()> {
    let mut i = 0;
    while i < 10 {
        out[i] = ctx.scale(&value[i], multiplier)?;
        i += 1;
    }
    Ok(())
}
pub(super) fn endpoint(ctx: &mut Context, value: &Raw) -> Calc<Raw> {
    let mut out = raw_zero();
    let mut i = 0;
    while i < 10 {
        endpoint_coefficient(ctx, &mut out[0][i], value, i)?;
        i += 1;
    }
    Ok(out)
}
fn endpoint_coefficient(ctx: &mut Context, out: &mut Small, value: &Raw, i: usize) -> Calc<()> {
    let mut t = 0;
    while t < 3 {
        *out = ctx.add(out, &value[t][i])?;
        t += 1;
    }
    Ok(())
}

pub(super) fn add_flux(
    ctx: &mut Context,
    out: &mut Flux,
    value: &Raw,
    multiplier: &Nat,
    negative: bool,
) -> Calc<()> {
    let mut t = 0;
    while t < 3 {
        add_flux_row(ctx, &mut out[t], &value[t], multiplier, negative)?;
        t += 1;
    }
    Ok(())
}
fn add_flux_row(
    ctx: &mut Context,
    out: &mut [Large; 10],
    value: &[Small; 10],
    multiplier: &Nat,
    negative: bool,
) -> Calc<()> {
    let mut i = 0;
    while i < 10 {
        let coefficient = Large::signed(
            ctx.mul_nat(&value[i].magnitude, multiplier)?,
            value[i].negative != negative,
        );
        out[i] = ctx.add(&out[i], &coefficient)?;
        i += 1;
    }
    Ok(())
}
pub(super) fn promote(ctx: &mut Context, value: &Raw) -> Calc<Flux> {
    let mut out = flux_zero();
    let mut t = 0;
    while t < 3 {
        promote_row(ctx, &mut out[t], &value[t])?;
        t += 1;
    }
    Ok(out)
}
fn promote_row(ctx: &mut Context, out: &mut [Large; 10], value: &[Small; 10]) -> Calc<()> {
    let mut i = 0;
    while i < 10 {
        out[i] = ctx.widen(&value[i])?;
        i += 1;
    }
    Ok(())
}

/// Exact diagonal Gram evaluation after two rational basis conversions. The
/// associated mathematical lane proves equality to the full signed moments.
pub(super) fn square(ctx: &mut Context, value: &Flux, element: usize) -> Calc<Nat> {
    if !square_nonzero(value) {
        return Ok(Nat::ZERO);
    }
    let spatial = square_spatial(ctx, value)?;
    let mut sum = Large::ZERO;
    let mut t = 0;
    while t < 3 {
        square_time_row(ctx, &mut sum, &spatial, element, t)?;
        t += 1;
    }
    Ok(sum.magnitude)
}

fn square_nonzero(value: &Flux) -> bool {
    let mut nonzero = false;
    let mut t = 0;
    while t < 3 {
        let mut i = 0;
        while i < 10 {
            let current = square_coefficient_nonzero(&value[t][i]);
            nonzero |= current;
            i += 1;
        }
        t += 1;
    }
    nonzero
}

fn square_coefficient_nonzero(value: &Large) -> bool {
    !value.magnitude.is_zero()
}

fn square_spatial(ctx: &mut Context, value: &Flux) -> Calc<Flux> {
    let mut spatial = flux_zero();
    let mut t = 0;
    while t < 3 {
        spatial_row(ctx, &mut spatial[t], &value[t])?;
        t += 1;
    }
    Ok(spatial)
}

fn spatial_row(ctx: &mut Context, out: &mut [Large; 10], value: &[Large; 10]) -> Calc<()> {
    let mut k = 0;
    while k < 10 {
        spatial_coefficient(ctx, &mut out[k], value, k)?;
        k += 1;
    }
    Ok(())
}

fn spatial_coefficient(
    ctx: &mut Context,
    out: &mut Large,
    value: &[Large; 10],
    k: usize,
) -> Calc<()> {
    let mut i = k;
    while i < 10 {
        let term = ctx.scale(&value[i], SPACE[k][i])?;
        *out = ctx.add(out, &term)?;
        i += 1;
    }
    Ok(())
}

fn square_time_row(
    ctx: &mut Context,
    sum: &mut Large,
    spatial: &Flux,
    element: usize,
    t: usize,
) -> Calc<()> {
    let mut k = 0;
    while k < 10 {
        let coefficient = square_time_coefficient(ctx, spatial, t, k)?;
        let squared: Nat = ctx.mul_nat(&coefficient.magnitude, &coefficient.magnitude)?;
        let factor = width(element) * (ODD_SCALE / (((2 * t + 1) * (2 * k + 1)) as u64));
        let term = Large::signed(ctx.word_nat(&squared, factor)?, false);
        *sum = ctx.add(sum, &term)?;
        k += 1;
    }
    Ok(())
}

fn square_time_coefficient(ctx: &mut Context, spatial: &Flux, t: usize, k: usize) -> Calc<Large> {
    let mut coefficient = Large::ZERO;
    let mut u = t;
    while u < 3 {
        let term = ctx.scale(&spatial[u][k], TIME[t][u])?;
        coefficient = ctx.add(&coefficient, &term)?;
        u += 1;
    }
    Ok(coefficient)
}

pub(super) fn time_square(ctx: &mut Context, value: &[Small; 3]) -> Calc<Nat> {
    let mut sum = Large::ZERO;
    let mut t = 0;
    while t < 3 {
        let coefficient = time_square_coefficient(ctx, value, t)?;
        let squared: Nat = ctx.mul_nat(&coefficient.magnitude, &coefficient.magnitude)?;
        let term = Large::signed(ctx.word_nat(&squared, 15 / (2 * t + 1) as u64)?, false);
        sum = ctx.add(&sum, &term)?;
        t += 1;
    }
    Ok(sum.magnitude)
}

fn time_square_coefficient(ctx: &mut Context, value: &[Small; 3], t: usize) -> Calc<Small> {
    let mut coefficient = Small::ZERO;
    let mut u = t;
    while u < 3 {
        let term = ctx.scale(&value[u], TIME[t][u])?;
        coefficient = ctx.add(&coefficient, &term)?;
        u += 1;
    }
    Ok(coefficient)
}

pub(super) fn norm_denominator(ctx: &mut Context) -> Calc<Nat> {
    let mut result = ctx.natural::<160>(SPACE_SCALE)?;
    result = ctx.word_nat(&result, SPACE_SCALE)?;
    result = ctx.word_nat(&result, 36)?;
    result = ctx.word_nat(&result, ODD_SCALE)?;
    ctx.shift(&result, 32)
}

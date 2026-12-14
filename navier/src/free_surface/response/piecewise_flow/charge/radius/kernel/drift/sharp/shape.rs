//! Moment forms of the shape matrix of the scalar relaxation on the hats
//! `phi_k` of `x_k = k / 5`, `k = 0..=80`, with
//! `D_m(e) = F_m(x_{e+1}) - F_m(x_e)`:
//!
//! ```text
//! B_ii = 0,  B_ji = -B_ij,
//!   j0(i) = (i + 1) D_0(i) - 5 D_1(i)  (int phi_i g on element i; 0 for i = 80)
//!   j1(e) = 5 D_1(e) - e D_0(e)        (int phi_{e+1} g on element e)
//!   20 B_{i,i-1} = 25 D_2(e) + (5 s - 10 e) D_1(e) + (e^2 - s e) D_0(e) + w j0(i),
//!       e = i - 1, s = 0 if e = 0 else 1, w = 1 + s
//!   20 B_ij = w_j (j0(i) + j1(i - 1)),  j <= i - 2,  w_j = 1 if j = 0 else 2
//! ```
//!
//! where `B = (H - H^T) / 2`, `H_ij = int_0^16 g phi_i int_0^x phi_j`,
//! `g = erfc(x / 2)`; the `x^3` moments cancel in `H - H^T`. Each `20 B_ij`
//! is an integer linear form in the moments; its interval takes `lo` on a
//! positive coefficient and `hi` on a negative one, so it holds the form for
//! every moment value in the premises.
use super::super::definite::IntervalWordsV1;
use super::{NODES, Sharp};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{Context, Small, decoded};

/// Premise intervals of `F_m(x_k)`, `m = 0, 1, 2`.
pub(super) type Moments = [[IntervalWordsV1; 3]; NODES];

const ELEMENTS: usize = NODES - 1;

/// Integer coefficients on `F_m(x_{base + n})`, `n, m < 3`.
pub(super) struct Form {
    base: usize,
    coefficients: [[i64; 3]; 3],
}

/// Interval `[lower, upper]` of a form or of a scaled form.
pub(super) struct Bounds {
    pub(super) lower: Small,
    pub(super) upper: Small,
}

/// Adds `c D_m(e)`.
fn difference(form: &mut Form, element: usize, moment: usize, c: i64) {
    form.coefficients[element + 1 - form.base][moment] += c;
    form.coefficients[element - form.base][moment] -= c;
}

/// Adds `w j0(i)`, absent on the last node.
fn left(form: &mut Form, i: usize, w: i64) {
    if i < ELEMENTS {
        difference(form, i, 0, w * (i as i64 + 1));
        difference(form, i, 1, -5 * w);
    }
}

/// Adds `w j1(e)`.
fn right(form: &mut Form, element: usize, w: i64) {
    difference(form, element, 1, 5 * w);
    difference(form, element, 0, -w * element as i64);
}

/// `20 B_{i,i-1}`, `i >= 1`.
pub(super) fn near(i: usize) -> Form {
    let element = i - 1;
    let e = element as i64;
    let s = if element == 0 { 0 } else { 1 };
    let mut form = Form {
        base: element,
        coefficients: [[0; 3]; 3],
    };
    difference(&mut form, element, 2, 25);
    difference(&mut form, element, 1, 5 * s - 10 * e);
    difference(&mut form, element, 0, e * e - s * e);
    left(&mut form, i, 1 + s);
    form
}

/// `j0(i) + j1(i - 1) = int phi_i g`, `i >= 2`.
pub(super) fn far(i: usize) -> Form {
    let mut form = Form {
        base: i - 1,
        coefficients: [[0; 3]; 3],
    };
    left(&mut form, i, 1);
    right(&mut form, i - 1, 1);
    form
}

/// Adds `c F` of one premise interval to the bounds.
fn term(
    ctx: &mut Context,
    interval: &IntervalWordsV1,
    c: i64,
    fractional: u32,
    bounds: &mut Bounds,
) -> Sharp<()> {
    let lower = decoded(ctx, interval.lower, fractional)?;
    let upper = decoded(ctx, interval.upper, fractional)?;
    let (low, high) = if c > 0 {
        (lower, upper)
    } else {
        (upper, lower)
    };
    let low = ctx.signed_scale(&low, c)?;
    let high = ctx.signed_scale(&high, c)?;
    bounds.lower = ctx.add(&bounds.lower, &low)?;
    bounds.upper = ctx.add(&bounds.upper, &high)?;
    Ok(())
}

fn evaluate_node(
    ctx: &mut Context,
    form: &Form,
    offset: usize,
    moments: &Moments,
    fractional: u32,
    bounds: &mut Bounds,
) -> Sharp<()> {
    let mut moment = 0;
    while moment < 3 {
        let c = form.coefficients[offset][moment];
        if c != 0 {
            let interval = &moments[form.base + offset][moment];
            term(ctx, interval, c, fractional, bounds)?;
        }
        moment += 1;
    }
    Ok(())
}

/// The interval of a form over the premise intervals, at `2^-F`.
pub(super) fn evaluate(
    ctx: &mut Context,
    form: &Form,
    moments: &Moments,
    fractional: u32,
) -> Sharp<Bounds> {
    let mut bounds = Bounds {
        lower: Small::ZERO,
        upper: Small::ZERO,
    };
    let mut offset = 0;
    while offset < 3 {
        evaluate_node(ctx, form, offset, moments, fractional, &mut bounds)?;
        offset += 1;
    }
    Ok(bounds)
}

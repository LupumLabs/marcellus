//! Exact denominator clearing and Sylvester tests for the wide witness.

use super::super::grid_witness::{Ratio, Symmetric4, Witness};
use super::limbs::{Int, add, from_i128, mul, neg, positive, sub};

/// Reasons the exact witness replay can reject.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WideWitnessError {
    /// A strict parameter inequality or input bound failed.
    Domain,
    /// An intermediate integer exceeded the fixed arithmetic capacity.
    ArithmeticLimit,
    /// A storage slack failed the strict Sylvester test.
    Storage,
    /// The pencil with the claimed margin subtracted failed the test at `W`.
    PencilAtW,
    /// The pencil with the claimed margin subtracted failed the test at `V = W rho`.
    PencilAtV,
}

const MAX_INPUT: i128 = 1 << 103;

macro_rules! checked {
    ($value:expr) => {
        checked!($value, None)
    };
    ($value:expr, $error:expr) => {
        match $value {
            Some(value) => value,
            None => return $error,
        }
    };
}

fn in_bounds(value: i128, bound: i128) -> bool {
    (value >= -bound) & (value <= bound)
}

fn valid_denominator(den: i128) -> bool {
    (den > 0) & (den <= MAX_INPUT)
}

fn matrix_in_bounds(m: Symmetric4, bound: i128) -> bool {
    in_bounds(m.a00, bound)
        & in_bounds(m.a01, bound)
        & in_bounds(m.a02, bound)
        & in_bounds(m.a03, bound)
        & in_bounds(m.a11, bound)
        & in_bounds(m.a12, bound)
        & in_bounds(m.a13, bound)
        & in_bounds(m.a22, bound)
        & in_bounds(m.a23, bound)
        & in_bounds(m.a33, bound)
}

fn valid_parameters(w: Witness) -> bool {
    let denominators_ok = valid_denominator(w.u_den)
        & valid_denominator(w.skew_den)
        & valid_denominator(w.t.den)
        & valid_denominator(w.w.den)
        & valid_denominator(w.rho.den)
        & valid_denominator(w.margin.den);
    let numerators_ok = matrix_in_bounds(w.u, MAX_INPUT)
        & in_bounds(w.a_num, MAX_INPUT)
        & in_bounds(w.b_num, MAX_INPUT)
        & in_bounds(w.t.num, MAX_INPUT)
        & in_bounds(w.w.num, MAX_INPUT)
        & in_bounds(w.rho.num, MAX_INPUT)
        & in_bounds(w.margin.num, MAX_INPUT);
    if !(denominators_ok & numerators_ok) {
        return false;
    }
    (w.t.num > w.t.den)
        & (3 * w.t.num < 4 * w.t.den)
        & (w.w.num > 0)
        & (w.w.num <= 4 * w.w.den)
        & (w.rho.num > w.rho.den)
        & (5 * w.rho.num < 7 * w.rho.den)
        & (w.margin.num > 0)
        & (w.margin.num <= 4 * w.margin.den)
        & in_bounds(w.a_num, 2 * w.skew_den)
        & in_bounds(w.b_num, 2 * w.skew_den)
        & matrix_in_bounds(w.u, 2 * w.u_den)
}

#[derive(Clone, Copy)]
struct WideSymmetric4 {
    a00: Int,
    a01: Int,
    a02: Int,
    a03: Int,
    a11: Int,
    a12: Int,
    a13: Int,
    a22: Int,
    a23: Int,
    a33: Int,
}

fn storage(u: Symmetric4, scale: i128, diagonal: i128) -> WideSymmetric4 {
    WideSymmetric4 {
        a00: from_i128(scale * u.a00 + diagonal),
        a01: from_i128(scale * u.a01),
        a02: from_i128(scale * u.a02),
        a03: from_i128(scale * u.a03),
        a11: from_i128(scale * u.a11 + diagonal),
        a12: from_i128(scale * u.a12),
        a13: from_i128(scale * u.a13),
        a22: from_i128(scale * u.a22 + diagonal),
        a23: from_i128(scale * u.a23),
        a33: from_i128(scale * u.a33 + diagonal),
    }
}

fn lower_storage(u: Symmetric4, d: i128) -> WideSymmetric4 {
    storage(u, 2, -d)
}

fn upper_storage(u: Symmetric4, d: i128) -> WideSymmetric4 {
    storage(u, -1, 2 * d)
}

#[derive(Clone, Copy)]
struct Frequency {
    num: Int,
    den: Int,
}

fn upper_frequency(w: Ratio, rho: Ratio) -> Option<Frequency> {
    let num = checked!(mul(from_i128(w.num), from_i128(rho.num)));
    let den = checked!(mul(from_i128(w.den), from_i128(rho.den)));
    Some(Frequency { num, den })
}

#[derive(Clone, Copy)]
struct Row4 {
    x0: i128,
    x1: i128,
    x2: i128,
    x3: i128,
}

#[derive(Clone, Copy)]
struct PencilRow {
    u: Row4,
    s: Row4,
    q2: i128,
    q3: i128,
    b2: i128,
    b3: i128,
}

fn pencil_row(u: Row4, s: Row4, d2: i128, d3: i128) -> PencilRow {
    PencilRow {
        u,
        s,
        q2: 5 * u.x2 - 6 * d2,
        q3: 5 * u.x3 - 6 * d3,
        b2: 2 * d2 - 3 * u.x2,
        b3: 2 * d3 - 3 * u.x3,
    }
}

fn dot2(a0: i128, a1: i128, b0: i128, b1: i128) -> Option<Int> {
    let first = checked!(mul(from_i128(a0), from_i128(b0)));
    let second = checked!(mul(from_i128(a1), from_i128(b1)));
    add(first, second)
}

fn dot(row: Row4, col: Row4) -> Option<Int> {
    let first = checked!(dot2(row.x0, row.x1, col.x0, col.x1));
    let second = checked!(dot2(row.x2, row.x3, col.x2, col.x3));
    add(first, second)
}

#[derive(Clone, Copy)]
struct PencilCoefficients {
    comm: Int,
    q: Int,
    u: Int,
    b: Int,
    first_diagonal: Int,
    second_diagonal: Int,
}

fn pencil_coefficients(w: Witness, omega: Frequency) -> Option<PencilCoefficients> {
    let d = from_i128(w.u_den);
    let e = from_i128(w.skew_den);
    let t = from_i128(w.t.num);
    let gap = from_i128(w.t.num - w.t.den);
    let delta = from_i128(4 * w.t.den - 3 * w.t.num);
    let margin_num = from_i128(w.margin.num);
    let margin_den = from_i128(w.margin.den);

    // The multiplier is 60 * omega.den * E * D² * T * (T - H) * margin.den.
    let frequency_skew = checked!(mul(omega.den, e));
    let time_gap = checked!(mul(t, gap));
    let frequency_skew_time_gap = checked!(mul(frequency_skew, time_gap));
    let d_squared = checked!(mul(d, d));
    let base_unit = checked!(mul(frequency_skew_time_gap, d_squared));
    let base = checked!(mul(base_unit, margin_den));
    let margin = checked!(mul(checked!(mul(base_unit, margin_num)), from_i128(-60)));
    let first_diagonal = checked!(add(checked!(mul(base, from_i128(-60))), margin));
    let second_diagonal = checked!(add(checked!(mul(base, from_i128(84))), margin));

    let comm = checked!(mul(omega.num, d));
    let comm = checked!(mul(comm, checked!(mul(time_gap, margin_den))));
    let comm = checked!(mul(comm, from_i128(120)));
    let q = checked!(mul(frequency_skew_time_gap, margin_den));
    let q = checked!(mul(q, from_i128(-9)));
    let weighted_delta = checked!(mul(checked!(mul(frequency_skew, margin_den)), delta));
    let u = checked!(mul(checked!(mul(weighted_delta, gap)), from_i128(-20)));
    let b = checked!(mul(checked!(mul(weighted_delta, t)), from_i128(-5)));

    Some(PencilCoefficients {
        comm,
        q,
        u,
        b,
        first_diagonal,
        second_diagonal,
    })
}

fn pencil_entry(f: PencilCoefficients, row: PencilRow, col: PencilRow, offset: Int) -> Option<Int> {
    // The column of S is the negated row by skew symmetry, and U is symmetric.
    let us = checked!(dot(row.u, col.s));
    let su = checked!(dot(row.s, col.u));
    let commutator = neg(checked!(add(us, su)));
    let q_gram = checked!(dot2(row.q2, row.q3, col.q2, col.q3));
    let u_gram = checked!(dot2(row.u.x0, row.u.x1, col.u.x0, col.u.x1));
    let b_gram = checked!(dot2(row.b2, row.b3, col.b2, col.b3));
    let comm_term = checked!(mul(f.comm, commutator));
    let q_term = checked!(mul(f.q, q_gram));
    let u_term = checked!(mul(f.u, u_gram));
    let b_term = checked!(mul(f.b, b_gram));
    let entry = checked!(add(offset, comm_term));
    let entry = checked!(add(entry, q_term));
    let entry = checked!(add(entry, u_term));
    add(entry, b_term)
}

fn pencil(w: Witness, omega: Frequency) -> Option<WideSymmetric4> {
    let u = w.u;
    let d = w.u_den;
    let e = w.skew_den;
    let a = w.a_num;
    let b = w.b_num;
    let row0 = pencil_row(
        Row4 {
            x0: u.a00,
            x1: u.a01,
            x2: u.a02,
            x3: u.a03,
        },
        Row4 {
            x0: 0,
            x1: a,
            x2: -e,
            x3: 0,
        },
        0,
        0,
    );
    let row1 = pencil_row(
        Row4 {
            x0: u.a01,
            x1: u.a11,
            x2: u.a12,
            x3: u.a13,
        },
        Row4 {
            x0: -a,
            x1: 0,
            x2: 0,
            x3: 0,
        },
        0,
        0,
    );
    let row2 = pencil_row(
        Row4 {
            x0: u.a02,
            x1: u.a12,
            x2: u.a22,
            x3: u.a23,
        },
        Row4 {
            x0: e,
            x1: 0,
            x2: 0,
            x3: b,
        },
        d,
        0,
    );
    let row3 = pencil_row(
        Row4 {
            x0: u.a03,
            x1: u.a13,
            x2: u.a23,
            x3: u.a33,
        },
        Row4 {
            x0: 0,
            x1: 0,
            x2: -b,
            x3: 0,
        },
        0,
        d,
    );

    let f = checked!(pencil_coefficients(w, omega));
    let zero = from_i128(0);
    Some(WideSymmetric4 {
        a00: checked!(pencil_entry(f, row0, row0, f.first_diagonal)),
        a01: checked!(pencil_entry(f, row0, row1, zero)),
        a02: checked!(pencil_entry(f, row0, row2, zero)),
        a03: checked!(pencil_entry(f, row0, row3, zero)),
        a11: checked!(pencil_entry(f, row1, row1, f.first_diagonal)),
        a12: checked!(pencil_entry(f, row1, row2, zero)),
        a13: checked!(pencil_entry(f, row1, row3, zero)),
        a22: checked!(pencil_entry(f, row2, row2, f.second_diagonal)),
        a23: checked!(pencil_entry(f, row2, row3, zero)),
        a33: checked!(pencil_entry(f, row3, row3, f.second_diagonal)),
    })
}

fn det2(a: Int, b: Int, c: Int, d: Int) -> Option<Int> {
    let ad = checked!(mul(a, d));
    let bc = checked!(mul(b, c));
    sub(ad, bc)
}

fn det3(m: WideSymmetric4) -> Option<Int> {
    let d0 = checked!(det2(m.a11, m.a12, m.a12, m.a22));
    let d1 = checked!(det2(m.a01, m.a12, m.a02, m.a22));
    let d2 = checked!(det2(m.a01, m.a11, m.a02, m.a12));
    let t0 = checked!(mul(m.a00, d0));
    let t1 = checked!(mul(m.a01, d1));
    let t2 = checked!(mul(m.a02, d2));
    let partial = checked!(sub(t0, t1));
    add(partial, t2)
}

// Laplace expansion along the first two rows into complementary two-by-two minors.
fn det4(m: WideSymmetric4) -> Option<Int> {
    let a0 = checked!(det2(m.a00, m.a01, m.a01, m.a11));
    let b0 = checked!(det2(m.a22, m.a23, m.a23, m.a33));
    let t0 = checked!(mul(a0, b0));
    let a1 = checked!(det2(m.a00, m.a02, m.a01, m.a12));
    let b1 = checked!(det2(m.a12, m.a23, m.a13, m.a33));
    let t1 = checked!(mul(a1, b1));
    let a2 = checked!(det2(m.a00, m.a03, m.a01, m.a13));
    let b2 = checked!(det2(m.a12, m.a22, m.a13, m.a23));
    let t2 = checked!(mul(a2, b2));
    let a3 = checked!(det2(m.a01, m.a02, m.a11, m.a12));
    let b3 = checked!(det2(m.a02, m.a23, m.a03, m.a33));
    let t3 = checked!(mul(a3, b3));
    let a4 = checked!(det2(m.a01, m.a03, m.a11, m.a13));
    let b4 = checked!(det2(m.a02, m.a22, m.a03, m.a23));
    let t4 = checked!(mul(a4, b4));
    let a5 = checked!(det2(m.a02, m.a03, m.a12, m.a13));
    let b5 = checked!(det2(m.a02, m.a12, m.a03, m.a13));
    let t5 = checked!(mul(a5, b5));
    let partial = checked!(sub(t0, t1));
    let partial = checked!(add(partial, t2));
    let partial = checked!(add(partial, t3));
    let partial = checked!(sub(partial, t4));
    add(partial, t5)
}

fn positive_minors(m: WideSymmetric4) -> Option<bool> {
    let second = checked!(det2(m.a00, m.a01, m.a01, m.a11));
    let third = checked!(det3(m));
    let fourth = checked!(det4(m));
    Some(positive(m.a00) & positive(second) & positive(third) & positive(fourth))
}

/// Check the exact storage slacks and both endpoint pencils against the claimed margin.
pub fn verify_witness(w: Witness) -> Result<(), WideWitnessError> {
    if !valid_parameters(w) {
        return Err(WideWitnessError::Domain);
    }

    let lower = lower_storage(w.u, w.u_den);
    let upper = upper_storage(w.u, w.u_den);
    let lower_ok = checked!(
        positive_minors(lower),
        Err(WideWitnessError::ArithmeticLimit)
    );
    let upper_ok = checked!(
        positive_minors(upper),
        Err(WideWitnessError::ArithmeticLimit)
    );
    if !(lower_ok & upper_ok) {
        return Err(WideWitnessError::Storage);
    }

    let frequency_w = Frequency {
        num: from_i128(w.w.num),
        den: from_i128(w.w.den),
    };
    let pencil_w = checked!(
        pencil(w, frequency_w),
        Err(WideWitnessError::ArithmeticLimit)
    );
    if !checked!(
        positive_minors(pencil_w),
        Err(WideWitnessError::ArithmeticLimit)
    ) {
        return Err(WideWitnessError::PencilAtW);
    }

    let frequency_v = checked!(
        upper_frequency(w.w, w.rho),
        Err(WideWitnessError::ArithmeticLimit)
    );
    let pencil_v = checked!(
        pencil(w, frequency_v),
        Err(WideWitnessError::ArithmeticLimit)
    );
    if !checked!(
        positive_minors(pencil_v),
        Err(WideWitnessError::ArithmeticLimit)
    ) {
        return Err(WideWitnessError::PencilAtV);
    }
    Ok(())
}

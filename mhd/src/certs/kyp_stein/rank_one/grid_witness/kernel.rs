//! Bounded integer arithmetic for the rank-one KYP pencil replay.

/// A rational value represented by its numerator and positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ratio {
    /// Numerator.
    pub num: i128,
    /// Denominator.
    pub den: i128,
}

/// The upper triangle of a symmetric four-by-four matrix in zero-based coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Symmetric4 {
    /// Entry `(0, 0)`.
    pub a00: i128,
    /// Entry `(0, 1)`.
    pub a01: i128,
    /// Entry `(0, 2)`.
    pub a02: i128,
    /// Entry `(0, 3)`.
    pub a03: i128,
    /// Entry `(1, 1)`.
    pub a11: i128,
    /// Entry `(1, 2)`.
    pub a12: i128,
    /// Entry `(1, 3)`.
    pub a13: i128,
    /// Entry `(2, 2)`.
    pub a22: i128,
    /// Entry `(2, 3)`.
    pub a23: i128,
    /// Entry `(3, 3)`.
    pub a33: i128,
}

/// Rational inputs to the witness checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Witness {
    /// Numerators of the symmetric storage matrix `U`.
    pub u: Symmetric4,
    /// Common positive denominator of the entries of `U`.
    pub u_den: i128,
    /// Numerator of the skew entry `S[0,1]`.
    pub a_num: i128,
    /// Numerator of the skew entry `S[2,3]`.
    pub b_num: i128,
    /// Common positive denominator of the skew parameters `a` and `b`.
    pub skew_den: i128,
    /// Pencil parameter in `(1, 4/3)`.
    pub t: Ratio,
    /// Positive lower frequency `W`.
    pub w: Ratio,
    /// Frequency ratio `rho = V/W` in `(1, 7/5)`.
    pub rho: Ratio,
    /// Positive margin to verify at both frequencies.
    pub margin: Ratio,
}

/// Exact rational outputs of a successful witness replay, as unreduced fractions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WitnessAudit {
    /// Upper frequency `V = W rho`.
    pub v: Ratio,
    /// Objective `32 W^2 rho (7 - 5 rho)`.
    pub objective: Ratio,
}

/// Reasons a bounded witness replay can reject.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessError {
    /// A strict parameter inequality or input bound failed.
    Domain,
    /// A shifted grid matrix exceeded the entry bound for determinants.
    MatrixBound,
    /// The strict spectral interval for `U` could not be certified.
    Storage,
    /// Strict positivity of `G_W - margin I` could not be certified.
    PencilAtW,
    /// Strict positivity of `G_V - margin I` could not be certified.
    PencilAtV,
}

const SCALE: i128 = 268_435_456;
const MAX_MATRIX_ENTRY: i128 = 1_073_741_824;

fn valid_denominator(denominator: i128, upper: i128) -> bool {
    (denominator > 0) & (denominator <= upper)
}

fn in_bounds(value: i128, bound: i128) -> bool {
    (value >= -bound) & (value <= bound)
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
    let denominators_ok = valid_denominator(w.u_den, 1_000_000_000_000)
        & valid_denominator(w.skew_den, 1_000_000_000)
        & valid_denominator(w.t.den, 1_000_000_000_000)
        & valid_denominator(w.w.den, 1_000_000)
        & valid_denominator(w.rho.den, 1_000_000_000)
        & valid_denominator(w.margin.den, 1_000_000_000_000);
    if !denominators_ok {
        return false;
    }
    let ratios_bounded = (w.t.num > w.t.den)
        & (w.t.num <= 2 * w.t.den)
        & (w.w.num > 0)
        & (w.w.num <= 4 * w.w.den)
        & (w.rho.num > w.rho.den)
        & (w.rho.num <= 2 * w.rho.den)
        & (w.margin.num > 0)
        & (w.margin.num <= 4 * w.margin.den);
    if !ratios_bounded {
        return false;
    }
    (3 * w.t.num < 4 * w.t.den)
        & (5 * w.rho.num < 7 * w.rho.den)
        & in_bounds(w.a_num, 2 * w.skew_den)
        & in_bounds(w.b_num, 2 * w.skew_den)
        & matrix_in_bounds(w.u, 2 * w.u_den)
}

fn floor_parts(numerator: i128, denominator: i128) -> (i128, i128) {
    let quotient = numerator / denominator;
    let remainder = numerator % denominator;
    if remainder < 0 {
        (quotient - 1, remainder + denominator)
    } else {
        (quotient, remainder)
    }
}

fn floor_step(quotient: i128, remainder: i128, denominator: i128) -> (i128, i128) {
    let scaled = 16 * remainder;
    (16 * quotient + scaled / denominator, scaled % denominator)
}

// Seven base-16 digits compute floor(2^28 n/d) without forming 2^28 n.
fn floor_scaled(numerator: i128, denominator: i128) -> i128 {
    let (q, r) = floor_parts(numerator, denominator);
    let (q, r) = floor_step(q, r, denominator);
    let (q, r) = floor_step(q, r, denominator);
    let (q, r) = floor_step(q, r, denominator);
    let (q, r) = floor_step(q, r, denominator);
    let (q, r) = floor_step(q, r, denominator);
    let (q, r) = floor_step(q, r, denominator);
    let (q, _) = floor_step(q, r, denominator);
    q
}

fn storage_grid(u: Symmetric4, d: i128, sign: i128, diagonal: i128) -> Symmetric4 {
    Symmetric4 {
        a00: floor_scaled(sign * u.a00, d) + diagonal,
        a01: floor_scaled(sign * u.a01, d),
        a02: floor_scaled(sign * u.a02, d),
        a03: floor_scaled(sign * u.a03, d),
        a11: floor_scaled(sign * u.a11, d) + diagonal,
        a12: floor_scaled(sign * u.a12, d),
        a13: floor_scaled(sign * u.a13, d),
        a22: floor_scaled(sign * u.a22, d) + diagonal,
        a23: floor_scaled(sign * u.a23, d),
        a33: floor_scaled(sign * u.a33, d) + diagonal,
    }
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

fn dot(row: Row4, col: Row4) -> i128 {
    row.x0 * col.x0 + row.x1 * col.x1 + row.x2 * col.x2 + row.x3 * col.x3
}

#[derive(Clone, Copy)]
struct PencilCoefficients {
    c_num: i128,
    c_den: i128,
    q_den: i128,
    t_gap: i128,
    u_den: i128,
    b_den: i128,
}

fn pencil_entry(f: PencilCoefficients, row: PencilRow, col: PencilRow, offset: i128) -> i128 {
    let commutator = -dot(row.u, col.s) - dot(row.s, col.u);
    let q_gram = row.q2 * col.q2 + row.q3 * col.q3;
    let u_gram = row.u.x0 * col.u.x0 + row.u.x1 * col.u.x1;
    let b_gram = row.b2 * col.b2 + row.b3 * col.b3;
    offset
        + floor_scaled(f.c_num * commutator, f.c_den)
        + floor_scaled(-3 * q_gram, f.q_den)
        + floor_scaled(-f.t_gap * u_gram, f.u_den)
        + floor_scaled(-f.t_gap * b_gram, f.b_den)
}

fn pencil_grid(w: Witness, omega: Ratio) -> Symmetric4 {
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
    let d_sq = d * d;
    let f = PencilCoefficients {
        c_num: 2 * omega.num,
        c_den: omega.den * d * e,
        q_den: 20 * d_sq,
        t_gap: 4 * w.t.den - 3 * w.t.num,
        u_den: 3 * w.t.num * d_sq,
        b_den: 12 * (w.t.num - w.t.den) * d_sq,
    };
    // At most six floors contribute less than six units of error per entry. A shift
    // of 4 * 6 makes the resulting symmetric grid matrix a lower bound in PSD order.
    let shift = floor_scaled(-w.margin.num, w.margin.den) - 24;
    let p1 = -SCALE + shift;
    let p2 = floor_scaled(7, 5) + shift;
    Symmetric4 {
        a00: pencil_entry(f, row0, row0, p1),
        a01: pencil_entry(f, row0, row1, 0),
        a02: pencil_entry(f, row0, row2, 0),
        a03: pencil_entry(f, row0, row3, 0),
        a11: pencil_entry(f, row1, row1, p1),
        a12: pencil_entry(f, row1, row2, 0),
        a13: pencil_entry(f, row1, row3, 0),
        a22: pencil_entry(f, row2, row2, p2),
        a23: pencil_entry(f, row2, row3, 0),
        a33: pencil_entry(f, row3, row3, p2),
    }
}

fn det2(a: i128, b: i128, c: i128, d: i128) -> i128 {
    a * d - b * c
}

fn det3(m: Symmetric4) -> i128 {
    m.a00 * det2(m.a11, m.a12, m.a12, m.a22) - m.a01 * det2(m.a01, m.a12, m.a02, m.a22)
        + m.a02 * det2(m.a01, m.a11, m.a02, m.a12)
}

// Laplace expansion along the first two rows into complementary two-by-two minors.
fn det4(m: Symmetric4) -> i128 {
    det2(m.a00, m.a01, m.a01, m.a11) * det2(m.a22, m.a23, m.a23, m.a33)
        - det2(m.a00, m.a02, m.a01, m.a12) * det2(m.a12, m.a23, m.a13, m.a33)
        + det2(m.a00, m.a03, m.a01, m.a13) * det2(m.a12, m.a22, m.a13, m.a23)
        + det2(m.a01, m.a02, m.a11, m.a12) * det2(m.a02, m.a23, m.a03, m.a33)
        - det2(m.a01, m.a03, m.a11, m.a13) * det2(m.a02, m.a22, m.a03, m.a23)
        + det2(m.a02, m.a03, m.a12, m.a13) * det2(m.a02, m.a12, m.a03, m.a13)
}

fn positive_minors(m: Symmetric4) -> bool {
    (m.a00 > 0) & (det2(m.a00, m.a01, m.a01, m.a11) > 0) & (det3(m) > 0) & (det4(m) > 0)
}

fn upper_frequency(w: Ratio, rho: Ratio) -> Ratio {
    Ratio {
        num: w.num * rho.num,
        den: w.den * rho.den,
    }
}

fn objective(w: Ratio, rho: Ratio) -> Ratio {
    Ratio {
        num: 32 * w.num * w.num * rho.num * (7 * rho.den - 5 * rho.num),
        den: w.den * w.den * rho.den * rho.den,
    }
}

/// Replay strict storage and pencil positivity directly from the rational witness.
pub fn verify_witness(w: Witness) -> Result<WitnessAudit, WitnessError> {
    if !valid_parameters(w) {
        return Err(WitnessError::Domain);
    }
    // The validated caps bound the absolute term numerators by 135 * 10^36
    // and denominators by 4 * 10^36. Term magnitudes are at most 11 * 10^12
    // since t.num - t.den is at least 1, so scaled quotients also fit in i128.
    let lower_u = storage_grid(w.u, w.u_den, 1, -SCALE / 2 - 4);
    let upper_u = storage_grid(w.u, w.u_den, -1, 2 * SCALE - 4);
    let v = upper_frequency(w.w, w.rho);
    let pencil_w = pencil_grid(w, w.w);
    let pencil_v = pencil_grid(w, v);
    // Each determinant and partial sum has magnitude at most 24 * (2^30)^4.
    let matrices_bounded = matrix_in_bounds(lower_u, MAX_MATRIX_ENTRY)
        & matrix_in_bounds(upper_u, MAX_MATRIX_ENTRY)
        & matrix_in_bounds(pencil_w, MAX_MATRIX_ENTRY)
        & matrix_in_bounds(pencil_v, MAX_MATRIX_ENTRY);
    if !matrices_bounded {
        return Err(WitnessError::MatrixBound);
    }
    if !(positive_minors(lower_u) & positive_minors(upper_u)) {
        return Err(WitnessError::Storage);
    }
    if !positive_minors(pencil_w) {
        return Err(WitnessError::PencilAtW);
    }
    if !positive_minors(pencil_v) {
        return Err(WitnessError::PencilAtV);
    }
    Ok(WitnessAudit {
        v,
        objective: objective(w.w, w.rho),
    })
}

#[cfg(test)]
mod tests;

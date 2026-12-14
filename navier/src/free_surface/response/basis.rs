//! Exact rational polynomial descriptors. Higher shapes use integrated shifted Legendre polynomials.
use super::MAX_VERTICAL;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RationalCoefficient {
    pub numerator: i64,
    pub denominator: u16,
}

// P_i(2r-1), in increasing powers of r; degrees 0..7.
const LEGENDRE: [[i64; MAX_VERTICAL]; MAX_VERTICAL] = [
    [1, 0, 0, 0, 0, 0, 0, 0],
    [-1, 2, 0, 0, 0, 0, 0, 0],
    [1, -6, 6, 0, 0, 0, 0, 0],
    [-1, 12, -30, 20, 0, 0, 0, 0],
    [1, -20, 90, -140, 70, 0, 0, 0],
    [-1, 30, -210, 560, -630, 252, 0, 0],
    [1, -42, 420, -1680, 3150, -2772, 924, 0],
    [-1, 56, -756, 4200, -11550, 16632, -12012, 3432],
];

/// beta0=r², beta1=r³-r²; beta_i=K²P_i for i>=2.
pub fn poloidal_coefficient(index: usize, power: usize) -> Option<RationalCoefficient> {
    if index >= MAX_VERTICAL || power > MAX_VERTICAL + 1 {
        return None;
    }
    let numerator = if index == 0 {
        if power == 2 { 1 } else { 0 }
    } else if index == 1 {
        if power == 2 {
            -1
        } else if power == 3 {
            1
        } else {
            0
        }
    } else if power >= 2 {
        LEGENDRE[index][power - 2]
    } else {
        0
    };
    let denominator = if index >= 2 && power >= 2 {
        (power * (power - 1)) as u16
    } else {
        1
    };
    Some(RationalCoefficient {
        numerator,
        denominator,
    })
}

/// chi0=r; chi_i=KP_i for i>=1. Higher transverse shapes vanish at the top.
pub fn transverse_coefficient(index: usize, power: usize) -> Option<RationalCoefficient> {
    if index >= MAX_VERTICAL || power > MAX_VERTICAL {
        return None;
    }
    let numerator = if index == 0 {
        if power == 1 { 1 } else { 0 }
    } else if power >= 1 {
        LEGENDRE[index][power - 1]
    } else {
        0
    };
    Some(RationalCoefficient {
        numerator,
        denominator: if index >= 1 && power >= 1 {
            power as u16
        } else {
            1
        },
    })
}

pub(super) fn evaluate(index: usize, r: f64, derivative: usize, transverse: bool) -> f64 {
    // Horner evaluation of the exact descriptor is a numerical proposal.
    let mut result = 0.0;
    for power in (derivative..=MAX_VERTICAL + 1).rev() {
        let coefficient = if transverse {
            transverse_coefficient(index, power)
        } else {
            poloidal_coefficient(index, power)
        };
        let mut value = coefficient.map_or(0.0, |c| c.numerator as f64 / f64::from(c.denominator));
        for j in 0..derivative {
            value *= (power - j) as f64;
        }
        result = result * r + value;
    }
    result
}

pub(super) fn top(index: usize, derivative: usize, transverse: bool) -> f64 {
    match (transverse, index, derivative) {
        (true, 0, 0) => 1.0,
        (true, _, 0) => 0.0,
        (false, 0, 0) => 1.0,
        (false, _, 0) => 0.0,
        (false, 0, 1) => 2.0,
        (false, 1, 1) => 1.0,
        (false, _, 1) => 0.0,
        _ => evaluate(index, 1.0, derivative, transverse),
    }
}

// Sixteen point Gauss-Legendre on [0,1], paired nodes/weights. Integrates all
// products in this bounded polynomial family in real arithmetic.
pub(super) const GAUSS: [(f64, f64); 8] = [
    (0.09501250983763744, 0.1894506104550685),
    (0.2816035507792589, 0.1826034150449236),
    (0.4580167776572274, 0.16915651939500254),
    (0.6178762444026438, 0.14959598881657673),
    (0.755404408355003, 0.12462897125553388),
    (0.8656312023878318, 0.09515851168249278),
    (0.9445750230732326, 0.062253523938647894),
    (0.9894009349916499, 0.027152459411754096),
];

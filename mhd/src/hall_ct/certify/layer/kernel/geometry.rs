//! Bind the step ratio and face units to the physical grid using exact dyadics.

use super::number::{Number, le, mul};

#[derive(Clone, Copy, Debug)]
pub(crate) struct Grid {
    pub(crate) dx: Number,
    pub(crate) dy: Number,
    pub(crate) dz: Number,
    pub(crate) duration: Number,
    pub(crate) density: i16,
    pub(crate) material: i16,
    pub(crate) numerator: i16,
    pub(crate) denominator: u32,
    pub(crate) aspect: u8,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Factors {
    pub(crate) x: Number,
    pub(crate) y: Number,
    pub(crate) z: Number,
    pub(crate) k: Number,
}

#[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas.
fn product(x: Number, y: Number, z: Number) -> Option<Number> {
    let Some(xy) = mul(x, y) else {
        return None;
    };
    mul(xy, z)
}

/// Check h K F q = 8 dx² p and both aspect bounds before constructing
/// the three face flux units and the material unit.
#[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas.
pub(crate) fn check(g: Grid) -> Option<Factors> {
    if g.dx.coefficient <= 0 || g.dy.coefficient <= 0 || g.dz.coefficient <= 0 {
        return None;
    }
    if g.duration.coefficient <= 0 || g.numerator <= 0 || g.denominator == 0 || g.aspect == 0 {
        return None;
    }
    let f = Number {
        coefficient: 1,
        exponent: i32::from(g.density),
    };
    let k = Number {
        coefficient: 1,
        exponent: i32::from(g.material),
    };
    let q = Number {
        coefficient: g.denominator as i128,
        exponent: 0,
    };
    let eight_p = Number {
        coefficient: i128::from(g.numerator),
        exponent: 3,
    };
    let aspect = Number {
        coefficient: g.aspect as i128,
        exponent: 0,
    };
    let Some(hkf) = product(g.duration, k, f) else {
        return None;
    };
    let Some(lhs) = mul(hkf, q) else {
        return None;
    };
    let Some(rhs) = product(g.dx, g.dx, eight_p) else {
        return None;
    };
    if !le(lhs, rhs) || !le(rhs, lhs) {
        return None;
    }
    let Some(y_bound) = mul(aspect, g.dy) else {
        return None;
    };
    let Some(z_bound) = mul(aspect, g.dz) else {
        return None;
    };
    if !le(g.dx, y_bound) || !le(g.dx, z_bound) {
        return None;
    }
    let Some(x) = product(g.dy, g.dz, f) else {
        return None;
    };
    let Some(y) = product(g.dz, g.dx, f) else {
        return None;
    };
    let Some(z) = product(g.dx, g.dy, f) else {
        return None;
    };
    Some(Factors { x, y, z, k })
}

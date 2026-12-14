use super::*;

mod bounds;
mod gates;
mod linear;
mod matrix;
mod polynomial;
mod substeps;
mod terminal;

fn poly_from_i64(coeffs: &[i64]) -> HomPoly {
    let mut p = HOM_POLY_ZERO;
    p.degree = coeffs.len() - 1;
    for (i, &c) in coeffs.iter().enumerate() {
        p.coeffs[i] = i256_from_i64(c);
    }
    p
}

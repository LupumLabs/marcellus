//! CPython bindings for `navier_arith::hom_poly` fixed-width 256-bit Bernstein kernels.

use navier_arith::hom_poly::{
    DEG12_SLOTS, HOM_COEFF_SLOTS, HOM_MAX_DEGREE, HOM_POLY_ZERO, HomPoly as RustHomPoly,
    HomPolyResult, HomStatus, I256, I256_ZERO,
    check_outward_dyadic_bracket as rust_check_outward_dyadic_bracket,
    check_radii_polynomial_contraction as rust_check_radii_polynomial_contraction,
    de_casteljau_halves_deg12 as rust_de_casteljau_halves_deg12, hom_add_aligned,
    hom_controls_nonneg, hom_controls_positive, hom_deriv, hom_elevate, hom_elevate_one, hom_equal,
    hom_mul, hom_wronskian,
};
use pyo3::{
    exceptions::{PyOverflowError, PyValueError},
    prelude::*,
};

use crate::convert::{
    extract_bounded_any_vec, extract_i256, extract_u32, extract_u128, extract_u256_limbs,
    extract_usize, i256_to_py,
};

pub(crate) fn format_hom_status(status: HomStatus) -> &'static str {
    match status {
        HomStatus::Ok => "ok",
        HomStatus::InvalidDegree => "invalid_degree",
        HomStatus::InvalidWord => "invalid_word",
        HomStatus::InvalidScale => "invalid_scale",
        HomStatus::WidthLimit => "width_limit",
        HomStatus::SignFailed => "sign_failed",
        HomStatus::EqualityFailed => "equality_failed",
        HomStatus::BracketFailed => "bracket_failed",
    }
}

fn status_error(op: &str, status: HomStatus) -> PyErr {
    match status {
        HomStatus::WidthLimit => {
            PyOverflowError::new_err(format!("{op} exceeded fixed 256-bit width limit"))
        }
        _ => PyValueError::new_err(format!("{op} failed: {}", format_hom_status(status))),
    }
}

fn unwrap_poly_result(op: &str, result: HomPolyResult) -> PyResult<HomPoly> {
    if result.status == HomStatus::Ok {
        Ok(HomPoly { inner: result.poly })
    } else {
        Err(status_error(op, result.status))
    }
}

/// Fixed-width 256-bit homogeneous Bernstein polynomial `sum_{k=0}^m a_k u^k (1 - u)^(m - k)`.
#[pyclass(frozen, module = "navier")]
#[derive(Clone, Copy)]
pub struct HomPoly {
    inner: RustHomPoly,
}

#[pymethods]
impl HomPoly {
    /// Construct a homogeneous Bernstein polynomial from exact Python integer controls.
    #[new]
    fn new(coeffs: &Bound<'_, PyAny>) -> PyResult<Self> {
        let coeffs = extract_bounded_any_vec(coeffs, "coeffs", HOM_COEFF_SLOTS)?;
        if coeffs.is_empty() {
            return Err(PyValueError::new_err(format!(
                "coeffs length must be in 1..={HOM_COEFF_SLOTS}, got 0"
            )));
        }
        let mut poly = HOM_POLY_ZERO;
        poly.degree = coeffs.len() - 1;
        for (idx, obj) in coeffs.iter().enumerate() {
            poly.coeffs[idx] = extract_i256(obj, &format!("coeffs[{idx}]"))?;
        }
        Ok(Self { inner: poly })
    }

    /// Formal Bernstein degree `m <= 32`.
    #[getter]
    fn degree(&self) -> usize {
        self.inner.degree
    }

    /// Exact Python integer coefficients `[a_0, ..., a_m]`.
    #[getter]
    fn coeffs(&self, py: Python<'_>) -> PyResult<Vec<Py<PyAny>>> {
        let mut out = Vec::with_capacity(self.inner.degree + 1);
        for &coeff in &self.inner.coeffs[..=self.inner.degree] {
            out.push(i256_to_py(py, coeff)?);
        }
        Ok(out)
    }

    /// Check whether all homogeneous Bernstein controls are nonnegative (`>= 0` on `[0, 1]`).
    fn controls_nonneg(&self) -> (bool, &'static str) {
        let st = hom_controls_nonneg(&self.inner);
        (st == HomStatus::Ok, format_hom_status(st))
    }

    /// Check whether all controls are nonnegative with strictly positive endpoints (`> 0` on `[0, 1]`).
    fn controls_positive(&self) -> (bool, &'static str) {
        let st = hom_controls_positive(&self.inner);
        (st == HomStatus::Ok, format_hom_status(st))
    }

    /// Elevate the formal degree by 1 without changing the represented polynomial.
    fn elevate_one(&self) -> PyResult<Self> {
        unwrap_poly_result("hom_elevate_one", hom_elevate_one(&self.inner))
    }

    /// Elevate the formal degree to `target_degree <= 32`.
    fn elevate(&self, target_degree: &Bound<'_, PyAny>) -> PyResult<Self> {
        let target = extract_usize(target_degree, "target_degree")?;
        if target > HOM_MAX_DEGREE {
            return Err(PyValueError::new_err(format!(
                "target_degree {target} exceeds cap {HOM_MAX_DEGREE}"
            )));
        }
        unwrap_poly_result("hom_elevate", hom_elevate(&self.inner, target))
    }

    /// Exact aligned linear combination `scale_self * self + scale_other * other`.
    #[pyo3(signature = (other, *, scale_self=None, scale_other=None))]
    fn add(
        &self,
        other: &Self,
        scale_self: Option<&Bound<'_, PyAny>>,
        scale_other: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let one = I256 {
            negative: false,
            limbs: [1, 0, 0, 0],
        };
        let sa = match scale_self {
            Some(obj) => extract_i256(obj, "scale_self")?,
            None => one,
        };
        let sb = match scale_other {
            Some(obj) => extract_i256(obj, "scale_other")?,
            None => one,
        };
        unwrap_poly_result(
            "hom_add_aligned",
            hom_add_aligned(&self.inner, sa, &other.inner, sb),
        )
    }

    /// Exact homogeneous polynomial product `self * other`.
    fn mul(&self, other: &Self) -> PyResult<Self> {
        unwrap_poly_result("hom_mul", hom_mul(&self.inner, &other.inner))
    }

    /// Exact homogeneous derivative `d/du self(u)`.
    fn deriv(&self) -> PyResult<Self> {
        unwrap_poly_result("hom_deriv", hom_deriv(&self.inner))
    }

    /// Exact homogeneous Wronskian `self' * other - self * other'`.
    fn wronskian(&self, other: &Self) -> PyResult<Self> {
        unwrap_poly_result("hom_wronskian", hom_wronskian(&self.inner, &other.inner))
    }

    /// Check polynomial identity `self == other` after degree elevation.
    fn equals_poly(&self, other: &Self) -> (bool, &'static str) {
        let st = hom_equal(&self.inner, &other.inner);
        (st == HomStatus::Ok, format_hom_status(st))
    }

    fn __repr__(&self) -> String {
        format!("HomPoly(degree={})", self.inner.degree)
    }
}

type PyIntHalves = (Vec<Py<PyAny>>, Vec<Py<PyAny>>);

/// Split 13 normalized degree-12 Bernstein controls `c_k` (for `sum C(12,k) c_k u^k (1-u)^(12-k)`)
/// into scaled `[0, 1/2]` and `[1/2, 1]` halves `(left, right)` (each scaled by `2^12 = 4096`).
#[pyfunction]
pub fn de_casteljau_halves_deg12(
    py: Python<'_>,
    controls: &Bound<'_, PyAny>,
) -> PyResult<PyIntHalves> {
    let items = extract_bounded_any_vec(controls, "controls", DEG12_SLOTS)?;
    if items.len() != DEG12_SLOTS {
        return Err(PyValueError::new_err(format!(
            "de_casteljau_halves_deg12 requires exactly {DEG12_SLOTS} controls, got {}",
            items.len()
        )));
    }
    let mut c = [I256_ZERO; DEG12_SLOTS];
    for (idx, obj) in items.iter().enumerate() {
        c[idx] = extract_i256(obj, &format!("controls[{idx}]"))?;
    }
    let res = rust_de_casteljau_halves_deg12(c);
    if res.status != HomStatus::Ok {
        return Err(status_error("de_casteljau_halves_deg12", res.status));
    }
    let mut left = Vec::with_capacity(DEG12_SLOTS);
    let mut right = Vec::with_capacity(DEG12_SLOTS);
    for idx in 0..DEG12_SLOTS {
        left.push(i256_to_py(py, res.left[idx])?);
        right.push(i256_to_py(py, res.right[idx])?);
    }
    Ok((left, right))
}

/// Check an exact tight outward dyadic bracket:
/// `floor_a / 2^shift_f <= num / den <= ceil_b / 2^shift_f` AND bracket width
/// `ceil_b - floor_a <= 1` grid unit (with `den > 0`, and checked 512-bit scaling so
/// `num * 2^shift_f` must fit within `U512` without overflow).
#[pyfunction]
pub fn check_outward_dyadic_bracket(
    num: &Bound<'_, PyAny>,
    den: &Bound<'_, PyAny>,
    shift_f: &Bound<'_, PyAny>,
    floor_a: &Bound<'_, PyAny>,
    ceil_b: &Bound<'_, PyAny>,
) -> PyResult<(bool, &'static str)> {
    let num = extract_u256_limbs(num, "num")?;
    let den = extract_u256_limbs(den, "den")?;
    let shift_f = extract_u32(shift_f, "shift_f")?;
    let floor_a = extract_u256_limbs(floor_a, "floor_a")?;
    let ceil_b = extract_u256_limbs(ceil_b, "ceil_b")?;
    let st = rust_check_outward_dyadic_bracket(num, den, shift_f, floor_a, ceil_b);
    Ok((st == HomStatus::Ok, format_hom_status(st)))
}

/// Check the two-inequality dyadic Banach radii-polynomial contraction conditions
/// with dyadic grid spacing `2^(-grid_shift)`, where `Y = y / 2^grid_shift`,
/// `Z1 = z1 / 2^grid_shift`, `Z2 = z2 / 2^grid_shift`, and `R = r / 2^grid_shift`:
/// ball invariance `Y + Z1 * R + Z2 * R^2 <= R` AND strict contraction
/// `Z1 + 2 * Z2 * R < 1` (with `r > 0` and `grid_shift <= 128`).
#[pyfunction]
pub fn check_radii_polynomial_contraction(
    y: &Bound<'_, PyAny>,
    z1: &Bound<'_, PyAny>,
    z2: &Bound<'_, PyAny>,
    r: &Bound<'_, PyAny>,
    grid_shift: &Bound<'_, PyAny>,
) -> PyResult<(bool, &'static str)> {
    let y = extract_u128(y, "y")?;
    let z1 = extract_u128(z1, "z1")?;
    let z2 = extract_u128(z2, "z2")?;
    let r = extract_u128(r, "r")?;
    let grid_shift = extract_u32(grid_shift, "grid_shift")?;
    let st = rust_check_radii_polynomial_contraction(y, z1, z2, r, grid_shift);
    Ok((st == HomStatus::Ok, format_hom_status(st)))
}

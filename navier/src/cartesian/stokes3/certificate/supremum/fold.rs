//! Folding `coefficient-screen-v1` rows into conjugate storage.
//!
//! The input lists the full symmetric family `{l, -l}`, each row a box. This
//! fold takes the already parsed rows (no JSON here): it keeps the box of
//! each positive representative unchanged, requires the `-l` row to be its
//! conjugate box exactly (`re` equal, `im` negated), and requires the zero
//! row's imaginary intervals to contain zero, then drops them because a real
//! `G` has a real zero mode. The input boxes retain their original bounds.
//! The five supplier flags are declarations, so a fold is at
//! most `Conditional`.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::verdict::SupplierEvidence;
use super::native::NormingFactor;
use super::{BoxCoefficient, BoxPolynomial, Interval, Mode, PositiveRepresentative};
use crate::cartesian::Axis3;
use std::collections::BTreeMap;

/// One row `{ mode, vector }` of the full symmetric family.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymmetricRow {
    pub mode: Mode,
    pub vector: BoxCoefficient,
}

/// The bundle's five supplier assertions; every one must be declared.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SupplierFlags {
    /// Each box encloses the coefficient of the exact-real `G`.
    pub coefficients_enclose_g: bool,
    /// `g_(-l) = conj(g_l)`, so `G` is real.
    pub actual_g_is_conjugate_symmetric: bool,
    /// The listed support is complete.
    pub unlisted_coefficients_are_exact_zero: bool,
    /// `sup ||F - F_core|| <= B` on the full torus.
    pub b_bounds_f_minus_f_core_on_full_torus: bool,
    /// `||c_pair - E|| <= eta` at every admitted native query.
    pub eta_bounds_c_pair_minus_e_on_native_domain: bool,
}

impl SupplierFlags {
    fn all(self) -> bool {
        self.coefficients_enclose_g
            && self.actual_g_is_conjugate_symmetric
            && self.unlisted_coefficients_are_exact_zero
            && self.b_bounds_f_minus_f_core_on_full_torus
            && self.eta_bounds_c_pair_minus_e_on_native_domain
    }
}

/// A folded spectrum with the evidence its suppliers carry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FoldedSpectrum {
    polynomial: BoxPolynomial,
    evidence: SupplierEvidence,
}

impl FoldedSpectrum {
    pub fn polynomial(&self) -> &BoxPolynomial {
        &self.polynomial
    }
    /// Always `Conditional`: the flags are asserted, not proved.
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
}

fn conjugate(g: &BoxCoefficient) -> BoxCoefficient {
    BoxCoefficient {
        re: g.re.clone(),
        im: g.im.each_ref().map(Interval::negate),
    }
}

/// Folds `rows` on `band` into a [`BoxPolynomial`] for the case on `axis` at
/// `time`; an absent zero row is the zero box. Refuses an undeclared
/// supplier flag (`UndeclaredSupplier`), a band without a native norming
/// factor (`NativeBand`), a repeated mode (`DuplicateMode`), a mode without
/// its partner (`UnpairedMode`), a partner that is not the conjugate box or
/// a zero row whose imaginary interval excludes zero (`ConjugateMismatch`),
/// and whatever [`BoxPolynomial::new`] refuses.
pub fn fold_symmetric_rows(
    axis: Axis3,
    time: CertificateRational,
    band: [u32; 3],
    rows: &[SymmetricRow],
    suppliers: SupplierFlags,
) -> Result<FoldedSpectrum, CertificateRefusal> {
    if !suppliers.all() {
        return Err(CertificateRefusal::UndeclaredSupplier);
    }
    NormingFactor::new(band)?;
    let mut table = BTreeMap::new();
    for row in rows {
        if table.insert(row.mode, &row.vector).is_some() {
            return Err(CertificateRefusal::DuplicateMode { mode: row.mode });
        }
    }
    let mut zero = std::array::from_fn(|_| Interval::point(CertificateRational::zero()));
    let mut modes = Vec::new();
    for (&mode, &g) in &table {
        if mode == [0; 3] {
            if !g.im.iter().all(Interval::contains_zero) {
                return Err(CertificateRefusal::ConjugateMismatch { mode });
            }
            zero = g.re.clone();
            continue;
        }
        let [x, y, z] = mode.map(i32::checked_neg);
        let opposite = match (x, y, z) {
            (Some(x), Some(y), Some(z)) => [x, y, z],
            _ => return Err(CertificateRefusal::DegreeExceeded { mode }),
        };
        let partner = table
            .get(&opposite)
            .ok_or(CertificateRefusal::UnpairedMode { mode })?;
        if let Ok(positive) = PositiveRepresentative::new(mode) {
            if **partner != conjugate(g) {
                return Err(CertificateRefusal::ConjugateMismatch { mode });
            }
            modes.push((positive, g.clone()));
        }
    }
    Ok(FoldedSpectrum {
        polynomial: BoxPolynomial::new(axis, time, band, zero, modes)?,
        evidence: SupplierEvidence::Conditional,
    })
}

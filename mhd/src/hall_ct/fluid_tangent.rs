//! Fixed-guide tangent fluid coupling operators for periodic staggered Constrained-Transport MHD.
//!
//! Implements the exact discrete stencils verified in `proofs/Mhd/NativeCt/NativeCt.lean`
//! and `cert::ct_induction::tangent` in `hall_ct`'s x-fastest MAC layout:
//!
//! - Edge current numerator `q = C^T (diag(h^2) b)`
//! - Doubled motional edge voltage `m = 2 M u` and edge EMF `E_mot = -M u = -(1/2) m`
//!   (matching `hall_ct`'s `db/dt = -C E` Faraday sign convention)
//! - Ideal Faraday rate numerator `C m` (physical rate `+(1/2) C m = -C E_mot`;
//!   the exact unrounded stencil satisfies `div(C m) = 0`, while independent `f64`
//!   rounding of each face component can leave a nonzero divergence on extreme scales)
//! - Doubled Lorentz face load `L = -2 M^T q` (negative adjoint of `m` with
//!   `<hodge(b), C m> + <u, L> = 0`) and physical face force `F_L = L / (2 mu V)`
//! - Incompressible MAC fluid operators: `velocity_divergence(u) = div(A u)`,
//!   `pressure_force(p) = A * d^T p`, `viscous_force(u) = -sum_b A_b^2 d^T_b d_b u`,
//!   and `viscous_loss(u) >= 0`
//!
//! # Scope and trust boundary
//!
//! This module provides Tier-2 `binary64` operators for coupled runtime solvers.
//! Rounding can introduce discrepancies. For exact integer verification of
//! tangent and work identities, use
//! `cert::ct_induction::tangent::evaluate` with the `cert` feature.

use super::{
    HallCtGridLimits, HallCtModel, HallCtStage,
    arith::{
        ScaledPairErr, ScaledVal, StackExactSum, exact_mul_pair, exact_sum_pair, run_banded_sum,
    },
    operator::round_exact_ratio,
};

type ScaledPair = (ScaledVal, ScaledVal);

/// Refusal to construct a [`FixedGuideTangent`] or evaluate one of its operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum FluidTangentError {
    /// A periodic axis has zero extent.
    #[error("periodic axis {axis} must have positive extent")]
    EmptyAxis {
        /// Zero-based axis index (0 = x, 1 = y, 2 = z).
        axis: usize,
    },
    /// The product of the grid extents overflowed `usize`.
    #[error("grid site count overflowed")]
    SiteCountOverflow,
    /// The grid site count exceeded the caller's configured cap.
    #[error("grid site count {count} exceeds limit {limit}")]
    SiteLimit {
        /// Requested total sites.
        count: usize,
        /// Caller limit.
        limit: usize,
    },
    /// Cell lengths, squared lengths, face areas, or cell volume were not finite and strictly positive.
    #[error("cell lengths and derived geometric weights must be finite and strictly positive")]
    InvalidSpacing,
    /// Guide magnetic flux density contained a nonfinite component.
    #[error("guide magnetic flux density must be finite")]
    InvalidGuide,
    /// Permeability was not finite and strictly positive.
    #[error("permeability must be finite and strictly positive")]
    InvalidPermeability,
    /// An input or output slice length did not match the grid site count.
    #[error("expected {expected} field rows, received {actual}")]
    FieldShape {
        /// Grid site count.
        expected: usize,
        /// Supplied slice length.
        actual: usize,
    },
    /// Nonfinite floating-point value encountered in parameters, inputs, or arithmetic.
    #[error("nonfinite floating-point value during {0:?}")]
    NonFinite(HallCtStage),
}

/// Validated geometry and fixed-guide weights for coupled staggered CT fluid-magnetic tangents.
///
/// Stores only stack data and performs zero heap allocations during construction or evaluation.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FixedGuideTangent {
    extents: [usize; 3],
    plane: usize,
    sites: usize,
    spacing: [f64; 3],
    cell_volume: f64,
    hodge: [f64; 3],
    area: [f64; 3],
    guide: [f64; 3],
}

impl FixedGuideTangent {
    /// Validate periodic extents, positive cell spacings `[hx, hy, hz]` in m,
    /// uniform guide magnetic flux density `[gx, gy, gz]` in T, and `limits`.
    pub fn new(
        extents: [usize; 3],
        spacing: [f64; 3],
        guide: [f64; 3],
        limits: HallCtGridLimits,
    ) -> Result<Self, FluidTangentError> {
        if let Some(axis) = extents.iter().position(|&n| n == 0) {
            return Err(FluidTangentError::EmptyAxis { axis });
        }
        let [nx, ny, nz] = extents;
        let plane = nx
            .checked_mul(ny)
            .ok_or(FluidTangentError::SiteCountOverflow)?;
        let sites = plane
            .checked_mul(nz)
            .ok_or(FluidTangentError::SiteCountOverflow)?;
        if sites > limits.max_sites {
            return Err(FluidTangentError::SiteLimit {
                count: sites,
                limit: limits.max_sites,
            });
        }
        let [hx, hy, hz] = spacing;
        if !(hx.is_finite() && hy.is_finite() && hz.is_finite() && hx > 0.0 && hy > 0.0 && hz > 0.0)
        {
            return Err(FluidTangentError::InvalidSpacing);
        }
        let hodge = [hx * hx, hy * hy, hz * hz];
        let area = [hy * hz, hz * hx, hx * hy];
        let cell_volume = ScaledPairErr::from_f64(hx)
            .mul_exact(ScaledPairErr::from_f64(hy))
            .mul_exact(ScaledPairErr::from_f64(hz))
            .to_f64_checked(HallCtStage::Model)
            .map_err(|_| FluidTangentError::InvalidSpacing)?;
        let geom_ok = hodge
            .into_iter()
            .chain(area)
            .chain([cell_volume])
            .all(|v| v.is_finite() && v > 0.0);
        if !geom_ok {
            return Err(FluidTangentError::InvalidSpacing);
        }
        if !guide.into_iter().all(f64::is_finite) {
            return Err(FluidTangentError::InvalidGuide);
        }
        Ok(Self {
            extents,
            plane,
            sites,
            spacing,
            cell_volume,
            hodge,
            area,
            guide,
        })
    }

    /// Construct a fixed-guide tangent operator sharing the extents and spacings of `model`.
    pub fn from_model(model: &HallCtModel, guide: [f64; 3]) -> Result<Self, FluidTangentError> {
        Self::new(
            model.extents(),
            model.spacing(),
            guide,
            HallCtGridLimits {
                max_sites: model.site_count(),
            },
        )
    }

    /// Periodic site extents `[nx, ny, nz]` in x, y, z order.
    pub const fn extents(&self) -> [usize; 3] {
        self.extents
    }

    /// Total site count `nx * ny * nz`.
    pub const fn site_count(&self) -> usize {
        self.sites
    }

    /// Positive cell lengths `[hx, hy, hz]` in m.
    pub const fn spacing(&self) -> [f64; 3] {
        self.spacing
    }

    /// Cell volume `hx * hy * hz` in m^3.
    pub const fn cell_volume(&self) -> f64 {
        self.cell_volume
    }

    /// Uniform guide magnetic flux density `[gx, gy, gz]` in T.
    pub const fn guide(&self) -> [f64; 3] {
        self.guide
    }

    /// Face Hodge weights `[hx^2, hy^2, hz^2]`.
    pub const fn hodge_weights(&self) -> [f64; 3] {
        self.hodge
    }

    /// Face areas `[hy*hz, hz*hx, hx*hy]`.
    pub const fn face_areas(&self) -> [f64; 3] {
        self.area
    }

    fn check_vec_slice(&self, slice: &[[f64; 3]]) -> Result<(), FluidTangentError> {
        if slice.len() != self.sites {
            return Err(FluidTangentError::FieldShape {
                expected: self.sites,
                actual: slice.len(),
            });
        }
        for row in slice {
            for &v in row {
                if !v.is_finite() {
                    return Err(FluidTangentError::NonFinite(HallCtStage::Input));
                }
            }
        }
        Ok(())
    }

    fn check_scalar_slice(&self, slice: &[f64]) -> Result<(), FluidTangentError> {
        if slice.len() != self.sites {
            return Err(FluidTangentError::FieldShape {
                expected: self.sites,
                actual: slice.len(),
            });
        }
        for &v in slice {
            if !v.is_finite() {
                return Err(FluidTangentError::NonFinite(HallCtStage::Input));
            }
        }
        Ok(())
    }

    fn check_out_len(&self, actual: usize) -> Result<(), FluidTangentError> {
        if actual != self.sites {
            return Err(FluidTangentError::FieldShape {
                expected: self.sites,
                actual,
            });
        }
        Ok(())
    }

    #[inline]
    fn site_neighbors(&self, site: usize) -> ([usize; 3], [usize; 3]) {
        let [nx, ny, nz] = self.extents;
        let (xm, xp) = axis_neighbors(site, nx, 1);
        let (ym, yp) = axis_neighbors(site, ny, nx);
        let (zm, zp) = axis_neighbors(site, nz, self.plane);
        ([xm, ym, zm], [xp, yp, zp])
    }

    /// Compute edge current numerator `q = C^T (diag(h^2) b)` into `out`.
    ///
    /// Differences backward face fluxes before applying squared grid spacings in
    /// exponent-scaled arithmetic so adjacent fluxes on nonunit grids do not lose
    /// signal to premature weighting. Validates slice lengths and input finiteness
    /// before mutating `out`. If arithmetic overflows mid-pass
    /// (`FluidTangentError::NonFinite(HallCtStage::Operator)`), `out` contents are unspecified.
    pub fn current_numerator_into(
        &self,
        flux: &[[f64; 3]],
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.check_out_len(out.len())?;
        self.check_vec_slice(flux)?;
        let h2 = self.hodge_scaled_pair_err();
        for (site, out_row) in out.iter_mut().enumerate() {
            let (m, _) = self.site_neighbors(site);
            let mut row = [0.0; 3];
            for (a, slot) in row.iter_mut().enumerate() {
                let (j, k) = ((a + 1) % 3, (a + 2) % 3);
                let dj = ScaledPairErr::from_pair(exact_sum_pair(flux[site][k], -flux[m[j]][k]));
                let dk = ScaledPairErr::from_pair(exact_sum_pair(flux[site][j], -flux[m[k]][j]));
                *slot = ScaledPairErr::bilinear_diff(h2[k], dj, h2[j], dk)
                    .to_f64_checked(HallCtStage::Operator)
                    .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))?;
            }
            *out_row = row;
        }
        Ok(())
    }

    fn motion_weight_pairs(
        &self,
        scale_exp: i32,
        negate: bool,
    ) -> ([ScaledPair; 3], [ScaledPair; 3]) {
        let [hx, hy, hz] = self.spacing.map(ScaledVal::from_f64);
        let [gx, gy, gz] = self.guide.map(ScaledVal::from_f64);
        let adjust = |(a, b): (ScaledVal, ScaledVal)| {
            let mut a = a.scale_exp(scale_exp);
            let mut b = b.scale_exp(scale_exp);
            if negate {
                a = a.neg();
                b = b.neg();
            }
            (a, b)
        };
        let left = [
            adjust(exact_mul_pair(hx, gz)),
            adjust(exact_mul_pair(hy, gx)),
            adjust(exact_mul_pair(hz, gy)),
        ];
        let right = [
            adjust(exact_mul_pair(hx, gy)),
            adjust(exact_mul_pair(hy, gz)),
            adjust(exact_mul_pair(hz, gx)),
        ];
        (left, right)
    }

    fn motion_weights_scaled(
        &self,
        scale_exp: i32,
        negate: bool,
    ) -> ([ScaledPairErr; 3], [ScaledPairErr; 3]) {
        let (left, right) = self.motion_weight_pairs(scale_exp, negate);
        (
            left.map(ScaledPairErr::from_pair),
            right.map(ScaledPairErr::from_pair),
        )
    }

    fn areas_scaled(&self) -> [ScaledPairErr; 3] {
        let [hx, hy, hz] = self.spacing.map(ScaledVal::from_f64);
        [
            ScaledPairErr::from_pair(exact_mul_pair(hy, hz)),
            ScaledPairErr::from_pair(exact_mul_pair(hz, hx)),
            ScaledPairErr::from_pair(exact_mul_pair(hx, hy)),
        ]
    }

    fn eval_motional_into(
        &self,
        velocity: &[[f64; 3]],
        scale_exp: i32,
        negate: bool,
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.check_out_len(out.len())?;
        self.check_vec_slice(velocity)?;
        let ([lx, ly, lz], [rx, ry, rz]) = self.motion_weights_scaled(scale_exp, negate);
        for (site, out_row) in out.iter_mut().enumerate() {
            let ([xm, ym, zm], _) = self.site_neighbors(site);
            let [cx, cy, cz] = velocity[site];
            let [_, xy, xz] = velocity[xm];
            let [yx, _, yz] = velocity[ym];
            let [zx, zy, _] = velocity[zm];
            let pairs = [
                (lx, exact_sum_pair(cy, zy), rx, exact_sum_pair(cz, yz)),
                (ly, exact_sum_pair(cz, xz), ry, exact_sum_pair(cx, zx)),
                (lz, exact_sum_pair(cx, yx), rz, exact_sum_pair(cy, xy)),
            ];
            let mut row = [0.0; 3];
            for (slot, (wl, sl, wr, sr)) in row.iter_mut().zip(pairs) {
                let val = ScaledPairErr::bilinear_diff(
                    wl,
                    ScaledPairErr::from_pair(sl),
                    wr,
                    ScaledPairErr::from_pair(sr),
                );
                *slot = val
                    .to_f64_checked(HallCtStage::Operator)
                    .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))?;
            }
            *out_row = row;
        }
        Ok(())
    }

    /// Compute doubled motional edge voltage `m = 2 M u` into `out`.
    ///
    /// Uses shared exponent-scaled coupling weights consistent with [`Self::motional_emf_into`],
    /// [`Self::lorentz_load_doubled_into`], and [`Self::lorentz_force_into`].
    /// Validates slice lengths and input finiteness before mutating `out`. If arithmetic
    /// overflows mid-pass, `out` contents are unspecified.
    pub fn motional_voltage_doubled_into(
        &self,
        velocity: &[[f64; 3]],
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.eval_motional_into(velocity, 0, false, out)
    }

    /// Compute edge motional EMF `E_mot = -M u = -(1/2) m` into `out`.
    ///
    /// Uses `hall_ct`'s sign convention `db/dt = -C E`, so `-C E_mot = +(1/2) C m = +C (M u)`.
    /// Applies the exact `-0.5` factor to the coupling weights before banded summation so
    /// rounding midpoints are resolved without post-compression loss.
    /// Validates slice lengths and input finiteness before mutating `out`. If arithmetic
    /// overflows mid-pass, `out` contents are unspecified.
    pub fn motional_emf_into(
        &self,
        velocity: &[[f64; 3]],
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.eval_motional_into(velocity, -1, true, out)
    }

    /// Compute doubled ideal Faraday rate `C m` from doubled motional edge voltage `m` into `out`.
    ///
    /// Accumulates all four signed edge terms per face component exactly before rounding once
    /// to `f64`. The exact unrounded discrete curl satisfies `div(C m) = 0`; because each face
    /// component is rounded independently to `f64`, the rounded output can have nonzero discrete
    /// divergence when edge magnitudes differ widely (callers needing exact divergence cancellation
    /// should retain unrounded curl terms or check the divergence residual).
    /// Validates slice lengths and input finiteness before mutating `out`. If arithmetic
    /// overflows mid-pass, `out` contents are unspecified.
    pub fn ideal_faraday_rate_doubled_into(
        &self,
        motional_voltage_doubled: &[[f64; 3]],
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.check_out_len(out.len())?;
        self.check_vec_slice(motional_voltage_doubled)?;
        for (site, out_row) in out.iter_mut().enumerate() {
            let (_, [xp, yp, zp]) = self.site_neighbors(site);
            let c = motional_voltage_doubled[site];
            let x = motional_voltage_doubled[xp];
            let y = motional_voltage_doubled[yp];
            let z = motional_voltage_doubled[zp];
            *out_row = [
                exact_four_term_sum(y[2], -c[2], -z[1], c[1])?,
                exact_four_term_sum(z[0], -c[0], -x[2], c[2])?,
                exact_four_term_sum(x[1], -c[1], -y[0], c[0])?,
            ];
        }
        Ok(())
    }

    /// Compute doubled Lorentz face load `L = -2 M^T q` from edge current numerator `q` into `out`.
    ///
    /// Negative adjoint of [`Self::motional_voltage_doubled_into`], satisfying the exact
    /// unrounded stencil identity `<hodge(b), C m> + <u, L> = 0` when `q = C^T (diag(h^2) b)`.
    /// Uses the same exponent-scaled coupling weights as [`Self::lorentz_force_into`].
    /// Validates slice lengths and input finiteness before mutating `out`. If arithmetic
    /// overflows mid-pass, `out` contents are unspecified.
    pub fn lorentz_load_doubled_into(
        &self,
        current_numerator: &[[f64; 3]],
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.eval_lorentz_into(current_numerator, None, out)
    }

    /// Compute integrated Lorentz face force `F_L = L / (2 * permeability * cell_volume)` into `out`.
    ///
    /// Evaluates the scaled load and unrounded spacing product `2 * permeability * hx * hy * hz`
    /// in exponent-scaled arithmetic and resolves rounding-boundary intervals via exact
    /// numerator/denominator comparison so every output component is correctly rounded to
    /// nearest-even `f64` (including subnormal midpoints). Because the unrounded spacing product
    /// is used directly, dividing [`Self::lorentz_load_doubled_into`] by [`Self::cell_volume`]
    /// separately can differ for subnormal volumes.
    /// Validates `permeability`, slice lengths, and input finiteness before mutating `out`.
    /// If arithmetic overflows mid-pass, `out` contents are unspecified.
    pub fn lorentz_force_into(
        &self,
        current_numerator: &[[f64; 3]],
        permeability: f64,
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        if !(permeability.is_finite() && permeability > 0.0) {
            return Err(FluidTangentError::InvalidPermeability);
        }
        let [hx, hy, hz] = self.spacing.map(ScaledVal::from_f64);
        let two_mu = ScaledVal::from_f64(permeability).scale_exp(1);
        let vol = ScaledPairErr::from_pair(exact_mul_pair(hx, hy))
            .mul_exact(ScaledPairErr::from_f64(self.spacing[2]));
        let two_h = ScaledPairErr::from_f64(2.0)
            .mul_exact(ScaledPairErr::from_f64(permeability))
            .mul_exact(vol);
        let (den_terms, den_len) = exact_four_factor_terms(two_mu, hx, hy, hz);
        self.eval_lorentz_into(current_numerator, Some((two_h, &den_terms[..den_len])), out)
    }

    fn eval_lorentz_into(
        &self,
        current_numerator: &[[f64; 3]],
        divisor: Option<(ScaledPairErr, &[ScaledVal])>,
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.check_out_len(out.len())?;
        self.check_vec_slice(current_numerator)?;
        let (left_pairs, right_pairs) = self.motion_weight_pairs(0, false);
        let [lx_p, ly_p, lz_p] = left_pairs;
        let [rx_p, ry_p, rz_p] = right_pairs;
        for (site, out_row) in out.iter_mut().enumerate() {
            let (_, [xp, yp, zp]) = self.site_neighbors(site);
            let [cx, cy, cz] = current_numerator[site];
            let [_, xy, xz] = current_numerator[xp];
            let [yx, _, yz] = current_numerator[yp];
            let [zx, zy, _] = current_numerator[zp];
            let pairs = [
                (ry_p, exact_sum_pair(cy, zy), lz_p, exact_sum_pair(cz, yz)),
                (rz_p, exact_sum_pair(cz, xz), lx_p, exact_sum_pair(cx, zx)),
                (rx_p, exact_sum_pair(cx, yx), ly_p, exact_sum_pair(cy, xy)),
            ];
            let mut row = [0.0; 3];
            for (slot, (wl, sl, wr, sr)) in row.iter_mut().zip(pairs) {
                let num = ScaledPairErr::bilinear_diff(
                    ScaledPairErr::from_pair(wl),
                    ScaledPairErr::from_pair(sl),
                    ScaledPairErr::from_pair(wr),
                    ScaledPairErr::from_pair(sr),
                );
                *slot = if let Some((den_approx, den_terms)) = divisor {
                    round_exact_ratio(
                        num.div_exact(den_approx),
                        || exact_bilinear_diff_terms(wl, sl, wr, sr),
                        den_terms,
                        HallCtStage::Operator,
                    )
                    .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))?
                } else {
                    num.to_f64_checked(HallCtStage::Operator)
                        .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))?
                };
            }
            *out_row = row;
        }
        Ok(())
    }

    /// Compute integrated face-velocity divergence `div(A u)` into `out`.
    ///
    /// Evaluates the three area-weighted directional differences jointly via exact banded
    /// dot summation so cross-axis cancellation precedes rounding to `f64`.
    /// Validates slice lengths and input finiteness before mutating `out`. If arithmetic
    /// overflows mid-pass, `out` contents are unspecified.
    pub fn velocity_divergence_into(
        &self,
        velocity: &[[f64; 3]],
        out: &mut [f64],
    ) -> Result<(), FluidTangentError> {
        self.check_out_len(out.len())?;
        self.check_vec_slice(velocity)?;
        let [ax, ay, az] = self.areas_scaled();
        for (site, out_val) in out.iter_mut().enumerate() {
            let (_, [xp, yp, zp]) = self.site_neighbors(site);
            let [cx, cy, cz] = velocity[site];
            let dx = ScaledPairErr::from_pair(exact_sum_pair(velocity[xp][0], -cx));
            let dy = ScaledPairErr::from_pair(exact_sum_pair(velocity[yp][1], -cy));
            let dz = ScaledPairErr::from_pair(exact_sum_pair(velocity[zp][2], -cz));
            *out_val = ScaledPairErr::dot_exact(&[(ax, dx), (ay, dy), (az, dz)])
                .to_f64_checked(HallCtStage::Operator)
                .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))?;
        }
        Ok(())
    }

    /// Compute integrated face pressure force `A * d^T p` into `out`.
    ///
    /// Exact unrounded stencil adjoint of [`Self::velocity_divergence_into`], satisfying
    /// `<u, pressure_force(p)> = <p, velocity_divergence(u)>` before independent per-entry
    /// `f64` rounding.
    /// Validates slice lengths and input finiteness before mutating `out`. If arithmetic
    /// overflows mid-pass, `out` contents are unspecified.
    pub fn pressure_force_into(
        &self,
        pressure: &[f64],
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.check_out_len(out.len())?;
        self.check_scalar_slice(pressure)?;
        let areas = self.areas_scaled();
        for (site, out_row) in out.iter_mut().enumerate() {
            let ([xm, ym, zm], _) = self.site_neighbors(site);
            let p = pressure[site];
            let partners = [pressure[xm], pressure[ym], pressure[zm]];
            let mut row = [0.0; 3];
            for a in 0..3 {
                let diff = ScaledPairErr::from_pair(exact_sum_pair(partners[a], -p));
                row[a] = areas[a]
                    .mul_exact(diff)
                    .to_f64_checked(HallCtStage::Operator)
                    .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))?;
            }
            *out_row = row;
        }
        Ok(())
    }

    /// Compute integrated face viscous force numerator `-sum_b A_b^2 d^T_b d_b u` into `out`.
    ///
    /// Accumulates all signed area-squared neighbor and center terms across all three axes
    /// in a single exact banded trilinear sum before rounding once to `f64`, preventing
    /// premature compression of cancelling multi-scale terms.
    /// Validates slice lengths and input finiteness before mutating `out`. If arithmetic
    /// overflows mid-pass, `out` contents are unspecified.
    pub fn viscous_force_into(
        &self,
        velocity: &[[f64; 3]],
        out: &mut [[f64; 3]],
    ) -> Result<(), FluidTangentError> {
        self.check_out_len(out.len())?;
        self.check_vec_slice(velocity)?;
        let [hx, hy, hz] = self.spacing.map(ScaledVal::from_f64);
        let areas = [
            exact_mul_pair(hy, hz),
            exact_mul_pair(hz, hx),
            exact_mul_pair(hx, hy),
        ];
        let mut noop = || Ok(());
        for (site, out_row) in out.iter_mut().enumerate() {
            let ([xm, ym, zm], [xp, yp, zp]) = self.site_neighbors(site);
            let c = velocity[site];
            let mut row = [0.0; 3];
            for (a, slot) in row.iter_mut().enumerate() {
                let neg_two_c = ScaledVal::from_f64(c[a]).scale_exp(1).neg();
                let axis_terms = [
                    (
                        areas[0],
                        [
                            ScaledVal::from_f64(velocity[xp][a]),
                            ScaledVal::from_f64(velocity[xm][a]),
                            neg_two_c,
                        ],
                    ),
                    (
                        areas[1],
                        [
                            ScaledVal::from_f64(velocity[yp][a]),
                            ScaledVal::from_f64(velocity[ym][a]),
                            neg_two_c,
                        ],
                    ),
                    (
                        areas[2],
                        [
                            ScaledVal::from_f64(velocity[zp][a]),
                            ScaledVal::from_f64(velocity[zm][a]),
                            neg_two_c,
                        ],
                    ),
                ];
                let mut peak: Option<i32> = None;
                for (area, vals) in axis_terms {
                    for v in vals {
                        if v.m != 0.0 {
                            let e = 2 * area.0.e + v.e + 4;
                            peak = Some(peak.map_or(e, |p| p.max(e)));
                        }
                    }
                }
                let Some(initial_peak) = peak else {
                    *slot = 0.0;
                    continue;
                };
                let sum = run_banded_sum(initial_peak, ScaledVal::ZERO, &mut noop, |band| {
                    for (area, vals) in axis_terms {
                        for v in vals {
                            if v.m != 0.0 {
                                band.add_trilinear(area, area, (v, ScaledVal::ZERO));
                            }
                        }
                    }
                })
                .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))?;
                *slot = sum
                    .to_f64_checked(HallCtStage::Operator)
                    .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))?;
            }
            *out_row = row;
        }
        Ok(())
    }

    fn hodge_exact_pairs(&self) -> [(ScaledVal, ScaledVal); 3] {
        self.spacing.map(|h| {
            let s = ScaledVal::from_f64(h);
            exact_mul_pair(s, s)
        })
    }

    fn hodge_scaled_pair_err(&self) -> [ScaledPairErr; 3] {
        self.hodge_exact_pairs().map(ScaledPairErr::from_pair)
    }

    /// Compute nonnegative viscous dissipation quadratic form `sum_s sum_b ||A_b d_b u||^2`.
    ///
    /// Evaluates each difference and squared face-area weight in exponent-scaled arithmetic
    /// and accumulates with exact banded summation before rounding once to `f64`, preventing
    /// intermediate underflow or overflow of representable terms.
    pub fn viscous_loss(&self, velocity: &[[f64; 3]]) -> Result<f64, FluidTangentError> {
        self.check_vec_slice(velocity)?;
        let [hx, hy, hz] = self.spacing.map(ScaledVal::from_f64);
        let areas = [
            exact_mul_pair(hy, hz),
            exact_mul_pair(hz, hx),
            exact_mul_pair(hx, hy),
        ];
        let mut peak: Option<i32> = None;
        for site in 0..self.sites {
            let (_, [xp, yp, zp]) = self.site_neighbors(site);
            let c = velocity[site];
            for (area, partner) in [
                (areas[0], velocity[xp]),
                (areas[1], velocity[yp]),
                (areas[2], velocity[zp]),
            ] {
                for a in 0..3 {
                    let (d0, _) = exact_sum_pair(partner[a], -c[a]);
                    if d0.m != 0.0 {
                        let e = 2 * (area.0.e + d0.e) + 4;
                        peak = Some(peak.map_or(e, |p| p.max(e)));
                    }
                }
            }
        }
        let Some(initial_peak) = peak else {
            return Ok(0.0);
        };
        let mut noop = || Ok(());
        let sum = run_banded_sum(initial_peak, ScaledVal::ZERO, &mut noop, |band| {
            for site in 0..self.sites {
                let (_, [xp, yp, zp]) = self.site_neighbors(site);
                let c = velocity[site];
                for (area, partner) in [
                    (areas[0], velocity[xp]),
                    (areas[1], velocity[yp]),
                    (areas[2], velocity[zp]),
                ] {
                    for a in 0..3 {
                        let d = exact_sum_pair(partner[a], -c[a]);
                        if d.0.m == 0.0 && d.1.m == 0.0 {
                            continue;
                        }
                        // Accumulate (area * d)^2 = sum (a_i * d_j) * (a_k * d_l) without intermediate rounding.
                        let mut terms = [ScaledVal::ZERO; 8];
                        let mut count = 0usize;
                        for ai in [area.0, area.1] {
                            for dj in [d.0, d.1] {
                                if ai.m != 0.0 && dj.m != 0.0 {
                                    let (p0, p1) = exact_mul_pair(ai, dj);
                                    terms[count] = p0;
                                    terms[count + 1] = p1;
                                    count += 2;
                                }
                            }
                        }
                        for i in 0..count {
                            for j in 0..count {
                                let (q0, q1) = exact_mul_pair(terms[i], terms[j]);
                                band.add_scaled(q0);
                                band.add_scaled(q1);
                            }
                        }
                    }
                }
            }
        })
        .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Energy))?;
        sum.to_f64_checked(HallCtStage::Energy)
            .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Energy))
    }

    /// Vector inner product `<lhs, rhs>` evaluated in exponent-scaled exact banded summation
    /// before rounding once to `f64`.
    pub fn vector_inner_product(
        &self,
        lhs: &[[f64; 3]],
        rhs: &[[f64; 3]],
    ) -> Result<f64, FluidTangentError> {
        self.check_vec_slice(lhs)?;
        self.check_vec_slice(rhs)?;
        let mut peak: Option<i32> = None;
        for (l, r) in lhs.iter().zip(rhs) {
            for a in 0..3 {
                let (sl, sr) = (ScaledVal::from_f64(l[a]), ScaledVal::from_f64(r[a]));
                if sl.m != 0.0 && sr.m != 0.0 {
                    let e = sl.e + sr.e + 2;
                    peak = Some(peak.map_or(e, |p| p.max(e)));
                }
            }
        }
        let Some(initial_peak) = peak else {
            return Ok(0.0);
        };
        let mut noop = || Ok(());
        let sum = run_banded_sum(initial_peak, ScaledVal::ZERO, &mut noop, |band| {
            for (l, r) in lhs.iter().zip(rhs) {
                for a in 0..3 {
                    let (sl, sr) = (ScaledVal::from_f64(l[a]), ScaledVal::from_f64(r[a]));
                    if sl.m != 0.0 && sr.m != 0.0 {
                        let (p0, p1) = exact_mul_pair(sl, sr);
                        band.add_scaled(p0);
                        band.add_scaled(p1);
                    }
                }
            }
        })
        .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Energy))?;
        sum.to_f64_checked(HallCtStage::Energy)
            .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Energy))
    }

    /// Hodge-weighted inner product `<diag(h^2) lhs, rhs>` evaluated symmetrically in
    /// exponent-scaled exact banded summation before rounding once to `f64`.
    pub fn hodge_inner_product(
        &self,
        lhs: &[[f64; 3]],
        rhs: &[[f64; 3]],
    ) -> Result<f64, FluidTangentError> {
        self.check_vec_slice(lhs)?;
        self.check_vec_slice(rhs)?;
        let h2 = self.hodge_exact_pairs();
        let mut peak: Option<i32> = None;
        for (l, r) in lhs.iter().zip(rhs) {
            for a in 0..3 {
                let (sl, sr) = (ScaledVal::from_f64(l[a]), ScaledVal::from_f64(r[a]));
                if sl.m != 0.0 && sr.m != 0.0 {
                    let e = h2[a].0.e + sl.e + sr.e + 3;
                    peak = Some(peak.map_or(e, |p| p.max(e)));
                }
            }
        }
        let Some(initial_peak) = peak else {
            return Ok(0.0);
        };
        let mut noop = || Ok(());
        let sum = run_banded_sum(initial_peak, ScaledVal::ZERO, &mut noop, |band| {
            for (l, r) in lhs.iter().zip(rhs) {
                for a in 0..3 {
                    let (sl, sr) = (ScaledVal::from_f64(l[a]), ScaledVal::from_f64(r[a]));
                    if sl.m != 0.0 && sr.m != 0.0 {
                        band.add_trilinear(h2[a], (sl, ScaledVal::ZERO), (sr, ScaledVal::ZERO));
                    }
                }
            }
        })
        .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Energy))?;
        sum.to_f64_checked(HallCtStage::Energy)
            .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Energy))
    }

    /// Scalar inner product `<lhs, rhs>` evaluated in exponent-scaled exact banded summation
    /// before rounding once to `f64`.
    pub fn scalar_inner_product(&self, lhs: &[f64], rhs: &[f64]) -> Result<f64, FluidTangentError> {
        self.check_scalar_slice(lhs)?;
        self.check_scalar_slice(rhs)?;
        let mut peak: Option<i32> = None;
        for (&l, &r) in lhs.iter().zip(rhs) {
            let (sl, sr) = (ScaledVal::from_f64(l), ScaledVal::from_f64(r));
            if sl.m != 0.0 && sr.m != 0.0 {
                let e = sl.e + sr.e + 2;
                peak = Some(peak.map_or(e, |p| p.max(e)));
            }
        }
        let Some(initial_peak) = peak else {
            return Ok(0.0);
        };
        let mut noop = || Ok(());
        let sum = run_banded_sum(initial_peak, ScaledVal::ZERO, &mut noop, |band| {
            for (&l, &r) in lhs.iter().zip(rhs) {
                let (sl, sr) = (ScaledVal::from_f64(l), ScaledVal::from_f64(r));
                if sl.m != 0.0 && sr.m != 0.0 {
                    let (p0, p1) = exact_mul_pair(sl, sr);
                    band.add_scaled(p0);
                    band.add_scaled(p1);
                }
            }
        })
        .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Energy))?;
        sum.to_f64_checked(HallCtStage::Energy)
            .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Energy))
    }
}

#[inline]
const fn axis_neighbors(site: usize, extent: usize, stride: usize) -> (usize, usize) {
    let last = extent - 1;
    let coord = (site / stride) % extent;
    let wrap = stride * last;
    let minus = if coord == 0 {
        site + wrap
    } else {
        site - stride
    };
    let plus = if coord == last {
        site - wrap
    } else {
        site + stride
    };
    (minus, plus)
}

#[inline]
fn exact_four_term_sum(a: f64, b: f64, c: f64, d: f64) -> Result<f64, FluidTangentError> {
    let mut sum = StackExactSum::new();
    sum.add(a);
    sum.add(b);
    sum.add(c);
    sum.add(d);
    sum.div_u64_to_f64(1, HallCtStage::Operator)
        .map_err(|_| FluidTangentError::NonFinite(HallCtStage::Operator))
}

fn exact_four_factor_terms(
    a: ScaledVal,
    b: ScaledVal,
    c: ScaledVal,
    d: ScaledVal,
) -> ([ScaledVal; 8], usize) {
    let (ab0, ab1) = exact_mul_pair(a, b);
    let (cd0, cd1) = exact_mul_pair(c, d);
    let mut out = [ScaledVal::ZERO; 8];
    let mut n = 0usize;
    for x in [ab0, ab1] {
        for y in [cd0, cd1] {
            if x.m != 0.0 && y.m != 0.0 {
                let (p0, p1) = exact_mul_pair(x, y);
                if p0.m != 0.0 {
                    out[n] = p0;
                    n += 1;
                }
                if p1.m != 0.0 {
                    out[n] = p1;
                    n += 1;
                }
            }
        }
    }
    (out, n)
}

fn exact_bilinear_diff_terms(
    wl: (ScaledVal, ScaledVal),
    sl: (ScaledVal, ScaledVal),
    wr: (ScaledVal, ScaledVal),
    sr: (ScaledVal, ScaledVal),
) -> ([ScaledVal; 32], usize) {
    let mut out = [ScaledVal::ZERO; 32];
    let mut n = 0usize;
    for (w, s, negate) in [(wl, sl, false), (wr, sr, true)] {
        for wi in [w.0, w.1] {
            for sj in [s.0, s.1] {
                if wi.m != 0.0 && sj.m != 0.0 {
                    let (p0, p1) = exact_mul_pair(wi, sj);
                    for p in [p0, p1] {
                        if p.m != 0.0 {
                            out[n] = if negate { p.neg() } else { p };
                            n += 1;
                        }
                    }
                }
            }
        }
    }
    (out, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cert::ct_induction::tangent::{Shape, evaluate};
    use crate::hall_ct::{HallCtSpec, operator::max_divergence_for_extents};

    fn synthetic_fields(sites: usize) -> (Vec<[i16; 3]>, Vec<[i16; 3]>, Vec<i16>) {
        let mut velocity = Vec::with_capacity(sites);
        let mut flux = Vec::with_capacity(sites);
        let mut pressure = Vec::with_capacity(sites);
        for s in 0..sites {
            let k = s as i16;
            velocity.push([
                ((k.wrapping_mul(7) + 3) % 13) - 6,
                ((k.wrapping_mul(11) + 5) % 15) - 7,
                ((k.wrapping_mul(5) + 1) % 11) - 5,
            ]);
            flux.push([
                ((k.wrapping_mul(13) + 2) % 17) - 8,
                ((k.wrapping_mul(3) + 9) % 19) - 9,
                ((k.wrapping_mul(17) + 4) % 13) - 6,
            ]);
            pressure.push(((k.wrapping_mul(19) + 7) % 21) - 10);
        }
        (velocity, flux, pressure)
    }

    #[test]
    fn operators_match_native_ct_replay_bit_for_bit_and_satisfy_exact_work_identities() {
        for (extents, axis_lengths, guide_i16) in [
            ([3, 2, 4], [2_u8, 3, 5], [3_i16, -5, 7]),
            ([2, 3, 2], [4, 1, 2], [-2, 4, -1]),
            ([1, 3, 2], [3, 2, 4], [5, -3, 2]),
        ] {
            let sites = extents[0] * extents[1] * extents[2];
            let (u_i16, b_i16, p_i16) = synthetic_fields(sites);
            let shape = Shape::new(extents, sites as u32).unwrap();
            let exact = evaluate(shape, axis_lengths, &u_i16, &b_i16, &p_i16, guide_i16).unwrap();

            let spacing = axis_lengths.map(f64::from);
            let guide = guide_i16.map(f64::from);
            let op = FixedGuideTangent::new(
                extents,
                spacing,
                guide,
                HallCtGridLimits { max_sites: sites },
            )
            .unwrap();
            assert_eq!(op.extents(), extents);
            assert_eq!(op.site_count(), sites);
            assert_eq!(op.spacing(), spacing);
            assert_eq!(op.guide(), guide);

            let u: Vec<[f64; 3]> = u_i16.iter().map(|r| r.map(f64::from)).collect();
            let b: Vec<[f64; 3]> = b_i16.iter().map(|r| r.map(f64::from)).collect();
            let p: Vec<f64> = p_i16.iter().map(|&v| f64::from(v)).collect();

            let mut q = vec![[0.0; 3]; sites];
            let mut m = vec![[0.0; 3]; sites];
            let mut emf = vec![[0.0; 3]; sites];
            let mut cm = vec![[0.0; 3]; sites];
            let mut c_emf = vec![[0.0; 3]; sites];
            let mut l = vec![[0.0; 3]; sites];
            let mut force = vec![[0.0; 3]; sites];
            let mut div_u = vec![0.0; sites];
            let mut p_force = vec![[0.0; 3]; sites];
            let mut v_force = vec![[0.0; 3]; sites];

            op.current_numerator_into(&b, &mut q).unwrap();
            op.motional_voltage_doubled_into(&u, &mut m).unwrap();
            op.motional_emf_into(&u, &mut emf).unwrap();
            op.ideal_faraday_rate_doubled_into(&m, &mut cm).unwrap();
            op.ideal_faraday_rate_doubled_into(&emf, &mut c_emf)
                .unwrap();
            op.lorentz_load_doubled_into(&q, &mut l).unwrap();
            op.lorentz_force_into(&q, 0.25, &mut force).unwrap();
            op.velocity_divergence_into(&u, &mut div_u).unwrap();
            op.pressure_force_into(&p, &mut p_force).unwrap();
            op.viscous_force_into(&u, &mut v_force).unwrap();
            let v_loss = op.viscous_loss(&u).unwrap();

            for s in 0..sites {
                assert_eq!(q[s], exact.current_numerators[s].map(|v| v as f64));
                assert_eq!(emf[s], m[s].map(|v| -0.5 * v));
                assert_eq!(cm[s], exact.ideal_rate_numerators[s].map(|v| v as f64));
                assert_eq!(c_emf[s].map(|v| -v), cm[s].map(|v| 0.5 * v));
                assert_eq!(l[s], exact.lorentz_numerators[s].map(|v| v as f64));
            }
            assert_eq!(v_loss, exact.work.viscous_loss_numerator as f64);
            assert!(v_loss >= 0.0);

            // Exact discrete divergence-free ideal Faraday rate.
            assert_eq!(max_divergence_for_extents(extents, &cm).unwrap(), 0.0);

            // Exact discrete work-pairing and energy-exchange cancellation identities.
            let mag_rate_work = op.hodge_inner_product(&b, &cm).unwrap();
            let edge_work = op.vector_inner_product(&q, &m).unwrap();
            let lorentz_work = op.vector_inner_product(&u, &l).unwrap();
            assert_eq!(mag_rate_work, edge_work);
            assert_eq!(edge_work, exact.work.ideal_edge_work_numerator as f64);
            assert_eq!(
                mag_rate_work,
                exact.work.ideal_magnetic_work_numerator as f64
            );
            assert_eq!(lorentz_work, exact.work.lorentz_work_numerator as f64);
            assert_eq!(mag_rate_work + lorentz_work, 0.0);

            // Physical force scaling: F_L = L / (2 * mu * V).
            let two_h = 2.0 * 0.25 * op.cell_volume();
            for s in 0..sites {
                for a in 0..3 {
                    assert_eq!(force[s][a], l[s][a] / two_h);
                }
            }

            let p_work_u = op.vector_inner_product(&u, &p_force).unwrap();
            let p_work_div = op.scalar_inner_product(&p, &div_u).unwrap();
            assert_eq!(p_work_u, p_work_div);
            assert_eq!(
                p_work_div,
                exact.work.pressure_divergence_work_numerator as f64
            );
            assert_eq!(p_work_u, exact.work.pressure_force_work_numerator as f64);

            let v_work = op.vector_inner_product(&u, &v_force).unwrap();
            assert_eq!(v_work, exact.work.viscous_force_work_numerator as f64);
            assert_eq!(v_work + v_loss, 0.0);
        }
    }

    #[test]
    fn from_model_and_fail_closed_validation_boundaries() {
        let spec = HallCtSpec {
            extents: [2, 2, 2],
            spacing: [1.0, 2.0, 0.5],
            hall_coefficient: vec![1.0; 8],
            resistivity: 0.0,
        };
        let model = spec.build(HallCtGridLimits { max_sites: 8 }).unwrap();
        let op = FixedGuideTangent::from_model(&model, [0.0, 0.0, 1.5]).unwrap();
        assert_eq!(op.site_count(), 8);
        assert_eq!(op.cell_volume(), 1.0);
        assert_eq!(op.hodge_weights(), [1.0, 4.0, 0.25]);
        assert_eq!(op.face_areas(), [1.0, 0.5, 2.0]);

        let limits = HallCtGridLimits { max_sites: 16 };
        assert_eq!(
            FixedGuideTangent::new([2, 0, 2], [1.0; 3], [0.0; 3], limits),
            Err(FluidTangentError::EmptyAxis { axis: 1 })
        );
        assert_eq!(
            FixedGuideTangent::new([usize::MAX, 2, 1], [1.0; 3], [0.0; 3], limits),
            Err(FluidTangentError::SiteCountOverflow)
        );
        assert_eq!(
            FixedGuideTangent::new([3, 3, 3], [1.0; 3], [0.0; 3], limits),
            Err(FluidTangentError::SiteLimit {
                count: 27,
                limit: 16,
            })
        );
        assert_eq!(
            FixedGuideTangent::new([2, 2, 2], [1e200, 1.0, 1.0], [0.0; 3], limits),
            Err(FluidTangentError::InvalidSpacing)
        );
        assert_eq!(
            FixedGuideTangent::new([2, 2, 2], [1e200, 1e-200, 1.0], [1e200, 0.0, 0.0], limits),
            Err(FluidTangentError::InvalidSpacing)
        );
        assert_eq!(
            FixedGuideTangent::new(
                [2, 2, 2],
                [1.0, 1.0, 1.0],
                [0.0, 0.0, f64::INFINITY],
                limits
            ),
            Err(FluidTangentError::InvalidGuide)
        );
        // Exponent-scaled coupling preserves exact force even when h_i * g_j alone would underflow.
        let extreme_guide = FixedGuideTangent::new(
            [1, 1, 1],
            [2.0_f64.powi(-500), 1.0, 1.0],
            [0.0, 0.0, 2.0_f64.powi(-600)],
            limits,
        )
        .unwrap();
        let mut extreme_force = [[0.0; 3]; 1];
        extreme_guide
            .lorentz_force_into(&[[2.0_f64.powi(600), 0.0, 0.0]], 1.0, &mut extreme_force)
            .unwrap();
        assert_eq!(extreme_force[0][1], -1.0);

        // Subnormal coupling weight gives consistent doubled load and physical Lorentz force.
        let sub_coupling = FixedGuideTangent::new(
            [1, 1, 1],
            [1.0, 1.5 * 2.0_f64.powi(-500), 1.0],
            [0.0, 0.0, 2.0_f64.powi(-574)],
            limits,
        )
        .unwrap();
        let sub_q = [[0.0, 2.0_f64.powi(574), 0.0]];
        let mut sub_load = [[0.0; 3]; 1];
        let mut sub_force = [[0.0; 3]; 1];
        sub_coupling
            .lorentz_load_doubled_into(&sub_q, &mut sub_load)
            .unwrap();
        sub_coupling
            .lorentz_force_into(&sub_q, 1.0, &mut sub_force)
            .unwrap();
        assert_eq!(sub_load[0][0] / (2.0 * sub_coupling.cell_volume()), 1.0);
        assert_eq!(sub_force[0][0], 1.0);

        // Subnormal squared area weight preserves exact viscous work-loss identity.
        let sub_visc = FixedGuideTangent::new(
            [2, 1, 1],
            [1.0, 1.25 * 2.0_f64.powi(-269), 2.0_f64.powi(-268)],
            [0.0; 3],
            limits,
        )
        .unwrap();
        let sub_u = [[0.0; 3], [2.0_f64.powi(537), 0.0, 0.0]];
        let mut sub_vf = [[0.0; 3]; 2];
        sub_visc.viscous_force_into(&sub_u, &mut sub_vf).unwrap();
        let sub_v_work = sub_visc.vector_inner_product(&sub_u, &sub_vf).unwrap();
        let sub_v_loss = sub_visc.viscous_loss(&sub_u).unwrap();
        assert_eq!(sub_v_loss, 3.125);
        assert_eq!(sub_v_work, -3.125);
        assert_eq!(sub_v_work + sub_v_loss, 0.0);

        // Four-term exact curl summation preserves cancellation and exact discrete div(C m) = 0.
        let cancel_grid = FixedGuideTangent::new([2, 2, 3], [1.0; 3], [0.0; 3], limits).unwrap();
        let big = 2.0_f64.powi(55);
        let mut voltage = Vec::with_capacity(12);
        for t in [-1.0, 1.0, 0.0] {
            voltage.extend_from_slice(&[
                [0.0, t, 0.0],
                [0.0, big, 0.0],
                [big, 0.0, 0.0],
                [-big, -big, 0.0],
            ]);
        }
        let mut curl_out = vec![[0.0; 3]; 12];
        cancel_grid
            .ideal_faraday_rate_doubled_into(&voltage, &mut curl_out)
            .unwrap();
        assert_eq!(curl_out[0][2], 1.0);
        assert_eq!(
            max_divergence_for_extents([2, 2, 3], &curl_out).unwrap(),
            0.0
        );

        // Subnormal intermediate area matches HallCtModel::cell_volume() via exact ScaledPairErr.
        let sub_vol_spec = HallCtSpec {
            extents: [1, 1, 1],
            spacing: [1.125 * 2.0_f64.powi(-537), 1.125 * 2.0_f64.powi(-537), 0.5],
            hall_coefficient: vec![0.0],
            resistivity: 0.0,
        };
        let sub_vol_model = sub_vol_spec
            .build(HallCtGridLimits { max_sites: 1 })
            .unwrap();
        let sub_vol_op = FixedGuideTangent::from_model(&sub_vol_model, [0.0; 3]).unwrap();
        assert_eq!(sub_vol_op.cell_volume(), sub_vol_model.cell_volume());
        assert!(sub_vol_op.cell_volume() > 0.0);

        // Independent per-face f64 rounding of curl components can leave a nonzero rounded
        // divergence even though the unrounded stencil satisfies div(C m) = 0.
        let round_div_grid = FixedGuideTangent::new([2, 2, 1], [1.0; 3], [0.0; 3], limits).unwrap();
        let z_volt = [
            [0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0],
            [0.0, 0.0, big],
            [0.0, 0.0, big],
        ];
        let mut round_curl = [[0.0; 3]; 4];
        round_div_grid
            .ideal_faraday_rate_doubled_into(&z_volt, &mut round_curl)
            .unwrap();
        assert_eq!(round_curl[0], [big, -1.0, 0.0]);
        assert_eq!(round_curl[1], [big, 1.0, 0.0]);
        assert_eq!(round_curl[2], [-big, 0.0, 0.0]);
        assert_eq!(
            max_divergence_for_extents([2, 2, 1], &round_curl).unwrap(),
            1.0
        );

        // Joint dot_exact preserves cross-axis velocity_divergence cancellation and pressure work.
        let h_eps = 1.0 + 2.0_f64.powi(-52);
        let div_grid =
            FixedGuideTangent::new([2, 2, 1], [h_eps, h_eps, h_eps], [0.0; 3], limits).unwrap();
        let mut div_u_in = [[0.0; 3]; 4];
        div_u_in[0][0] = -1.0;
        div_u_in[1][0] = 2.0_f64.powi(200);
        div_u_in[2][1] = -2.0_f64.powi(200);
        let mut div_out = [0.0; 4];
        div_grid
            .velocity_divergence_into(&div_u_in, &mut div_out)
            .unwrap();
        assert_eq!(div_out[0], div_grid.face_areas()[0]);
        let unit_p = [1.0, 0.0, 0.0, 0.0];
        let mut pf_out = [[0.0; 3]; 4];
        div_grid.pressure_force_into(&unit_p, &mut pf_out).unwrap();
        assert_eq!(
            div_grid.vector_inner_product(&div_u_in, &pf_out).unwrap(),
            div_grid.scalar_inner_product(&unit_p, &div_out).unwrap()
        );

        // Multi-scale cross-axis viscous cancellation preserves exact center contribution (-4).
        let visc3_grid = FixedGuideTangent::new([3, 3, 1], [1.0; 3], [0.0; 3], limits).unwrap();
        let mut visc3_u = [[0.0; 3]; 9];
        // Center is (1, 1) -> index 4; x-neighbors are (0,1)=3, (2,1)=5; y-neighbors are (1,0)=1, (1,2)=7.
        visc3_u[4][0] = 1.0;
        visc3_u[3][0] = 2.0_f64.powi(120);
        visc3_u[5][0] = 2.0_f64.powi(60);
        visc3_u[1][0] = -2.0_f64.powi(120);
        visc3_u[7][0] = -2.0_f64.powi(60);
        let mut visc3_f = [[0.0; 3]; 9];
        visc3_grid
            .viscous_force_into(&visc3_u, &mut visc3_f)
            .unwrap();
        assert_eq!(visc3_f[4][0], -4.0);

        // Pre-scaled motional_emf_into resolves the overflow midpoint cleanly to -f64::MAX.
        let emf_ov_grid =
            FixedGuideTangent::new([1, 1, 2], [1.0; 3], [0.0, 1.0, 2.0], limits).unwrap();
        let emf_ov_u = [[0.0, f64::MAX, 1.0], [0.0, 2.0_f64.powi(970), 1.0]];
        let mut emf_ov_out = [[0.0; 3]; 2];
        emf_ov_grid
            .motional_emf_into(&emf_ov_u, &mut emf_ov_out)
            .unwrap();
        assert_eq!(emf_ov_out[0][0], -f64::MAX);

        // Exact ratio resolution in lorentz_force_into resolves a subnormal midpoint upward to min_subnormal.
        let s = 1.0 + 2.0_f64.powi(-52);
        let sub_mid_grid = FixedGuideTangent::new(
            [1, 1, 1],
            [s, 1.0, 1.0],
            [0.0, -2.0_f64.powi(-650), s * 2.0_f64.powi(-537)],
            limits,
        )
        .unwrap();
        let sub_mid_q = [[0.0, s * 2.0_f64.powi(-538), 2.0_f64.powi(-650)]];
        let mut sub_mid_force = [[0.0; 3]; 1];
        sub_mid_grid
            .lorentz_force_into(&sub_mid_q, s, &mut sub_mid_force)
            .unwrap();
        assert_eq!(sub_mid_force[0][0], f64::from_bits(1));
        // Representable viscous loss survives intermediate diff^2 underflow and matches -<u, V u>.
        let wide_visc = FixedGuideTangent::new(
            [2, 1, 1],
            [1.0, 2.0_f64.powi(250), 2.0_f64.powi(250)],
            [0.0; 3],
            limits,
        )
        .unwrap();
        let tiny_u = [[0.0, 0.0, 0.0], [2.0_f64.powi(-550), 0.0, 0.0]];
        let mut tiny_vf = [[0.0; 3]; 2];
        wide_visc.viscous_force_into(&tiny_u, &mut tiny_vf).unwrap();
        let tiny_v_work = wide_visc.vector_inner_product(&tiny_u, &tiny_vf).unwrap();
        let tiny_v_loss = wide_visc.viscous_loss(&tiny_u).unwrap();
        assert_eq!(tiny_v_loss, 2.0_f64.powi(-99));
        assert_eq!(tiny_v_work + tiny_v_loss, 0.0);

        // Adjacent fluxes on a nonunit grid preserve current when differenced before weighting.
        let nonunit = FixedGuideTangent::new([2, 1, 1], [1.0, 1.0, 3.0], [0.0; 3], limits).unwrap();
        let adj_flux = [
            [0.0, 0.0, 1.0 - 2.0_f64.powi(-52)],
            [0.0, 0.0, 1.0 - 2.0_f64.powi(-53)],
        ];
        let mut adj_q = [[0.0; 3]; 2];
        nonunit
            .current_numerator_into(&adj_flux, &mut adj_q)
            .unwrap();
        assert_eq!(adj_q[0][1], 9.0 * 2.0_f64.powi(-53));
        assert_eq!(adj_q[1][1], -9.0 * 2.0_f64.powi(-53));

        // Exponent-scaled lorentz_force_into avoids intermediate load underflow and denominator overflow.
        let tiny_grid =
            FixedGuideTangent::new([2, 1, 1], [2.0_f64.powi(-250); 3], [0.0, 0.0, 1.0], limits)
                .unwrap();
        let tiny_q = [[0.0, 2.0_f64.powi(-850), 0.0]; 2];
        let mut tiny_force = [[0.0; 3]; 2];
        tiny_grid
            .lorentz_force_into(&tiny_q, 1.0, &mut tiny_force)
            .unwrap();
        assert_eq!(tiny_force[0][0], 2.0_f64.powi(-350));
        assert_eq!(tiny_force[1][0], 2.0_f64.powi(-350));

        let big_mu_grid =
            FixedGuideTangent::new([1, 1, 1], [0.5, 0.5, 1.0], [0.0, 0.0, 1.0], limits).unwrap();
        let big_mu_q = [[0.0, 2.0_f64.powi(1022), 0.0]];
        let mut big_mu_force = [[0.0; 3]; 1];
        big_mu_grid
            .lorentz_force_into(&big_mu_q, 2.0_f64.powi(1023), &mut big_mu_force)
            .unwrap();
        assert_eq!(big_mu_force[0][0], 1.0);

        // Hodge inner product stays exact and symmetric across widely separated exponents.
        let sym_grid =
            FixedGuideTangent::new([1, 1, 1], [2.0_f64.powi(-500), 1.0, 1.0], [0.0; 3], limits)
                .unwrap();
        let lhs = [[2.0_f64.powi(-100), 0.0, 0.0]];
        let rhs = [[2.0_f64.powi(1000), 0.0, 0.0]];
        assert_eq!(
            sym_grid.hodge_inner_product(&lhs, &rhs).unwrap(),
            2.0_f64.powi(-100)
        );
        assert_eq!(
            sym_grid.hodge_inner_product(&rhs, &lhs).unwrap(),
            2.0_f64.powi(-100)
        );

        // Input shape and nonfinite checks refuse before mutating `out`.
        let sentinel = [[42.0; 3]; 8];
        let mut out = sentinel;
        assert_eq!(
            op.motional_emf_into(&[[0.0; 3]; 7], &mut out),
            Err(FluidTangentError::FieldShape {
                expected: 8,
                actual: 7,
            })
        );
        assert_eq!(out, sentinel);

        let mut bad_u = vec![[1.0; 3]; 8];
        bad_u[7][2] = f64::NAN;
        assert_eq!(
            op.motional_emf_into(&bad_u, &mut out),
            Err(FluidTangentError::NonFinite(HallCtStage::Input))
        );
        assert_eq!(out, sentinel);

        assert_eq!(
            op.lorentz_force_into(&[[0.0; 3]; 8], 0.0, &mut out),
            Err(FluidTangentError::InvalidPermeability)
        );
        assert_eq!(
            op.lorentz_force_into(&[[0.0; 3]; 8], -1.0, &mut out),
            Err(FluidTangentError::InvalidPermeability)
        );
        assert_eq!(out, sentinel);

        // Operator overflow during evaluation returns NonFinite(Operator).
        let huge = vec![[1e308, 1e308, 1e308]; 8];
        assert_eq!(
            op.motional_voltage_doubled_into(&huge, &mut out),
            Err(FluidTangentError::NonFinite(HallCtStage::Operator))
        );
        let mut scalar_out = [9.0; 7];
        assert_eq!(
            op.velocity_divergence_into(&[[0.0; 3]; 8], &mut scalar_out),
            Err(FluidTangentError::FieldShape {
                expected: 8,
                actual: 7,
            })
        );
        assert_eq!(scalar_out, [9.0; 7]);
        let mut bad_p = [0.0; 8];
        bad_p[3] = f64::INFINITY;
        let mut out_p = sentinel;
        assert_eq!(
            op.pressure_force_into(&bad_p, &mut out_p),
            Err(FluidTangentError::NonFinite(HallCtStage::Input))
        );
        assert_eq!(out_p, sentinel);
    }
}

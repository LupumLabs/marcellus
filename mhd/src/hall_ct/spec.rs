use std::sync::Arc;

use crate::sha256::Sha256;

use super::{
    HallCtError, HallCtStage,
    arith::{ScaledPairErr, StackExactSum},
    check_finite, try_vec_filled,
};

/// Upper bounds enforced when validating a [`HallCtSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HallCtGridLimits {
    /// Maximum number of grid sites (`nx * ny * nz`).
    pub max_sites: usize,
}

/// Declarative, validated specification for a periodic staggered CT Hall-MHD model.
///
/// Pure configuration data decoupled from runtime buffers so CAD UIs,
/// serialization layers, and agentic harnesses can inspect or diff models
/// before compiling them into a [`HallCtModel`].
#[derive(Clone, Debug, PartialEq)]
pub struct HallCtSpec {
    /// Periodic site extents `[nx, ny, nz]`, each at least one.
    pub extents: [usize; 3],
    /// Positive cell edge lengths `[hx, hy, hz]` in meters with finite positive squares and volume.
    pub spacing: [f64; 3],
    /// Per-cell signed Hall coefficient in x-fastest site order.
    pub hall_coefficient: Vec<f64>,
    /// Uniform nonnegative magnetic resistivity `eta >= 0`.
    pub resistivity: f64,
}

impl HallCtSpec {
    /// Convenience builder with a spatially uniform Hall coefficient.
    pub fn uniform(
        extents: [usize; 3],
        spacing: [f64; 3],
        hall_coefficient: f64,
        resistivity: f64,
        limits: HallCtGridLimits,
    ) -> Result<Self, HallCtError> {
        let sites = checked_site_count(extents, limits)?;
        Ok(Self {
            extents,
            spacing,
            hall_coefficient: try_vec_filled(sites, hall_coefficient)?,
            resistivity,
        })
    }

    /// Compile and validate this specification into a shared immutable [`HallCtModel`].
    pub fn build(self, limits: HallCtGridLimits) -> Result<Arc<HallCtModel>, HallCtError> {
        HallCtModel::new(self, limits).map(Arc::new)
    }
}

/// Optional per-step external edge-integrated EMF actuation for CAD or RL control.
#[derive(Clone, Copy, Debug, Default)]
pub struct HallCtControl<'a> {
    /// External edge-integrated EMF in x-fastest lower-edge order (see [`crate::hall_ct`]).
    pub external_emf: Option<&'a [[f64; 3]]>,
}

/// Immutable compiled geometry, precomputed periodic neighbors, and material data.
#[derive(Clone, Debug)]
pub struct HallCtModel {
    extents: [usize; 3],
    plane: usize,
    sites: usize,
    spacing: [f64; 3],
    hodge: [f64; 3],
    volume: f64,
    hall_coefficient: Vec<f64>,
    hall_coeff_sup: f64,
    resistivity: f64,
    fingerprint: [u8; 32],
    minus: Vec<[usize; 3]>,
    plus: Vec<[usize; 3]>,
}

pub(crate) fn spec_fingerprint(spec: &HallCtSpec) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(b"mhd::hall_ct::model::v1");
    for &e in &spec.extents {
        hasher.update_usize(e);
    }
    for &s in &spec.spacing {
        hasher.update_f64(s);
    }
    hasher.update_usize(spec.hall_coefficient.len());
    for &k in &spec.hall_coefficient {
        hasher.update_f64(k);
    }
    hasher.update_f64(spec.resistivity);
    hasher.finalize()
}

impl HallCtModel {
    /// Validate `spec` under `limits` and precompute neighbor and Hodge tables.
    pub fn new(spec: HallCtSpec, limits: HallCtGridLimits) -> Result<Self, HallCtError> {
        let sites = checked_site_count(spec.extents, limits)?;
        if spec.hall_coefficient.len() != sites {
            return Err(HallCtError::HallCoefficientShape {
                expected: sites,
                actual: spec.hall_coefficient.len(),
            });
        }
        let [hx, hy, hz] = spec.spacing;
        if !(hx.is_finite() && hy.is_finite() && hz.is_finite() && hx > 0.0 && hy > 0.0 && hz > 0.0)
        {
            return Err(HallCtError::InvalidSpacing);
        }
        let hodge = [hx * hx, hy * hy, hz * hz];
        let volume = ScaledPairErr::from_f64(hx)
            .mul_exact(ScaledPairErr::from_f64(hy))
            .mul_exact(ScaledPairErr::from_f64(hz))
            .to_f64_checked(HallCtStage::Model)
            .map_err(|_| HallCtError::InvalidSpacing)?;
        if !(volume > 0.0 && hodge.into_iter().all(|h| h.is_finite() && h > 0.0)) {
            return Err(HallCtError::InvalidSpacing);
        }
        if !spec.resistivity.is_finite() || spec.resistivity < 0.0 {
            return Err(HallCtError::InvalidResistivity);
        }

        let mut hall_coeff_sup = 0.0_f64;
        for &k in &spec.hall_coefficient {
            check_finite(k, HallCtStage::Model)?;
            hall_coeff_sup = hall_coeff_sup.max(k.abs());
        }

        let [nx, ny, nz] = spec.extents;
        let plane = nx * ny;
        let idx = |x, y, z| x + nx * y + plane * z;
        let wrap = |i, n| (if i == 0 { n - 1 } else { i - 1 }, (i + 1) % n);
        let mut minus = try_vec_filled(sites, [0usize; 3])?;
        let mut plus = try_vec_filled(sites, [0usize; 3])?;
        for z in 0..nz {
            let (zm, zp) = wrap(z, nz);
            for y in 0..ny {
                let (ym, yp) = wrap(y, ny);
                for x in 0..nx {
                    let (xm, xp) = wrap(x, nx);
                    let site = idx(x, y, z);
                    minus[site] = [idx(xm, y, z), idx(x, ym, z), idx(x, y, zm)];
                    plus[site] = [idx(xp, y, z), idx(x, yp, z), idx(x, y, zp)];
                }
            }
        }

        let fingerprint = spec_fingerprint(&spec);
        Ok(Self {
            extents: spec.extents,
            plane,
            sites,
            spacing: spec.spacing,
            hodge,
            volume,
            hall_coefficient: spec.hall_coefficient,
            hall_coeff_sup,
            resistivity: spec.resistivity,
            fingerprint,
            minus,
            plus,
        })
    }

    /// Periodic site extents `[nx, ny, nz]`.
    pub const fn extents(&self) -> [usize; 3] {
        self.extents
    }
    /// Total number of grid sites `nx * ny * nz`.
    pub const fn site_count(&self) -> usize {
        self.sites
    }
    /// Cell lengths `[hx, hy, hz]`.
    pub const fn spacing(&self) -> [f64; 3] {
        self.spacing
    }
    /// Squared cell lengths `[hx^2, hy^2, hz^2]`.
    pub const fn hodge(&self) -> [f64; 3] {
        self.hodge
    }
    /// Cell volume `hx * hy * hz`.
    pub const fn cell_volume(&self) -> f64 {
        self.volume
    }
    /// Per-cell signed Hall coefficients in x-fastest order.
    pub fn hall_coefficient(&self) -> &[f64] {
        &self.hall_coefficient
    }
    /// Maximum absolute Hall coefficient `max_q |k_q|`.
    pub const fn hall_coeff_sup(&self) -> f64 {
        self.hall_coeff_sup
    }
    /// Uniform magnetic resistivity `eta >= 0`.
    pub const fn resistivity(&self) -> f64 {
        self.resistivity
    }
    /// Canonical SHA-256 fingerprint of this model's extents, spacing, Hall coefficients, and resistivity.
    pub const fn fingerprint(&self) -> [u8; 32] {
        self.fingerprint
    }
    /// Export the declarative [`HallCtSpec`] corresponding to this compiled model.
    pub fn to_spec(&self) -> Result<HallCtSpec, HallCtError> {
        let mut hall_coefficient = Vec::new();
        hall_coefficient
            .try_reserve_exact(self.hall_coefficient.len())
            .map_err(|_| HallCtError::Allocation)?;
        hall_coefficient.extend_from_slice(&self.hall_coefficient);
        Ok(HallCtSpec {
            extents: self.extents,
            spacing: self.spacing,
            hall_coefficient,
            resistivity: self.resistivity,
        })
    }
    /// Construct a discrete face-flux field `b = curl(potential) + guide_flux`.
    ///
    /// `potential` holds edge-integrated vector potential components in x-fastest
    /// lower-edge order (matching `external_emf`), and `guide_flux` specifies the
    /// target mean face-integrated flux `[gx, gy, gz]` before per-face rounding. Each
    /// face component is summed exactly before a single nearest-even rounding to `f64`,
    /// zeroing identical singleton-axis differences.
    ///
    /// Because each face component is rounded independently to `f64`, large guide
    /// fluxes relative to curl increments can introduce nonzero discrete divergence,
    /// and a small `guide_flux` added to a large curl can round away so the installed
    /// mean flux differs from `guide_flux` even when divergence remains zero. Callers
    /// should validate the returned field against their admission tolerance (for
    /// example via [`crate::hall_ct::HallCtState::new`]).
    pub fn flux_from_potential(
        &self,
        potential: &[[f64; 3]],
        guide_flux: [f64; 3],
    ) -> Result<Vec<[f64; 3]>, HallCtError> {
        if potential.len() != self.sites {
            return Err(HallCtError::FieldShape {
                expected: self.sites,
                actual: potential.len(),
            });
        }
        for &g in &guide_flux {
            check_finite(g, HallCtStage::Input)?;
        }
        for &v in potential.iter().flatten() {
            check_finite(v, HallCtStage::Input)?;
        }
        let mut flux = try_vec_filled(self.sites, [0.0; 3])?;
        for (site, out_row) in flux.iter_mut().enumerate() {
            let p = self.plus[site];
            let a0 = potential[site];
            for axis in 0..3 {
                let (j, k) = ((axis + 1) % 3, (axis + 2) % 3);
                let mut sum = StackExactSum::new();
                if p[j] != site {
                    sum.add(potential[p[j]][k]);
                    sum.add(-a0[k]);
                }
                if p[k] != site {
                    sum.add(-potential[p[k]][j]);
                    sum.add(a0[j]);
                }
                sum.add(guide_flux[axis]);
                out_row[axis] = sum.div_u64_to_f64(1, HallCtStage::Input)?;
            }
        }
        Ok(flux)
    }
    /// Convert `[x, y, z]` coordinates into x-fastest site index, returning `None` if out of range.
    pub const fn site_index(&self, [x, y, z]: [usize; 3]) -> Option<usize> {
        if x < self.extents[0] && y < self.extents[1] && z < self.extents[2] {
            Some(x + self.extents[0] * y + self.plane * z)
        } else {
            None
        }
    }
    /// Convert x-fastest site index into `[x, y, z]` coordinates.
    pub const fn coordinates(&self, site: usize) -> Option<[usize; 3]> {
        if site >= self.sites {
            return None;
        }
        let [nx, ny, _] = self.extents;
        Some([site % nx, (site / nx) % ny, site / self.plane])
    }
    pub(crate) fn minus(&self, site: usize) -> [usize; 3] {
        self.minus[site]
    }
    pub(crate) fn plus(&self, site: usize) -> [usize; 3] {
        self.plus[site]
    }
}

pub(crate) fn checked_site_count(
    extents: [usize; 3],
    limits: HallCtGridLimits,
) -> Result<usize, HallCtError> {
    if let Some(axis) = extents.iter().position(|&e| e == 0) {
        return Err(HallCtError::EmptyAxis { axis });
    }
    let plane = extents[0]
        .checked_mul(extents[1])
        .ok_or(HallCtError::SiteCountOverflow)?;
    let sites = plane
        .checked_mul(extents[2])
        .ok_or(HallCtError::SiteCountOverflow)?;
    if sites > limits.max_sites {
        return Err(HallCtError::SiteLimit {
            count: sites,
            limit: limits.max_sites,
        });
    }
    Ok(sites)
}

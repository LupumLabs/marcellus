//! Reusable zero-allocation scratch workspace for implicit midpoint Hall-CT solves and certification.

use super::super::{HallCtError, HallCtModel, HallCtStage, arith::ScaledPairErr, try_vec_filled};
use super::anderson::AndersonScratch;
use super::{
    MAX_ANDERSON_DEPTH, MAX_KRYLOV_DIMENSION,
    newton::{Newton, Reference},
};

/// Reusable scratch buffers for zero-allocation implicit midpoint solves (~1,296 B/site
/// on 64-bit targets for plain Picard via [`Self::for_model`], plus 192 B/site and
/// 72 B/site per allocated history slot when Anderson acceleration is enabled via
/// [`Self::for_model_with_anderson`]).
#[derive(Clone, Debug)]
pub struct HallCtWorkspace {
    pub(super) extents: [usize; 3],
    pub(super) has_valid_midpoint: bool,
    pub(super) midpoint: Vec<[ScaledPairErr; 3]>,
    pub(super) current: Vec<[ScaledPairErr; 3]>,
    pub(super) face_gather: Vec<[ScaledPairErr; 3]>,
    pub(super) pairing: Vec<[ScaledPairErr; 3]>,
    pub(super) cell_emf: Vec<[ScaledPairErr; 3]>,
    pub(super) edge_emf: Vec<[ScaledPairErr; 3]>,
    pub(super) curl_emf: Vec<[ScaledPairErr; 3]>,
    pub(super) external_curl: Vec<[[f64; 4]; 3]>,
    pub(super) trial_flux: Vec<[f64; 3]>,
    pub(super) next_trial: Vec<[f64; 3]>,
    pub(super) residual: Vec<[ScaledPairErr; 3]>,
    pub(super) anderson: AndersonScratch,
    pub(super) newton: Option<Newton>,
}

impl HallCtWorkspace {
    /// Allocate a plain Picard workspace sized for `model` (zero Anderson scratch overhead).
    pub fn for_model(model: &HallCtModel) -> Result<Self, HallCtError> {
        Self::for_model_with_anderson(model, 0)
    }

    /// Allocate a workspace sized for `model` with opt-in Anderson acceleration capacity
    /// and initial active depth in `0..=MAX_ANDERSON_DEPTH`.
    pub fn for_model_with_anderson(
        model: &HallCtModel,
        anderson_depth: usize,
    ) -> Result<Self, HallCtError> {
        if anderson_depth > MAX_ANDERSON_DEPTH {
            return Err(HallCtError::InvalidLimits);
        }
        let sites = model.site_count();
        let zs = || try_vec_filled(sites, [ScaledPairErr::ZERO; 3]);
        let zf = || try_vec_filled(sites, [0.0; 3]);
        Ok(Self {
            extents: model.extents(),
            has_valid_midpoint: false,
            midpoint: zs()?,
            current: zs()?,
            face_gather: zs()?,
            pairing: zs()?,
            cell_emf: zs()?,
            edge_emf: zs()?,
            curl_emf: zs()?,
            external_curl: try_vec_filled(sites, [[0.0; 4]; 3])?,
            trial_flux: zf()?,
            next_trial: zf()?,
            residual: zs()?,
            anderson: AndersonScratch::new(sites, anderson_depth)?,
            newton: None,
        })
    }

    /// Allocate an opt-in Newton workspace with one right-preconditioned GMRES
    /// cycle of at most `dimension` directions per trial (1..=MAX_KRYLOV_DIMENSION).
    /// The FFT plans depend only on extents. Each proposal refreshes the guide,
    /// material, timestep and geometry. The ordinary acceptance gates still apply.
    /// Newton convergence alone does not select or certify a solution branch.
    pub fn for_model_with_newton(
        model: &HallCtModel,
        dimension: usize,
    ) -> Result<Self, HallCtError> {
        Self::newton_workspace(model, dimension, Reference::MeanProduct)
    }

    /// Use a finite signed background Hall coefficient for the Fourier inverse.
    ///
    /// Suitable for isolated inclusions in an otherwise uniform material.
    /// The coefficient persists across workspace reuse. Each proposal recomputes
    /// the mean midpoint field. The Jacobian and acceptance tests always use
    /// the full material table, including when the background is zero.
    /// Dimension and work limits follow [`Self::for_model_with_newton`].
    pub fn for_model_with_newton_background(
        model: &HallCtModel,
        dimension: usize,
        coefficient: f64,
    ) -> Result<Self, HallCtError> {
        let background = super::check_finite(coefficient, HallCtStage::Model)?;
        Self::newton_workspace(model, dimension, Reference::Background(background))
    }

    fn newton_workspace(
        model: &HallCtModel,
        dimension: usize,
        reference: Reference,
    ) -> Result<Self, HallCtError> {
        if !(1..=MAX_KRYLOV_DIMENSION).contains(&dimension) {
            return Err(HallCtError::InvalidLimits);
        }
        let mut workspace = Self::for_model(model)?;
        workspace.newton = Some(Newton::new(model, dimension, reference)?);
        Ok(workspace)
    }

    /// Completed Jacobian products since the last prepare attempt, including
    /// work on rejected trials. Zero for Picard and Anderson workspaces.
    pub fn jacobian_products(&self) -> u64 {
        self.newton.as_ref().map_or(0, Newton::products)
    }

    /// Grid extents this workspace is allocated for.
    pub const fn extents(&self) -> [usize; 3] {
        self.extents
    }

    /// Maximum Anderson acceleration depth supported without reallocation.
    pub const fn anderson_capacity(&self) -> usize {
        self.anderson.capacity
    }

    /// Active Anderson acceleration depth used on subsequent [`super::HallCtState::prepare`] calls.
    pub const fn anderson_depth(&self) -> usize {
        self.anderson.active_depth
    }

    /// Adjust the active Anderson acceleration depth within `0..=self.anderson_capacity()`.
    pub fn set_anderson_depth(&mut self, depth: usize) -> Result<(), HallCtError> {
        if depth > self.anderson.capacity {
            return Err(HallCtError::InvalidLimits);
        }
        self.anderson.active_depth = depth;
        Ok(())
    }

    /// Export the midpoint flux from the most recent committed step rounded to `f64`,
    /// or `Ok(None)` before the first commit or after any refused, cancelled, or dropped step.
    pub fn midpoint_flux(&self) -> Result<Option<Vec<[f64; 3]>>, HallCtError> {
        if !self.has_valid_midpoint {
            return Ok(None);
        }
        let mut out = try_vec_filled(self.midpoint.len(), [0.0; 3])?;
        self.write_midpoint_flux(&mut out)?;
        Ok(Some(out))
    }

    /// Write the midpoint flux from the most recent committed step into `out` without
    /// allocating. Returns `Ok(false)` (leaving `out` unchanged) before the first commit
    /// or after any refused, cancelled, or dropped step.
    pub fn write_midpoint_flux(&self, out: &mut [[f64; 3]]) -> Result<bool, HallCtError> {
        if !self.has_valid_midpoint {
            return Ok(false);
        }
        if out.len() != self.midpoint.len() {
            return Err(HallCtError::FieldShape {
                expected: self.midpoint.len(),
                actual: out.len(),
            });
        }
        for (dst, src) in out.iter_mut().zip(self.midpoint.iter()) {
            for a in 0..3 {
                dst[a] = src[a].to_f64_checked(HallCtStage::Solver)?;
            }
        }
        Ok(true)
    }

    #[cfg(any(test, feature = "cert"))]
    pub(crate) fn swap_midpoint(&mut self, valid: &mut bool, buf: &mut Vec<[ScaledPairErr; 3]>) {
        debug_assert_eq!(buf.len(), self.midpoint.len());
        std::mem::swap(&mut self.midpoint, buf);
        std::mem::swap(&mut self.has_valid_midpoint, valid);
    }

    /// Split-borrow operator scratch buffers for certification without touching `midpoint`.
    #[cfg(any(test, feature = "cert"))]
    pub(crate) fn certify_scratch_mut(&mut self) -> CertifyWorkspaceScratch<'_> {
        CertifyWorkspaceScratch {
            center_scaled: &mut self.residual,
            current: &mut self.current,
            face_gather: &mut self.face_gather,
            pairing: &mut self.pairing,
            cell_emf: &mut self.cell_emf,
            edge_emf: &mut self.edge_emf,
            curl_emf: &mut self.curl_emf,
        }
    }
}

/// Disjoint mutable scratch slice views borrowed from [`HallCtWorkspace`] during certification.
#[cfg(any(test, feature = "cert"))]
pub(crate) struct CertifyWorkspaceScratch<'a> {
    pub(crate) center_scaled: &'a mut [[ScaledPairErr; 3]],
    pub(crate) current: &'a mut [[ScaledPairErr; 3]],
    pub(crate) face_gather: &'a mut [[ScaledPairErr; 3]],
    pub(crate) pairing: &'a mut [[ScaledPairErr; 3]],
    pub(crate) cell_emf: &'a mut [[ScaledPairErr; 3]],
    pub(crate) edge_emf: &'a mut [[ScaledPairErr; 3]],
    pub(crate) curl_emf: &'a mut [[ScaledPairErr; 3]],
}

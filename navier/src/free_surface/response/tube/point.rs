//! Pointwise radii of presented quantities at one instant of one cell.
//!
//! A phase pair `(a_0, a_1)` reads at a horizontal point as
//! `sqrt(2)(a_0 cos + a_1 sin)`, at most `sqrt(2) |(a_0, a_1)|`; modes add.
//! With `R_m eps_(m,p)^2 <= 2 X_(m,p)^2` (the poloidal block envelopes) and
//! `X_m^2 = X_(m,0)^2 + X_(m,1)^2`, mode `m` contributes at most
//! `2 X_m/R_m^(1/2)` to the height, `2 q_m X_m/R_m^(1/2)` to the slope and
//! `2 R_m^(1/2) X_m` to the restoring load. Each radius is the smaller of
//! that sum and the global form in the state envelope `X` (both valid;
//! Cauchy-Schwarz orders them only when `X` is the blocks' `l^2` sum):
//! `2 (sum 1/R_m)^(1/2) X`, `2 (sum q_m^2/R_m)^(1/2) X`, `2 (sum R_m)^(1/2) X`.
//! Surface traction errors need no tube: the continuum's traction is the
//! applied one, so the candidate's error is the exact defect `G_n`,
//! `q h G_s`, `G_t/q`. Pressure and interior stress need the rate tube.
//!
//! Every radius here is keyed by the exact instant, and pressure and stress
//! also by the depth; each output is its own type.

use super::envelope::{
    Radius, ResponseTube, TubeAxis, TubeBlock, TubePart, TubeRefusal, TubeWindow,
};
use super::exact::{self, Rational, sqrt_upper, zero};
use crate::free_surface::response::MODES;

/// Height error at a point, m.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointHeight {}
/// Slope error magnitude at a point, dimensionless.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointSlope {}
/// Restoring load error `|(rho g - gamma Delta_x)(eta - eta~)|` on the surface, Pa.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointRestoring {}
/// Normal candidate error `|T~_zz + R eta~ - N| = |G_n|` on the surface, Pa.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointCandidateNormal {}
/// Normal-stress error `|T_zz - T~_zz|` on the surface, from the state tube, Pa.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointSurfaceNormalStress {}
/// Surface shear stress vector error, hence each component, Pa.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointSurfaceShear {}
/// Pressure error `|p - p~|` at a depth, Pa.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointPressure {}
/// Normal-stress error `|T_zz - T~_zz|` on the reference plane through a depth, Pa.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointNormalStress {}

/// Radii at one instant, holding at every horizontal point of the cell's
/// slab; all keyed [`TubeWindow::Instant`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointRadii {
    height: Radius<PointHeight>,
    slope: Radius<PointSlope>,
    restoring: Radius<PointRestoring>,
    candidate_normal: Radius<PointCandidateNormal>,
    surface_normal_stress: Radius<PointSurfaceNormalStress>,
    surface_shear: Radius<PointSurfaceShear>,
}

impl PointRadii {
    /// `|eta - eta~|`.
    pub fn height(&self) -> &Radius<PointHeight> {
        &self.height
    }
    /// `|grad (eta - eta~)|`, hence each slope component.
    pub fn slope(&self) -> &Radius<PointSlope> {
        &self.slope
    }
    /// `|(rho g - gamma Delta_x)(eta - eta~)|` on the surface.
    pub fn restoring(&self) -> &Radius<PointRestoring> {
        &self.restoring
    }
    /// The normal candidate `T~_zz + R eta~` against the applied `N`: `|G_n|`.
    pub fn candidate_normal(&self) -> &Radius<PointCandidateNormal> {
        &self.candidate_normal
    }
    /// `|T_zz - T~_zz|` on the surface: the candidate and restoring parts.
    pub fn surface_normal_stress(&self) -> &Radius<PointSurfaceNormalStress> {
        &self.surface_normal_stress
    }
    /// The surface shear stress vector error, hence each component.
    pub fn surface_shear(&self) -> &Radius<PointSurfaceShear> {
        &self.surface_shear
    }
}

/// Pressure and normal-stress radii at one instant and depth, at every
/// horizontal point; both keyed [`TubeWindow::Depth`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointStressRadius {
    pressure: Radius<PointPressure>,
    normal_stress: Radius<PointNormalStress>,
}

impl PointStressRadius {
    /// `|p - p~|`.
    pub fn pressure(&self) -> &Radius<PointPressure> {
        &self.pressure
    }
    /// `|T_zz - T~_zz|` on the reference plane through the depth.
    pub fn normal_stress(&self) -> &Radius<PointNormalStress> {
        &self.normal_stress
    }
}

fn up(value: &Rational) -> Rational {
    sqrt_upper(value)
}

fn lesser(a: Rational, b: Rational) -> Rational {
    if a < b { a } else { b }
}

fn radius<O>(window: TubeWindow, value: Rational) -> Result<Radius<O>, TubeRefusal> {
    Ok(Radius::new(window, TubeAxis::Envelope, checked(value)?))
}

fn checked(value: Rational) -> Result<Rational, TubeRefusal> {
    if exact::bits(&value) > exact::CAPACITY_BITS {
        Err(TubeRefusal::ArithmeticCapacity)
    } else {
        Ok(value)
    }
}

/// `|T_zz - T~_zz|` at `r = 1` from the candidate and restoring radii of one
/// instant. The continuum's surface normal stress is `N - R eta` and the
/// candidate misses `N` by `G_n`, so `T_zz - T~_zz = G_n - R (eta - eta~)`:
/// at most the sum of the two radii, which bound `|G_n|` and
/// `|R (eta - eta~)|` at every point.
pub(super) fn surface_normal_stress(
    candidate: &Radius<PointCandidateNormal>,
    restoring: &Radius<PointRestoring>,
) -> Result<Radius<PointSurfaceNormalStress>, TubeRefusal> {
    match candidate.window() {
        window @ TubeWindow::Instant { .. } if window == restoring.window() => {
            radius(window, candidate.upper() + restoring.upper())
        }
        _ => Err(TubeRefusal::Key),
    }
}

/// The surface normal stress is the normal stress on the plane `r = 1`: at
/// that depth of the same instant both radii bound one error, and the
/// smaller is kept. Not capacity checked; the caller checks the result.
pub(super) fn at_surface(
    stress: Radius<PointNormalStress>,
    surface: &Radius<PointSurfaceNormalStress>,
) -> Result<Radius<PointNormalStress>, TubeRefusal> {
    let TubeWindow::Depth { cell, theta, depth } = stress.window() else {
        return Err(TubeRefusal::Key);
    };
    if surface.window() != (TubeWindow::Instant { cell, theta })
        || exact::unit(depth) != Some(exact::integer(1))
    {
        return Err(TubeRefusal::Key);
    }
    Ok(if surface.upper() < stress.upper() {
        Radius::new(stress.window(), TubeAxis::Envelope, surface.upper().clone())
    } else {
        stress
    })
}

impl ResponseTube {
    /// Pointwise height, slope and surface traction radii at the instant word
    /// `theta` of `cell`, from the state tube and the exact defect.
    pub fn point_radii(&self, cell: usize, theta: u64) -> Result<PointRadii, TubeRefusal> {
        let record = self.cells().get(cell).ok_or(TubeRefusal::Cell)?;
        let defect = record.defect();
        let constants = &defect.constants;
        let state = record.state();
        let x = state.envelope().upper();
        let four = exact::integer(4);
        let root_two = up(&exact::integer(2));
        let (mut inverse, mut slope, mut restoring) = (zero(), zero(), zero());
        // Twice the per-mode sums over the poloidal blocks.
        let mut blocks = [zero(), zero(), zero()];
        let (mut normal, mut shear) = (zero(), zero());
        for (mode, constant) in constants.modes.iter().enumerate() {
            inverse += exact::integer(1) / &constant.restoring;
            slope += &constant.square / &constant.restoring;
            restoring += &constant.restoring;
            let mut square = zero();
            for phase in 0..2 {
                let block = TubeBlock {
                    mode,
                    phase,
                    part: TubePart::Poloidal,
                };
                let upper = state
                    .block(block)
                    .ok_or(TubeRefusal::Cell)?
                    .envelope()
                    .upper();
                square += upper * upper;
            }
            let height = &square / &constant.restoring;
            blocks[0] += up(&(&four * &height));
            blocks[1] += up(&(&four * &constant.square * &height));
            blocks[2] += up(&(&four * &constant.restoring * &square));
            let (mut normal_square, mut shear_square) = (zero(), zero());
            let reach = &constant.square * &constants.depth * &constants.depth;
            for phase in 0..2 {
                let instant = defect.at(theta, mode, phase)?;
                normal_square += &instant.normal * &instant.normal;
                shear_square += &reach * &instant.shear * &instant.shear;
                shear_square +=
                    &instant.transverse_shear * &instant.transverse_shear / &constant.square;
            }
            normal += up(&normal_square);
            shear += up(&shear_square);
        }
        debug_assert_eq!(constants.modes.len(), MODES);
        // `defect.at` has admitted `theta`.
        let window = TubeWindow::Instant { cell, theta };
        let [height, slope_blocks, restoring_blocks] = blocks;
        let height = lesser(height, up(&(&four * inverse)) * x);
        let slope = lesser(slope_blocks, up(&(&four * slope)) * x);
        let restoring = lesser(restoring_blocks, up(&(&four * restoring)) * x);
        let restoring = radius(window, restoring)?;
        let candidate_normal = radius(window, &root_two * normal)?;
        Ok(PointRadii {
            height: radius(window, height)?,
            slope: radius(window, slope)?,
            surface_normal_stress: surface_normal_stress(&candidate_normal, &restoring)?,
            restoring,
            candidate_normal,
            surface_shear: radius(window, &root_two * shear)?,
        })
    }

    /// Pointwise pressure and normal-stress radii at the depth word `depth`,
    /// from both tubes; refused without a bounded rate channel on this cell.
    pub fn point_stress(
        &self,
        cell: usize,
        theta: u64,
        depth: u64,
    ) -> Result<PointStressRadius, TubeRefusal> {
        let root_two = up(&exact::integer(2));
        let (mut pressure, mut stress) = (zero(), zero());
        for mode in 0..MODES {
            let (mut p, mut s) = (zero(), zero());
            for phase in 0..2 {
                let radius = self.stress(cell, theta, mode, phase, depth)?;
                p += radius.pressure().upper() * radius.pressure().upper();
                s += radius.normal_stress().upper() * radius.normal_stress().upper();
            }
            pressure += up(&p);
            stress += up(&s);
        }
        // `self.stress` has admitted both words.
        let window = TubeWindow::Depth { cell, theta, depth };
        let mut stress = Radius::new(window, TubeAxis::Envelope, &root_two * stress);
        if exact::unit(depth) == Some(exact::integer(1)) {
            let surface = self.point_radii(cell, theta)?;
            stress = at_surface(stress, surface.surface_normal_stress())?;
        }
        Ok(PointStressRadius {
            pressure: radius(window, &root_two * pressure)?,
            normal_stress: radius(window, stress.upper().clone())?,
        })
    }
}

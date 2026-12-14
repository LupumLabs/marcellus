//! A signed sharp rectangle on a coordinate plane of the torus.

use super::CertificateRefusal;
use super::arithmetic::{Capacity, CertificateRational};
use super::identity::{NEGATIVE, POSITIVE, ProblemId, SurfaceId};
use super::problem::TerminalProblem3;
use crate::cartesian::{Axis3, PatchOrientation3, PeriodicPatch3};

/// A [`PeriodicPatch3`] with its exact physical area, bound to one problem.
///
/// The observable is the unaveraged integral over the sharp rectangle of the
/// kinematic traction `(-p I + nu (grad u + grad u^T)) n`, as a full vector in
/// m^4/s^2. Density is not applied. Tangents are cyclic: X uses (Y, Z), Y uses
/// (Z, X), Z uses (X, Y). Both tangent intervals are unwrapped on the torus,
/// so every parameter point of the rectangle is counted with multiplicity one.
/// The area is `L_b L_c h_b h_c` m^2 for tangent axes `b, c` and spans `h`.
/// Reversing the normal negates the whole vector.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharpSurface3 {
    patch: PeriodicPatch3,
    area: CertificateRational,
    problem: ProblemId,
    id: SurfaceId,
}

fn tangents(axis: Axis3) -> [usize; 2] {
    let a = axis.index();
    [(a + 1) % 3, (a + 2) % 3]
}

impl SharpSurface3 {
    pub fn new(
        problem: &TerminalProblem3,
        patch: PeriodicPatch3,
    ) -> Result<Self, CertificateRefusal> {
        let lengths = problem.lengths();
        let mut area = CertificateRational::integer(1);
        for (tangent, span) in tangents(patch.axis()).into_iter().zip(patch.spans()) {
            area = area
                .multiply(&CertificateRational::exact(lengths[tangent]))?
                .multiply(&CertificateRational::turn_span(
                    span.numerator(),
                    span.denominator(),
                ))?;
        }
        let id = encode(patch, problem.id(), &area)?;
        Ok(Self {
            patch,
            area,
            problem: problem.id().clone(),
            id,
        })
    }

    pub fn patch(&self) -> PeriodicPatch3 {
        self.patch
    }
    pub fn axis(&self) -> Axis3 {
        self.patch.axis()
    }
    pub fn orientation(&self) -> PatchOrientation3 {
        self.patch.orientation()
    }
    /// Physical area in m^2.
    pub fn area(&self) -> &CertificateRational {
        &self.area
    }
    /// The problem whose lengths define the area.
    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn id(&self) -> &SurfaceId {
        &self.id
    }

    /// The same rectangle with the opposite normal and a distinct identity.
    pub fn reversed(&self) -> Self {
        let p = self.patch;
        let orientation = match p.orientation() {
            PatchOrientation3::Positive => PatchOrientation3::Negative,
            PatchOrientation3::Negative => PatchOrientation3::Positive,
        };
        Self {
            patch: PeriodicPatch3::new(p.axis(), orientation, p.plane(), p.starts(), p.spans()),
            area: self.area.clone(),
            problem: self.problem.clone(),
            id: self.id.reversed(),
        }
    }
}

/// Field order: axis, orientation, problem id, plane, starts and spans in
/// tangent order, area, then the observable rule byte.
fn encode(
    patch: PeriodicPatch3,
    problem: &ProblemId,
    area: &CertificateRational,
) -> Result<SurfaceId, Capacity> {
    let mut out = SurfaceId::encoder()?;
    out.byte(patch.axis().index() as u8)?;
    out.byte(match patch.orientation() {
        PatchOrientation3::Positive => POSITIVE,
        PatchOrientation3::Negative => NEGATIVE,
    })?;
    out.prefixed(problem.as_bytes())?;
    out.rational(&CertificateRational::turn(patch.plane()))?;
    for start in patch.starts() {
        out.rational(&CertificateRational::turn(start))?;
    }
    for span in patch.spans() {
        out.rational(&CertificateRational::turn_span(
            span.numerator(),
            span.denominator(),
        ))?;
    }
    out.rational(area)?;
    // Unaveraged sharp integral, multiplicity one, full kinematic vector.
    out.byte(1)?;
    Ok(SurfaceId::new(&out))
}

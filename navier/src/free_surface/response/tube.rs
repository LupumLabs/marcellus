//! Continuum error tube of the prescribed response.
//!
//! `docs/free-surface-response-tube.adoc` fixes the continuum slab problem,
//! the exact defect of a receipt polynomial in it and the energy identity.
//! Everything certified is an exact rational from original words; the only
//! rounding is an outward square root. Floating values are diagnostics.

mod defect;
mod dual;
mod envelope;
mod exact;
mod point;
mod stress;
#[cfg(test)]
mod tests;

pub use defect::{
    DEFECT_WORK_BOUND, DefectRefusal, InstantDefect, PhaseIntegrals, ResponseDefect, TubeChannel,
};
pub use envelope::{
    BlockCell, ChannelCell, EvidenceTier, PhaseNormalStress, PhasePressure,
    PhaseSurfaceNormalStress, Radius, RateCell, RateEnergy, RateLoss, ResponseTube,
    ResponseTubeCertificate, StateEnergy, TUBE_BLOCKS, TUBE_EXTEND_WORK, TubeAxis, TubeBlock,
    TubeCell, TubePart, TubePremise, TubeRefusal, TubeStart, TubeWindow,
};
pub use num_rational::BigRational as ExactRational;
pub use point::{
    PointCandidateNormal, PointHeight, PointNormalStress, PointPressure, PointRadii,
    PointRestoring, PointSlope, PointStressRadius, PointSurfaceNormalStress, PointSurfaceShear,
};
pub use stress::PhaseStressRadius;

//! Returned binary64 traction words and their declared meaning.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::identity::{ProblemId, SurfaceId};
use super::problem::GaugeRule;
use crate::cartesian::{Axis3, ExactRational3};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

/// Three returned binary64 bit patterns and the quantity they claim to denote:
/// the traction on one surface of one problem at one physical time, for one
/// pressure representative.
///
/// Words are kept as returned. Decoding happens at comparison, where each
/// finite word denotes its exact dyadic value and NaN or infinity is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CandidateWords {
    problem: ProblemId,
    surface: SurfaceId,
    time: ExactRational3,
    representative: GaugeRule,
    words: [u64; 3],
}

impl CandidateWords {
    pub fn new(
        problem: ProblemId,
        surface: SurfaceId,
        time: ExactRational3,
        representative: GaugeRule,
        words: [u64; 3],
    ) -> Self {
        Self {
            problem,
            surface,
            time,
            representative,
            words,
        }
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn surface(&self) -> &SurfaceId {
        &self.surface
    }
    /// Claimed physical time in seconds.
    pub fn time(&self) -> ExactRational3 {
        self.time
    }
    pub fn representative(&self) -> GaugeRule {
        self.representative
    }
    pub fn words(&self) -> [u64; 3] {
        self.words
    }

    /// The same claim for the reversed normal: every sign bit flips, which is
    /// exact negation of each finite word.
    pub fn negated(&self) -> Self {
        Self {
            surface: self.surface.reversed(),
            words: self.words.map(|word| word ^ (1 << 63)),
            ..self.clone()
        }
    }

    /// Exact decoded components; the first nonfinite component is refused.
    pub fn decode(&self) -> Result<[CertificateRational; 3], CertificateRefusal> {
        let mut decoded = [
            CertificateRational::zero(),
            CertificateRational::zero(),
            CertificateRational::zero(),
        ];
        for ((slot, word), component) in decoded.iter_mut().zip(self.words).zip(AXES) {
            *slot = CertificateRational::from_binary64(word)
                .ok_or(CertificateRefusal::NonfiniteWord { component })?;
        }
        Ok(decoded)
    }
}

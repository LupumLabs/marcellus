//! The endpoint mismatch `j >= ||v(b) - z||_2` of a Bernstein reference.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::bernstein::{BERNSTEIN_DEGREE, BernsteinReference};
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::identity::{CentreId, PhysicalSupportId, ProblemId};
use super::{SteadyCentre, physical_upper, plus, square_upper};

/// `j >= ||v(b) - z||_2` and the tail `j_tail` of one reference against one
/// centre, bound to both. Built only by [`EndpointMismatch::new`].
///
/// The end control of the last cell is `v(b)` exactly, since the Bernstein
/// basis interpolates its end controls; row `l` stands for
/// `2 c_l sin(kappa_l x)` in the translated frame, the centre's convention,
/// so the difference is formed coefficient by coefficient on the module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EndpointMismatch {
    problem: ProblemId,
    support: PhysicalSupportId,
    digest: [u8; 32],
    horizon: CertificateRational,
    centre: CentreId,
    upper: CertificateRational,
    reach: u32,
}

impl EndpointMismatch {
    /// Refuses a reference and a centre of different problems
    /// (`ProblemMismatch`); overflow is `Capacity`.
    pub fn new(
        reference: &BernsteinReference,
        centre: &SteadyCentre,
    ) -> Result<Self, CertificateRefusal> {
        if reference.problem() != centre.problem() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        let support = reference.support();
        let rows = support.frequencies().len();
        let last = reference
            .cell_controls(reference.cells() - 1)
            .unwrap_or_else(|| unreachable!("an admitted reference has a cell"));
        let end = &last[BERNSTEIN_DEGREE * rows..];
        let scale = reference.scale();
        let unit = Enclosure::point(Dyadic::from_parts(1, scale.exponent())?).multiply(
            Enclosure::from_rational(&CertificateRational::new(
                1,
                u128::from(scale.denominator().get()),
            )?)?,
        )?;
        let field = centre.field();
        let mut sum = Dyadic::ZERO;
        for (l, m) in support.frequencies().iter().zip(end) {
            let z = field.at(*l);
            let mut gap = [Enclosure::ZERO; 3];
            for ((slot, m), z) in gap.iter_mut().zip(m).zip(z) {
                *slot = Enclosure::integer(i128::from(*m))?
                    .multiply(unit)?
                    .subtract(z)?;
            }
            sum = plus(sum, square_upper(&gap)?)?;
        }
        // The rows of `z` off the reference's support, where `v(b) = 0`.
        let mut inside = support.frequencies().to_vec();
        inside.sort_unstable();
        for c in field.coefficients() {
            if inside.binary_search(&c.frequency).is_err() {
                sum = plus(sum, square_upper(&c.value)?)?;
            }
        }
        Ok(Self {
            problem: reference.problem().clone(),
            support: support.id().clone(),
            digest: *reference.digest(),
            horizon: reference.horizon().clone(),
            centre: centre.id().clone(),
            upper: physical_upper(&centre.volume, sum)?,
            reach: support.radius().max(centre.support_radius()),
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// The reference's physical support.
    pub fn support(&self) -> &PhysicalSupportId {
        &self.support
    }
    /// The reference's pinned digest.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    /// `b`, in s.
    pub fn horizon(&self) -> &CertificateRational {
        &self.horizon
    }
    pub fn centre(&self) -> &CentreId {
        &self.centre
    }
    /// `j`, an upper of `||v(b) - z||_2`.
    pub fn upper(&self) -> &CertificateRational {
        &self.upper
    }
    /// `max(N_v, N_z)`: `v(b) - z` lives at `q <= max(N_v, N_z)`.
    pub fn reach(&self) -> u32 {
        self.reach
    }
    /// `j_tail >= A_sigma(Q_N (v(b) - z))`: zero when both supports lie in
    /// `q <= N`; `None` otherwise, as no tail is bounded here.
    pub fn tail(&self, cutoff: u32) -> Option<CertificateRational> {
        (self.reach <= cutoff).then(CertificateRational::zero)
    }
}

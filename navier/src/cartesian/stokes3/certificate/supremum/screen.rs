//! The RMS lower, the two triangle uppers, the room judgment and the
//! physical status.
//!
//! Boxes. Each coordinate enters through [`Scalar`] magnitude bounds: the RMS
//! sums squared lower magnitudes, so `R_G^2` is then an exact lower; `a`,
//! `c`, the zero norm and the component moduli use squared upper magnitudes;
//! `|b|` is the larger endpoint magnitude of the exact interval of
//! `sum_j re_j im_j`. For a point coordinate both magnitudes are `|x|` and
//! the interval is `[b, b]`, so a degenerate box reproduces the point screens
//! operand for operand.
//!
//! Rounding. Every square root is outward:
//! [`CertificateRational::sqrt_upper_dyadic`] at `2^-k`, `k = precision`. A
//! mode's Gram entries `a`, `c` and `|b|` are rounded up to `2^-2k`
//! (`lambda_max` is nondecreasing in each) and the inner root is taken at
//! `2^-2k`, so `lambda_up <= lambda_max + 4^(1-k)` and the mode upper
//! `2 sqrt_upper_dyadic(lambda_up)` exceeds `2 sqrt(lambda_max)` by at most
//! `6 2^-k`. The zero norm and the final Euclidean norm each add at most
//! `2^-k`; each component modulus, doubled, adds at most `2 2^-k` to its
//! component sum. `R_G^2` is exact.
//!
//! Width. With coordinates below `2^256` and `k <= SUPREMUM_PRECISION_BITS =
//! 512`, a Gram entry has at most 1538-bit numerator and 1536-bit denominator,
//! the inner radicand about 3080 and 2050, and its scaled root operand below
//! 5130 bits; the registers hold 10240. The exact sum `R_G^2` and the
//! component sums grow with the number of distinct non-dyadic denominators;
//! [`CertificateRefusal::Capacity`] stays the checked refusal there.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::problem::TerminalProblem3;
use super::super::surface::SharpSurface3;
use super::super::verdict::{SupplierEvidence, admitted, surface_of};
use super::interval::{Scalar, dot_upper};
use super::native::NormingFactor;
use super::{BoxPolynomial, Coefficient, Polynomial};
use crate::cartesian::Axis3;
use std::cmp::Ordering;

/// Largest admitted screen precision `k`; roots are rounded at `2^-k`.
pub const SUPREMUM_PRECISION_BITS: u32 = 512;

fn sum_squares(v: &[CertificateRational; 3]) -> Result<CertificateRational, CertificateRefusal> {
    let mut sum = CertificateRational::zero();
    for x in v {
        sum = sum.add(&x.square()?)?;
    }
    Ok(sum)
}

fn uppers<S: Scalar>(v: &[S; 3]) -> Result<[CertificateRational; 3], CertificateRefusal> {
    let [a, b, c] = v.each_ref().map(S::magnitude_upper);
    Ok([a?, b?, c?])
}

fn lowers<S: Scalar>(v: &[S; 3]) -> Result<[CertificateRational; 3], CertificateRefusal> {
    let [a, b, c] = v.each_ref().map(S::magnitude_lower);
    Ok([a?, b?, c?])
}

fn twice(x: &CertificateRational) -> Result<CertificateRational, CertificateRefusal> {
    Ok(x.add(x)?)
}

/// `2 sqrt_upper_dyadic(lambda_up)`, an outward upper of
/// `max_theta ||g e^(i theta) + conj(g) e^(-i theta)||_2 = 2 sqrt(lambda_max)`.
/// For a box, the maximum over every point it encloses.
pub(super) fn vector_mode_upper<S: Scalar>(
    g: &Coefficient<S>,
    precision: u32,
) -> Result<CertificateRational, CertificateRefusal> {
    let inner = 2 * precision;
    let a = sum_squares(&uppers(&g.re)?)?.dyadic_ceiling(inner)?;
    let c = sum_squares(&uppers(&g.im)?)?.dyadic_ceiling(inner)?;
    let b = dot_upper(&g.re, &g.im)?.dyadic_ceiling(inner)?;
    let radicand = a.subtract(&c)?.half()?.square()?.add(&b.square()?)?;
    let lambda = a
        .add(&c)?
        .half()?
        .add(&radicand.sqrt_upper_dyadic(inner)?)?;
    twice(&lambda.sqrt_upper_dyadic(precision)?)
}

/// The screens of one polynomial at one precision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Screens {
    axis: Axis3,
    time: CertificateRational,
    degree: [u32; 3],
    precision: u32,
    rms_squared: CertificateRational,
    rms_lower: CertificateRational,
    vector_triangle_upper: CertificateRational,
    component_triangle_upper: CertificateRational,
    best_upper: CertificateRational,
}

impl Screens {
    /// Refuses `precision > SUPREMUM_PRECISION_BITS` as `ScreenPrecision`.
    pub fn evaluate(polynomial: &Polynomial, precision: u32) -> Result<Self, CertificateRefusal> {
        Self::screen(polynomial, precision)
    }

    /// The screens of every polynomial the box encloses: `rms_squared` is a
    /// lower, the triangles uppers. Refuses as [`Self::evaluate`].
    pub fn evaluate_box(
        polynomial: &BoxPolynomial,
        precision: u32,
    ) -> Result<Self, CertificateRefusal> {
        Self::screen(polynomial, precision)
    }

    fn screen<S: Scalar>(
        polynomial: &Polynomial<S>,
        precision: u32,
    ) -> Result<Self, CertificateRefusal> {
        if precision > SUPREMUM_PRECISION_BITS {
            return Err(CertificateRefusal::ScreenPrecision);
        }
        let zero_upper = uppers(polynomial.zero())?;
        let mut rms_squared = sum_squares(&lowers(polynomial.zero())?)?;
        let mut vector = sum_squares(&zero_upper)?.sqrt_upper_dyadic(precision)?;
        let mut component = zero_upper;
        for (_, g) in polynomial.modes() {
            let (re, im) = (uppers(&g.re)?, uppers(&g.im)?);
            let energy = sum_squares(&lowers(&g.re)?)?.add(&sum_squares(&lowers(&g.im)?)?)?;
            rms_squared = rms_squared.add(&twice(&energy)?)?;
            vector = vector.add(&vector_mode_upper(g, precision)?)?;
            for (sum, (re, im)) in component.iter_mut().zip(re.iter().zip(&im)) {
                let modulus = re
                    .square()?
                    .add(&im.square()?)?
                    .sqrt_upper_dyadic(precision)?;
                *sum = sum.add(&twice(&modulus)?)?;
            }
        }
        let component = sum_squares(&component)?.sqrt_upper_dyadic(precision)?;
        let best_upper = match vector.compare(&component)? {
            Ordering::Greater => component.clone(),
            _ => vector.clone(),
        };
        Ok(Self {
            axis: polynomial.axis(),
            time: polynomial.time().clone(),
            degree: polynomial.degree(),
            precision,
            rms_lower: rms_squared.sqrt_lower_dyadic(precision)?,
            rms_squared,
            vector_triangle_upper: vector,
            component_triangle_upper: component,
            best_upper,
        })
    }

    /// The screened polynomial's axis.
    pub fn axis(&self) -> Axis3 {
        self.axis
    }
    /// The screened polynomial's terminal time.
    pub fn time(&self) -> &CertificateRational {
        &self.time
    }
    /// The screened polynomial's band.
    pub fn degree(&self) -> [u32; 3] {
        self.degree
    }
    pub fn precision(&self) -> u32 {
        self.precision
    }
    /// `R_G^2`, exact for points and a lower for boxes; `R_G <= sup ||G||`.
    pub fn rms_squared(&self) -> &CertificateRational {
        &self.rms_squared
    }
    /// `sqrt_lower_dyadic(R_G^2)` at `2^-k`, a reported lower; [`Self::judge`]
    /// compares `R_G^2` exactly instead.
    pub fn rms_lower(&self) -> &CertificateRational {
        &self.rms_lower
    }
    /// The Gram triangle (H4), an outward upper on `sup ||G||`.
    pub fn vector_triangle_upper(&self) -> &CertificateRational {
        &self.vector_triangle_upper
    }
    /// The component triangle, an outward upper on `sup ||G||`.
    pub fn component_triangle_upper(&self) -> &CertificateRational {
        &self.component_triangle_upper
    }
    /// The smaller of the two uppers.
    pub fn best_upper(&self) -> &CertificateRational {
        &self.best_upper
    }

    /// Room success iff `best_upper <= r`; room refuted iff `R_G^2 > r^2`;
    /// otherwise undecided. Exclusive, since `R_G <= S <= best_upper`.
    /// The [`PhysicalStatus`] is judged beside it. Refuses a room on another
    /// axis (`AxisMismatch`) or at another time (`TimeMismatch`), and a band
    /// without a native norming factor (`NativeBand`).
    pub fn judge(&self, room: &Room) -> Result<ScreenVerdict, CertificateRefusal> {
        if room.axis() != self.axis {
            return Err(CertificateRefusal::AxisMismatch);
        }
        if room.time != self.time {
            return Err(CertificateRefusal::TimeMismatch);
        }
        let norming = NormingFactor::new(self.degree)?;
        let exceeds = |threshold: &CertificateRational| -> Result<bool, CertificateRefusal> {
            Ok(self.rms_squared.compare(&threshold.square()?)? == Ordering::Greater)
        };
        let judgment = if self.best_upper.compare(&room.value)? != Ordering::Greater {
            ScreenJudgment::RoomSuccess
        } else if exceeds(&room.value)? {
            ScreenJudgment::RoomRefuted
        } else {
            ScreenJudgment::Undecided
        };
        let torus = if exceeds(&room.torus_threshold)? {
            TorusStatus::FailureSomewhere
        } else {
            TorusStatus::Unjudged
        };
        let native = if judgment == ScreenJudgment::RoomSuccess {
            NativeStatus::Success
        } else if exceeds(&room.physical_threshold.multiply(norming.value())?)? {
            NativeStatus::FailureSomewhere
        } else {
            NativeStatus::Unjudged
        };
        Ok(ScreenVerdict {
            judgment,
            physical: PhysicalStatus { torus, native },
            room: room.clone(),
            precision: self.precision,
            best_upper: self.best_upper.clone(),
            rms_squared: self.rms_squared.clone(),
            norming,
            evidence: room.evidence.meet(SupplierEvidence::Conditional),
        })
    }
}

/// Where a room comes from: `r = tau - B - eta` for one traction case.
///
/// Unchecked until [`Room::new`] binds it to a problem.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RoomProvenance {
    /// The signed patch; its axis is the case's normal axis.
    pub surface: SharpSurface3,
    /// `tau > 0`, the traction tolerance.
    pub tolerance: CertificateRational,
    /// `B >= 0`, the ball from the finite observation to truth.
    pub ball: CertificateRational,
    /// `eta >= 0`, the uniform native rounding allowance.
    pub eta: CertificateRational,
    /// The evidence behind `B`, as its supplier declares it.
    pub evidence: SupplierEvidence,
}

/// A positive admitted room `r = tau - B - eta`, bound to a problem's
/// surface and terminal time.
///
/// `sup ||G|| <= r` gives `sup ||G|| + B + eta <= tau`, the sufficient
/// sum-form certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Room {
    time: CertificateRational,
    value: CertificateRational,
    torus_threshold: CertificateRational,
    physical_threshold: CertificateRational,
    evidence: SupplierEvidence,
    provenance: RoomProvenance,
}

impl Room {
    /// Refuses a surface of another problem (`ProblemMismatch`), a
    /// nonpositive tolerance, a negative ball or eta (`NegativeRadius`),
    /// operands or a room wider than `OPERAND_BITS`, and `tau - B - eta <= 0`
    /// (`NonPositiveRoom`).
    pub fn new(
        problem: &TerminalProblem3,
        provenance: RoomProvenance,
    ) -> Result<Self, CertificateRefusal> {
        let p = &provenance;
        surface_of(problem, &p.surface)?;
        [&p.tolerance, &p.ball, &p.eta]
            .into_iter()
            .try_for_each(admitted)?;
        if p.tolerance.is_negative() || p.tolerance.is_zero() {
            return Err(CertificateRefusal::NonPositiveTolerance);
        }
        if p.ball.is_negative() || p.eta.is_negative() {
            return Err(CertificateRefusal::NegativeRadius);
        }
        let value = p.tolerance.subtract(&p.ball)?.subtract(&p.eta)?;
        if value.is_negative() || value.is_zero() {
            return Err(CertificateRefusal::NonPositiveRoom);
        }
        admitted(&value)?;
        let torus_threshold = p.tolerance.add(&p.ball)?;
        let physical_threshold = torus_threshold.add(&p.eta)?;
        Ok(Self {
            time: CertificateRational::exact(problem.time()),
            value,
            torus_threshold,
            physical_threshold,
            evidence: p.evidence,
            provenance,
        })
    }

    /// `r = tau - B - eta`.
    pub fn value(&self) -> &CertificateRational {
        &self.value
    }
    /// `tau`.
    pub fn tolerance(&self) -> &CertificateRational {
        &self.provenance.tolerance
    }
    /// `B`.
    pub fn ball(&self) -> &CertificateRational {
        &self.provenance.ball
    }
    /// `eta`.
    pub fn eta(&self) -> &CertificateRational {
        &self.provenance.eta
    }
    /// `tau + B`: what `sup ||G||` must exceed for failure of the exact-real
    /// `E - F` somewhere on the full torus.
    pub fn torus_threshold(&self) -> &CertificateRational {
        &self.torus_threshold
    }
    /// `tau + B + eta`: what the native maximum of `||G||` must exceed for
    /// failure of `c_pair - F` at some admitted native query.
    pub fn physical_threshold(&self) -> &CertificateRational {
        &self.physical_threshold
    }
    /// The surface's normal axis.
    pub fn axis(&self) -> Axis3 {
        self.provenance.surface.axis()
    }
    /// The problem's terminal time.
    pub fn time(&self) -> &CertificateRational {
        &self.time
    }
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
    pub fn provenance(&self) -> &RoomProvenance {
        &self.provenance
    }
}

/// The screen decision about the sum-form certificate, never the physical
/// case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScreenJudgment {
    /// `sup ||G|| <= best_upper <= r`.
    RoomSuccess,
    /// `r < R_G <= sup ||G||`: no upper can fit the room.
    RoomRefuted,
    /// `R_G <= r < best_upper`: a grid stage is needed.
    Undecided,
}

/// A [`ScreenJudgment`] with the room and exact operands that produced it;
/// only [`Screens::judge`] makes one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScreenVerdict {
    judgment: ScreenJudgment,
    physical: PhysicalStatus,
    room: Room,
    precision: u32,
    best_upper: CertificateRational,
    rms_squared: CertificateRational,
    norming: NormingFactor,
    evidence: SupplierEvidence,
}

impl ScreenVerdict {
    pub fn judgment(&self) -> ScreenJudgment {
        self.judgment
    }
    /// The judged room, with its provenance.
    pub fn room(&self) -> &Room {
        &self.room
    }
    pub fn precision(&self) -> u32 {
        self.precision
    }
    pub fn best_upper(&self) -> &CertificateRational {
        &self.best_upper
    }
    pub fn rms_squared(&self) -> &CertificateRational {
        &self.rms_squared
    }
    /// The room's evidence met with `Conditional`: `eta_uniform` is not
    /// verified, so a screen verdict is never `Admitted`.
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
    /// The norming factor of the polynomial's band.
    pub fn norming_factor(&self) -> &NormingFactor {
        &self.norming
    }
    /// The physical status, judged beside [`Self::judgment`].
    pub fn physical(&self) -> PhysicalStatus {
        self.physical
    }
}

/// The physical status of a traction case on its two targets, apart from
/// the [`ScreenJudgment`]: a refuted room is not physical failure.
///
/// Both are conditional on the room's suppliers; a failure is existence,
/// never a located witness. The native status further assumes the supplied
/// norming theorem behind `Lambda_M` and that
/// every final coordinate `j/M` is an admitted native query.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhysicalStatus {
    torus: TorusStatus,
    native: NativeStatus,
}

impl PhysicalStatus {
    /// The exact-real `E - F` over the full torus.
    pub fn torus(self) -> TorusStatus {
        self.torus
    }
    /// `c_pair - F` over the admitted native queries.
    pub fn native(self) -> NativeStatus {
        self.native
    }
}

/// The full-torus status of `E - F`, `||E - F|| >= ||G|| - B`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TorusStatus {
    /// `R_G^2 > (tau + B)^2`: `sup ||E - F|| > tau`.
    FailureSomewhere,
    /// No full-torus decision is made otherwise.
    Unjudged,
}

/// The native status of `c_pair - F`, within `B + eta` of `G`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NativeStatus {
    /// `best_upper + B + eta <= tau`, the room success.
    Success,
    /// `R_G^2 > ((tau + B + eta) Lambda_M)^2`: the native maximum of `||G||`
    /// is at least `R_G/Lambda_M > tau + B + eta`, so some admitted query
    /// fails. This assumes the supplied norming theorem and admission of every
    /// final coordinate `j/M` as a native query.
    FailureSomewhere,
    /// Neither.
    Unjudged,
}

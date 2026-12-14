//! Original-word admission and the integrated affine impulse row.

use super::super::super::port::{PortRefusal, parameter};
use super::super::super::{ChargeRefusal, Context, RadiusRefusal, Ratio, add, at_least, product};
use super::{ImpulseUpperWords, MomentRefusal, MomentUpperWords, decode_word, evaluate_moment};

/// Physical base stress, affine in time on `[0, duration]`, for a slab starting at rest.
/// Each field is the original IEEE binary64 bit pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineBaseStressWords {
    /// Duration in seconds. It must be finite and positive.
    pub duration: u64,
    /// Constant fluid density in kg/m³. It must be finite and positive.
    pub density: u64,
    /// Uniform along-wind surface stresses at time zero and at the duration,
    /// in pascals. Each is finite and nonnegative, including either signed zero.
    /// These are base-traction words, distinct from the perturbation Fourier loads.
    pub stress: [u64; 2],
}

/// The original scalar rejected by affine window admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseStressWord {
    Duration,
    Density,
    StressAtStart,
    StressAtEnd,
}

#[derive(Clone, Copy, Debug)]
pub enum AffineMomentRefusal {
    Input(BaseStressWord),
    Impulse(RadiusRefusal),
    InsufficientImpulse,
    Arithmetic(RadiusRefusal),
    Moment(MomentRefusal),
}

impl From<RadiusRefusal> for AffineMomentRefusal {
    fn from(cause: RadiusRefusal) -> Self {
        Self::Arithmetic(cause)
    }
}

impl From<ChargeRefusal> for AffineMomentRefusal {
    fn from(cause: ChargeRefusal) -> Self {
        Self::Arithmetic(RadiusRefusal::Arithmetic(cause))
    }
}

impl std::fmt::Display for AffineMomentRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "affine base-stress moment refusal: {self:?}")
    }
}

impl std::error::Error for AffineMomentRefusal {}

/// An exact arithmetic assessment bound to one original affine base-stress window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineMomentAssessment {
    window: AffineBaseStressWords,
    impulse: ImpulseUpperWords,
    moment: MomentUpperWords,
}

impl AffineMomentAssessment {
    pub const fn window(&self) -> AffineBaseStressWords {
        self.window
    }

    pub const fn impulse_upper(&self) -> ImpulseUpperWords {
        self.impulse
    }

    pub const fn moment_upper(&self) -> MomentUpperWords {
        self.moment
    }
}

/// Read a physical binary64 word exactly. Only stress may be zero.
fn physical(
    ctx: &mut Context,
    word: u64,
    role: BaseStressWord,
) -> Result<Ratio, AffineMomentRefusal> {
    if matches!(
        role,
        BaseStressWord::StressAtStart | BaseStressWord::StressAtEnd
    ) && matches!(word, 0 | 0x8000_0000_0000_0000)
    {
        return Ok(Ratio {
            numerator: ctx.natural::<160>(0)?,
            denominator: ctx.natural::<160>(1)?,
        });
    }
    match parameter(ctx, word) {
        Ok(value) => Ok(value),
        Err(PortRefusal::Radius(cause)) => Err(AffineMomentRefusal::Arithmetic(cause)),
        Err(_) => Err(AffineMomentRefusal::Input(role)),
    }
}

fn impulse_check(
    window: AffineBaseStressWords,
    impulse: ImpulseUpperWords,
) -> Result<(), AffineMomentRefusal> {
    let mut ctx = Context::new();
    let duration = physical(&mut ctx, window.duration, BaseStressWord::Duration)?;
    let density = physical(&mut ctx, window.density, BaseStressWord::Density)?;
    let first = physical(&mut ctx, window.stress[0], BaseStressWord::StressAtStart)?;
    let last = physical(&mut ctx, window.stress[1], BaseStressWord::StressAtEnd)?;
    let upper = match decode_word(&mut ctx, impulse.significand, impulse.exponent) {
        Ok(value) => value,
        Err(cause) => return Err(AffineMomentRefusal::Impulse(cause)),
    };
    let stress_sum = add(&mut ctx, &first, &last)?;
    let total = product(&mut ctx, &duration, &stress_sum)?;
    let twice_density = add(&mut ctx, &density, &density)?;
    let limit = product(&mut ctx, &twice_density, &upper)?;
    if !at_least(&mut ctx, &limit, &total)? {
        return Err(AffineMomentRefusal::InsufficientImpulse);
    }
    Ok(())
}

/// Check the proposed impulse and moment for a prescribed affine base stress.
///
/// The first exact row checks `duration * (stress[0] + stress[1]) / (2 * density) <= Q_hi`.
/// The second checks `Q_hi² <= pi_lo * M_b` with the fixed Q48 lower endpoint of pi.
/// The dyadic proposals use a normalized 64-bit significand and an exponent
/// in `[-1024, 1024]`. The unique zero proposal uses `(0, 0)`.
///
/// For a matching velocity profile solving the depth-monotone diffusion problem
/// from rest with an absorbing bed, the returned moment bounds `∫₀ʰ y U(t, y)² dy`
/// throughout the original window. The depth coordinate `y` increases downward
/// from the free surface (`0`) to the bed (`h`). That profile correspondence is a
/// consumer premise.
///
/// # Errors
///
/// Returns the invalid original input role, invalid dyadic proposal, insufficient
/// impulse or moment, or a bounded arithmetic refusal.
pub fn evaluate_affine_moment(
    window: AffineBaseStressWords,
    impulse: ImpulseUpperWords,
    moment: MomentUpperWords,
) -> Result<AffineMomentAssessment, AffineMomentRefusal> {
    impulse_check(window, impulse)?;
    let checked = match evaluate_moment(impulse, moment) {
        Ok(checked) => checked,
        Err(cause) => return Err(AffineMomentRefusal::Moment(cause)),
    };
    Ok(AffineMomentAssessment {
        window,
        impulse,
        moment: checked.words(),
    })
}

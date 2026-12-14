//! Response words of the air derived from an enclosure rectangle.
//!
//! An external certificate encloses the complex air pressure coefficient
//! `Z` of one record (mode, direction `s`, the uncoupled water frequency `w`,
//! wind, roughness) by a rectangle `[aL, aU] x [bL, bU]`. On the `s`-wave the
//! frozen three-term law with added mass `mu = rho_a / q` and gyroscopic
//! coefficient `Gam` reproduces `Z` exactly for `Hc = mu w^2 - s Gam w - Re Z`
//! and `G = Im Z`, whatever `Gam` (Lean `AirRectangle.frozen_response`;
//! `Im Z >= 0` is energy input on the following wave, `frozen_work`). With
//! `g = s Gam`, `Q = k0^2 |n|^2` the exact `q^2` and the frequency words
//! `[wL, wU]`, the kernel checks on exact words:
//!
//! ```text
//! AR1  0 <= iU and rho_a^2 wU^4 <= iU^2 Q;   iL <= 0 or iL^2 Q <= rho_a^2 wL^4
//!      kL = iL - max(g wL, g wU),  kU = iU - min(g wL, g wU)
//! AR2  max((kL - aU - H0)^2, (kU - aL - H0)^2) + max((bL - G0)^2, (bU - G0)^2) <= r^2
//! ```
//!
//! AR1 is Lean `inertia_le` and `le_inertia`, hence `kL <= K <= kU` for the
//! stiffness `K = mu w^2 - s Gam w` (`stiffness_mem`). AR2 at the centre
//! `(H0, G0) = (Hs, 0)` with `r = Zr` is `corner_of_rectangle`, and both
//! rows together are `response_of_rectangle`: `Zr` bounds
//! `sqrt((Hc - Hs)^2 + G^2)`, the response word of the stored rate row. At
//! the centre of a reference law `(Hr, Gr)` with `r = S` the row is AR3,
//! `spread_of_rectangle`, and both rows are `reference_spread_of_rectangle`:
//! `S` bounds `sqrt((Hc - Hr)^2 + (G - Gr)^2)`, the spread word of the
//! allowance, whose admitted `Gam` is then the reference's exactly. Any `Gam`
//! and `Hs` the caller chooses are exact; no profile moment is a premise, it
//! only keeps the corner small.
//!
//! Words are binary64 bit patterns and radius words, decoded exactly at the
//! finest scale `2^-F` the input needs. With `F <= 256` fractional and 64
//! integer bits a decoded word is below `2^320`; the products of AR1 sit at
//! `2^-6F` below `2^1930` and the squares of AR2 at `2^-4F` below `2^1290`,
//! inside the wide register. A capacity overflow is a refusal, never a
//! truncation.
use super::super::allowance::PortReferenceV2;
use super::*;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{Small, decoded, visit};
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::{
    ComplexIntervalV1, IntervalWordsV1, signed_at_least,
};
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS,
};
use crate::free_surface::response::residual::arithmetic::Integer;

/// Direction of a record's wave against a wind that projects positively on
/// the catalogue wave vector `n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AirDirection {
    /// `s = 1`: the phase pair (cosine, sine) turns as `(cos w t, sin w t)`,
    /// the wave travels along `n`, with the wind (Lean `travelling`).
    Following,
    /// `s = -1`: the wave travels against the wind.
    Opposing,
}

/// Identity of an air record: the words a caller names to ask for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AirRecordV1 {
    /// Catalogue mode, an index into `WAVES`.
    pub mode: usize,
    pub direction: AirDirection,
    /// Binary64 word of the reference wind speed `U10`, in m/s.
    pub wind: u64,
    /// Binary64 word of the roughness length `z0`, in m.
    pub roughness: u64,
}

/// Binary64 words of the water and the air the record was computed for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AirMediumV1 {
    pub depth: u64,
    pub density: u64,
    pub gravity: u64,
    pub tension: u64,
    pub base_wave_number: u64,
    pub air_density: u64,
}

/// Enclosure of `Z` on one record, binary64 words rounded outward from the
/// certificate's decimals. That it encloses `Z` is the caller's premise
/// `AirRectangle`: an inviscid logarithmic profile with the record's wind and
/// roughness, small slope, and the air response frozen at the uncoupled
/// water frequency of the record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AirRectangleV1 {
    pub record: AirRecordV1,
    pub medium: AirMediumV1,
    /// Enclosure of the uncoupled water frequency `w`, in rad/s.
    pub frequency: IntervalWordsV1,
    /// Enclosures of `Re Z` (`real`) and `Im Z` (`imaginary`), in Pa/m.
    pub response: ComplexIntervalV1,
}

/// The caller's law words of one mode on one record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AirLawV1 {
    pub record: AirRecordV1,
    /// Gyroscopic coefficient `Gam`, a signed binary64 word, in Pa s/m.
    pub gyro: u64,
    /// Stored reactive weight `Hs` of the mode.
    pub weight: StoredWeightV1,
    /// Untrusted upper bound of the wave number `q`, in 1/m, for the stored
    /// rate row.
    pub wave_number: RadiusWordsV1,
}

/// Untrusted words: the inertia interval `[iL, iU]` of `rho_a w^2 / q` as
/// binary64 words, and the corner `Zr`.
#[derive(Clone, Copy, Debug)]
pub struct AirCornerCandidates {
    pub inertia: IntervalWordsV1,
    pub corner: RadiusWordsV1,
}

/// The caller's reference law of one mode on one record, for the allowance.
/// The admitted gyroscopic coefficient is the reference's exactly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AirReferenceLawV1 {
    pub record: AirRecordV1,
    /// Reference reactive coefficient `Hr`, a signed binary64 word, in Pa/m.
    pub reactive: u64,
    /// Reference slope coefficient `Gr`, a signed binary64 word, in Pa/m.
    pub slope: u64,
    /// Gyroscopic coefficient `Gam` of the reference and of the admitted law,
    /// a signed binary64 word, in Pa s/m.
    pub gyro: u64,
    /// Reference added mass `m`, a nonnegative binary64 word, in kg/m^2.
    pub mass: u64,
    /// Upper bound of `|rho_a / q - m|`, checked by the allowance, in kg/m^2.
    pub mass_spread: RadiusWordsV1,
    /// Untrusted upper bound of the wave number `q`, in 1/m.
    pub wave_number: RadiusWordsV1,
}

/// Untrusted words: the inertia interval and the spread `S`.
#[derive(Clone, Copy, Debug)]
pub struct AirReferenceCandidates {
    pub inertia: IntervalWordsV1,
    pub spread: RadiusWordsV1,
}

/// One refusal per failing row.
#[derive(Clone, Copy, Debug)]
pub enum AirRefusal {
    /// The law names a mode outside the catalogue.
    UnknownMode,
    /// The rectangle is of another mode than the law.
    ForeignMode,
    /// The rectangle is of the other direction.
    ForeignDirection,
    /// The rectangle is of another wind word.
    ForeignWind,
    /// The rectangle is of another roughness word.
    ForeignRoughness,
    /// A medium word of the rectangle differs from the parameter or air
    /// density word of the evaluation.
    ForeignMedium,
    /// A NaN or infinite word.
    Nonfinite,
    /// The words need more than the admitted fractional or integer bits.
    InputCapacity,
    /// The air density word is negative, negative zero included.
    NegativeAirDensity,
    /// A zero weight marked as lowering.
    NoncanonicalWeight,
    /// `wL < 0`.
    NegativeFrequency,
    /// `wL > wU`.
    InvertedFrequency,
    /// `aL > aU`.
    InvertedReal,
    /// `bL > bU`.
    InvertedImaginary,
    /// An opposing record with a nonzero `Im Z` word.
    OpposingQuadrature,
    /// AR1, upper row: `iU < 0` or `iU^2 Q < rho_a^2 wU^4`.
    InsufficientInertia,
    /// AR1, lower row: `iL > 0` and `iL^2 Q > rho_a^2 wL^4`.
    ExcessiveInertia,
    /// AR2 at the centre `(Hs, 0)`: the corner word is below the worst corner.
    InsufficientCorner,
    /// AR3 at the reference `(Hr, Gr)`: the spread word is below the worst
    /// corner.
    InsufficientSpread,
    Port(PortRefusal),
}

impl From<PortRefusal> for AirRefusal {
    fn from(value: PortRefusal) -> Self {
        Self::Port(value)
    }
}

impl From<RadiusRefusal> for AirRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Port(PortRefusal::Radius(value))
    }
}

impl From<ChargeRefusal> for AirRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Port(PortRefusal::Radius(RadiusRefusal::Arithmetic(value)))
    }
}

impl std::fmt::Display for AirRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "air rectangle refusal: {self:?}")
    }
}

impl std::error::Error for AirRefusal {}

/// A response corner derived from an air rectangle. Only successful exact
/// checking constructs it; it records the law, the parameter and air density
/// words and the record's frequency it was checked under.
///
/// It grants that `response` bounds `sqrt((Hc - Hs)^2 + G^2)` for the frozen
/// law with `Hc = (rho_a / q) w^2 - s Gam w - Re Z` and `G = Im Z` at every
/// `Z` in the rectangle and `w` in the frequency words. It grants no
/// enclosure of `Z`, which is the caller's premise `AirRectangle`, no
/// adequacy of the frozen law away from the record's direction and
/// frequency, and no viscous correction.
#[derive(Clone, Copy, Debug)]
pub struct AirCorner {
    law: AirLawV1,
    parameters: [u64; 6],
    air_density: u64,
    frequency: IntervalWordsV1,
    inertia: IntervalWordsV1,
    response: RadiusWordsV1,
    statistics: RadiusStatistics,
}

impl AirCorner {
    pub const fn record(&self) -> AirRecordV1 {
        self.law.record
    }

    pub const fn law(&self) -> AirLawV1 {
        self.law
    }

    /// Original words h, rho, mu, g, gamma, k0 of the check.
    pub const fn parameters(&self) -> [u64; 6] {
        self.parameters
    }

    /// Binary64 word of the air density `rho_a` of the added mass `rho_a / q`.
    pub const fn air_density(&self) -> u64 {
        self.air_density
    }

    /// The record's frequency words.
    pub const fn frequency(&self) -> IntervalWordsV1 {
        self.frequency
    }

    /// The checked inertia words `[iL, iU]`.
    pub const fn inertia(&self) -> IntervalWordsV1 {
        self.inertia
    }

    /// Checked upper bound of `sqrt((Hc - Hs)^2 + G^2)`, in Pa/m.
    pub const fn response(&self) -> RadiusWordsV1 {
        self.response
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }

    /// The corner words this response supplies to the stored rate row.
    pub(super) const fn corner(&self) -> StoredCornerV1 {
        StoredCornerV1 {
            weight: self.law.weight,
            response: self.response,
            velocity_response: RadiusWordsV1::ZERO,
            wave_number: self.law.wave_number,
        }
    }
}

/// A reference law whose spread is derived from an air rectangle. Only
/// successful exact checking constructs it; it records the law, the parameter
/// and air density words and the record's frequency it was checked under.
///
/// It grants that `spread` bounds `sqrt((Hc - Hr)^2 + (G - Gr)^2)` for the
/// frozen law with the reference's `Gam` and the added mass `rho_a / q` at
/// every `Z` in the rectangle and `w` in the frequency words, so that its
/// gyroscopic spread is zero. It grants no enclosure of `Z`, which is the
/// caller's premise `AirRectangle`, no velocity coefficient and no added mass
/// tolerance: the allowance checks `|rho_a / q - m| <= mass_spread`.
#[derive(Clone, Copy, Debug)]
pub struct AirReference {
    law: AirReferenceLawV1,
    parameters: [u64; 6],
    air_density: u64,
    frequency: IntervalWordsV1,
    inertia: IntervalWordsV1,
    spread: RadiusWordsV1,
    statistics: RadiusStatistics,
}

impl AirReference {
    pub const fn record(&self) -> AirRecordV1 {
        self.law.record
    }

    pub const fn law(&self) -> AirReferenceLawV1 {
        self.law
    }

    /// Original words h, rho, mu, g, gamma, k0 of the check.
    pub const fn parameters(&self) -> [u64; 6] {
        self.parameters
    }

    /// Binary64 word of the air density `rho_a` of the added mass `rho_a / q`.
    pub const fn air_density(&self) -> u64 {
        self.air_density
    }

    /// The record's frequency words.
    pub const fn frequency(&self) -> IntervalWordsV1 {
        self.frequency
    }

    /// The checked inertia words `[iL, iU]`.
    pub const fn inertia(&self) -> IntervalWordsV1 {
        self.inertia
    }

    /// Checked upper bound of `sqrt((Hc - Hr)^2 + (G - Gr)^2)`, in Pa/m.
    pub const fn spread(&self) -> RadiusWordsV1 {
        self.spread
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }

    /// The reference words this law supplies to the allowance: the derived
    /// spread and no gyroscopic spread.
    pub const fn reference(&self) -> PortReferenceV2 {
        PortReferenceV2 {
            reactive: self.law.reactive,
            slope: self.law.slope,
            gyro: self.law.gyro,
            mass: self.law.mass,
            spread: self.spread,
            gyro_spread: RadiusWordsV1::ZERO,
            mass_spread: self.law.mass_spread,
            wave_number: self.law.wave_number,
        }
    }
}

type Air<T> = Result<T, AirRefusal>;

/// Centre of the distance row in words: the stored weight `(Hs, 0)` or a
/// reference law `(Hr, Gr)`.
enum Centre {
    Stored(StoredWeightV1),
    Reference { reactive: u64, slope: u64 },
}

/// Decoded words at the common scale `2^-F`.
struct Words {
    real: [Small; 2],
    imaginary: [Small; 2],
    frequency: [Small; 2],
    inertia: [Small; 2],
    /// `g = s Gam`.
    gyro: Small,
    air: Small,
    base: Small,
    reactive: Small,
    slope: Small,
    radius: Small,
}

/// Word-for-word identity of the rectangle with the law's record and the
/// evaluation's medium, before any arithmetic.
fn bound(
    rectangle: &AirRectangleV1,
    record: &AirRecordV1,
    parameters: &[u64; 6],
    air_density: u64,
) -> Air<()> {
    if record.mode >= MODES {
        return Err(AirRefusal::UnknownMode);
    }
    let own = &rectangle.record;
    if own.mode != record.mode {
        return Err(AirRefusal::ForeignMode);
    }
    if own.direction != record.direction {
        return Err(AirRefusal::ForeignDirection);
    }
    if own.wind != record.wind {
        return Err(AirRefusal::ForeignWind);
    }
    if own.roughness != record.roughness {
        return Err(AirRefusal::ForeignRoughness);
    }
    let medium = &rectangle.medium;
    let same = medium.depth == parameters[0]
        && medium.density == parameters[1]
        && medium.gravity == parameters[3]
        && medium.tension == parameters[4]
        && medium.base_wave_number == parameters[5]
        && medium.air_density == air_density;
    if !same {
        return Err(AirRefusal::ForeignMedium);
    }
    Ok(())
}

fn scan(word: u64, fractional: &mut u32, integer: &mut u32) -> Air<()> {
    visit(word, fractional, integer).map_err(|_| AirRefusal::Nonfinite)
}

/// The scale a radius word `significand 2^exponent` needs.
fn scan_radius(words: RadiusWordsV1, fractional: &mut u32, integer: &mut u32) {
    if words.significand != 0 {
        if words.exponent < 0 && (-words.exponent) as u32 > *fractional {
            *fractional = (-words.exponent) as u32;
        }
        let top = words.exponent + 64;
        if top > 0 && top as u32 > *integer {
            *integer = top as u32;
        }
    }
}

fn scan_interval(interval: &IntervalWordsV1, fractional: &mut u32, integer: &mut u32) -> Air<()> {
    scan(interval.lower, fractional, integer)?;
    scan(interval.upper, fractional, integer)
}

/// Common scale `F` of every word of one evaluation.
fn scale(
    rectangle: &AirRectangleV1,
    inertia: &IntervalWordsV1,
    gyro: u64,
    air_density: u64,
    base: u64,
    centre: &Centre,
    radius: RadiusWordsV1,
) -> Air<u32> {
    let mut fractional = 0;
    let mut integer = 0;
    scan_interval(&rectangle.frequency, &mut fractional, &mut integer)?;
    scan_interval(&rectangle.response.real, &mut fractional, &mut integer)?;
    scan_interval(&rectangle.response.imaginary, &mut fractional, &mut integer)?;
    scan_interval(inertia, &mut fractional, &mut integer)?;
    scan(gyro, &mut fractional, &mut integer)?;
    scan(air_density, &mut fractional, &mut integer)?;
    scan(base, &mut fractional, &mut integer)?;
    match centre {
        Centre::Stored(weight) => scan_radius(weight.magnitude, &mut fractional, &mut integer),
        Centre::Reference { reactive, slope } => {
            scan(*reactive, &mut fractional, &mut integer)?;
            scan(*slope, &mut fractional, &mut integer)?;
        }
    }
    scan_radius(radius, &mut fractional, &mut integer);
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(AirRefusal::InputCapacity);
    }
    Ok(fractional)
}

/// A radius word with a sign, at the scale `2^-F`.
fn radius_word(
    ctx: &mut Context,
    words: RadiusWordsV1,
    negative: bool,
    fractional: u32,
) -> Air<Small> {
    if words.significand == 0 {
        return Ok(Small::ZERO);
    }
    let shift = words.exponent + fractional as i32;
    if shift < 0 {
        return Err(AirRefusal::InputCapacity);
    }
    let natural = ctx.natural::<16>(words.significand)?;
    let magnitude = ctx.shift(&natural, shift as usize)?;
    Ok(Small::signed(magnitude, negative))
}

fn pair(ctx: &mut Context, interval: &IntervalWordsV1, fractional: u32) -> Air<[Small; 2]> {
    Ok([
        decoded(ctx, interval.lower, fractional)?,
        decoded(ctx, interval.upper, fractional)?,
    ])
}

#[allow(clippy::too_many_arguments)]
fn words(
    ctx: &mut Context,
    rectangle: &AirRectangleV1,
    inertia: &IntervalWordsV1,
    gyro: u64,
    air_density: u64,
    base: u64,
    centre: &Centre,
    radius: RadiusWordsV1,
    fractional: u32,
) -> Air<Words> {
    let turn = decoded(ctx, gyro, fractional)?;
    let signed = match rectangle.record.direction {
        AirDirection::Following => turn,
        AirDirection::Opposing => turn.negate(),
    };
    let (reactive, slope) = match centre {
        Centre::Stored(weight) => (
            radius_word(ctx, weight.magnitude, weight.lowers, fractional)?,
            Small::ZERO,
        ),
        Centre::Reference { reactive, slope } => (
            decoded(ctx, *reactive, fractional)?,
            decoded(ctx, *slope, fractional)?,
        ),
    };
    Ok(Words {
        real: pair(ctx, &rectangle.response.real, fractional)?,
        imaginary: pair(ctx, &rectangle.response.imaginary, fractional)?,
        frequency: pair(ctx, &rectangle.frequency, fractional)?,
        inertia: pair(ctx, inertia, fractional)?,
        gyro: signed,
        air: decoded(ctx, air_density, fractional)?,
        base: decoded(ctx, base, fractional)?,
        reactive,
        slope,
        radius: radius_word(ctx, radius, false, fractional)?,
    })
}

/// `0 <= wL <= wU`, `aL <= aU`, `bL <= bU`, and `bL = bU = 0` on an
/// opposing record.
fn ordered(words: &Words, direction: AirDirection) -> Air<()> {
    let [low, high] = &words.frequency;
    if low.negative {
        return Err(AirRefusal::NegativeFrequency);
    }
    if !signed_at_least(high, low) {
        return Err(AirRefusal::InvertedFrequency);
    }
    if !signed_at_least(&words.real[1], &words.real[0]) {
        return Err(AirRefusal::InvertedReal);
    }
    if !signed_at_least(&words.imaginary[1], &words.imaginary[0]) {
        return Err(AirRefusal::InvertedImaginary);
    }
    let quadrature =
        !words.imaginary[0].magnitude.is_zero() || !words.imaginary[1].magnitude.is_zero();
    if direction == AirDirection::Opposing && quadrature {
        return Err(AirRefusal::OpposingQuadrature);
    }
    Ok(())
}

/// `value` at a scale finer by `2^bits`.
fn lifted<const N: usize>(ctx: &mut Context, value: &Integer<N>, bits: usize) -> Air<Integer<N>> {
    let magnitude = ctx.shift(&value.magnitude, bits)?;
    Ok(Integer::signed(magnitude, value.negative))
}

/// `rho_a^2 w^4` at `2^-6F`.
fn quartic(ctx: &mut Context, air: &Small, frequency: &Small) -> Air<Large> {
    let density: Small = ctx.mul(air, air)?;
    let square: Small = ctx.mul(frequency, frequency)?;
    let fourth: Large = ctx.mul(&square, &square)?;
    let wide = ctx.widen(&density)?;
    Ok(ctx.mul(&wide, &fourth)?)
}

/// `i^2 Q` at `2^-6F`, with `Q = k0^2 |n|^2`.
fn weighted(
    ctx: &mut Context,
    inertia: &Small,
    base: &Small,
    count: u64,
    fractional: u32,
) -> Air<Large> {
    let square: Small = ctx.mul(inertia, inertia)?;
    let base_square: Small = ctx.mul(base, base)?;
    let wave_square = ctx.scale(&base_square, count)?;
    let product: Large = ctx.mul(&square, &wave_square)?;
    lifted(ctx, &product, 2 * fractional as usize)
}

/// AR1: `0 <= iU` and `rho_a^2 wU^4 <= iU^2 Q`; `iL <= 0` or
/// `iL^2 Q <= rho_a^2 wL^4`.
fn inertia_rows(ctx: &mut Context, words: &Words, count: u64, fractional: u32) -> Air<()> {
    let [low, high] = &words.inertia;
    if high.negative {
        return Err(AirRefusal::InsufficientInertia);
    }
    let demand = quartic(ctx, &words.air, &words.frequency[1])?;
    let supply = weighted(ctx, high, &words.base, count, fractional)?;
    if !signed_at_least(&supply, &demand) {
        return Err(AirRefusal::InsufficientInertia);
    }
    let positive = !low.negative && !low.magnitude.is_zero();
    if !positive {
        return Ok(());
    }
    let reach = quartic(ctx, &words.air, &words.frequency[0])?;
    let claim = weighted(ctx, low, &words.base, count, fractional)?;
    if !signed_at_least(&reach, &claim) {
        return Err(AirRefusal::ExcessiveInertia);
    }
    Ok(())
}

/// `max(left^2, right^2)` at twice the scale of its arguments.
fn wider_square(ctx: &mut Context, left: &Small, right: &Small) -> Air<Large> {
    let first: Large = ctx.mul(left, left)?;
    let second: Large = ctx.mul(right, right)?;
    Ok(if signed_at_least(&first, &second) {
        first
    } else {
        second
    })
}

/// AR2: the distance of the rectangle of `(Hc, G)` from the centre, with
/// `kL = iL - max(g wL, g wU)` and `kU = iU - min(g wL, g wU)` at `2^-2F`.
fn distance_row(ctx: &mut Context, words: &Words, fractional: u32) -> Air<bool> {
    let shift = fractional as usize;
    let first: Small = ctx.mul(&words.gyro, &words.frequency[0])?;
    let second: Small = ctx.mul(&words.gyro, &words.frequency[1])?;
    let ordered = signed_at_least(&second, &first);
    let (least, most) = if ordered {
        (first, second)
    } else {
        (second, first)
    };
    let low = lifted(ctx, &words.inertia[0], shift)?;
    let high = lifted(ctx, &words.inertia[1], shift)?;
    let floor = ctx.subtract(&low, &most)?;
    let ceiling = ctx.subtract(&high, &least)?;
    let top = ctx.add(&words.real[1], &words.reactive)?;
    let bottom = ctx.add(&words.real[0], &words.reactive)?;
    let top = lifted(ctx, &top, shift)?;
    let bottom = lifted(ctx, &bottom, shift)?;
    let below = ctx.subtract(&floor, &top)?;
    let above = ctx.subtract(&ceiling, &bottom)?;
    let reactive = wider_square(ctx, &below, &above)?;
    let lower = ctx.subtract(&words.imaginary[0], &words.slope)?;
    let upper = ctx.subtract(&words.imaginary[1], &words.slope)?;
    let quadrature = wider_square(ctx, &lower, &upper)?;
    let quadrature = lifted(ctx, &quadrature, 2 * shift)?;
    let demand = ctx.add(&reactive, &quadrature)?;
    let radius: Large = ctx.mul(&words.radius, &words.radius)?;
    let radius = lifted(ctx, &radius, 2 * shift)?;
    Ok(signed_at_least(&radius, &demand))
}

fn statistics(ctx: &Context) -> RadiusStatistics {
    RadiusStatistics {
        maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
        arithmetic_operations: ctx.stats.arithmetic_operations,
        limb_work: ctx.stats.limb_work,
    }
}

/// AR1 and the distance row at `centre` after the word-level checks.
#[allow(clippy::too_many_arguments)]
fn checked(
    rectangle: &AirRectangleV1,
    mode: usize,
    gyro: u64,
    centre: &Centre,
    inertia: &IntervalWordsV1,
    radius: RadiusWordsV1,
    parameters: &[u64; 6],
    air_density: u64,
    short: AirRefusal,
) -> Air<RadiusStatistics> {
    let negative = air_density >> 63 != 0;
    if negative {
        return Err(AirRefusal::NegativeAirDensity);
    }
    let base = parameters[5];
    let fractional = scale(rectangle, inertia, gyro, air_density, base, centre, radius)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    parameter(&mut ctx, base)?;
    let words = words(
        &mut ctx,
        rectangle,
        inertia,
        gyro,
        air_density,
        base,
        centre,
        radius,
        fractional,
    )?;
    ordered(&words, rectangle.record.direction)?;
    let wave = WAVES[mode];
    let count = (wave[0] * wave[0] + wave[1] * wave[1]) as u64;
    inertia_rows(&mut ctx, &words, count, fractional)?;
    let covered = distance_row(&mut ctx, &words, fractional)?;
    if !covered {
        return Err(short);
    }
    Ok(statistics(&ctx))
}

/// Checks the hypotheses of Lean `response_of_rectangle` on actual words:
/// the rectangle's record is the law's (mode, direction, wind, roughness)
/// and its medium the evaluation's (`parameters` without the viscosity, and
/// `air_density`), word for word, before any arithmetic; `wave` and
/// `square` through the exact `Q = k0^2 |n|^2` of the catalogue mode;
/// `density` (`rho_a >= 0`); `mass` at `mu = rho_a / q`; `frequency` up to
/// the premise `wL <= w <= wU`, with `0 <= wL <= wU` checked; AR1 (`upper`,
/// `lower`); and AR2 (`corner`) at the centre `(Hs, 0)` with `g = Gam` on a
/// following and `g = -Gam` on an opposing record. It also refuses an
/// inverted rectangle and an opposing record with a nonzero quadrature.
///
/// Success grants the corner of the frozen law with the law's `Gam` and the
/// added mass `rho_a / q`: the stored kernel must charge that same law, and
/// an allowance must admit it. Success is conditional on the premise
/// `AirRectangle`: the rectangle encloses `Z` at the uncoupled water
/// frequency of the record, for an inviscid logarithmic profile at the
/// record's wind and roughness and small slope. It grants no velocity
/// coefficient, no other direction, frequency or mode, and no history
/// installation authority.
pub fn evaluate_air_corner(
    rectangle: &AirRectangleV1,
    law: &AirLawV1,
    parameters: &[u64; 6],
    air_density: u64,
    candidates: &AirCornerCandidates,
) -> Result<AirCorner, AirRefusal> {
    bound(rectangle, &law.record, parameters, air_density)?;
    validate(law.weight.magnitude)?;
    validate(law.wave_number)?;
    validate(candidates.corner)?;
    let lowered_zero = law.weight.lowers && law.weight.magnitude.significand == 0;
    if lowered_zero {
        return Err(AirRefusal::NoncanonicalWeight);
    }
    let statistics = checked(
        rectangle,
        law.record.mode,
        law.gyro,
        &Centre::Stored(law.weight),
        &candidates.inertia,
        candidates.corner,
        parameters,
        air_density,
        AirRefusal::InsufficientCorner,
    )?;
    Ok(AirCorner {
        law: *law,
        parameters: *parameters,
        air_density,
        frequency: rectangle.frequency,
        inertia: candidates.inertia,
        response: candidates.corner,
        statistics,
    })
}

/// Checks the hypotheses of Lean `reference_spread_of_rectangle` on actual
/// words, as `evaluate_air_corner` does those of `response_of_rectangle`,
/// with AR3 at the reference `(Hr, Gr)` in place of AR2.
///
/// Success grants the spread of the frozen law with the reference's `Gam` and
/// the added mass `rho_a / q` from the reference, under the premise
/// `AirRectangle`: an allowance charged with it admits exactly that `Gam`,
/// and a stored step must charge that same law. It grants no added mass
/// tolerance, no velocity coefficient, no other direction, frequency or mode,
/// and no history installation authority.
pub fn evaluate_air_reference(
    rectangle: &AirRectangleV1,
    law: &AirReferenceLawV1,
    parameters: &[u64; 6],
    air_density: u64,
    candidates: &AirReferenceCandidates,
) -> Result<AirReference, AirRefusal> {
    bound(rectangle, &law.record, parameters, air_density)?;
    validate(law.mass_spread)?;
    validate(law.wave_number)?;
    validate(candidates.spread)?;
    let centre = Centre::Reference {
        reactive: law.reactive,
        slope: law.slope,
    };
    let statistics = checked(
        rectangle,
        law.record.mode,
        law.gyro,
        &centre,
        &candidates.inertia,
        candidates.spread,
        parameters,
        air_density,
        AirRefusal::InsufficientSpread,
    )?;
    Ok(AirReference {
        law: *law,
        parameters: *parameters,
        air_density,
        frequency: rectangle.frequency,
        inertia: candidates.inertia,
        spread: candidates.spread,
        statistics,
    })
}

//! Exact defect allowance of a wave-coherent port on one cell.
//!
//! The decoded reference solved the cell under its own affine normal load
//! `N_c`. Under the three-term air law with reference coefficients
//! `(Hc, G, Gam, m)` the true normal load on the reference is
//! `N_ext - (Hc + G J) eta - Gam J v - m a`: height `eta`, surface normal
//! velocity `v` and its rate `a = dv/dt`, all of the reference. The reference
//! therefore carries the defect `n = N_ext - N_c - (Hc + G J) eta - Gam J v - m a`,
//! a quadratic polynomial in the cell time `theta`. An admitted law within
//! `spread` of `(Hc, G)`, `gyro_spread` of `Gam` and `mass_spread` of `m` adds at
//! most `spread |eta| + gyro_spread |v| + mass_spread |a|`. With the trace
//! constant `q / rho` the joint cost in the radius is at most `X + Y + V + A`,
//!
//! ```text
//! X^2 = D^2 sum_modes (q / rho) int_0^1 |n|^2 d theta / 2,
//! Y^2 = D^2 sum_modes (q / rho) spread^2 int_0^1 |eta|^2 d theta / 2,
//! V^2 = D^2 sum_modes (q / rho) gyro_spread^2 int_0^1 |v|^2 d theta / 2,
//! A^2 = D^2 sum_modes (q / rho) mass_spread^2 int_0^1 |a|^2 d theta / 2.
//! ```
//!
//! `v` is the surface trace of the decoded poloidal field, reconstructed as in
//! the kinematic charge: quadratic in `theta`, with `a` its exact derivative.
//! Neither is read off the height curve, whose rate differs from `v` by the
//! reference's kinematic discrepancy. The air's added mass is `rho_a / q`, and
//! `|rho_a / q - m| <= mass_spread` is checked on exact words. Every integral
//! is an exact rational of the cell words. No coupled reference is solved: a
//! reference whose own load already contains the feedback of a previous iterate
//! has a small defect. A velocity coefficient `beta` of the reference law is not
//! represented here.
//!
//! Lean: `n` is the defect of `mass_wind_outward_cell_bound` at the reference
//! law; `spread_moment` bounds each spread term, and `allowance_split_memLp`
//! with `allowance_of_moments_memLp` (`WindAllowance`) compose the four roots.
//!
//! The spreads of a mode are declared by the caller, or derived from an air
//! rectangle by [`super::stored::air::evaluate_air_reference`] with no
//! gyroscopic spread; the allowance records which.
use super::stored::ResponseSourceV1;
use super::stored::air::AirReference;
use super::*;
use crate::free_surface::response::piecewise_flow::charge::DualNodeWords;
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Calc, Small, decoded, visit,
};
use crate::free_surface::response::piecewise_flow::charge::polynomial as poly;
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS,
};
use crate::free_surface::response::piecewise_flow::{
    PiecewiseCellWordsV1, PiecewiseModeWords, T9_DOF, T9_ELEMENTS,
};
use crate::free_surface::response::residual::arithmetic::Integer;

/// Two-term reference response of one mode and the half-width of its
/// admitted interval.
#[derive(Clone, Copy, Debug)]
pub struct PortReferenceV1 {
    /// Reference reactive coefficient `Hc`, a signed binary64 word, in Pa/m.
    pub reactive: u64,
    /// Reference slope coefficient `G`, a signed binary64 word, in Pa/m.
    pub slope: u64,
    /// Upper bound of `sqrt(dHc^2 + dG^2)` over the admitted interval, in Pa/m.
    pub spread: RadiusWordsV1,
    /// Untrusted upper bound of the wave number `q`, in 1/m.
    pub wave_number: RadiusWordsV1,
}

/// Three-term reference air law of one mode and the half-widths of its
/// admitted interval.
#[derive(Clone, Copy, Debug)]
pub struct PortReferenceV2 {
    /// Reference reactive coefficient `Hc`, a signed binary64 word, in Pa/m.
    pub reactive: u64,
    /// Reference slope coefficient `G`, a signed binary64 word, in Pa/m.
    pub slope: u64,
    /// Reference gyroscopic coefficient `Gam`, a signed binary64 word, in Pa s/m.
    pub gyro: u64,
    /// Reference added mass `m`, a nonnegative binary64 word, in kg/m^2.
    pub mass: u64,
    /// Upper bound of `sqrt(dHc^2 + dG^2)` over the admitted interval, in Pa/m.
    pub spread: RadiusWordsV1,
    /// Upper bound of `|dGam|` over the admitted interval, in Pa s/m.
    pub gyro_spread: RadiusWordsV1,
    /// Checked upper bound of `|rho_a / q - m|`, in kg/m^2.
    pub mass_spread: RadiusWordsV1,
    /// Untrusted upper bound of the wave number `q`, in 1/m.
    pub wave_number: RadiusWordsV1,
}

impl From<PortReferenceV1> for PortReferenceV2 {
    /// The two-term law: no gyroscopic term and no added mass.
    fn from(value: PortReferenceV1) -> Self {
        Self {
            reactive: value.reactive,
            slope: value.slope,
            gyro: 0,
            mass: 0,
            spread: value.spread,
            gyro_spread: RadiusWordsV1::ZERO,
            mass_spread: RadiusWordsV1::ZERO,
            wave_number: value.wave_number,
        }
    }
}

/// The reference law of one mode: spreads that are premises of the caller,
/// or a spread derived from an air rectangle with no gyroscopic spread.
#[derive(Clone, Copy, Debug)]
pub enum PortLawV2 {
    Declared(PortReferenceV2),
    Derived(AirReference),
}

impl From<PortReferenceV2> for PortLawV2 {
    fn from(value: PortReferenceV2) -> Self {
        Self::Declared(value)
    }
}

impl From<AirReference> for PortLawV2 {
    fn from(value: AirReference) -> Self {
        Self::Derived(value)
    }
}

/// Untrusted uppers for `X`, `Y`, `V`, `A` and their sum.
#[derive(Clone, Copy, Debug)]
pub struct AllowanceCandidates {
    pub defect_root: RadiusWordsV1,
    pub spread_root: RadiusWordsV1,
    pub gyro_root: RadiusWordsV1,
    pub mass_root: RadiusWordsV1,
    pub allowance: RadiusWordsV1,
}

#[derive(Clone, Copy, Debug)]
pub enum AllowanceRefusal {
    /// The packet's integer waves are not the catalogue waves.
    WaveDescriptor,
    /// The air density word is negative, negative zero included.
    NegativeAirDensity,
    /// The wave-number word of this mode is below `q`.
    InsufficientWaveNumber(usize),
    /// The reference mass word of this mode is negative, negative zero included.
    NegativeAddedMass(usize),
    /// `|rho_a / q - m| > mass_spread` on this mode.
    AddedMassOutside(usize),
    /// The derived reference in this slot is of another mode.
    ForeignReferenceMode(usize),
    /// The derived reference of this mode was checked under other parameter
    /// words than the packet's.
    ForeignReferenceParameters(usize),
    /// The derived reference of this mode was checked under another air
    /// density word.
    ForeignReferenceAirDensity(usize),
    InsufficientDefectRoot,
    InsufficientSpreadRoot,
    InsufficientGyroRoot,
    InsufficientMassRoot,
    InsufficientAllowance,
    Port(PortRefusal),
}

impl From<PortRefusal> for AllowanceRefusal {
    fn from(value: PortRefusal) -> Self {
        Self::Port(value)
    }
}

impl From<RadiusRefusal> for AllowanceRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Port(PortRefusal::Radius(value))
    }
}

impl From<ChargeRefusal> for AllowanceRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Port(PortRefusal::Radius(RadiusRefusal::Arithmetic(value)))
    }
}

impl std::fmt::Display for AllowanceRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "port allowance refusal: {self:?}")
    }
}

impl std::error::Error for AllowanceRefusal {}

/// Only successful exact checking constructs this allowance.
#[derive(Clone, Copy, Debug)]
pub struct PortAllowance {
    radius: DimensionalRadius,
    parameters: [u64; 6],
    air_density: u64,
    laws: [ResponseSourceV1; MODES],
    statistics: RadiusStatistics,
}

impl PortAllowance {
    /// The checked allowance, in the units of the radius.
    pub const fn radius(&self) -> DimensionalRadius {
        self.radius
    }

    /// Original parameter words h, rho, mu, g, gamma, k0 of the charged packet.
    pub(super) const fn parameters(&self) -> &[u64; 6] {
        &self.parameters
    }

    /// Binary64 word of the air density `rho_a` the added mass was checked
    /// against, in kg/m^3.
    pub const fn air_density(&self) -> u64 {
        self.air_density
    }

    /// Where each mode's spreads came from.
    pub const fn laws(&self) -> [ResponseSourceV1; MODES] {
        self.laws
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

type Allowed<T> = Result<T, AllowanceRefusal>;

/// Twice the monomial coefficients in `theta` of one phase, on a common scale.
type Curve = [Small; 3];
/// The same, on a wider register.
type WideCurve = [Large; 3];

/// Decoded reference law of one mode at the common scale.
struct Law {
    reactive: Small,
    slope: Small,
    gyro: Small,
    mass: Small,
}

/// Height, surface velocity and its `theta` rate of one phase.
struct Trace {
    height: Curve,
    velocity: Curve,
    rate: Curve,
}

/// `30 int |2 n D|^2`, `30 int |2 eta|^2`, `30 int |2 v|^2` and
/// `30 int |2 dv / d theta|^2` of one mode, each on its scale.
struct Moments {
    defect: Nat,
    height: Nat,
    velocity: Nat,
    rate: Nat,
}

struct Sums {
    defect: Ratio,
    spread: Ratio,
    gyro: Ratio,
    mass: Ratio,
}

/// A finite binary64 word with a clear sign bit, as an exact ratio; `negative`
/// is the refusal of a set sign bit, negative zero included.
pub(super) fn nonnegative<E>(ctx: &mut Context, word: u64, negative: E) -> Result<Ratio, E>
where
    E: From<PortRefusal> + From<ChargeRefusal>,
{
    let decoded = parts(word).map_err(|_| PortRefusal::NonfiniteParameter)?;
    let (mantissa, _, signed) = decoded;
    if signed {
        return Err(negative);
    }
    if mantissa == 0 {
        return Ok(Ratio {
            numerator: ctx.natural::<160>(0)?,
            denominator: ctx.natural::<160>(1)?,
        });
    }
    let value = parameter(ctx, word)?;
    Ok(value)
}

/// The wave numbers checked here are those of the catalogue; the packet must
/// describe the same waves.
pub(in crate::free_surface::response::piecewise_flow::charge::radius::kernel) fn catalogue_waves(
    packet: &PiecewiseCellWordsV1,
) -> bool {
    let mut same = true;
    let mut mode = 0;
    while mode < MODES {
        if packet.integer_waves[mode][0] != WAVES[mode][0]
            || packet.integer_waves[mode][1] != WAVES[mode][1]
        {
            same = false;
        }
        mode += 1;
    }
    same
}

/// Every poloidal word of one node and phase.
fn visit_node(
    words: &PiecewiseModeWords,
    phase: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut coordinate = 0;
    while coordinate < T9_DOF {
        visit(words.poloidal[coordinate][phase], fractional, integer)?;
        coordinate += 1;
    }
    Ok(())
}

fn visit_phase(
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    mode: usize,
    phase: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    visit(packet.source[mode].height[phase], fractional, integer)?;
    visit(packet.stages[0][mode].height[phase], fractional, integer)?;
    visit(packet.stages[1][mode].height[phase], fractional, integer)?;
    visit(packet.endpoint_load[0][mode][0][phase], fractional, integer)?;
    visit(packet.endpoint_load[1][mode][0][phase], fractional, integer)?;
    visit(external[0][mode][phase], fractional, integer)?;
    visit(external[1][mode][phase], fractional, integer)?;
    visit_node(&packet.source[mode], phase, fractional, integer)?;
    visit_node(&packet.stages[0][mode], phase, fractional, integer)?;
    visit_node(&packet.stages[1][mode], phase, fractional, integer)?;
    Ok(())
}

fn visit_modes(
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    references: &[PortReferenceV2; MODES],
    fractional: &mut u32,
    integer: &mut u32,
) -> Calc<()> {
    let mut mode = 0;
    while mode < MODES {
        visit_phase(packet, external, mode, 0, fractional, integer)?;
        visit_phase(packet, external, mode, 1, fractional, integer)?;
        visit(references[mode].reactive, fractional, integer)?;
        visit(references[mode].slope, fractional, integer)?;
        visit(references[mode].gyro, fractional, integer)?;
        visit(references[mode].mass, fractional, integer)?;
        mode += 1;
    }
    Ok(())
}

/// Common binary scale of every word read by this kernel.
fn common_scale(
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    references: &[PortReferenceV2; MODES],
) -> Calc<u32> {
    let mut fractional = 0;
    let mut integer = 0;
    visit(packet.duration, &mut fractional, &mut integer)?;
    visit_modes(packet, external, references, &mut fractional, &mut integer)?;
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(ChargeRefusal::InputCapacity);
    }
    Ok(fractional)
}

/// `2 v` at the scale of `poly::temporal`: the top value of the primitive of
/// the decoded poloidal field over the elements, as in the kinematic charge.
fn surface_curve(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    phase: usize,
    fractional: u32,
) -> Calc<Curve> {
    let mut top = poly::row_zero();
    let mut element = 0;
    while element < T9_ELEMENTS {
        let field = poly::field(
            ctx,
            packet,
            &DualNodeWords::ZERO,
            poly::selection(mode, phase, element, false, false),
            fractional,
        )?;
        let primitive = poly::primitive(ctx, &field, element, &top)?;
        top = poly::top(ctx, &primitive)?;
        element += 1;
    }
    Ok(top)
}

/// `2 eta`, `2 v` and `2 dv / d theta` of one phase at the scale of
/// `poly::temporal`.
fn trace(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    mode: usize,
    phase: usize,
    fractional: u32,
) -> Calc<Trace> {
    let height = poly::temporal(
        ctx,
        [
            packet.source[mode].height[phase],
            packet.stages[0][mode].height[phase],
            packet.stages[1][mode].height[phase],
        ],
        fractional,
    )?;
    let velocity = surface_curve(ctx, packet, mode, phase, fractional)?;
    let rate = [
        velocity[1].clone(),
        ctx.scale(&velocity[2], 2)?,
        Small::ZERO,
    ];
    Ok(Trace {
        height,
        velocity,
        rate,
    })
}

/// `value` times the scale `SHAPE_ODD 2^SHAPE_SHIFT` of `poly::temporal`.
fn shaped(ctx: &mut Context, value: &Small) -> Calc<Small> {
    let odd = ctx.scale(value, poly::SHAPE_ODD)?;
    let magnitude = ctx.shift(&odd.magnitude, poly::SHAPE_SHIFT)?;
    Ok(Small::signed(magnitude, odd.negative))
}

fn raised(ctx: &mut Context, value: &Small, fractional: u32) -> Calc<Small> {
    let magnitude = ctx.shift(&value.magnitude, fractional as usize)?;
    Ok(Small::signed(magnitude, value.negative))
}

/// `2 (N_ext - N_c)`, affine in `theta`, at the scale of a law coefficient
/// times a `poly::temporal` curve.
fn load_curve(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    mode: usize,
    phase: usize,
    fractional: u32,
) -> Calc<Curve> {
    let outer_start = decoded(ctx, external[0][mode][phase], fractional)?;
    let outer_end = decoded(ctx, external[1][mode][phase], fractional)?;
    let own_start = decoded(ctx, packet.endpoint_load[0][mode][0][phase], fractional)?;
    let own_end = decoded(ctx, packet.endpoint_load[1][mode][0][phase], fractional)?;
    let start = ctx.subtract(&outer_start, &own_start)?;
    let end = ctx.subtract(&outer_end, &own_end)?;
    let rise = ctx.subtract(&end, &start)?;
    let constant = ctx.scale(&start, 2)?;
    let linear = ctx.scale(&rise, 2)?;
    let constant = raised(ctx, &constant, fractional)?;
    let linear = raised(ctx, &linear, fractional)?;
    Ok([shaped(ctx, &constant)?, shaped(ctx, &linear)?, Small::ZERO])
}

/// One coefficient of `2 n D`. The phase turn is `J (a0, a1) = (a1, -a0)`;
/// `rate` is `2 dv / d theta = 2 D a`.
#[allow(clippy::too_many_arguments)]
fn defect_term(
    ctx: &mut Context,
    load: &Small,
    same: &Trace,
    other: &Trace,
    law: &Law,
    duration: &Small,
    fractional: u32,
    phase: usize,
    t: usize,
) -> Calc<Large> {
    let stored: Small = ctx.mul(&law.reactive, &same.height[t])?;
    let sloped: Small = ctx.mul(&law.slope, &other.height[t])?;
    let gyroscopic: Small = ctx.mul(&law.gyro, &other.velocity[t])?;
    let turned = ctx.add(&sloped, &gyroscopic)?;
    let reduced = ctx.subtract(load, &stored)?;
    let affine = if phase == 0 {
        ctx.subtract(&reduced, &turned)?
    } else {
        ctx.add(&reduced, &turned)?
    };
    let timed: Large = ctx.mul(&affine, duration)?;
    let inertial: Large = ctx.mul(&law.mass, &same.rate[t])?;
    let magnitude = ctx.shift(&inertial.magnitude, fractional as usize)?;
    let accelerated = Large::signed(magnitude, inertial.negative);
    ctx.subtract(&timed, &accelerated)
}

#[allow(clippy::too_many_arguments)]
fn defect_curve(
    ctx: &mut Context,
    load: &Curve,
    same: &Trace,
    other: &Trace,
    law: &Law,
    duration: &Small,
    fractional: u32,
    phase: usize,
) -> Calc<WideCurve> {
    let constant = defect_term(
        ctx, &load[0], same, other, law, duration, fractional, phase, 0,
    )?;
    let linear = defect_term(
        ctx, &load[1], same, other, law, duration, fractional, phase, 1,
    )?;
    let quadratic = defect_term(
        ctx, &load[2], same, other, law, duration, fractional, phase, 2,
    )?;
    Ok([constant, linear, quadratic])
}

fn weighted<const N: usize>(
    ctx: &mut Context,
    left: &Integer<N>,
    right: &Integer<N>,
    weight: u64,
) -> Calc<Large> {
    let product: Large = ctx.mul(left, right)?;
    ctx.scale(&product, weight)
}

/// `30 int_0^1 (a0 + a1 theta + a2 theta^2)^2 d theta`
/// `= 30 a0^2 + 30 a0 a1 + 20 a0 a2 + 10 a1^2 + 15 a1 a2 + 6 a2^2`.
fn moment<const N: usize>(ctx: &mut Context, curve: &[Integer<N>; 3]) -> Calc<Nat> {
    let first = weighted(ctx, &curve[0], &curve[0], 30)?;
    let second = weighted(ctx, &curve[0], &curve[1], 30)?;
    let third = weighted(ctx, &curve[0], &curve[2], 20)?;
    let fourth = weighted(ctx, &curve[1], &curve[1], 10)?;
    let fifth = weighted(ctx, &curve[1], &curve[2], 15)?;
    let sixth = weighted(ctx, &curve[2], &curve[2], 6)?;
    let low = ctx.add(&first, &second)?;
    let middle = ctx.add(&third, &fourth)?;
    let high = ctx.add(&fifth, &sixth)?;
    let partial = ctx.add(&low, &middle)?;
    let total = ctx.add(&partial, &high)?;
    if total.negative {
        return Err(ChargeRefusal::ArithmeticInvariant(ctx.stage));
    }
    Ok(total.magnitude)
}

fn joined(ctx: &mut Context, left: Nat, right: Nat) -> Calc<Nat> {
    let sum = ctx.add(&Large::signed(left, false), &Large::signed(right, false))?;
    Ok(sum.magnitude)
}

fn law(ctx: &mut Context, reference: &PortReferenceV2, fractional: u32) -> Calc<Law> {
    Ok(Law {
        reactive: decoded(ctx, reference.reactive, fractional)?,
        slope: decoded(ctx, reference.slope, fractional)?,
        gyro: decoded(ctx, reference.gyro, fractional)?,
        mass: decoded(ctx, reference.mass, fractional)?,
    })
}

/// Both phases of one mode.
fn mode_moments(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    reference: &PortReferenceV2,
    mode: usize,
    fractional: u32,
) -> Calc<Moments> {
    let law = law(ctx, reference, fractional)?;
    let duration = decoded(ctx, packet.duration, fractional)?;
    let cosine = trace(ctx, packet, mode, 0, fractional)?;
    let sine = trace(ctx, packet, mode, 1, fractional)?;
    let cosine_load = load_curve(ctx, packet, external, mode, 0, fractional)?;
    let sine_load = load_curve(ctx, packet, external, mode, 1, fractional)?;
    let cosine_defect = defect_curve(
        ctx,
        &cosine_load,
        &cosine,
        &sine,
        &law,
        &duration,
        fractional,
        0,
    )?;
    let sine_defect = defect_curve(
        ctx, &sine_load, &sine, &cosine, &law, &duration, fractional, 1,
    )?;
    let first = moment(ctx, &cosine_defect)?;
    let second = moment(ctx, &sine_defect)?;
    let defect = joined(ctx, first, second)?;
    let first = moment(ctx, &cosine.height)?;
    let second = moment(ctx, &sine.height)?;
    let height = joined(ctx, first, second)?;
    let first = moment(ctx, &cosine.velocity)?;
    let second = moment(ctx, &sine.velocity)?;
    let velocity = joined(ctx, first, second)?;
    let first = moment(ctx, &cosine.rate)?;
    let second = moment(ctx, &sine.rate)?;
    let rate = joined(ctx, first, second)?;
    Ok(Moments {
        defect,
        height,
        velocity,
        rate,
    })
}

fn whole(ctx: &mut Context, numerator: Nat) -> Allowed<Ratio> {
    Ok(Ratio {
        numerator,
        denominator: ctx.natural::<160>(1)?,
    })
}

/// `|rho_a / q - m| <= dm` with `q^2 = k0^2 |n|^2` exact:
/// `rho_a^2 <= (m + dm)^2 q^2`, and `m <= dm` or `(m - dm)^2 q^2 <= rho_a^2`.
fn mass_check(
    ctx: &mut Context,
    air: &Ratio,
    wave_square: &Ratio,
    reference: &PortReferenceV2,
    mode: usize,
) -> Allowed<()> {
    let mass = nonnegative(
        ctx,
        reference.mass,
        AllowanceRefusal::NegativeAddedMass(mode),
    )?;
    let tolerance = represented(ctx, reference.mass_spread)?;
    let air_square = square(ctx, air)?;
    let upper = add(ctx, &mass, &tolerance)?;
    let upper_square = square(ctx, &upper)?;
    let reach = product(ctx, &upper_square, wave_square)?;
    let covered = at_least(ctx, &reach, &air_square)?;
    if !covered {
        return Err(AllowanceRefusal::AddedMassOutside(mode));
    }
    let free = at_least(ctx, &tolerance, &mass)?;
    if free {
        return Ok(());
    }
    let first: Nat = ctx.mul_nat(&mass.numerator, &tolerance.denominator)?;
    let second: Nat = ctx.mul_nat(&tolerance.numerator, &mass.denominator)?;
    let difference = ctx.add(&Large::signed(first, false), &Large::signed(second, true))?;
    let lower = Ratio {
        numerator: difference.magnitude,
        denominator: ctx.mul_nat(&mass.denominator, &tolerance.denominator)?,
    };
    let lower_square = square(ctx, &lower)?;
    let floor = product(ctx, &lower_square, wave_square)?;
    let below = at_least(ctx, &air_square, &floor)?;
    if !below {
        return Err(AllowanceRefusal::AddedMassOutside(mode));
    }
    Ok(())
}

/// One mode's terms `q M_n`, `q spread^2 M_eta`, `q gyro_spread^2 M_v` and
/// `q mass_spread^2 M_rate`, after the wave-number and added-mass checks.
#[allow(clippy::too_many_arguments)]
fn mode_terms(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    reference: &PortReferenceV2,
    base_square: &Ratio,
    air: &Ratio,
    mode: usize,
    fractional: u32,
) -> Allowed<Sums> {
    let wave = WAVES[mode];
    let count = (wave[0] * wave[0] + wave[1] * wave[1]) as u64;
    let wave_square = scaled(ctx, base_square, count)?;
    let q = represented(ctx, reference.wave_number)?;
    let q_square = square(ctx, &q)?;
    let covers = at_least(ctx, &q_square, &wave_square)?;
    if !covers {
        return Err(AllowanceRefusal::InsufficientWaveNumber(mode));
    }
    mass_check(ctx, air, &wave_square, reference, mode)?;
    let moments = mode_moments(ctx, packet, external, reference, mode, fractional)?;
    let defect = whole(ctx, moments.defect)?;
    let height = whole(ctx, moments.height)?;
    let velocity = whole(ctx, moments.velocity)?;
    let rate = whole(ctx, moments.rate)?;
    let spread = represented(ctx, reference.spread)?;
    let spread_square = square(ctx, &spread)?;
    let gyro_spread = represented(ctx, reference.gyro_spread)?;
    let gyro_square = square(ctx, &gyro_spread)?;
    let mass_spread = represented(ctx, reference.mass_spread)?;
    let mass_square = square(ctx, &mass_spread)?;
    let weighted_height = product(ctx, &spread_square, &height)?;
    let weighted_velocity = product(ctx, &gyro_square, &velocity)?;
    let weighted_rate = product(ctx, &mass_square, &rate)?;
    Ok(Sums {
        defect: product(ctx, &q, &defect)?,
        spread: product(ctx, &q, &weighted_height)?,
        gyro: product(ctx, &q, &weighted_velocity)?,
        mass: product(ctx, &q, &weighted_rate)?,
    })
}

fn sums(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    references: &[PortReferenceV2; MODES],
    base_square: &Ratio,
    air: &Ratio,
    fractional: u32,
) -> Allowed<Sums> {
    let zero = ctx.natural::<160>(0)?;
    let totals = Sums {
        defect: whole(ctx, zero.clone())?,
        spread: whole(ctx, zero.clone())?,
        gyro: whole(ctx, zero.clone())?,
        mass: whole(ctx, zero)?,
    };
    accumulate(
        ctx,
        packet,
        external,
        references,
        base_square,
        air,
        fractional,
        totals,
    )
}

/// Adds every mode's terms, in mode order. The loop stands alone so that its
/// refusals are the function's only early returns.
#[allow(clippy::too_many_arguments)]
fn accumulate(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    references: &[PortReferenceV2; MODES],
    base_square: &Ratio,
    air: &Ratio,
    fractional: u32,
    mut totals: Sums,
) -> Allowed<Sums> {
    let mut mode = 0;
    while mode < MODES {
        let terms = mode_terms(
            ctx,
            packet,
            external,
            &references[mode],
            base_square,
            air,
            mode,
            fractional,
        )?;
        totals.defect = add(ctx, &totals.defect, &terms.defect)?;
        totals.spread = add(ctx, &totals.spread, &terms.spread)?;
        totals.gyro = add(ctx, &totals.gyro, &terms.gyro)?;
        totals.mass = add(ctx, &totals.mass, &terms.mass)?;
        mode += 1;
    }
    Ok(totals)
}

/// `240 2^bits rho root^2 >= factor sum`, the squared form of `root >= X`,
/// `Y`, `V` or `A`.
fn bound_check(
    ctx: &mut Context,
    density: &Ratio,
    factor: &Ratio,
    sum: &Ratio,
    word: RadiusWordsV1,
    bits: usize,
) -> Allowed<Option<Ratio>> {
    let target = product(ctx, factor, sum)?;
    let exact_zero = zero(&target);
    if exact_zero && word.significand != 0 {
        return Err(AllowanceRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero,
        )));
    }
    let root = represented(ctx, word)?;
    let root_square = square(ctx, &root)?;
    let weighted = product(ctx, density, &root_square)?;
    let scaled_up = scaled(ctx, &weighted, 240)?;
    let supply = Ratio {
        numerator: ctx.shift(&scaled_up.numerator, bits)?,
        denominator: scaled_up.denominator,
    };
    let sufficient = at_least(ctx, &supply, &target)?;
    if !sufficient {
        return Ok(None);
    }
    Ok(Some(root))
}

/// A derived reference is of its slot's mode and was checked under these
/// parameter and air density words, word for word.
fn law_source(
    mode: usize,
    law: &PortLawV2,
    parameters: &[u64; 6],
    air_density: u64,
) -> Allowed<ResponseSourceV1> {
    let reference = match law {
        PortLawV2::Declared(_) => return Ok(ResponseSourceV1::Declared),
        PortLawV2::Derived(reference) => reference,
    };
    if reference.record().mode != mode {
        return Err(AllowanceRefusal::ForeignReferenceMode(mode));
    }
    let own = super::stored::same_parameters(&reference.parameters(), parameters);
    if !own {
        return Err(AllowanceRefusal::ForeignReferenceParameters(mode));
    }
    if reference.air_density() != air_density {
        return Err(AllowanceRefusal::ForeignReferenceAirDensity(mode));
    }
    Ok(ResponseSourceV1::Derived {
        record: reference.record(),
        gyro: reference.law().gyro,
    })
}

/// Every mode's law source, in mode order.
fn law_sources(
    laws: &[PortLawV2; MODES],
    parameters: &[u64; 6],
    air_density: u64,
) -> Allowed<[ResponseSourceV1; MODES]> {
    let mut sources = [ResponseSourceV1::Declared; MODES];
    let mut mode = 0;
    while mode < MODES {
        sources[mode] = law_source(mode, &laws[mode], parameters, air_density)?;
        mode += 1;
    }
    Ok(sources)
}

/// The reference words a law supplies.
fn reference_words(law: &PortLawV2) -> PortReferenceV2 {
    match law {
        PortLawV2::Declared(reference) => *reference,
        PortLawV2::Derived(reference) => reference.reference(),
    }
}

/// Every mode's reference words, in mode order.
fn law_words(laws: &[PortLawV2; MODES]) -> [PortReferenceV2; MODES] {
    let mut words = [reference_words(&laws[0]); MODES];
    let mut mode = 1;
    while mode < MODES {
        words[mode] = reference_words(&laws[mode]);
        mode += 1;
    }
    words
}

/// `1 / S^2` for the scale `S = SHAPE_ODD 2^SHAPE_SHIFT` of `poly::temporal`.
fn unshaped(ctx: &mut Context) -> Allowed<Ratio> {
    let odd = ctx.natural::<160>(poly::SHAPE_ODD)?;
    let odd_square: Nat = ctx.mul_nat(&odd, &odd)?;
    Ok(Ratio {
        numerator: ctx.natural::<160>(1)?,
        denominator: ctx.shift(&odd_square, 2 * poly::SHAPE_SHIFT)?,
    })
}

/// Checks an allowance when the caller supplies the reference spreads.
/// See [`evaluate_port_allowance_with_laws`] for the checked rows and premises.
pub fn evaluate_port_allowance(
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    air_density: u64,
    references: &[PortReferenceV2; MODES],
    candidates: &AllowanceCandidates,
) -> Result<PortAllowance, AllowanceRefusal> {
    evaluate_port_allowance_with_laws(
        packet,
        external,
        air_density,
        &references.map(PortLawV2::Declared),
        candidates,
    )
}

/// Checks that every derived reference is of its slot's mode and was checked
/// under the packet's parameter words and `air_density`, word for word,
/// before any arithmetic; `|rho_a / q - m| <= mass_spread` on every mode; and
/// `allowance >= defect_root + spread_root + gyro_root + mass_root` with the
/// four roots above `X`, `Y`, `V` and `A` on actual words, as in the module
/// header.
///
/// The result records the packet's parameter words, `air_density` and the
/// source of each mode's spreads.
/// Success is conditional on `external` being the true prescribed normal load
/// of the cell, affine between its endpoints; on the air's added mass being
/// `rho_a / q` on every mode; on the reference law having no velocity
/// coefficient; and on every admitted `(Hc, G)` and `Gam` lying within
/// `spread` and `gyro_spread` of the reference: for a declared law that is
/// the caller's premise, for a derived one the premise `AirRectangle` of its
/// record with the admitted `Gam` the reference's. It grants no adequacy of
/// the closure or of the coefficients.
pub fn evaluate_port_allowance_with_laws(
    packet: &PiecewiseCellWordsV1,
    external: &[[[u64; 2]; MODES]; 2],
    air_density: u64,
    laws: &[PortLawV2; MODES],
    candidates: &AllowanceCandidates,
) -> Result<PortAllowance, AllowanceRefusal> {
    validate(candidates.defect_root)?;
    validate(candidates.spread_root)?;
    validate(candidates.gyro_root)?;
    validate(candidates.mass_root)?;
    validate(candidates.allowance)?;
    let described = catalogue_waves(packet);
    if !described {
        return Err(AllowanceRefusal::WaveDescriptor);
    }
    let sources = law_sources(laws, &packet.parameters, air_density)?;
    let words = law_words(laws);
    let references = &words;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let fractional = common_scale(packet, external, references)?;
    let air = nonnegative(&mut ctx, air_density, AllowanceRefusal::NegativeAirDensity)?;
    let density = parameter(&mut ctx, packet.parameters[1])?;
    let base = parameter(&mut ctx, packet.parameters[5])?;
    let base_square = square(&mut ctx, &base)?;
    let elapsed = duration(&mut ctx, packet.duration)?;
    let elapsed_square = square(&mut ctx, &elapsed)?;
    let totals = sums(
        &mut ctx,
        packet,
        external,
        references,
        &base_square,
        &air,
        fractional,
    )?;
    let inverse = unshaped(&mut ctx)?;
    let widths = product(&mut ctx, &elapsed_square, &inverse)?;
    let bits = 2 * fractional as usize;
    let defect = bound_check(
        &mut ctx,
        &density,
        &inverse,
        &totals.defect,
        candidates.defect_root,
        3 * bits,
    )?;
    let first = match defect {
        Some(root) => root,
        None => return Err(AllowanceRefusal::InsufficientDefectRoot),
    };
    let spread = bound_check(
        &mut ctx,
        &density,
        &widths,
        &totals.spread,
        candidates.spread_root,
        bits,
    )?;
    let second = match spread {
        Some(root) => root,
        None => return Err(AllowanceRefusal::InsufficientSpreadRoot),
    };
    let gyro = bound_check(
        &mut ctx,
        &density,
        &widths,
        &totals.gyro,
        candidates.gyro_root,
        bits,
    )?;
    let third = match gyro {
        Some(root) => root,
        None => return Err(AllowanceRefusal::InsufficientGyroRoot),
    };
    let mass = bound_check(
        &mut ctx,
        &density,
        &inverse,
        &totals.mass,
        candidates.mass_root,
        bits,
    )?;
    let fourth = match mass {
        Some(root) => root,
        None => return Err(AllowanceRefusal::InsufficientMassRoot),
    };
    let reactive = add(&mut ctx, &first, &second)?;
    let inertial = add(&mut ctx, &third, &fourth)?;
    let sum = add(&mut ctx, &reactive, &inertial)?;
    let exact_zero = zero(&sum);
    if exact_zero && candidates.allowance.significand != 0 {
        return Err(AllowanceRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero,
        )));
    }
    let allowance = represented(&mut ctx, candidates.allowance)?;
    let sufficient = at_least(&mut ctx, &allowance, &sum)?;
    if !sufficient {
        return Err(AllowanceRefusal::InsufficientAllowance);
    }
    Ok(PortAllowance {
        radius: DimensionalRadius {
            words: candidates.allowance,
        },
        parameters: packet.parameters,
        air_density,
        laws: sources,
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    })
}

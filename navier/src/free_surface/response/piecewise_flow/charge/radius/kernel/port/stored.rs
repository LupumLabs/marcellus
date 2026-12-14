//! Radius steps of a wave-coherent port in the stored energy.
//!
//! Each mode stores a reactive weight `Hs` and the added mass `mu = rho_a / q`
//! of the air in its error energy `||x||^2 + Hs ||eta||^2 + mu ||tau||^2`, `tau`
//! the surface normal velocity: its restoring weight becomes `R + Hs`, its
//! inertia `rho + rho_a`, and the rate pays only the remainder `Hc - Hs`. The
//! gyroscopic term `-Gam J tau` does no work and enters no row. The radius runs
//! from cell to cell in the stored joint root, with no conversion per cell; the
//! plain root is converted once on entry and once on readout.
//!
//! Lean: `MassWindEnvelope`, at the trace constant `C0 = q / rho` of the exact
//! wave number `q = k0 |n|`, so that `mu C0 = rho_a / rho` exactly and the air
//! density `rho_a` is the only new word. At `rho_a = 0` every row is that of
//! `StoredWindEnvelope`. Every acceptance below is a polynomial inequality on
//! exact words.
//!
//! The response word of a mode is declared by the caller or derived from an
//! air rectangle by [`air::evaluate_air_corner`]; a step records which.
use super::allowance::{PortAllowance, nonnegative};
use super::*;
use air::{AirCorner, AirRecordV1};

/// Stored reactive weight `Hs` of one mode, in Pa/m: `-magnitude` when
/// `lowers`, else `magnitude`. Zero has one word, with `lowers` false.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoredWeightV1 {
    pub magnitude: RadiusWordsV1,
    pub lowers: bool,
}

impl StoredWeightV1 {
    /// No stored weight: the plain energy of the mode.
    pub const ZERO: Self = Self {
        magnitude: RadiusWordsV1::ZERO,
        lowers: false,
    };
}

/// Corner of one mode's response interval under its stored weight, as exact
/// dyadic words. The response word is a premise of the caller; the wave
/// number is checked.
#[derive(Clone, Copy, Debug)]
pub struct StoredCornerV1 {
    /// The stored weight of the radius on this mode.
    pub weight: StoredWeightV1,
    /// Upper bound of `sqrt((Hc - Hs)^2 + G^2)` over the admitted interval, in Pa/m.
    pub response: RadiusWordsV1,
    /// Nonnegative lower bound of `beta`, in Pa s/m. Only zero is admitted.
    pub velocity_response: RadiusWordsV1,
    /// Untrusted upper bound of the wave number `q`, in 1/m.
    pub wave_number: RadiusWordsV1,
}

/// The response of one mode: a corner whose response word is the caller's
/// premise, or one derived from an air rectangle by exact rows.
#[derive(Clone, Copy, Debug)]
pub enum StoredResponseV1 {
    Declared(StoredCornerV1),
    Derived(AirCorner),
}

impl From<StoredCornerV1> for StoredResponseV1 {
    fn from(value: StoredCornerV1) -> Self {
        Self::Declared(value)
    }
}

impl From<AirCorner> for StoredResponseV1 {
    fn from(value: AirCorner) -> Self {
        Self::Derived(value)
    }
}

/// Where a mode's response word came from, for the ledger.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResponseSourceV1 {
    /// A premise of the caller.
    Declared,
    /// Derived from the rectangle of this record, for the frozen law with
    /// this gyroscopic word.
    Derived { record: AirRecordV1, gyro: u64 },
}

/// Upper bound of the stored joint root
/// `sqrt(sum_m (||x_m||^2 + Hs_m ||eta_m||^2 + mu_m ||tau_m||^2) / 2)` in the
/// norm fixed by the original parameter words, the air density word and the
/// weights it carries. Only the entry check or a stored step constructs it;
/// only the checked readout turns it into a plain radius.
#[derive(Clone, Copy, Debug)]
pub struct StoredRadius {
    words: RadiusWordsV1,
    parameters: [u64; 6],
    air_density: u64,
    weights: [StoredWeightV1; MODES],
}

impl StoredRadius {
    pub const fn words(&self) -> RadiusWordsV1 {
        self.words
    }

    /// Original words h, rho, mu, g, gamma, k0 of the stored norm.
    pub const fn parameters(&self) -> [u64; 6] {
        self.parameters
    }

    /// Binary64 word of the air density `rho_a` of the stored norm, in kg/m^3.
    pub const fn air_density(&self) -> u64 {
        self.air_density
    }

    pub const fn weights(&self) -> [StoredWeightV1; MODES] {
        self.weights
    }

    pub const fn is_zero(&self) -> bool {
        self.words.significand == 0
    }
}

/// Untrusted ceiling `c` of the stored ratios and the stored entry root.
#[derive(Clone, Copy, Debug)]
pub struct StoredEntryCandidates {
    pub ceiling: RadiusWordsV1,
    pub entry: RadiusWordsV1,
}

/// Untrusted uppers for the rate, `exp(rate * D)`, the kinematic ratio `w`,
/// the two roots of the unforced step and the amplified result.
#[derive(Clone, Copy, Debug)]
pub struct StoredCandidates {
    pub rate: RadiusWordsV1,
    pub growth: RadiusWordsV1,
    pub ratio: RadiusWordsV1,
    pub combined_root: RadiusWordsV1,
    pub kinematic_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

/// Untrusted floor `f` of the stored ratios and the plain readout root.
#[derive(Clone, Copy, Debug)]
pub struct StoredReadoutCandidates {
    pub floor: RadiusWordsV1,
    pub readout: RadiusWordsV1,
}

#[derive(Clone, Copy, Debug)]
pub enum StoredRefusal {
    /// A zero weight marked as lowering, on this mode.
    NoncanonicalWeight(usize),
    /// The parameter words differ from those under which the radius was stored.
    ForeignParameters,
    /// The air density word is negative, negative zero included.
    NegativeAirDensity,
    /// The air density word differs from the one under which the radius was stored.
    ForeignAirDensity,
    /// The allowance was checked under other water parameters or air density words.
    ForeignAllowance,
    /// The corner weight of this mode is not the weight the radius carries.
    ForeignWeight(usize),
    /// `R + Hs <= 0` on this mode: the stored energy is no norm there.
    NonpositiveStoredWeight(usize),
    CeilingBelowOne,
    /// `c rho < rho + rho_a`: the ceiling misses the kinetic factor `1 + mu C0`.
    InsufficientMassCeiling,
    /// `c R < R + Hs` on this mode.
    InsufficientCeiling(usize),
    InsufficientEntry,
    /// A nonzero velocity word on this mode. The allowance omits the velocity
    /// term of the reference law, so no velocity credit is paired with it.
    VelocityCredit(usize),
    /// The derived corner in this slot is of another mode.
    ForeignCornerMode(usize),
    /// The derived corner of this mode was checked under other parameter words.
    ForeignCornerParameters(usize),
    /// The derived corner of this mode was checked under another air density word.
    ForeignCornerAirDensity(usize),
    /// The allowance derived this mode's spread for another record or another
    /// gyroscopic word than the derived corner's law.
    ForeignAllowanceLaw(usize),
    /// `w R < R + Hs` on this mode.
    InsufficientRatio(usize),
    /// The floor word is zero or above one.
    FloorRange,
    /// `f R > R + Hs` on this mode.
    ExcessiveFloor(usize),
    InsufficientReadout,
    Port(PortRefusal),
}

impl From<PortRefusal> for StoredRefusal {
    fn from(value: PortRefusal) -> Self {
        Self::Port(value)
    }
}

impl From<RadiusRefusal> for StoredRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Port(PortRefusal::Radius(value))
    }
}

impl From<ChargeRefusal> for StoredRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Port(PortRefusal::Radius(RadiusRefusal::Arithmetic(value)))
    }
}

impl std::fmt::Display for StoredRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "stored port radius refusal: {self:?}")
    }
}

impl std::error::Error for StoredRefusal {}

/// Only successful exact checking constructs this result.
#[derive(Clone, Copy, Debug)]
pub struct StoredAssessment {
    radius: StoredRadius,
    rate: RadiusWordsV1,
    growth: RadiusWordsV1,
    responses: [ResponseSourceV1; MODES],
    statistics: RadiusStatistics,
}

impl StoredAssessment {
    /// The next stored radius, under the weights of the prior.
    pub const fn radius(&self) -> StoredRadius {
        self.radius
    }

    /// Checked upper bound of every mode's stored rate, in 1/s.
    pub const fn rate(&self) -> RadiusWordsV1 {
        self.rate
    }

    /// Checked upper bound of `exp(rate * D)`.
    pub const fn growth(&self) -> RadiusWordsV1 {
        self.growth
    }

    /// Where each mode's response word came from.
    pub const fn responses(&self) -> [ResponseSourceV1; MODES] {
        self.responses
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

type Stored<T> = Result<T, StoredRefusal>;

/// Plain and stored restoring weights `R` and `R + Hs` of one mode.
struct Restoring {
    plain: Ratio,
    stored: Ratio,
}

/// The air density `rho_a`: a finite binary64 word with a clear sign bit.
fn air(ctx: &mut Context, word: u64) -> Stored<Ratio> {
    nonnegative(ctx, word, StoredRefusal::NegativeAirDensity)
}

/// `k0^2 |n|^2` of one catalogue wave.
fn squared_wave(ctx: &mut Context, medium: &Medium, mode: usize) -> Stored<Ratio> {
    let wave = WAVES[mode];
    let count = (wave[0] * wave[0] + wave[1] * wave[1]) as u64;
    let value = scaled(ctx, &medium.base_square, count)?;
    Ok(value)
}

/// `R = rho g + gamma k0^2 |n|^2` and `R + Hs`, refused unless `R + Hs > 0`.
fn restoring(
    ctx: &mut Context,
    medium: &Medium,
    wave_square: &Ratio,
    mode: usize,
    weight: &StoredWeightV1,
) -> Stored<Restoring> {
    let capillary = product(ctx, &medium.tension, wave_square)?;
    let plain = add(ctx, &medium.weight, &capillary)?;
    let magnitude = represented(ctx, weight.magnitude)?;
    let first: Nat = ctx.mul_nat(&plain.numerator, &magnitude.denominator)?;
    let second: Nat = ctx.mul_nat(&magnitude.numerator, &plain.denominator)?;
    let sum = ctx.add(
        &Large::signed(first, false),
        &Large::signed(second, weight.lowers),
    )?;
    let positive = !sum.negative && !sum.magnitude.is_zero();
    if !positive {
        return Err(StoredRefusal::NonpositiveStoredWeight(mode));
    }
    let denominator = ctx.mul_nat(&plain.denominator, &magnitude.denominator)?;
    Ok(Restoring {
        plain,
        stored: Ratio {
            numerator: sum.magnitude,
            denominator,
        },
    })
}

/// Word-for-word equality of two parameter sets.
pub(super) fn same_parameters(left: &[u64; 6], right: &[u64; 6]) -> bool {
    let mut same = true;
    let mut index = 0;
    while index < 6 {
        let equal = left[index] == right[index];
        if !equal {
            same = false;
        }
        index += 1;
    }
    same
}

fn same_weight(left: &StoredWeightV1, right: &StoredWeightV1) -> bool {
    left.magnitude.significand == right.magnitude.significand
        && left.magnitude.exponent == right.magnitude.exponent
        && left.lowers == right.lowers
}

/// Canonical weight, `R + Hs > 0` and `c R >= R + Hs` on one mode.
fn ceiling_check(
    ctx: &mut Context,
    medium: &Medium,
    mode: usize,
    weight: &StoredWeightV1,
    ceiling: &Ratio,
) -> Stored<()> {
    let lowered_zero = weight.lowers && weight.magnitude.significand == 0;
    if lowered_zero {
        return Err(StoredRefusal::NoncanonicalWeight(mode));
    }
    let wave_square = squared_wave(ctx, medium, mode)?;
    let levels = restoring(ctx, medium, &wave_square, mode, weight)?;
    let raised = product(ctx, ceiling, &levels.plain)?;
    let sufficient = at_least(ctx, &raised, &levels.stored)?;
    if !sufficient {
        return Err(StoredRefusal::InsufficientCeiling(mode));
    }
    Ok(())
}

/// Every mode's ceiling check, in mode order.
fn ceiling_checks(
    ctx: &mut Context,
    medium: &Medium,
    weights: &[StoredWeightV1; MODES],
    ceiling: &Ratio,
) -> Stored<()> {
    let mut mode = 0;
    while mode < MODES {
        ceiling_check(ctx, medium, mode, &weights[mode], ceiling)?;
        mode += 1;
    }
    Ok(())
}

/// `Z^2 q_hat <= 4 k (k (rho + rho_a) + beta q_hat) (R + Hs)` with `q_hat` the
/// checked upper word and `inertia = rho + rho_a`. Divided by `rho` it is the
/// row `Zr^2 C0 <= 4 k (k (1 + mu C0) + beta C0) (R + Hs)` of Lean
/// `mass_cell_rate_le` with `q_hat` in place of `q` in `C0 = q / rho` and
/// `mu C0 = rho_a / rho`. The
/// difference of its sides is affine in `q`, nonnegative at `0` and, by this
/// check, at `q_hat`: the row holds at the exact `q <= q_hat`.
fn stored_rate_check(
    ctx: &mut Context,
    inertia: &Ratio,
    mode: usize,
    corner: &StoredCornerV1,
    q: &Ratio,
    stored: &Ratio,
    rate: &Ratio,
) -> Stored<()> {
    let response = represented(ctx, corner.response)?;
    let response_square = square(ctx, &response)?;
    let demand = product(ctx, &response_square, q)?;
    let velocity = represented(ctx, corner.velocity_response)?;
    let inertial = product(ctx, rate, inertia)?;
    let damped = product(ctx, &velocity, q)?;
    let shifted = add(ctx, &inertial, &damped)?;
    let quadratic = product(ctx, rate, &shifted)?;
    let weighted = product(ctx, &quadratic, stored)?;
    let supply = scaled(ctx, &weighted, 4)?;
    let sufficient = at_least(ctx, &supply, &demand)?;
    if !sufficient {
        return Err(StoredRefusal::Port(PortRefusal::InsufficientRate(mode)));
    }
    Ok(())
}

/// Carried weight, no velocity credit, the wave number, `R + Hs > 0`, the
/// stored rate and `w R >= R + Hs` on one mode.
#[allow(clippy::too_many_arguments)]
fn mode_check(
    ctx: &mut Context,
    medium: &Medium,
    inertia: &Ratio,
    mode: usize,
    carried: &StoredWeightV1,
    corner: &StoredCornerV1,
    rate: &Ratio,
    ratio: &Ratio,
) -> Stored<()> {
    let same = same_weight(carried, &corner.weight);
    if !same {
        return Err(StoredRefusal::ForeignWeight(mode));
    }
    validate(corner.velocity_response)?;
    let credited = corner.velocity_response.significand != 0;
    if credited {
        return Err(StoredRefusal::VelocityCredit(mode));
    }
    let wave_square = squared_wave(ctx, medium, mode)?;
    let q = represented(ctx, corner.wave_number)?;
    let q_square = square(ctx, &q)?;
    let covers = at_least(ctx, &q_square, &wave_square)?;
    if !covers {
        return Err(StoredRefusal::Port(PortRefusal::InsufficientWaveNumber(
            mode,
        )));
    }
    let levels = restoring(ctx, medium, &wave_square, mode, &corner.weight)?;
    stored_rate_check(ctx, inertia, mode, corner, &q, &levels.stored, rate)?;
    let raised = product(ctx, ratio, &levels.plain)?;
    let bounded = at_least(ctx, &raised, &levels.stored)?;
    if !bounded {
        return Err(StoredRefusal::InsufficientRatio(mode));
    }
    Ok(())
}

/// The corner words a response supplies to the mode checks.
fn response_corner(response: &StoredResponseV1) -> StoredCornerV1 {
    match response {
        StoredResponseV1::Declared(corner) => *corner,
        StoredResponseV1::Derived(corner) => corner.corner(),
    }
}

/// Every mode's checks, in mode order.
fn mode_checks(
    ctx: &mut Context,
    medium: &Medium,
    inertia: &Ratio,
    carried: &[StoredWeightV1; MODES],
    responses: &[StoredResponseV1; MODES],
    rate: &Ratio,
    ratio: &Ratio,
) -> Stored<()> {
    let mut mode = 0;
    while mode < MODES {
        let corner = response_corner(&responses[mode]);
        mode_check(
            ctx,
            medium,
            inertia,
            mode,
            &carried[mode],
            &corner,
            rate,
            ratio,
        )?;
        mode += 1;
    }
    Ok(())
}

/// A derived corner is of its slot's mode and was checked under these
/// parameter and air density words, word for word; where the allowance
/// derived the spread of this mode too, both are of one record and one
/// gyroscopic word, the one law Lean `mass_wind_outward_cell_bound` charges.
fn response_source(
    mode: usize,
    response: &StoredResponseV1,
    parameters: &[u64; 6],
    air_density: u64,
    law: &ResponseSourceV1,
) -> Stored<ResponseSourceV1> {
    let corner = match response {
        StoredResponseV1::Declared(_) => return Ok(ResponseSourceV1::Declared),
        StoredResponseV1::Derived(corner) => corner,
    };
    if corner.record().mode != mode {
        return Err(StoredRefusal::ForeignCornerMode(mode));
    }
    let own = same_parameters(&corner.parameters(), parameters);
    if !own {
        return Err(StoredRefusal::ForeignCornerParameters(mode));
    }
    if corner.air_density() != air_density {
        return Err(StoredRefusal::ForeignCornerAirDensity(mode));
    }
    let source = ResponseSourceV1::Derived {
        record: corner.record(),
        gyro: corner.law().gyro,
    };
    let declared = *law == ResponseSourceV1::Declared;
    if !declared && *law != source {
        return Err(StoredRefusal::ForeignAllowanceLaw(mode));
    }
    Ok(source)
}

/// Every mode's response source, in mode order.
fn response_sources(
    responses: &[StoredResponseV1; MODES],
    parameters: &[u64; 6],
    air_density: u64,
    laws: &[ResponseSourceV1; MODES],
) -> Stored<[ResponseSourceV1; MODES]> {
    let mut sources = [ResponseSourceV1::Declared; MODES];
    let mut mode = 0;
    while mode < MODES {
        sources[mode] =
            response_source(mode, &responses[mode], parameters, air_density, &laws[mode])?;
        mode += 1;
    }
    Ok(sources)
}

/// `R + Hs > 0` and `f R <= R + Hs` on one mode.
fn floor_check(
    ctx: &mut Context,
    medium: &Medium,
    mode: usize,
    weight: &StoredWeightV1,
    floor: &Ratio,
) -> Stored<()> {
    let wave_square = squared_wave(ctx, medium, mode)?;
    let levels = restoring(ctx, medium, &wave_square, mode, weight)?;
    let lowered = product(ctx, floor, &levels.plain)?;
    let sufficient = at_least(ctx, &levels.stored, &lowered)?;
    if !sufficient {
        return Err(StoredRefusal::ExcessiveFloor(mode));
    }
    Ok(())
}

/// Every mode's floor check, in mode order.
fn floor_checks(
    ctx: &mut Context,
    medium: &Medium,
    weights: &[StoredWeightV1; MODES],
    floor: &Ratio,
) -> Stored<()> {
    let mut mode = 0;
    while mode < MODES {
        floor_check(ctx, medium, mode, &weights[mode], floor)?;
        mode += 1;
    }
    Ok(())
}

/// Checks `rho_a >= 0`, `c >= 1`, `c rho >= rho + rho_a`, `0 < R + Hs` and
/// `c R >= R + Hs` on every mode, and `entry^2 >= c prior^2` on actual words.
/// At `C0 = q / rho` and `mu = rho_a / q` every factor `1 + mu C0` is
/// `(rho + rho_a) / rho`, free of any wave-number word. Then
/// `c >= massCellCeiling`, and Lean `mass_entry` gives stored root
/// `<= sqrt(massCellCeiling)` plain root `<= entry`. A zero prior admits only
/// a zero entry word.
///
/// The result records `parameters`, `air_density` and `weights`: every later
/// step and the readout refuse other words. Success is conditional on `prior`
/// bounding the plain joint root at the entry time. It grants no step, no
/// added mass `rho_a / q` of the actual air and no history installation
/// authority.
pub fn evaluate_stored_entry(
    prior: &DimensionalRadius,
    parameters: &[u64; 6],
    air_density: u64,
    weights: &[StoredWeightV1; MODES],
    candidates: &StoredEntryCandidates,
) -> Result<StoredRadius, StoredRefusal> {
    validate(prior.words)?;
    validate(candidates.ceiling)?;
    validate(candidates.entry)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let medium = medium(&mut ctx, parameters)?;
    let air = air(&mut ctx, air_density)?;
    let inertia = add(&mut ctx, &medium.density, &air)?;
    let ceiling = represented(&mut ctx, candidates.ceiling)?;
    let one = unit(&mut ctx)?;
    let above = at_least(&mut ctx, &ceiling, &one)?;
    if !above {
        return Err(StoredRefusal::CeilingBelowOne);
    }
    let kinetic = product(&mut ctx, &ceiling, &medium.density)?;
    let carried = at_least(&mut ctx, &kinetic, &inertia)?;
    if !carried {
        return Err(StoredRefusal::InsufficientMassCeiling);
    }
    ceiling_checks(&mut ctx, &medium, weights, &ceiling)?;
    let x = represented(&mut ctx, prior.words)?;
    let x_square = square(&mut ctx, &x)?;
    let target = product(&mut ctx, &ceiling, &x_square)?;
    let exact_zero = zero(&target);
    if exact_zero && candidates.entry.significand != 0 {
        return Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero,
        )));
    }
    let entry = represented(&mut ctx, candidates.entry)?;
    let entry_square = square(&mut ctx, &entry)?;
    let sufficient = at_least(&mut ctx, &entry_square, &target)?;
    if !sufficient {
        return Err(StoredRefusal::InsufficientEntry);
    }
    Ok(StoredRadius {
        words: candidates.entry,
        parameters: *parameters,
        air_density,
        weights: *weights,
    })
}

/// Steps a stored radius when the caller supplies the response corners.
/// See [`evaluate_stored_port_radius_with_responses`] for the checked rows and premises.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_stored_port_radius(
    prior: &StoredRadius,
    parameters: &[u64; 6],
    air_density: u64,
    original_duration_word: u64,
    charge: &ExactCellCharge,
    corners: &[StoredCornerV1; MODES],
    allowance: &PortAllowance,
    residual: &DimensionalRadius,
    candidates: &StoredCandidates,
) -> Result<StoredAssessment, StoredRefusal> {
    evaluate_stored_port_radius_with_responses(
        prior,
        parameters,
        air_density,
        original_duration_word,
        charge,
        &corners.map(StoredResponseV1::Declared),
        allowance,
        residual,
        candidates,
    )
}

/// Checks the hypotheses of Lean `mass_wind_outward_cell_bound` on actual
/// words, at the exact wave number `q = k0 |n|`, `C0 = q / rho` and
/// `mu = rho_a / q`: `parameters` and `air_density` match both the prior and
/// the allowance word for word before any arithmetic. Each derived corner
/// matches its slot's mode and the same water and air words. When both that
/// corner and its spread are derived, their record and gyroscopic words also
/// match. The corners carry the prior's weights; per mode
/// `floor` (`0 < R + Hs`), `mass` (`rho_a >= 0`), `q <= q_hat` through the
/// wave-number check, and `check`
/// through the row of `stored_rate_check` (`mass_cell_rate_le`); `shifted`
/// (`0 <= 2 k (1 + mu C0) + beta C0`) holds since `k`, `mu`, `C0` and `beta`,
/// at least the unsigned velocity word, are nonnegative, and both rows only
/// gain from a larger `beta`; `range` (`k D <= 1`), `growth`
/// (`g >= 1 + k D + (k D)^2`), `hA` (`A^2 >= X^2 + I/4`), `hB` through the
/// ratio word (`w R >= R + Hs` on every mode, so `storedK <= w K`, and
/// `B^2 >= D w K / 2`), and `step` (`next >= g (A + B + Ba)`) with
/// `Ba = allowance + residual` as in `allowance_checked3`. The allowance is
/// charged at `q_hat / rho >= C0` and already carries `-Gam J v` and `-mu a`
/// of the reference. The gyroscopic coefficient enters no row here.
///
/// Success is conditional on the prior bounding the stored root at the cell
/// start; on the actual solution solving the paired problem of the three-term
/// air law with added mass `rho_a / q` on every mode; on each declared
/// response word bounding `sqrt((Hc - Hs)^2 + G^2)` over the interval the
/// allowance admits, and for each derived one on the premise `AirRectangle`
/// of its record with the law's `Hc`, `G` and `Gam` those of the frozen law it
/// was derived for (Lean `mass_wind_rectangle_outward_cell_bound`);
/// on `Hc`, `G`, `beta` and `Gam` constant over the cell and `rho_a` over the
/// history; on `allowance` and `charge` being those of this cell; and on
/// `residual` bounding every defect the allowance omits, `-beta v` on the
/// reference among them. It refuses any velocity credit. It grants no plain
/// radius, no adequacy of the coefficients or of the closure, and no history
/// installation authority.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_stored_port_radius_with_responses(
    prior: &StoredRadius,
    parameters: &[u64; 6],
    air_density: u64,
    original_duration_word: u64,
    charge: &ExactCellCharge,
    corners: &[StoredResponseV1; MODES],
    allowance: &PortAllowance,
    residual: &DimensionalRadius,
    candidates: &StoredCandidates,
) -> Result<StoredAssessment, StoredRefusal> {
    let own = same_parameters(&prior.parameters, parameters);
    if !own {
        return Err(StoredRefusal::ForeignParameters);
    }
    if prior.air_density != air_density {
        return Err(StoredRefusal::ForeignAirDensity);
    }
    let same_water = same_parameters(allowance.parameters(), parameters);
    if !same_water || allowance.air_density() != air_density {
        return Err(StoredRefusal::ForeignAllowance);
    }
    let laws = allowance.laws();
    let responses = response_sources(corners, parameters, air_density, &laws)?;
    let allowed = allowance.radius();
    validate(prior.words)?;
    validate(allowed.words)?;
    validate(residual.words)?;
    validate(candidates.rate)?;
    validate(candidates.growth)?;
    validate(candidates.ratio)?;
    validate(candidates.combined_root)?;
    validate(candidates.kinematic_root)?;
    validate(candidates.next)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let medium = medium(&mut ctx, parameters)?;
    let air = air(&mut ctx, air_density)?;
    let inertia = add(&mut ctx, &medium.density, &air)?;
    let rate = represented(&mut ctx, candidates.rate)?;
    let ratio = represented(&mut ctx, candidates.ratio)?;
    mode_checks(
        &mut ctx,
        &medium,
        &inertia,
        &prior.weights,
        corners,
        &rate,
        &ratio,
    )?;
    let elapsed = duration(&mut ctx, original_duration_word)?;
    let growth = represented(&mut ctx, candidates.growth)?;
    growth_check(&mut ctx, &rate, &elapsed, &growth)?;
    // `targets` reads only the words: the step stays in the stored norm.
    let carried = DimensionalRadius { words: prior.words };
    let target = targets(&mut ctx, &carried, original_duration_word, charge)?;
    let first = root_check(&mut ctx, &target.combined, candidates.combined_root)?;
    let kinematic = product(&mut ctx, &ratio, &target.kinematic)?;
    let second = root_check(&mut ctx, &kinematic, candidates.kinematic_root)?;
    let roots = add(&mut ctx, &first, &second)?;
    let extra = represented(&mut ctx, allowed.words)?;
    let further = represented(&mut ctx, residual.words)?;
    let defects = add(&mut ctx, &extra, &further)?;
    let sum = add(&mut ctx, &roots, &defects)?;
    let amplified = product(&mut ctx, &growth, &sum)?;
    let exact_zero = zero(&amplified);
    if exact_zero && candidates.next.significand != 0 {
        return Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero,
        )));
    }
    let next = represented(&mut ctx, candidates.next)?;
    let sufficient = at_least(&mut ctx, &next, &amplified)?;
    if !sufficient {
        return Err(StoredRefusal::Port(PortRefusal::InsufficientNext));
    }
    Ok(StoredAssessment {
        radius: StoredRadius {
            words: candidates.next,
            parameters: prior.parameters,
            air_density: prior.air_density,
            weights: prior.weights,
        },
        rate: candidates.rate,
        growth: candidates.growth,
        responses,
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    })
}

/// Checks that `parameters` and `air_density` are those of `stored`, word for
/// word, before any arithmetic; `0 < f <= 1`, `0 < R + Hs` and `f R <= R + Hs`
/// on every mode; and `readout^2 f >= stored^2` on actual words. Then
/// `f <= storedFloor`, and Lean `mass_readout` gives plain root
/// `<= stored root / sqrt(storedFloor) <= readout`: the added mass only raises
/// the stored energy, so the floor is free of the air density. A zero stored
/// radius admits only a zero readout word.
///
/// Success is conditional on `stored` bounding the stored root at the readout
/// time. It grants no history installation authority.
pub fn evaluate_stored_readout(
    stored: &StoredRadius,
    parameters: &[u64; 6],
    air_density: u64,
    candidates: &StoredReadoutCandidates,
) -> Result<DimensionalRadius, StoredRefusal> {
    let own = same_parameters(&stored.parameters, parameters);
    if !own {
        return Err(StoredRefusal::ForeignParameters);
    }
    if stored.air_density != air_density {
        return Err(StoredRefusal::ForeignAirDensity);
    }
    validate(stored.words)?;
    validate(candidates.floor)?;
    validate(candidates.readout)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let medium = medium(&mut ctx, parameters)?;
    let floor = represented(&mut ctx, candidates.floor)?;
    let one = unit(&mut ctx)?;
    let below = at_least(&mut ctx, &one, &floor)?;
    let ranged = below && !zero(&floor);
    if !ranged {
        return Err(StoredRefusal::FloorRange);
    }
    floor_checks(&mut ctx, &medium, &stored.weights, &floor)?;
    let x = represented(&mut ctx, stored.words)?;
    let target = square(&mut ctx, &x)?;
    let exact_zero = zero(&target);
    if exact_zero && candidates.readout.significand != 0 {
        return Err(StoredRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero,
        )));
    }
    let readout = represented(&mut ctx, candidates.readout)?;
    let readout_square = square(&mut ctx, &readout)?;
    let supply = product(&mut ctx, &readout_square, &floor)?;
    let sufficient = at_least(&mut ctx, &supply, &target)?;
    if !sufficient {
        return Err(StoredRefusal::InsufficientReadout);
    }
    Ok(DimensionalRadius {
        words: candidates.readout,
    })
}

pub mod air;

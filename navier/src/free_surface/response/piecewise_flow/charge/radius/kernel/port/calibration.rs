//! Exact calibration of a statistical residual allowance from held-out starts.
//!
//! Per held-out start, cell `j` and mode `m` the caller supplies an upper word
//! `I` of the time integral over the cell of the measured modal residual norm.
//! With the trace constant `qhat_m / rho` of the port check, the cell cost is
//! `Ba_j = sqrt(sum_m (qhat_m / rho) I_m^2 / 2)`, the quantity the wind
//! envelope consumes (`allowed` and `hBa` of `wind_outward_cell_bound`). A
//! start is covered at threshold `t` when `Ba_j <= t sigma_j` on every cell.
//!
//! With `epsilon = p / q`, `delta = u / w`, `n` starts and rank `r`:
//!
//! ```text
//! level  w sum_{k = 0}^{n - r} C(n, k) p^k (q - p)^(n - k) <= u q^n
//! rank   at least r starts covered, ties covered
//! issue  issued_j >= t sigma_j on every cell
//! ```
//!
//! The level sum is the probability that at most `n - r` of `n` IID starts
//! fall in an upper set of mass `epsilon`; at `r = n` it is `(1 - epsilon)^n`.
//! Every acceptance is an inequality on exact words.
use super::*;

/// Largest number of held-out starts. With 32-bit level words every level
/// intermediate is below `2^8 q^(n + 1) < 2^8200`, inside the 10240-bit
/// register, so the level check never refuses on capacity.
pub const CALIBRATION_MAX_STARTS: usize = 255;

/// Exact `numerator / denominator`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FractionV1 {
    pub numerator: u32,
    pub denominator: u32,
}

/// IID tolerance level: content at least `1 - epsilon` with confidence at
/// least `1 - delta`. Both lie strictly between zero and one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LevelV1 {
    pub epsilon: FractionV1,
    pub delta: FractionV1,
}

/// One held-out start: per cell and mode, an upper word of the time integral
/// over the cell of the Euclidean norm of the measured modal residual, in
/// Pa s. The words are premises of the caller.
#[derive(Clone, Copy, Debug)]
pub struct HeldOutStartV1<const C: usize> {
    pub integrals: [[RadiusWordsV1; MODES]; C],
}

/// Untrusted dimensionless threshold `t` and the issued allowance of each
/// cell, in the units of the radius.
#[derive(Clone, Copy, Debug)]
pub struct CalibrationCandidates<const C: usize> {
    pub threshold: RadiusWordsV1,
    pub issued: [RadiusWordsV1; C],
}

#[derive(Clone, Copy, Debug)]
pub enum CalibrationRefusal {
    /// `epsilon` or `delta` is not strictly between zero and one.
    LevelRange,
    /// The rank is zero or exceeds the number of held-out starts.
    RankRange,
    /// More held-out starts than `CALIBRATION_MAX_STARTS`.
    SampleCapacity,
    /// `w (q - p)^n > u q^n`: no rank meets the level with this many starts.
    SampleTooSmall,
    /// The level fails at this rank; the sample maximum would meet it.
    InsufficientLevel,
    /// The wave-number word of this mode is below `k0 |n|`.
    InsufficientWaveNumber(usize),
    /// The scale of this cell is zero.
    ZeroScale(usize),
    /// Only this many held-out starts are covered at the threshold.
    InsufficientRank(usize),
    /// The issued word of this cell is below `t sigma_j`.
    InsufficientIssue(usize),
    Port(PortRefusal),
}

impl From<PortRefusal> for CalibrationRefusal {
    fn from(value: PortRefusal) -> Self {
        Self::Port(value)
    }
}

impl From<RadiusRefusal> for CalibrationRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Port(PortRefusal::Radius(value))
    }
}

impl From<ChargeRefusal> for CalibrationRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Port(PortRefusal::Radius(RadiusRefusal::Arithmetic(value)))
    }
}

impl std::fmt::Display for CalibrationRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "calibration refusal: {self:?}")
    }
}

impl std::error::Error for CalibrationRefusal {}

/// Only successful exact checking constructs this allowance. It is a
/// statistical event of the calibration draw, not an enclosure: no conversion
/// to a deterministic radius is provided, and its words are not one.
#[derive(Clone, Copy, Debug)]
pub struct CalibratedAllowance<const C: usize> {
    issued: [RadiusWordsV1; C],
    threshold: RadiusWordsV1,
    level: LevelV1,
    starts: usize,
    rank: usize,
    statistics: RadiusStatistics,
}

impl<const C: usize> CalibratedAllowance<C> {
    /// Checked statistical allowance of each cell, in the units of the radius.
    pub const fn issued(&self) -> [RadiusWordsV1; C] {
        self.issued
    }

    pub const fn threshold(&self) -> RadiusWordsV1 {
        self.threshold
    }

    pub const fn level(&self) -> LevelV1 {
        self.level
    }

    /// Number of held-out starts.
    pub const fn starts(&self) -> usize {
        self.starts
    }

    /// Checked rank: at least this many held-out starts are covered.
    pub const fn rank(&self) -> usize {
        self.rank
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

type Calibrated<T> = Result<T, CalibrationRefusal>;

fn proper(fraction: &FractionV1) -> bool {
    fraction.numerator != 0 && fraction.numerator < fraction.denominator
}

fn validate_cells<const C: usize>(words: &[RadiusWordsV1; C]) -> Calibrated<()> {
    let mut cell = 0;
    while cell < C {
        validate(words[cell])?;
        cell += 1;
    }
    Ok(())
}

/// `sum_{k <= tail} C(n, k) p^k b^(tail - k)`, by Horner in `b`. The term
/// `C(n, k + 1) p^(k + 1) = C(n, k) p^k p (n - k) / (k + 1)` divides exactly.
fn horner(ctx: &mut Context, n: usize, tail: usize, p: u64, b: u64) -> Calibrated<Large> {
    let one = ctx.natural::<160>(1)?;
    let mut term = Large::signed(one, false);
    let mut sum = term.clone();
    let mut k = 0;
    while k < tail {
        let raised = ctx.scale(&term, p)?;
        let widened = ctx.scale(&raised, (n - k) as u64)?;
        term = ctx.divide_word(&widened, (k + 1) as u64)?;
        let shifted = ctx.scale(&sum, b)?;
        sum = ctx.add(&shifted, &term)?;
        k += 1;
    }
    Ok(sum)
}

/// `value * base^count`.
fn power(ctx: &mut Context, value: Large, base: u64, count: usize) -> Calibrated<Large> {
    let mut result = value;
    let mut k = 0;
    while k < count {
        result = ctx.scale(&result, base)?;
        k += 1;
    }
    Ok(result)
}

/// `w sum_{k <= n - r} C(n, k) p^k (q - p)^(n - k) <= u q^n`.
fn level_check(ctx: &mut Context, level: &LevelV1, starts: usize, rank: usize) -> Calibrated<bool> {
    let p = u64::from(level.epsilon.numerator);
    let q = u64::from(level.epsilon.denominator);
    let folded = horner(ctx, starts, starts - rank, p, q - p)?;
    let lifted = power(ctx, folded, q - p, rank)?;
    let left = ctx.scale(&lifted, u64::from(level.delta.denominator))?;
    let one = ctx.natural::<160>(1)?;
    let total = power(ctx, Large::signed(one, false), q, starts)?;
    let right = ctx.scale(&total, u64::from(level.delta.numerator))?;
    Ok(!matches!(
        compare(&left.magnitude, &right.magnitude),
        Ordering::Greater
    ))
}

/// `qhat^2 >= k0^2 |n|^2`, as in the port rate check.
fn wave_check(
    ctx: &mut Context,
    base_square: &Ratio,
    mode: usize,
    word: RadiusWordsV1,
) -> Calibrated<()> {
    let wave = WAVES[mode];
    let count = (wave[0] * wave[0] + wave[1] * wave[1]) as u64;
    let wave_square = scaled(ctx, base_square, count)?;
    let q = represented(ctx, word)?;
    let q_square = square(ctx, &q)?;
    let covers = at_least(ctx, &q_square, &wave_square)?;
    if !covers {
        return Err(CalibrationRefusal::InsufficientWaveNumber(mode));
    }
    Ok(())
}

fn wave_checks(
    ctx: &mut Context,
    base_square: &Ratio,
    wave_numbers: &[RadiusWordsV1; MODES],
) -> Calibrated<()> {
    let mut mode = 0;
    while mode < MODES {
        wave_check(ctx, base_square, mode, wave_numbers[mode])?;
        mode += 1;
    }
    Ok(())
}

fn scale_check(cell: usize, word: RadiusWordsV1) -> Calibrated<()> {
    validate(word)?;
    let vanishing = word.significand == 0;
    if vanishing {
        return Err(CalibrationRefusal::ZeroScale(cell));
    }
    Ok(())
}

fn scale_checks<const C: usize>(scales: &[RadiusWordsV1; C]) -> Calibrated<()> {
    let mut cell = 0;
    while cell < C {
        scale_check(cell, scales[cell])?;
        cell += 1;
    }
    Ok(())
}

/// `sum_m qhat_m I_m^2`, which is `2 rho Ba^2`.
fn weighted_cost(
    ctx: &mut Context,
    wave_numbers: &[RadiusWordsV1; MODES],
    integrals: &[RadiusWordsV1; MODES],
) -> Calibrated<Ratio> {
    let zero = ctx.natural::<160>(0)?;
    let mut total = Ratio {
        numerator: zero,
        denominator: ctx.natural::<160>(1)?,
    };
    let mut mode = 0;
    while mode < MODES {
        let q = represented(ctx, wave_numbers[mode])?;
        let integral = represented(ctx, integrals[mode])?;
        let integral_square = square(ctx, &integral)?;
        let term = product(ctx, &q, &integral_square)?;
        total = add(ctx, &total, &term)?;
        mode += 1;
    }
    Ok(total)
}

/// Clears the flag of every start whose cost on this cell exceeds
/// `t sigma_j`, in the squared form `sum_m qhat_m I_m^2 <= 2 rho t^2 sigma_j^2`.
/// `factor` is `rho t^2`.
fn cell_flags<const S: usize, const C: usize>(
    ctx: &mut Context,
    factor: &Ratio,
    wave_numbers: &[RadiusWordsV1; MODES],
    starts: &[HeldOutStartV1<C>; S],
    scale: RadiusWordsV1,
    cell: usize,
    flags: &mut [bool; S],
) -> Calibrated<()> {
    let sigma = represented(ctx, scale)?;
    let sigma_square = square(ctx, &sigma)?;
    let budget_half = product(ctx, factor, &sigma_square)?;
    let budget = scaled(ctx, &budget_half, 2)?;
    let mut start = 0;
    while start < S {
        let cost = weighted_cost(ctx, wave_numbers, &starts[start].integrals[cell])?;
        let within = at_least(ctx, &budget, &cost)?;
        if !within {
            flags[start] = false;
        }
        start += 1;
    }
    Ok(())
}

fn rank_flags<const S: usize, const C: usize>(
    ctx: &mut Context,
    factor: &Ratio,
    wave_numbers: &[RadiusWordsV1; MODES],
    starts: &[HeldOutStartV1<C>; S],
    scales: &[RadiusWordsV1; C],
    flags: &mut [bool; S],
) -> Calibrated<()> {
    let mut cell = 0;
    while cell < C {
        cell_flags(ctx, factor, wave_numbers, starts, scales[cell], cell, flags)?;
        cell += 1;
    }
    Ok(())
}

fn covered_count<const S: usize>(flags: &[bool; S]) -> usize {
    let mut count = 0;
    let mut start = 0;
    while start < S {
        let covered = flags[start];
        if covered {
            count += 1;
        }
        start += 1;
    }
    count
}

/// `issued >= t sigma_j`; an exactly zero product admits only a zero word.
fn issue_check(
    ctx: &mut Context,
    threshold: &Ratio,
    scale: RadiusWordsV1,
    issued: RadiusWordsV1,
    cell: usize,
) -> Calibrated<()> {
    let sigma = represented(ctx, scale)?;
    let target = product(ctx, threshold, &sigma)?;
    let exact_zero = zero(&target);
    if exact_zero && issued.significand != 0 {
        return Err(CalibrationRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero,
        )));
    }
    let value = represented(ctx, issued)?;
    let sufficient = at_least(ctx, &value, &target)?;
    if !sufficient {
        return Err(CalibrationRefusal::InsufficientIssue(cell));
    }
    Ok(())
}

fn issue_checks<const C: usize>(
    ctx: &mut Context,
    threshold: &Ratio,
    scales: &[RadiusWordsV1; C],
    issued: &[RadiusWordsV1; C],
) -> Calibrated<()> {
    let mut cell = 0;
    while cell < C {
        issue_check(ctx, threshold, scales[cell], issued[cell], cell)?;
        cell += 1;
    }
    Ok(())
}

/// Checks the level at `n = S` and `rank`, that at least `rank` held-out
/// starts are covered at the threshold on every cell, and that each issued
/// word is at least `t sigma_j`. Parameter words are in the order h, rho, mu,
/// g, gamma, k0; the wave-number words must be those of the port check.
///
/// Success grants, under the premises that the held-out starts and a fresh
/// start are IID draws of one population given the frozen design (fitting
/// starts, scales, wave-number words, score), and that each integral word
/// bounds its residual: with probability at least `1 - delta` over the
/// held-out draw, a fresh start has `Ba_j <= issued_j` on every cell with
/// probability at least `1 - epsilon` (Lean `ToleranceLevel.certificate_of_check`,
/// any rank). It grants no deterministic radius or enclosure, no statement
/// about any particular future start, and no coverage outside that population.
pub fn evaluate_calibration<const S: usize, const C: usize>(
    level: &LevelV1,
    rank: usize,
    parameters: &[u64; 6],
    wave_numbers: &[RadiusWordsV1; MODES],
    starts: &[HeldOutStartV1<C>; S],
    scales: &[RadiusWordsV1; C],
    candidates: &CalibrationCandidates<C>,
) -> Result<CalibratedAllowance<C>, CalibrationRefusal> {
    validate(candidates.threshold)?;
    validate_cells(&candidates.issued)?;
    let crowded = S > CALIBRATION_MAX_STARTS;
    if crowded {
        return Err(CalibrationRefusal::SampleCapacity);
    }
    let ranged = proper(&level.epsilon) && proper(&level.delta);
    if !ranged {
        return Err(CalibrationRefusal::LevelRange);
    }
    let ranked = rank != 0 && rank <= S;
    if !ranked {
        return Err(CalibrationRefusal::RankRange);
    }
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let enough = level_check(&mut ctx, level, S, S)?;
    if !enough {
        return Err(CalibrationRefusal::SampleTooSmall);
    }
    let leveled = level_check(&mut ctx, level, S, rank)?;
    if !leveled {
        return Err(CalibrationRefusal::InsufficientLevel);
    }
    let density = parameter(&mut ctx, parameters[1])?;
    let base = parameter(&mut ctx, parameters[5])?;
    let base_square = square(&mut ctx, &base)?;
    wave_checks(&mut ctx, &base_square, wave_numbers)?;
    scale_checks(scales)?;
    let threshold = represented(&mut ctx, candidates.threshold)?;
    let threshold_square = square(&mut ctx, &threshold)?;
    let factor = product(&mut ctx, &density, &threshold_square)?;
    let mut flags = [true; S];
    rank_flags(&mut ctx, &factor, wave_numbers, starts, scales, &mut flags)?;
    let covered = covered_count(&flags);
    let sufficient = covered >= rank;
    if !sufficient {
        return Err(CalibrationRefusal::InsufficientRank(covered));
    }
    issue_checks(&mut ctx, &threshold, scales, &candidates.issued)?;
    Ok(CalibratedAllowance {
        issued: candidates.issued,
        threshold: candidates.threshold,
        level: *level,
        starts: S,
        rank,
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    })
}

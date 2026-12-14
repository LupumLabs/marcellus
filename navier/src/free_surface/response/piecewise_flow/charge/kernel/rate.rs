//! Exact rate charges of the stored T9 trajectory. Inside one cell the problem
//! is linear and time invariant, so the rate error obeys the state identities
//! with every defect replaced by its physical derivative D^-1 d/dtheta. The
//! theta-derivative of the actual dual node interpolant certifies that defect
//! by linearity; there is no rate proposal. Rate charges own distinct types and
//! never stand in for state charges.
use super::*;
use crate::free_surface::response::Budget;
use crate::free_surface::response::piecewise_flow::charge::radius::{RadiusRefusal, RadiusWordsV1};
use crate::free_surface::response::piecewise_flow::{PiecewiseFlowError, charge as spend};

mod endpoint;
mod flux;
pub mod radius;

pub use endpoint::{
    ExactEndpointRate, RateCoefficient, RateEndpoint, RateField, RestStartRate, evaluate_endpoint,
    evaluate_rest_start,
};
pub use radius::{
    MixedRateRadiusCandidates, RateRadius, RateRadiusAssessment, RateRadiusCandidates,
    evaluate_mixed_rate_radius, evaluate_rate_radius, evaluate_rest_start_radius,
    propose_mixed_rate_radius, propose_rate_radius, propose_rest_start_radius,
};

/// Caller source credits, debited before each uninterruptible pure call and
/// never refunded. Measured limb work above an allowance refuses publication.
/// All-six-block maxima: cell 798323072, endpoint 291258688, check 1555680.
pub const PIECEWISE_RATE_CELL_WORK: u64 = 1 << 35;
pub const PIECEWISE_RATE_ENDPOINT_WORK: u64 = 1 << 31;
pub const PIECEWISE_RATE_RADIUS_PROPOSAL_WORK: u64 = 1 << 27;
pub const PIECEWISE_RATE_RADIUS_CHECK_WORK: u64 = 1 << 25;

/// I_rate=D*sum integral_0^1 |D^-1 d/dtheta delta|^2 has J/(m²*s²); K_rate,
/// the same form of R*kappa, has J/(m²*s³). Only successful assessment
/// constructs one, binding both charges to the original duration word.
#[derive(Clone, Debug)]
pub struct ExactRateCellCharge {
    duration_word: u64,
    momentum: ExactChargeRatio,
    kinematic: ExactChargeRatio,
    statistics: ChargeStatistics,
}

impl ExactRateCellCharge {
    pub const fn momentum(&self) -> &ExactChargeRatio {
        &self.momentum
    }
    pub const fn kinematic(&self) -> &ExactChargeRatio {
        &self.kinematic
    }
    pub const fn statistics(&self) -> ChargeStatistics {
        self.statistics
    }
}

/// Rates of the fixed mixed split: I_mix,rate in J/(m²*s²) and
/// J_rate=D*integral(Cbar2*(D^-1 lambda')²+R*(D^-1 kappa')²) in J/(m²*s³).
/// The derivative of lambda itself is charged; lambda of the rate trajectory
/// would vanish and is never used. The charges share the original duration word.
#[derive(Clone, Debug)]
pub struct ExactMixedRateCellCharge {
    duration_word: u64,
    strain_dual: ExactChargeRatio,
    hilbert: ExactChargeRatio,
    statistics: ChargeStatistics,
}

impl ExactMixedRateCellCharge {
    pub const fn strain_dual(&self) -> &ExactChargeRatio {
        &self.strain_dual
    }
    pub const fn hilbert(&self) -> &ExactChargeRatio {
        &self.hilbert
    }
    pub const fn statistics(&self) -> ChargeStatistics {
        self.statistics
    }
}

/// Pure rest-start refusal. A nonzero theta=0 load word has no admitted
/// initial rate bound; the onset rate is never extrapolated.
#[derive(Clone, Copy, Debug)]
pub enum RateRefusal {
    Charge(ChargeRefusal),
    LoadedRestStart,
}

impl From<ChargeRefusal> for RateRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Charge(value)
    }
}

impl std::fmt::Display for RateRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "piecewise rate refusal: {self:?}")
    }
}
impl std::error::Error for RateRefusal {}

#[derive(Debug, thiserror::Error)]
pub enum PiecewiseRateError {
    #[error(transparent)]
    Charge(#[from] PiecewiseChargeError),
    #[error("rest start has a nonzero theta=0 load; no initial rate bound is admitted")]
    LoadedRestStart,
    #[error("rate work {measured} exceeds its precharged allowance {allowance}")]
    Work { measured: u64, allowance: u64 },
}

impl From<PiecewiseFlowError> for PiecewiseRateError {
    fn from(value: PiecewiseFlowError) -> Self {
        Self::Charge(value.into())
    }
}
impl From<ChargeRefusal> for PiecewiseRateError {
    fn from(value: ChargeRefusal) -> Self {
        Self::Charge(value.into())
    }
}
impl From<RadiusRefusal> for PiecewiseRateError {
    fn from(value: RadiusRefusal) -> Self {
        Self::Charge(value.into())
    }
}
impl From<RateRefusal> for PiecewiseRateError {
    fn from(value: RateRefusal) -> Self {
        match value {
            RateRefusal::Charge(refusal) => refusal.into(),
            RateRefusal::LoadedRestStart => Self::LoadedRestStart,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Split {
    Baseline,
    Mixed,
}

struct RateMode {
    index: usize,
    factors: [Nat; 14],
    weights: [Nat; 4],
    restoring: Nat,
    normal: Nat,
}

struct RateAccumulated {
    momentum: Nat,
    kinematic: Nat,
    normal: Nat,
}

// Copies of the private mixed-kernel split and normal weight; the oracle
// controls compare both mixed state charges and their rates.
fn split_polynomial(ctx: &mut Context, block: &BlockValues) -> Calc<[Small; 3]> {
    let third = ctx.divide_word(&block.eta[2], 3)?;
    let linear = ctx.signed_scale(&third, -4)?;
    Ok([third, linear, block.eta[2].clone()])
}

fn normal_weight(ctx: &mut Context, chart: &Chart, n: u64, r: &Nat) -> Calc<Nat> {
    let k2: Nat = ctx.mul_nat(
        &chart.parameters[5].magnitude,
        &chart.parameters[5].magnitude,
    )?;
    let k2h: Nat = ctx.mul_nat(&k2, &chart.parameters[0].magnitude)?;
    let k2hn = ctx.word_nat(&k2h, n)?;
    let r2: Nat = ctx.mul_nat(r, r)?;
    ctx.mul_nat(&k2hn, &r2)
}

/// [a1, 2 a2, 0]: the theta-derivative of three power coefficients.
fn scalar_rate(ctx: &mut Context, values: &[Small; 3]) -> Calc<[Small; 3]> {
    let rate = poly::theta_derivative(ctx, &surface_polynomial(values))?;
    Ok([rate[0][0].clone(), rate[1][0].clone(), rate[2][0].clone()])
}

fn evaluate_modes(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    split: Split,
) -> Calc<RateAccumulated> {
    let mut accumulated = RateAccumulated {
        momentum: Nat::ZERO,
        kinematic: Nat::ZERO,
        normal: Nat::ZERO,
    };
    let mut mode = 0;
    while mode < 3 {
        evaluate_mode(ctx, packet, dual, chart, split, &mut accumulated, mode)?;
        mode += 1;
    }
    Ok(accumulated)
}

fn evaluate_mode(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    split: Split,
    accumulated: &mut RateAccumulated,
    mode: usize,
) -> Calc<()> {
    let n = (WAVES[mode][0] * WAVES[mode][0] + WAVES[mode][1] * WAVES[mode][1]) as u64;
    ctx.stage = ChargeStage::Factors;
    let factors = mode_factors(ctx, chart, n)?;
    let weights = mode_weights(ctx, chart, n)?;
    let restoring = restoring_numerator(ctx, chart, n)?;
    let normal = if split == Split::Mixed {
        normal_weight(ctx, chart, n, &restoring)?
    } else {
        Nat::ZERO
    };
    let data = RateMode {
        index: mode,
        factors,
        weights,
        restoring,
        normal,
    };
    let mut phase = 0;
    while phase < 2 {
        evaluate_phase(ctx, packet, dual, chart, &data, split, accumulated, phase)?;
        phase += 1;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn evaluate_phase(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    data: &RateMode,
    split: Split,
    accumulated: &mut RateAccumulated,
    phase: usize,
) -> Calc<()> {
    let mode = data.index;
    let fractional = chart.fractional;
    ctx.stage = ChargeStage::Shapes;
    let totals = totals(ctx, packet, dual, mode, phase, fractional)?;
    let eta = height(ctx, packet, mode, phase, fractional)?;
    let normal = load(ctx, packet, mode, phase, 0, fractional)?;
    let longitudinal = vector_load(ctx, packet, mode, phase, false, fractional)?;
    let transverse = vector_load(ctx, packet, mode, phase, true, fractional)?;
    let block = BlockValues {
        phase,
        totals,
        eta,
        normal,
        longitudinal,
        transverse,
    };
    let lambda = if split == Split::Mixed {
        Some(split_polynomial(ctx, &block)?)
    } else {
        None
    };
    evaluate_elements(
        ctx,
        packet,
        dual,
        chart,
        data,
        &block,
        lambda.as_ref(),
        accumulated,
    )?;
    ctx.stage = ChargeStage::Combine;
    let kappa = kinematic_polynomial(ctx, chart, &block)?;
    let kappa = scalar_rate(ctx, &kappa)?;
    let k = poly::time_square(ctx, &kappa)?;
    let kr: Nat = ctx.mul_nat(&k, &data.restoring)?;
    add_positive(ctx, &mut accumulated.kinematic, &kr)?;
    if let Some(lambda) = lambda {
        let lambda = scalar_rate(ctx, &lambda)?;
        let normal = poly::time_square(ctx, &lambda)?;
        let normal: Nat = ctx.mul_nat(&normal, &data.normal)?;
        add_positive(ctx, &mut accumulated.normal, &normal)?;
    }
    Ok(())
}

// Flat shared loans follow the parent kernel's translator boundary.
#[allow(clippy::too_many_arguments)]
fn evaluate_elements(
    ctx: &mut Context,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    chart: &Chart,
    data: &RateMode,
    block: &BlockValues,
    lambda: Option<&[Small; 3]>,
    accumulated: &mut RateAccumulated,
) -> Calc<()> {
    let mut prefixes = Prefixes {
        w: poly::row_zero(),
        integral_w: poly::row_zero(),
        zeta: poly::row_zero(),
    };
    let mut e = 0;
    while e < 9 {
        let position = ElementPosition {
            fractional: chart.fractional,
            mode: data.index,
            phase: block.phase,
            element: e,
        };
        let shapes =
            reconstruct_element(ctx, packet, dual, position, &block.totals, &mut prefixes)?;
        let sum = &mut accumulated.momentum;
        flux::alpha(ctx, &shapes, block, lambda, data, sum, e)?;
        flux::beta(ctx, &shapes, block, data, sum, e)?;
        flux::transverse_a(ctx, &shapes, block, data, sum, e)?;
        flux::transverse_b(ctx, &shapes, data, sum, e)?;
        e += 1;
    }
    Ok(())
}

fn power(ctx: &mut Context, fractional: u32, exponent: usize) -> Calc<Nat> {
    let one = ctx.natural::<160>(1)?;
    ctx.shift(&one, exponent * fractional as usize)
}

/// I_rate = P*sum / (D_int*C²*A²*Nnorm*Wden): one D from the time integral,
/// two D^-1 from the rate, with D=D_int/P.
fn momentum_ratio(ctx: &mut Context, chart: &Chart, momentum: Nat) -> Calc<ExactChargeRatio> {
    let numerator: Nat = ctx.mul_nat(&momentum, &chart.p)?;
    let c2: Nat = ctx.mul_nat(&chart.common, &chart.common)?;
    let a2: Nat = ctx.mul_nat(&chart.physical, &chart.physical)?;
    let den: Nat = ctx.mul_nat(&c2, &a2)?;
    let den: Nat = ctx.mul_nat(&den, &chart.norm)?;
    let den: Nat = ctx.mul_nat(&den, &chart.weight_denominator)?;
    let den: Nat = ctx.mul_nat(&den, &chart.parameters[6].magnitude)?;
    ctx.positive_ratio(numerator, den)
}

/// 540*C²*D_int³*P^q: the state kinematic denominator times (D_int/P)².
fn hilbert_denominator(ctx: &mut Context, chart: &Chart, p_power: usize) -> Calc<Nat> {
    let d = &chart.parameters[6].magnitude;
    let c2: Nat = ctx.mul_nat(&chart.common, &chart.common)?;
    let den: Nat = ctx.mul_nat(&c2, d)?;
    let den: Nat = ctx.mul_nat(&den, d)?;
    let den: Nat = ctx.mul_nat(&den, d)?;
    let p = power(ctx, chart.fractional, p_power)?;
    let den: Nat = ctx.mul_nat(&den, &p)?;
    ctx.word_nat(&den, 540)
}

/// Exact rational I_rate and K_rate from the actual stored words.
pub fn evaluate_cell(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
) -> Result<ExactRateCellCharge, ChargeRefusal> {
    let mut ctx = Context::new();
    let (fractional, _) = admission(&mut ctx, packet, dual)?;
    ctx.stage = ChargeStage::Factors;
    let chart = chart(&mut ctx, packet, fractional)?;
    let accumulated = evaluate_modes(&mut ctx, packet, dual, &chart, Split::Baseline)?;
    ctx.stage = ChargeStage::Combine;
    let momentum = momentum_ratio(&mut ctx, &chart, accumulated.momentum)?;
    let k_den = hilbert_denominator(&mut ctx, &chart, 2)?;
    let kinematic = ctx.positive_ratio(accumulated.kinematic, k_den)?;
    Ok(ExactRateCellCharge {
        duration_word: packet.duration,
        momentum,
        kinematic,
        statistics: ctx.stats,
    })
}

/// Exact rational I_mix,rate and J_rate. J_rate has numerator
/// rho*P^5*kinematic+D_int²*normal over 540*C²*D_int³*rho*P^7.
pub fn evaluate_mixed_cell(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
) -> Result<ExactMixedRateCellCharge, ChargeRefusal> {
    let mut ctx = Context::new();
    let (fractional, _) = admission(&mut ctx, packet, dual)?;
    ctx.stage = ChargeStage::Factors;
    let chart = chart(&mut ctx, packet, fractional)?;
    let accumulated = evaluate_modes(&mut ctx, packet, dual, &chart, Split::Mixed)?;
    ctx.stage = ChargeStage::Combine;
    let strain_dual = momentum_ratio(&mut ctx, &chart, accumulated.momentum)?;
    let rho = &chart.parameters[1].magnitude;
    let p5 = power(&mut ctx, fractional, 5)?;
    let rho_p5: Nat = ctx.mul_nat(rho, &p5)?;
    let mut total: Nat = ctx.mul_nat(&accumulated.kinematic, &rho_p5)?;
    let d = &chart.parameters[6].magnitude;
    let d2: Nat = ctx.mul_nat(d, d)?;
    let normal: Nat = ctx.mul_nat(&accumulated.normal, &d2)?;
    add_positive(&mut ctx, &mut total, &normal)?;
    let den = hilbert_denominator(&mut ctx, &chart, 7)?;
    let den: Nat = ctx.mul_nat(&den, rho)?;
    let hilbert = ctx.positive_ratio(total, den)?;
    Ok(ExactMixedRateCellCharge {
        duration_word: packet.duration,
        strain_dual,
        hilbert,
        statistics: ctx.stats,
    })
}

/// Post-call gate: the measured work bound, then cancellation. Any refusal
/// drops `value`, so nothing computed after a cancellation is returned.
fn published<T>(
    value: T,
    measured: u64,
    allowance: u64,
    budget: &mut Budget,
) -> Result<T, PiecewiseRateError> {
    if measured > allowance {
        return Err(PiecewiseRateError::Work {
            measured,
            allowance,
        });
    }
    spend(budget, 0)?;
    Ok(value)
}

/// Actual rate charge and its checked outward rate radius.
#[derive(Debug)]
pub struct RateStep {
    charge: Box<ExactRateCellCharge>,
    candidates: RateRadiusCandidates,
    radius: RateRadiusAssessment,
}

impl RateStep {
    pub fn charge(&self) -> &ExactRateCellCharge {
        &self.charge
    }
    pub const fn candidates(&self) -> RateRadiusCandidates {
        self.candidates
    }
    pub const fn radius(&self) -> RateRadiusAssessment {
        self.radius
    }
}

#[derive(Debug)]
pub struct MixedRateStep {
    charge: Box<ExactMixedRateCellCharge>,
    candidates: MixedRateRadiusCandidates,
    radius: RateRadiusAssessment,
}

impl MixedRateStep {
    pub fn charge(&self) -> &ExactMixedRateCellCharge {
        &self.charge
    }
    pub const fn candidates(&self) -> MixedRateRadiusCandidates {
        self.candidates
    }
    pub const fn radius(&self) -> RateRadiusAssessment {
        self.radius
    }
}

/// Exact theta=0 rate energy and its checked root. Valid as an initial rate
/// radius only under the external premise that the actual solution starts at
/// rest; the zero theta=0 load is checked on the actual words.
#[derive(Debug)]
pub struct RestStartStep {
    rest: Box<RestStartRate>,
    candidate: RadiusWordsV1,
    radius: RateRadiusAssessment,
}

impl RestStartStep {
    pub fn rest(&self) -> &RestStartRate {
        &self.rest
    }
    pub const fn candidate(&self) -> RadiusWordsV1 {
        self.candidate
    }
    pub const fn radius(&self) -> RateRadiusAssessment {
        self.radius
    }
}

/// X_rate+ = up(sqrt(X_rate²+I_rate/4)) + up(sqrt(D*K_rate/2)). Every refusal,
/// including cancellation after a pure call, returns nothing.
pub fn assess_rate_step(
    prior: &RateRadius,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    limits: PiecewiseChargeLimits,
    budget: &mut Budget,
) -> Result<RateStep, PiecewiseRateError> {
    admit_limits(limits)?;
    spend(budget, PIECEWISE_RATE_CELL_WORK)?;
    let charge = Box::new(evaluate_cell(packet, dual)?);
    let work = charge.statistics.limb_work;
    let charge = published(charge, work, PIECEWISE_RATE_CELL_WORK, budget)?;
    spend(budget, PIECEWISE_RATE_RADIUS_PROPOSAL_WORK)?;
    let candidates = propose_rate_radius(prior, &charge)?;
    spend(budget, 0)?;
    spend(budget, PIECEWISE_RATE_RADIUS_CHECK_WORK)?;
    let radius = evaluate_rate_radius(prior, &charge, &candidates)?;
    let work = radius.statistics().limb_work;
    let radius = published(radius, work, PIECEWISE_RATE_RADIUS_CHECK_WORK, budget)?;
    Ok(RateStep {
        charge,
        candidates,
        radius,
    })
}

/// The mixed rate step with J_rate in place of K_rate.
pub fn assess_mixed_rate_step(
    prior: &RateRadius,
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    limits: PiecewiseChargeLimits,
    budget: &mut Budget,
) -> Result<MixedRateStep, PiecewiseRateError> {
    admit_limits(limits)?;
    spend(budget, PIECEWISE_RATE_CELL_WORK)?;
    let charge = Box::new(evaluate_mixed_cell(packet, dual)?);
    let work = charge.statistics.limb_work;
    let charge = published(charge, work, PIECEWISE_RATE_CELL_WORK, budget)?;
    spend(budget, PIECEWISE_RATE_RADIUS_PROPOSAL_WORK)?;
    let candidates = propose_mixed_rate_radius(prior, &charge)?;
    spend(budget, 0)?;
    spend(budget, PIECEWISE_RATE_RADIUS_CHECK_WORK)?;
    let radius = evaluate_mixed_rate_radius(prior, &charge, &candidates)?;
    let work = radius.statistics().limb_work;
    let radius = published(radius, work, PIECEWISE_RATE_RADIUS_CHECK_WORK, budget)?;
    Ok(MixedRateStep {
        charge,
        candidates,
        radius,
    })
}

/// X_rate(0) = up(||U~_t(0)||_E), U~_t(0) = D^-1(-4 U0 + 9/2 Y1 - 1/2 Y2).
pub fn assess_rest_start(
    packet: &PiecewiseCellWordsV1,
    limits: PiecewiseChargeLimits,
    budget: &mut Budget,
) -> Result<RestStartStep, PiecewiseRateError> {
    admit_limits(limits)?;
    spend(budget, PIECEWISE_RATE_ENDPOINT_WORK)?;
    let rest = Box::new(evaluate_rest_start(packet)?);
    let work = rest.rate().statistics().limb_work;
    let rest = published(rest, work, PIECEWISE_RATE_ENDPOINT_WORK, budget)?;
    spend(budget, PIECEWISE_RATE_RADIUS_PROPOSAL_WORK)?;
    let candidate = propose_rest_start_radius(&rest)?;
    spend(budget, 0)?;
    spend(budget, PIECEWISE_RATE_RADIUS_CHECK_WORK)?;
    let radius = evaluate_rest_start_radius(&rest, candidate)?;
    let work = radius.statistics().limb_work;
    let radius = published(radius, work, PIECEWISE_RATE_RADIUS_CHECK_WORK, budget)?;
    Ok(RestStartStep {
        rest,
        candidate,
        radius,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::free_surface::response::Cancellation;
    use crate::free_surface::response::piecewise_flow::charge::radius::{
        DimensionalRadius, kernel::evaluate_radius, propose_radius,
    };

    #[test]
    fn cancellation_or_excess_work_after_a_pure_call_publishes_nothing() {
        let cancellation = Cancellation::default();
        let mut budget = Budget::with_cancellation(1 << 40, cancellation.clone());
        spend(&mut budget, PIECEWISE_RATE_CELL_WORK).unwrap();
        let remaining = budget.remaining();
        assert!(matches!(
            published(Box::new(7_u64), 2, 1, &mut budget),
            Err(PiecewiseRateError::Work {
                measured: 2,
                allowance: 1
            })
        ));
        cancellation.cancel();
        assert!(matches!(
            published(Box::new(7_u64), 1, 1, &mut budget),
            Err(PiecewiseRateError::Charge(PiecewiseChargeError::Flow(
                PiecewiseFlowError::Cancelled
            )))
        ));
        assert_eq!(budget.remaining(), remaining);
    }

    fn ratio(ctx: &mut Context, numerator: u64, shift: usize) -> ExactChargeRatio {
        let n = ctx.natural::<160>(numerator).unwrap();
        let one = ctx.natural::<160>(1).unwrap();
        let d = ctx.shift(&one, shift).unwrap();
        ctx.positive_ratio(n, d).unwrap()
    }

    /// The copied checker and proposer agree with the state step on equal
    /// numbers, and the copied word validation agrees with state admission.
    #[test]
    fn rate_step_reproduces_the_state_outward_rounding_on_equal_operands() {
        let w = |significand, exponent| RadiusWordsV1 {
            significand,
            exponent,
        };
        let mut ctx = Context::new();
        for (i, k, prior, duration) in [
            ((3, 40), (5, 70), RadiusWordsV1::ZERO, 0.125),
            ((0, 0), (1, 90), RadiusWordsV1::ZERO, 1.0 / 256.0),
            ((u64::MAX, 120), (0, 0), w(1 << 63, -80), 3.0),
        ] {
            let strain = ratio(&mut ctx, i.0, i.1);
            let kinematic = ratio(&mut ctx, k.0, k.1);
            let word = f64::to_bits(duration);
            let rate = ExactRateCellCharge {
                duration_word: word,
                momentum: strain.clone(),
                kinematic: kinematic.clone(),
                statistics: ChargeStatistics::default(),
            };
            let state = ExactCellCharge {
                momentum: strain.clone(),
                kinematic,
                endpoint_energy: strain,
                statistics: ChargeStatistics::default(),
            };
            let x = RateRadius::admit(prior).unwrap();
            let y = DimensionalRadius::admit(prior).unwrap();
            let a = propose_rate_radius(&x, &rate).unwrap();
            let b = propose_radius(&y, word, &state).unwrap();
            assert_eq!(
                [a.combined_root, a.kinematic_root, a.next],
                [b.combined_root, b.kinematic_root, b.next]
            );
            evaluate_rate_radius(&x, &rate, &a).unwrap();
            evaluate_radius(&y, word, &state, &b).unwrap();
        }
        for words in [w(0, -3), w(5, 0), w(1 << 63, -1025), w(1 << 63, 1024)] {
            let accepted = RateRadius::admit(words).is_ok();
            assert_eq!(accepted, DimensionalRadius::admit(words).is_ok());
        }
    }
}

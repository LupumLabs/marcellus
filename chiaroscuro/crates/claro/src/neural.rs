use burn_core as burn;
use burn_core::module::{Module, Param};
use burn_core::prelude::Backend;
use burn_core::tensor::activation::sigmoid;
use burn_core::tensor::{DType, Tensor, TensorData};
use burn_nn::{LayerNorm, LayerNormConfig, Linear};
use clero::{
    ActivationKind, EncodedLatentBatch, MAX_LATENT_DIM, MAX_NEURAL_BATCH_FIRMS, MIN_LATENT_DIM,
};
use scuro::{
    CivilDate, Currency, Decimal, FirmId, FiscalPeriod, KnowledgeTime, MAX_ANNUAL_PERIOD_DAYS,
    MIN_ANNUAL_PERIOD_DAYS, NonNegativeMoney,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::flow_builder::{ArithmeticOverflow, drivers_to_flow_proposal};
use crate::trajectory::{InsolvencySettlement, validate_initial_causality};
use crate::transition::StepOutcome;
use crate::{
    AdmissiblePeriodTransition, DeterministicUnitSampler, EnsembleRolloutError,
    FirmFundamentalState, FundamentalTrajectory, FundamentalTransitionModel, HydratedFirmAnchor,
    InadmissibleTransition, InvalidTrajectory, InvalidTrajectoryEnsemble,
    MAX_ENSEMBLE_TRAJECTORIES, MAX_TRAJECTORY_PERIODS, PeriodFlowProposal, RolloutError,
    SplitMixUnitSampler, TrajectoryEnsemble, TrajectoryStatus,
};

/// Number of scale-invariant autoregressive state features fed to
/// [`NeuralTransitionDecoder`].
pub const STATE_FEATURE_DIM: usize = 8;

/// Number of bounded free economic drivers predicted per reporting period.
pub const FREE_DRIVER_COUNT: usize = 9;

/// Minimum latent width admitted by [`NeuralTransitionDecoderConfig`].
pub const MIN_DECODER_LATENT_DIM: usize = MIN_LATENT_DIM;

/// Maximum latent width admitted by [`NeuralTransitionDecoderConfig`].
pub const MAX_DECODER_LATENT_DIM: usize = MAX_LATENT_DIM;

/// Minimum hidden width admitted by [`NeuralTransitionDecoderConfig`].
///
/// Layer normalization removes mean and scale (two degrees of freedom), so
/// widths below 3 collapse hidden representations onto discrete sign points.
pub const MIN_DECODER_HIDDEN_DIM: usize = 3;

/// Maximum hidden width admitted by [`NeuralTransitionDecoderConfig`].
pub const MAX_DECODER_HIDDEN_DIM: usize = 256;

/// Minimum residual block depth admitted by [`NeuralTransitionDecoderConfig`].
pub const MIN_DECODER_DEPTH: usize = 1;

/// Maximum residual block depth admitted by [`NeuralTransitionDecoderConfig`].
pub const MAX_DECODER_DEPTH: usize = 8;

/// Minimum allowed lower logit scale bound for [`NeuralTransitionDecoderConfig`].
pub const MIN_LOGIT_SCALE: f32 = 1e-4;

/// Maximum allowed upper logit scale bound for [`NeuralTransitionDecoderConfig`].
pub const MAX_LOGIT_SCALE: f32 = 10.0;

const MAX_DRIVER_BOUND_ABS: f32 = 100.0;
const DRIVER_DECIMAL_SCALE: u32 = 6;
const DRIVER_DECIMAL_MULT: f64 = 1_000_000.0;
const DRIVER_DECIMAL_UNIT: i64 = 1_000_000;

fn inward_quantized_bounds(lo: f32, hi: f32) -> (i64, i64) {
    #[allow(clippy::cast_possible_truncation)]
    let lo_q = libm::ceil(f64::from(lo) * DRIVER_DECIMAL_MULT) as i64;
    #[allow(clippy::cast_possible_truncation)]
    let hi_q = libm::floor(f64::from(hi) * DRIVER_DECIMAL_MULT) as i64;
    (lo_q, hi_q)
}

/// Standard Graham and Dodd inclusive `(lower, upper)` bounds for each of the
/// [`FREE_DRIVER_COUNT`] predicted period flow drivers:
///
/// 0. `revenue_growth` in `[-0.50, 0.80]`
/// 1. `operating_margin` in `[-0.50, 0.80]`
/// 2. `depreciation_rate_on_ppe` in `[0.00, 1.00]`
/// 3. `capex_to_depreciation_ratio` in `[0.00, 4.00]`
/// 4. `effective_debt_interest_rate` in `[0.00, 0.25]`
/// 5. `preferred_dividend_rate` in `[0.00, 0.25]`
/// 6. `effective_tax_rate` in `[0.00, 0.50]`
/// 7. `common_dividend_payout_ratio` in `[0.00, 1.00]`
/// 8. `short_term_debt_paydown_fraction` in `[0.00, 1.00]`
pub const FREE_DRIVER_BOUNDS: [(f32, f32); FREE_DRIVER_COUNT] = [
    (-0.50, 0.80),
    (-0.50, 0.80),
    (0.00, 1.00),
    (0.00, 4.00),
    (0.00, 0.25),
    (0.00, 0.25),
    (0.00, 0.50),
    (0.00, 1.00),
    (0.00, 1.00),
];

/// Canonical indices into the [`FREE_DRIVER_COUNT`] driver vector.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[repr(usize)]
pub enum FreeDriverIndex {
    RevenueGrowth = 0,
    OperatingMargin = 1,
    DepreciationRateOnPpe = 2,
    CapexToDepreciationRatio = 3,
    EffectiveDebtInterestRate = 4,
    PreferredDividendRate = 5,
    EffectiveTaxRate = 6,
    CommonDividendPayoutRatio = 7,
    ShortTermDebtPaydownFraction = 8,
}

impl FreeDriverIndex {
    /// All nine drivers in canonical index order.
    pub const ALL: [Self; FREE_DRIVER_COUNT] = [
        Self::RevenueGrowth,
        Self::OperatingMargin,
        Self::DepreciationRateOnPpe,
        Self::CapexToDepreciationRatio,
        Self::EffectiveDebtInterestRate,
        Self::PreferredDividendRate,
        Self::EffectiveTaxRate,
        Self::CommonDividendPayoutRatio,
        Self::ShortTermDebtPaydownFraction,
    ];

    #[must_use]
    pub const fn index(self) -> usize {
        self as usize
    }

    #[must_use]
    pub const fn bounds(self) -> (f32, f32) {
        FREE_DRIVER_BOUNDS[self as usize]
    }
}

/// Validated caller-configurable economic `(lower, upper)` bounds for the
/// [`FREE_DRIVER_COUNT`] predicted period drivers.
#[derive(Debug, Clone, Copy, PartialEq, Serialize)]
pub struct DriverBounds([(f32, f32); FREE_DRIVER_COUNT]);

impl<'de> Deserialize<'de> for DriverBounds {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = <[(f32, f32); FREE_DRIVER_COUNT]>::deserialize(deserializer)?;
        Self::try_new(raw).map_err(D::Error::custom)
    }
}

impl DriverBounds {
    /// Standard Graham and Dodd driver bounds matching [`FREE_DRIVER_BOUNDS`].
    #[must_use]
    pub const fn graham_dodd_standard() -> Self {
        Self(FREE_DRIVER_BOUNDS)
    }

    /// Validate caller-supplied per-driver economic bounds.
    ///
    /// Enforces finite strictly ordered `lo < hi` within
    /// `[-100.0, 100.0]`, revenue growth `lo > -1.0`, operating margin in
    /// `[-5.0, 1.0]`, non-negative capex-to-depreciation, and unit-interval
    /// accounting rates `[0.0, 1.0]` for depreciation, interest, preferred
    /// dividend, tax, payout, and short-term debt paydown.
    ///
    /// # Errors
    /// Returns [`InvalidNeuralDecoderConfig::InvalidDriverBounds`] naming the
    /// first violating driver.
    pub fn try_new(
        mut bounds: [(f32, f32); FREE_DRIVER_COUNT],
    ) -> Result<Self, InvalidNeuralDecoderConfig> {
        for (driver, pair) in FreeDriverIndex::ALL.into_iter().zip(bounds.iter_mut()) {
            let (mut lo, mut hi) = *pair;
            if !lo.is_finite()
                || !hi.is_finite()
                || lo >= hi
                || lo < -MAX_DRIVER_BOUND_ABS
                || hi > MAX_DRIVER_BOUND_ABS
            {
                return Err(InvalidNeuralDecoderConfig::InvalidDriverBounds { driver });
            }
            if lo == 0.0 {
                lo = 0.0;
            }
            if hi == 0.0 {
                hi = 0.0;
            }
            let (lo_q, hi_q) = inward_quantized_bounds(lo, hi);
            let domain_ok = lo_q < hi_q
                && match driver {
                    FreeDriverIndex::RevenueGrowth => lo > -1.0 && lo_q > -DRIVER_DECIMAL_UNIT,
                    FreeDriverIndex::OperatingMargin => {
                        lo >= -5.0
                            && hi <= 1.0
                            && lo_q >= -5 * DRIVER_DECIMAL_UNIT
                            && hi_q <= DRIVER_DECIMAL_UNIT
                    }
                    FreeDriverIndex::CapexToDepreciationRatio => lo >= 0.0 && lo_q >= 0,
                    FreeDriverIndex::DepreciationRateOnPpe
                    | FreeDriverIndex::EffectiveDebtInterestRate
                    | FreeDriverIndex::PreferredDividendRate
                    | FreeDriverIndex::EffectiveTaxRate
                    | FreeDriverIndex::CommonDividendPayoutRatio
                    | FreeDriverIndex::ShortTermDebtPaydownFraction => {
                        lo >= 0.0 && hi <= 1.0 && lo_q >= 0 && hi_q <= DRIVER_DECIMAL_UNIT
                    }
                };
            if !domain_ok {
                return Err(InvalidNeuralDecoderConfig::InvalidDriverBounds { driver });
            }
            *pair = (lo, hi);
        }
        Ok(Self(bounds))
    }

    #[must_use]
    pub const fn get(self, driver: FreeDriverIndex) -> (f32, f32) {
        self.0[driver.index()]
    }

    #[must_use]
    pub const fn as_array(self) -> [(f32, f32); FREE_DRIVER_COUNT] {
        self.0
    }
}

/// Named-field specification for [`NeuralTransitionDecoderConfig`].
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NeuralDecoderSpec {
    pub latent_dim: usize,
    pub hidden_dim: usize,
    pub depth: usize,
    pub activation: ActivationKind,
    pub driver_bounds: DriverBounds,
    pub min_logit_scale: f32,
    pub max_logit_scale: f32,
}

/// Explicit caller-supplied configuration for [`NeuralTransitionDecoder`].
#[derive(Debug, Clone, Copy, PartialEq, Serialize)]
pub struct NeuralTransitionDecoderConfig {
    latent_dim: usize,
    hidden_dim: usize,
    depth: usize,
    activation: ActivationKind,
    driver_bounds: DriverBounds,
    min_logit_scale: f32,
    max_logit_scale: f32,
}

impl<'de> Deserialize<'de> for NeuralTransitionDecoderConfig {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = NeuralDecoderSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

impl NeuralTransitionDecoderConfig {
    /// Validate an explicit [`NeuralDecoderSpec`].
    ///
    /// # Errors
    /// Returns [`InvalidNeuralDecoderConfig`] when any dimension, depth, or
    /// logit-scale bound lies outside its configured invariants.
    pub fn try_new(spec: NeuralDecoderSpec) -> Result<Self, InvalidNeuralDecoderConfig> {
        if !(MIN_DECODER_LATENT_DIM..=MAX_DECODER_LATENT_DIM).contains(&spec.latent_dim) {
            return Err(InvalidNeuralDecoderConfig::InvalidLatentDim {
                min: MIN_DECODER_LATENT_DIM,
                max: MAX_DECODER_LATENT_DIM,
            });
        }
        if !(MIN_DECODER_HIDDEN_DIM..=MAX_DECODER_HIDDEN_DIM).contains(&spec.hidden_dim) {
            return Err(InvalidNeuralDecoderConfig::InvalidHiddenDim {
                min: MIN_DECODER_HIDDEN_DIM,
                max: MAX_DECODER_HIDDEN_DIM,
            });
        }
        if !(MIN_DECODER_DEPTH..=MAX_DECODER_DEPTH).contains(&spec.depth) {
            return Err(InvalidNeuralDecoderConfig::InvalidDepth {
                min: MIN_DECODER_DEPTH,
                max: MAX_DECODER_DEPTH,
            });
        }
        if !spec.min_logit_scale.is_finite()
            || !spec.max_logit_scale.is_finite()
            || spec.min_logit_scale < MIN_LOGIT_SCALE
            || spec.max_logit_scale > MAX_LOGIT_SCALE
            || spec.min_logit_scale >= spec.max_logit_scale
        {
            return Err(InvalidNeuralDecoderConfig::InvalidLogitScaleRange);
        }
        Ok(Self {
            latent_dim: spec.latent_dim,
            hidden_dim: spec.hidden_dim,
            depth: spec.depth,
            activation: spec.activation,
            driver_bounds: spec.driver_bounds,
            min_logit_scale: spec.min_logit_scale,
            max_logit_scale: spec.max_logit_scale,
        })
    }

    /// Explicit standard two-block GELU probabilistic Logit-Normal decoder
    /// configuration using [`DriverBounds::graham_dodd_standard`] and logit
    /// scale range `[0.05, 2.0]`.
    ///
    /// # Errors
    /// Returns [`InvalidNeuralDecoderConfig`] when `latent_dim` or `hidden_dim`
    /// lies outside its `[MIN_*, MAX_*]` bounds.
    pub fn standard(
        latent_dim: usize,
        hidden_dim: usize,
    ) -> Result<Self, InvalidNeuralDecoderConfig> {
        Self::try_new(NeuralDecoderSpec {
            latent_dim,
            hidden_dim,
            depth: 2,
            activation: ActivationKind::Gelu,
            driver_bounds: DriverBounds::graham_dodd_standard(),
            min_logit_scale: 0.05,
            max_logit_scale: 2.0,
        })
    }

    #[must_use]
    pub const fn latent_dim(self) -> usize {
        self.latent_dim
    }

    #[must_use]
    pub const fn hidden_dim(self) -> usize {
        self.hidden_dim
    }

    #[must_use]
    pub const fn depth(self) -> usize {
        self.depth
    }

    #[must_use]
    pub const fn activation(self) -> ActivationKind {
        self.activation
    }

    #[must_use]
    pub const fn driver_bounds(self) -> DriverBounds {
        self.driver_bounds
    }

    #[must_use]
    pub const fn min_logit_scale(self) -> f32 {
        self.min_logit_scale
    }

    #[must_use]
    pub const fn max_logit_scale(self) -> f32 {
        self.max_logit_scale
    }

    /// Initialize a backend-generic [`NeuralTransitionDecoder`] on `device`
    /// with numerical weights and biases derived solely from `seed`
    /// (independent of Burn's global backend RNG), so equal seeds reproduce
    /// identical parameter values and forward outputs across threads.
    ///
    /// Parameter identifiers (`ParamId`) are allocated fresh per instance by
    /// Burn so independently initialized decoders sharing a seed remain
    /// distinguishable when composed in a parent module or optimizer.
    #[must_use]
    pub fn init<B: Backend>(&self, seed: u64, device: &B::Device) -> NeuralTransitionDecoder<B> {
        let mut rng = DeterministicInitRng::new(seed);
        let fan_in = self.latent_dim + STATE_FEATURE_DIM;
        let h = self.hidden_dim;
        let mut blocks = Vec::with_capacity(self.depth);
        for _ in 0..self.depth {
            blocks.push(ResidualDecoderBlock::new(
                h,
                self.activation,
                &mut rng,
                device,
            ));
        }
        NeuralTransitionDecoder {
            latent_proj: deterministic_linear_with_fan_in(
                self.latent_dim,
                h,
                fan_in,
                true,
                &mut rng,
                device,
            ),
            state_proj: deterministic_linear_with_fan_in(
                STATE_FEATURE_DIM,
                h,
                fan_in,
                false,
                &mut rng,
                device,
            ),
            blocks,
            out_norm: LayerNormConfig::new(h).init(device),
            loc_head: deterministic_linear_with_fan_in(
                h,
                FREE_DRIVER_COUNT,
                h,
                true,
                &mut rng,
                device,
            ),
            log_scale_head: deterministic_linear_with_fan_in(
                h,
                FREE_DRIVER_COUNT,
                h,
                true,
                &mut rng,
                device,
            ),
            driver_bounds: self.driver_bounds,
            min_logit_scale: self.min_logit_scale,
            max_logit_scale: self.max_logit_scale,
        }
    }
}

/// Why a [`NeuralTransitionDecoderConfig`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidNeuralDecoderConfig {
    #[error("latent_dim must lie in {min}..={max}")]
    InvalidLatentDim { min: usize, max: usize },
    #[error("hidden_dim must lie in {min}..={max}")]
    InvalidHiddenDim { min: usize, max: usize },
    #[error("decoder depth must lie in {min}..={max}")]
    InvalidDepth { min: usize, max: usize },
    #[error("driver bounds for {driver:?} violate finite economic domain invariants")]
    InvalidDriverBounds { driver: FreeDriverIndex },
    #[error(
        "logit scale bounds must be finite with 1e-4 <= min_logit_scale < max_logit_scale <= 10.0"
    )]
    InvalidLogitScaleRange,
}

/// Why neural transition prediction or rollout proposal failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum NeuralTransitionError {
    #[error("decoder batch must contain at least one row")]
    EmptyBatch,
    #[error("decoder batch exceeds the limit of {limit} rows")]
    BatchTooLarge { limit: usize },
    #[error("decoder tensor inputs must share the same batch size")]
    MismatchedBatchSize,
    #[error("latent_z width {actual} does not match decoder latent_dim ({expected})")]
    LatentDimensionMismatch { expected: usize, actual: usize },
    #[error("state_features width {actual} does not equal STATE_FEATURE_DIM ({expected})")]
    InvalidStateFeatureWidth { expected: usize, actual: usize },
    #[error("standard normal draw tensor shape does not match distribution shape")]
    MismatchedSampleShape,
    #[error("single-firm transition model requires latent_z shape [1, latent_dim]")]
    InvalidSingleFirmLatentShape,
    #[error("sampling temperature must be finite and non-negative")]
    InvalidTemperature,
    #[error("initial_operating_margin falls outside [-5, 1]")]
    InvalidInitialOperatingMargin,
    #[error("firm was not found in the encoded latent batch")]
    FirmNotFoundInBatch,
    #[error("rollout state firm does not match bound transition model firm")]
    FirmMismatch,
    #[error("cutoff {anchor} does not match bound causal cutoff {batch}")]
    CutoffMismatch {
        anchor: KnowledgeTime,
        batch: KnowledgeTime,
    },
    #[error("anchor normalization profile does not match encoded latent batch profile")]
    ProfileMismatch,
    #[error("anchor lacks an observed latest annual revenue or operating margin baseline")]
    MissingOperatingBaseline,
    #[error(
        "anchor balance-sheet date {stock_as_of} does not match annual baseline end {baseline_period_end}"
    )]
    MisalignedBaselineStockDate {
        stock_as_of: CivilDate,
        baseline_period_end: CivilDate,
    },
    #[error("requested fiscal period ({period_days} days) is outside admitted annual bounds")]
    NonAnnualPeriod { period_days: i64 },
    #[error(
        "requested fiscal period starting {actual_start} is not contiguous with expected start {expected_start}"
    )]
    NonContiguousPeriod {
        expected_start: CivilDate,
        actual_start: CivilDate,
    },
    #[error("rollout initial state does not match the bound opening anchor state")]
    OpeningStateMismatch,
    #[error("caller-supplied transition history is inconsistent with model identity or state")]
    IncoherentHistory,
    #[error("loaded decoder module parameters have inconsistent or out-of-bounds shapes or dtypes")]
    InvalidModuleParameters,
    #[error("input tensor dtype does not match active decoder parameter dtype")]
    DTypeMismatch,
    #[error("model currency {expected} does not match state currency {actual}")]
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    #[error("deterministic unit sampler returned a draw outside [0.0, 1.0)")]
    InvalidSamplerDraw,
    #[error("state feature could not be represented as a finite f32 scalar")]
    NonFiniteStateFeature,
    #[error("decoder input tensor contains a non-finite coordinate")]
    NonFiniteInput,
    #[error("decoder emitted a non-finite driver value")]
    NonFiniteDriverOutput,
    #[error("tensor backend execution or dtype readback failed")]
    BackendExecution,
    #[error("decimal arithmetic overflowed while constructing period flow proposal")]
    ArithmeticOverflow,
}

impl From<ArithmeticOverflow> for NeuralTransitionError {
    fn from(_: ArithmeticOverflow) -> Self {
        Self::ArithmeticOverflow
    }
}

struct DeterministicInitRng(u64);

impl DeterministicInitRng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    const fn mix64(mut z: u64) -> u64 {
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        Self::mix64(self.0)
    }

    fn next_signed_unit_f32(&mut self, bound: f64) -> f32 {
        let mantissa = self.next_u64() >> 11;
        #[allow(clippy::cast_precision_loss)]
        let unit = (mantissa as f64) / ((1_u64 << 53) as f64);
        #[allow(clippy::cast_possible_truncation)]
        let value = ((2.0 * unit - 1.0) * bound) as f32;
        value
    }
}

fn deterministic_linear_with_fan_in<B: Backend>(
    d_input: usize,
    d_output: usize,
    fan_in: usize,
    with_bias: bool,
    rng: &mut DeterministicInitRng,
    device: &B::Device,
) -> Linear<B> {
    #[allow(clippy::cast_precision_loss)]
    let bound = (1.0_f64 / (fan_in as f64)).sqrt();
    let mut weight_data = Vec::with_capacity(d_input * d_output);
    for _ in 0..(d_input * d_output) {
        weight_data.push(rng.next_signed_unit_f32(bound));
    }
    let weight =
        Tensor::<B, 2>::from_data(TensorData::new(weight_data, [d_input, d_output]), device);
    let bias = if with_bias {
        let mut bias_data = Vec::with_capacity(d_output);
        for _ in 0..d_output {
            bias_data.push(rng.next_signed_unit_f32(bound));
        }
        Some(Param::from_tensor(Tensor::<B, 1>::from_data(
            TensorData::new(bias_data, [d_output]),
            device,
        )))
    } else {
        None
    };
    Linear {
        weight: Param::from_tensor(weight),
        bias,
    }
}

#[derive(Module, Debug)]
struct ResidualDecoderBlock<B: Backend> {
    norm: LayerNorm<B>,
    in_proj: Linear<B>,
    out_proj: Linear<B>,
    #[module(skip)]
    activation: ActivationKind,
}

impl<B: Backend> ResidualDecoderBlock<B> {
    fn new(
        dim: usize,
        activation: ActivationKind,
        rng: &mut DeterministicInitRng,
        device: &B::Device,
    ) -> Self {
        Self {
            norm: LayerNormConfig::new(dim).init(device),
            in_proj: deterministic_linear_with_fan_in(dim, dim, dim, true, rng, device),
            out_proj: deterministic_linear_with_fan_in(dim, dim, dim, true, rng, device),
            activation,
        }
    }

    fn validate(&self, dim: usize, dtype: DType) -> bool {
        layer_norm_matches(&self.norm, dim, dtype)
            && linear_matches(&self.in_proj, dim, dim, dtype, true)
            && linear_matches(&self.out_proj, dim, dim, dtype, true)
    }

    fn forward(&self, x: Tensor<B, 2>) -> Tensor<B, 2> {
        let h = self
            .activation
            .apply(self.in_proj.forward(self.norm.forward(x.clone())));
        x + self.out_proj.forward(h)
    }
}

fn linear_matches<B: Backend>(
    layer: &Linear<B>,
    d_in: usize,
    d_out: usize,
    dtype: DType,
    require_bias: bool,
) -> bool {
    let bias_ok = match (&layer.bias, require_bias) {
        (Some(b), true) => b.dims() == [d_out] && b.dtype() == dtype,
        (None, false) => true,
        _ => false,
    };
    layer.weight.dims() == [d_in, d_out] && layer.weight.dtype() == dtype && bias_ok
}

fn layer_norm_matches<B: Backend>(layer: &LayerNorm<B>, dim: usize, dtype: DType) -> bool {
    layer.gamma.dims() == [dim]
        && layer.gamma.dtype() == dtype
        && layer
            .beta
            .as_ref()
            .is_some_and(|b| b.dims() == [dim] && b.dtype() == dtype)
}

/// Heteroscedastic Logit-Normal predictive distribution emitted by
/// [`NeuralTransitionDecoder`] over the [`FREE_DRIVER_COUNT`] bounded free
/// economic drivers.
///
/// For each driver `j` with economic bounds `[lo_j, hi_j]`, a latent normal
/// draw `eps_j ~ N(0, 1)` maps through `lo_j + sigmoid(loc_j + temperature *
/// scale_j * eps_j) * (hi_j - lo_j)`, guaranteeing strict economic-domain
/// adherence by construction while allowing end-to-end probabilistic calibration
/// of both location (`loc_head`) and heteroscedastic dispersion (`log_scale_head`).
#[derive(Debug, Clone)]
pub struct DriverDistribution<B: Backend> {
    logit_loc: Tensor<B, 2>,
    logit_scale: Tensor<B, 2>,
    driver_bounds: DriverBounds,
}

impl<B: Backend> DriverDistribution<B> {
    /// Predicted unconstrained logit-space location `mu` of shape `[batch, 9]`.
    #[must_use]
    pub const fn logit_loc(&self) -> &Tensor<B, 2> {
        &self.logit_loc
    }

    /// Predicted strictly positive logit-space scale `sigma` of shape `[batch, 9]`,
    /// bounded inside `[min_logit_scale, max_logit_scale]`.
    #[must_use]
    pub const fn logit_scale(&self) -> &Tensor<B, 2> {
        &self.logit_scale
    }

    /// Economic `(lower, upper)` bounds backing this distribution.
    #[must_use]
    pub const fn driver_bounds(&self) -> DriverBounds {
        self.driver_bounds
    }

    /// Deterministic median drivers `lo + sigmoid(logit_loc) * (hi - lo)` of
    /// shape `[batch, 9]`.
    #[must_use]
    pub fn median_drivers(&self) -> Tensor<B, 2> {
        let device = self.logit_loc.device();
        let dtype = self.logit_loc.dtype();
        map_logits_to_drivers(self.logit_loc.clone(), self.driver_bounds, &device, dtype)
    }

    /// Reparameterized sample `lo + sigmoid(loc + temperature * scale * std_normal) * span`
    /// given caller-supplied standard-normal variates of shape `[batch, 9]`.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError`] when `temperature` is negative or
    /// non-finite, `std_normal` shape or dtype mismatches, inputs contain
    /// non-finite coordinates, or output validation fails.
    pub fn sample_drivers(
        &self,
        std_normal: Tensor<B, 2>,
        temperature: f32,
    ) -> Result<Tensor<B, 2>, NeuralTransitionError> {
        if !temperature.is_finite() || temperature < 0.0 {
            return Err(NeuralTransitionError::InvalidTemperature);
        }
        if std_normal.dims() != self.logit_loc.dims() {
            return Err(NeuralTransitionError::MismatchedSampleShape);
        }
        let dtype = self.logit_loc.dtype();
        if std_normal.dtype() != dtype {
            return Err(NeuralTransitionError::DTypeMismatch);
        }
        ensure_finite_tensor(&std_normal, NeuralTransitionError::NonFiniteInput)?;

        let device = self.logit_loc.device();
        let logits = self.logit_loc.clone()
            + std_normal * (self.logit_scale.clone().mul_scalar(temperature));
        let sampled = map_logits_to_drivers(logits, self.driver_bounds, &device, dtype);
        ensure_finite_tensor(&sampled, NeuralTransitionError::NonFiniteDriverOutput)?;
        Ok(sampled)
    }
}

fn map_logits_to_drivers<B: Backend>(
    logits: Tensor<B, 2>,
    driver_bounds: DriverBounds,
    device: &B::Device,
    dtype: DType,
) -> Tensor<B, 2> {
    let arr = driver_bounds.as_array();
    let lows: Vec<f32> = arr.iter().map(|&(lo, _)| lo).collect();
    let highs: Vec<f32> = arr.iter().map(|&(_, hi)| hi).collect();
    let low_tensor = Tensor::<B, 2>::from_data(
        TensorData::new(lows, [1, FREE_DRIVER_COUNT]),
        (device, dtype),
    );
    let high_tensor = Tensor::<B, 2>::from_data(
        TensorData::new(highs, [1, FREE_DRIVER_COUNT]),
        (device, dtype),
    );
    let span_tensor = high_tensor.clone() - low_tensor.clone();
    let raw = low_tensor.clone() + sigmoid(logits) * span_tensor;
    raw.max_pair(low_tensor).min_pair(high_tensor)
}

/// Backend-generic Burn probabilistic constrained autoregressive driver decoder.
///
/// Maps `(latent_z, state_features)` through a configurable pre-LayerNorm
/// residual stack into a heteroscedastic Logit-Normal [`DriverDistribution`]
/// over the nine free economic drivers. Accounting articulation is NOT learned
/// as a soft penalty: during rollout via [`BurnTransitionModel`], sampled
/// drivers construct an exact [`PeriodFlowProposal`] that passes through
/// [`AdmissiblePeriodTransition`] so balance-sheet, cash-bridge, equity-bridge,
/// fixed-asset, and solvency invariants hold by construction.
///
/// Structural choices (`ActivationKind`, [`DriverBounds`], `min_logit_scale`,
/// and `max_logit_scale`) are carried on [`NeuralTransitionDecoderConfig`]
/// rather than serialized inside Burn module records. Always restore a
/// checkpoint record into a decoder initialized from its matching
/// [`NeuralTransitionDecoderConfig`].
#[derive(Module, Debug)]
pub struct NeuralTransitionDecoder<B: Backend> {
    latent_proj: Linear<B>,
    state_proj: Linear<B>,
    blocks: Vec<ResidualDecoderBlock<B>>,
    out_norm: LayerNorm<B>,
    loc_head: Linear<B>,
    log_scale_head: Linear<B>,
    #[module(skip)]
    driver_bounds: DriverBounds,
    #[module(skip)]
    min_logit_scale: f32,
    #[module(skip)]
    max_logit_scale: f32,
}

impl<B: Backend> NeuralTransitionDecoder<B> {
    /// Expected latent vector width `z`, derived directly from the active
    /// `latent_proj` parameter shape so it remains synchronized after record
    /// loading.
    #[must_use]
    pub fn latent_dim(&self) -> usize {
        self.latent_proj.weight.dims()[0]
    }

    /// Hidden layer width, derived directly from the active parameter shape.
    #[must_use]
    pub fn hidden_dim(&self) -> usize {
        self.latent_proj.weight.dims()[1]
    }

    /// Number of residual decoder blocks in the active module.
    #[must_use]
    pub fn depth(&self) -> usize {
        self.blocks.len()
    }

    /// Output driver width, derived directly from the active parameter shape.
    #[must_use]
    pub fn driver_count(&self) -> usize {
        self.loc_head.weight.dims()[1]
    }

    /// Active economic bounds for the nine predicted drivers.
    #[must_use]
    pub const fn driver_bounds(&self) -> DriverBounds {
        self.driver_bounds
    }

    /// Lower bound on predicted logit-space dispersion `sigma`.
    #[must_use]
    pub const fn min_logit_scale(&self) -> f32 {
        self.min_logit_scale
    }

    /// Upper bound on predicted logit-space dispersion `sigma`.
    #[must_use]
    pub const fn max_logit_scale(&self) -> f32 {
        self.max_logit_scale
    }

    /// Device holding the decoder's parameters.
    #[must_use]
    pub fn device(&self) -> B::Device {
        self.latent_proj.weight.device()
    }

    /// Fallibly load a Burn module record while checking residual block count
    /// and parameter shapes/dtypes before mutating.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError::InvalidModuleParameters`] when the
    /// record's depth or tensor shapes/dtypes disagree with this decoder's
    /// architecture.
    pub fn try_load_record(
        self,
        record: NeuralTransitionDecoderRecord<B>,
    ) -> Result<Self, NeuralTransitionError> {
        if record.blocks.len() != self.blocks.len() || record.state_proj.bias.is_some() {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
        let expected_latent = self.latent_dim();
        let expected_hidden = self.hidden_dim();
        let expected_depth = self.depth();
        let expected_dtype = self.latent_proj.weight.dtype();
        let loaded = self.load_record(record);
        loaded.validate_parameters()?;
        if loaded.latent_dim() != expected_latent
            || loaded.hidden_dim() != expected_hidden
            || loaded.depth() != expected_depth
            || loaded.latent_proj.weight.dtype() != expected_dtype
        {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
        Ok(loaded)
    }

    /// Checked public probabilistic prediction boundary: validates independent
    /// `latent_dim` and `STATE_FEATURE_DIM` shapes, uniform dtype, finite
    /// inputs, and finite emitted Logit-Normal parameters.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError`] if module parameters are invalid,
    /// shapes or dtypes mismatch, the batch is empty or exceeds
    /// [`MAX_NEURAL_BATCH_FIRMS`], or any input or output coordinate is
    /// non-finite.
    pub fn predict_distribution(
        &self,
        latent_z: Tensor<B, 2>,
        state_features: Tensor<B, 2>,
    ) -> Result<DriverDistribution<B>, NeuralTransitionError> {
        self.validate_input_shapes(&latent_z, &state_features)?;
        ensure_finite_tensor(&latent_z, NeuralTransitionError::NonFiniteInput)?;
        ensure_finite_tensor(&state_features, NeuralTransitionError::NonFiniteInput)?;

        let dist = self.forward_validated(latent_z, state_features);
        ensure_finite_tensor(
            &dist.logit_loc,
            NeuralTransitionError::NonFiniteDriverOutput,
        )?;
        ensure_finite_tensor(
            &dist.logit_scale,
            NeuralTransitionError::NonFiniteDriverOutput,
        )?;
        Ok(dist)
    }

    /// Checked public deterministic median prediction returning bounded drivers
    /// of shape `[batch, FREE_DRIVER_COUNT]`.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError`] if parameter, shape, dtype, or
    /// finiteness checks fail.
    pub fn predict_median_drivers(
        &self,
        latent_z: Tensor<B, 2>,
        state_features: Tensor<B, 2>,
    ) -> Result<Tensor<B, 2>, NeuralTransitionError> {
        let dist = self.predict_distribution(latent_z, state_features)?;
        let median = dist.median_drivers();
        ensure_finite_tensor(&median, NeuralTransitionError::NonFiniteDriverOutput)?;
        Ok(median)
    }

    /// Internal differentiable forward pass for already-validated finite
    /// training tensors inside [`crate::WalkForwardTrainer`].
    pub(crate) fn predict_distribution_differentiable(
        &self,
        latent_z: Tensor<B, 2>,
        state_features: Tensor<B, 2>,
    ) -> Result<DriverDistribution<B>, NeuralTransitionError> {
        self.validate_input_shapes(&latent_z, &state_features)?;
        Ok(self.forward_validated(latent_z, state_features))
    }

    /// Validate that every parameter tensor in this decoder has mutually
    /// consistent shapes and a single uniform dtype within configured bounds.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError::InvalidModuleParameters`] when any
    /// weight, bias, normalization parameter, depth, or scale range violates
    /// structural invariants.
    pub fn validate_parameters(&self) -> Result<(), NeuralTransitionError> {
        let [z_dim, h_dim] = self.latent_proj.weight.dims();
        let depth = self.blocks.len();
        let expected_dtype = self.latent_proj.weight.dtype();

        let scale_range_valid = self.min_logit_scale.is_finite()
            && self.max_logit_scale.is_finite()
            && self.min_logit_scale >= MIN_LOGIT_SCALE
            && self.max_logit_scale <= MAX_LOGIT_SCALE
            && self.min_logit_scale < self.max_logit_scale;

        let valid = scale_range_valid
            && (MIN_DECODER_LATENT_DIM..=MAX_DECODER_LATENT_DIM).contains(&z_dim)
            && (MIN_DECODER_HIDDEN_DIM..=MAX_DECODER_HIDDEN_DIM).contains(&h_dim)
            && (MIN_DECODER_DEPTH..=MAX_DECODER_DEPTH).contains(&depth)
            && linear_matches(&self.latent_proj, z_dim, h_dim, expected_dtype, true)
            && linear_matches(
                &self.state_proj,
                STATE_FEATURE_DIM,
                h_dim,
                expected_dtype,
                false,
            )
            && self
                .blocks
                .iter()
                .all(|block| block.validate(h_dim, expected_dtype))
            && layer_norm_matches(&self.out_norm, h_dim, expected_dtype)
            && linear_matches(
                &self.loc_head,
                h_dim,
                FREE_DRIVER_COUNT,
                expected_dtype,
                true,
            )
            && linear_matches(
                &self.log_scale_head,
                h_dim,
                FREE_DRIVER_COUNT,
                expected_dtype,
                true,
            );

        if !valid {
            return Err(NeuralTransitionError::InvalidModuleParameters);
        }
        Ok(())
    }

    fn validate_input_shapes(
        &self,
        latent_z: &Tensor<B, 2>,
        state_features: &Tensor<B, 2>,
    ) -> Result<(), NeuralTransitionError> {
        self.validate_parameters()?;
        let expected_dtype = self.latent_proj.weight.dtype();
        if latent_z.dtype() != expected_dtype || state_features.dtype() != expected_dtype {
            return Err(NeuralTransitionError::DTypeMismatch);
        }
        let [batch_z, z_dim] = latent_z.dims();
        let [batch_s, s_dim] = state_features.dims();

        if batch_z == 0 {
            return Err(NeuralTransitionError::EmptyBatch);
        }
        if batch_z > MAX_NEURAL_BATCH_FIRMS {
            return Err(NeuralTransitionError::BatchTooLarge {
                limit: MAX_NEURAL_BATCH_FIRMS,
            });
        }
        if batch_s != batch_z {
            return Err(NeuralTransitionError::MismatchedBatchSize);
        }
        if z_dim != self.latent_dim() {
            return Err(NeuralTransitionError::LatentDimensionMismatch {
                expected: self.latent_dim(),
                actual: z_dim,
            });
        }
        if s_dim != STATE_FEATURE_DIM {
            return Err(NeuralTransitionError::InvalidStateFeatureWidth {
                expected: STATE_FEATURE_DIM,
                actual: s_dim,
            });
        }
        Ok(())
    }

    fn forward_validated(
        &self,
        latent_z: Tensor<B, 2>,
        state_features: Tensor<B, 2>,
    ) -> DriverDistribution<B> {
        let device = latent_z.device();
        let dtype = self.latent_proj.weight.dtype();
        let mut h = self.latent_proj.forward(latent_z) + self.state_proj.forward(state_features);
        for block in &self.blocks {
            h = block.forward(h);
        }
        let normed = self.out_norm.forward(h);
        let logit_loc = self.loc_head.forward(normed.clone());
        let raw_scale = self.log_scale_head.forward(normed);
        let min_scale = Tensor::<B, 2>::from_data(
            TensorData::new(vec![self.min_logit_scale], [1, 1]),
            (&device, dtype),
        );
        let max_scale = Tensor::<B, 2>::from_data(
            TensorData::new(vec![self.max_logit_scale], [1, 1]),
            (&device, dtype),
        );
        let span = max_scale.clone() - min_scale.clone();
        let logit_scale = (sigmoid(raw_scale) * span + min_scale.clone())
            .max_pair(min_scale)
            .min_pair(max_scale);

        DriverDistribution {
            logit_loc,
            logit_scale,
            driver_bounds: self.driver_bounds,
        }
    }
}

/// Extract the [`STATE_FEATURE_DIM`] deterministic, scale-invariant
/// autoregressive features from a firm's current fundamental state and prior
/// projected history.
///
/// # Errors
/// Returns [`NeuralTransitionError::NonFiniteStateFeature`] if any derived
/// coordinate overflows finite `f32`.
pub fn extract_state_features(
    current_state: &FirmFundamentalState,
    history: &[AdmissiblePeriodTransition],
    initial_revenue: NonNegativeMoney,
    initial_operating_margin: Decimal,
) -> Result<[f32; STATE_FEATURE_DIM], NeuralTransitionError> {
    let (trailing_margin, trailing_growth) = match history {
        [] => (decimal_to_f64(initial_operating_margin), 0.0_f64),
        [only] => {
            let rev = decimal_to_f64(only.proposal().revenue.amount());
            let prev_rev = decimal_to_f64(initial_revenue.amount());
            let margin = if rev > 0.0 {
                decimal_to_f64(only.recurring_ebit().amount()) / rev
            } else {
                decimal_to_f64(initial_operating_margin)
            };
            let growth = if prev_rev > 0.0 {
                (rev - prev_rev) / prev_rev
            } else {
                0.0
            };
            (margin, growth)
        }
        [.., prev, last] => {
            let rev = decimal_to_f64(last.proposal().revenue.amount());
            let prev_rev = decimal_to_f64(prev.proposal().revenue.amount());
            let margin = if rev > 0.0 {
                decimal_to_f64(last.recurring_ebit().amount()) / rev
            } else {
                decimal_to_f64(initial_operating_margin)
            };
            let growth = if prev_rev > 0.0 {
                (rev - prev_rev) / prev_rev
            } else {
                0.0
            };
            (margin, growth)
        }
    };
    extract_state_features_from_trailing(current_state, trailing_margin, trailing_growth)
}

pub(crate) fn extract_state_features_from_trailing(
    current_state: &FirmFundamentalState,
    trailing_margin: f64,
    trailing_growth: f64,
) -> Result<[f32; STATE_FEATURE_DIM], NeuralTransitionError> {
    let total_assets = decimal_to_f64(current_state.balance_sheet().assets().amount());
    let ratio = |amount: Decimal| -> f64 {
        if total_assets > 0.0 {
            (decimal_to_f64(amount) / total_assets).clamp(0.0, 1.0)
        } else {
            0.0
        }
    };

    let raw = [
        ratio(current_state.cash_assets().amount()),
        ratio(current_state.receivables().amount()),
        ratio(current_state.inventories().amount()),
        ratio(current_state.net_fixed_assets().amount()),
        ratio(current_state.short_term_debt().amount()),
        ratio(current_state.long_term_debt().amount()),
        libm::asinh(trailing_margin),
        libm::asinh(trailing_growth),
    ];

    let mut out = [0.0_f32; STATE_FEATURE_DIM];
    for (dst, src) in out.iter_mut().zip(raw) {
        #[allow(clippy::cast_possible_truncation)]
        let val = src as f32;
        if !val.is_finite() {
            return Err(NeuralTransitionError::NonFiniteStateFeature);
        }
        *dst = val;
    }
    Ok(out)
}

/// Burn-backed [`FundamentalTransitionModel`] adapter binding a trained or
/// initialized [`NeuralTransitionDecoder`] together with one firm's identity,
/// causal cutoff, latent vector `z`, and sampling `temperature`.
///
/// Retains `firm` and `cutoff` across rollout so the adapter refuses to roll
/// out any other firm or any state with a mismatched knowledge-time cutoff.
/// Supports both per-path [`FundamentalTrajectory::rollout`] and vectorized
/// batched [`Self::rollout_ensemble`].
#[derive(Debug, Clone)]
pub struct BurnTransitionModel<'a, B: Backend> {
    decoder: &'a NeuralTransitionDecoder<B>,
    firm: FirmId,
    cutoff: KnowledgeTime,
    opening_state: Option<FirmFundamentalState>,
    latent_z: Tensor<B, 2>,
    initial_revenue: NonNegativeMoney,
    initial_operating_margin: Decimal,
    temperature: f32,
}

impl<'a, B: Backend> BurnTransitionModel<'a, B> {
    /// Construct a single-firm neural transition model bound explicitly to
    /// `firm`, `cutoff`, a finite `[1, decoder.latent_dim()]` latent row, an
    /// observed operating baseline, and a non-negative sampling `temperature`
    /// (`0.0` produces exact deterministic median rollouts; `1.0` samples from
    /// the learned heteroscedastic Logit-Normal predictive distribution).
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError`] if shapes, dtypes, finiteness,
    /// `temperature`, or `initial_operating_margin` violate decoder contracts.
    pub fn try_new(
        decoder: &'a NeuralTransitionDecoder<B>,
        firm: FirmId,
        cutoff: KnowledgeTime,
        latent_z: Tensor<B, 2>,
        initial_revenue: NonNegativeMoney,
        initial_operating_margin: Decimal,
        temperature: f32,
    ) -> Result<Self, NeuralTransitionError> {
        decoder.validate_parameters()?;
        if latent_z.dtype() != decoder.latent_proj.weight.dtype() {
            return Err(NeuralTransitionError::DTypeMismatch);
        }
        let [rows, z_dim] = latent_z.dims();
        if rows != 1 {
            return Err(NeuralTransitionError::InvalidSingleFirmLatentShape);
        }
        if z_dim != decoder.latent_dim() {
            return Err(NeuralTransitionError::LatentDimensionMismatch {
                expected: decoder.latent_dim(),
                actual: z_dim,
            });
        }
        ensure_finite_tensor(&latent_z, NeuralTransitionError::NonFiniteInput)?;
        if !temperature.is_finite() || temperature < 0.0 {
            return Err(NeuralTransitionError::InvalidTemperature);
        }
        if initial_operating_margin < Decimal::from(-5) || initial_operating_margin > Decimal::ONE {
            return Err(NeuralTransitionError::InvalidInitialOperatingMargin);
        }

        Ok(Self {
            decoder,
            firm,
            cutoff,
            opening_state: None,
            latent_z,
            initial_revenue,
            initial_operating_margin,
            temperature,
        })
    }

    /// Construct a single-firm neural transition model directly from a
    /// cutoff-coherent [`EncodedLatentBatch`] and [`HydratedFirmAnchor`].
    ///
    /// Binds `anchor.state()` (opening balance sheet, firm, cutoff, and
    /// currency), enforces matching normalization profile, and requires the
    /// anchor's opening balance-sheet date to match its annual operating
    /// baseline end so annual driver rollouts cannot start from a different
    /// same-cutoff state.
    ///
    /// # Errors
    /// Returns [`NeuralTransitionError`] if the anchor's firm is absent from
    /// `batch`, cutoffs, profiles, or currencies disagree, the anchor lacks an
    /// aligned annual operating baseline, or decoder validation fails.
    pub fn from_anchor_and_batch(
        decoder: &'a NeuralTransitionDecoder<B>,
        batch: &EncodedLatentBatch<B>,
        anchor: &HydratedFirmAnchor,
        temperature: f32,
    ) -> Result<Self, NeuralTransitionError> {
        if anchor.cutoff() != batch.cutoff() {
            return Err(NeuralTransitionError::CutoffMismatch {
                anchor: anchor.cutoff(),
                batch: batch.cutoff(),
            });
        }
        if anchor.profile_id() != batch.profile_id() {
            return Err(NeuralTransitionError::ProfileMismatch);
        }
        if anchor.state().currency() != batch.currency() {
            return Err(NeuralTransitionError::CurrencyMismatch {
                expected: batch.currency(),
                actual: anchor.state().currency(),
            });
        }
        let latent_z = batch
            .firm_latent_z(anchor.state().firm())
            .ok_or(NeuralTransitionError::FirmNotFoundInBatch)?;
        let (Some(baseline_period), Some(initial_revenue), Some(initial_operating_margin)) = (
            anchor.latest_annual_period(),
            anchor.latest_revenue(),
            anchor.latest_operating_margin(),
        ) else {
            return Err(NeuralTransitionError::MissingOperatingBaseline);
        };
        if anchor.state().as_of() != baseline_period.end() {
            return Err(NeuralTransitionError::MisalignedBaselineStockDate {
                stock_as_of: anchor.state().as_of(),
                baseline_period_end: baseline_period.end(),
            });
        }
        let mut model = Self::try_new(
            decoder,
            anchor.state().firm().clone(),
            anchor.cutoff(),
            latent_z,
            initial_revenue,
            initial_operating_margin,
            temperature,
        )?;
        model.opening_state = Some(anchor.state().clone());
        Ok(model)
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn temperature(&self) -> f32 {
        self.temperature
    }

    /// Vectorized batched ensemble rollout executing one batched Burn decoder
    /// pass per active chunk per reporting period, producing trajectories
    /// equivalent to [`TrajectoryEnsemble::rollout_many`] with per-path
    /// deterministic streams keyed on `(base_seed, path_index)`.
    ///
    /// Validates ensemble size, causality, opening state, decoder parameters,
    /// and the entire annual period schedule upfront before executing Burn
    /// kernels. Paths terminating in liquidity insolvency are retired from
    /// subsequent period batches automatically.
    ///
    /// # Errors
    /// Returns [`EnsembleRolloutError`] when ensemble size, causal bounds,
    /// period schedule, decoder validation, or accounting invariants fail.
    #[allow(clippy::too_many_lines)]
    pub fn rollout_ensemble(
        &self,
        cutoff: KnowledgeTime,
        initial_state: &FirmFundamentalState,
        periods: impl IntoIterator<Item = FiscalPeriod>,
        num_paths: usize,
        base_seed: u64,
    ) -> Result<TrajectoryEnsemble, EnsembleRolloutError<NeuralTransitionError>> {
        if num_paths == 0 {
            return Err(EnsembleRolloutError::Ensemble(
                InvalidTrajectoryEnsemble::Empty,
            ));
        }
        if num_paths > MAX_ENSEMBLE_TRAJECTORIES {
            return Err(EnsembleRolloutError::Ensemble(
                InvalidTrajectoryEnsemble::TooManyTrajectories {
                    limit: MAX_ENSEMBLE_TRAJECTORIES,
                },
            ));
        }

        validate_initial_causality(cutoff, initial_state)
            .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Trajectory(e)))?;
        self.validate_rollout(cutoff, initial_state)
            .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;
        self.decoder
            .validate_parameters()
            .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;

        // Validate full period schedule upfront for deterministic fail-closed checks.
        let mut period_vec: Vec<FiscalPeriod> = Vec::new();
        let mut expected_prev_end = initial_state.as_of();
        for period in periods {
            if period_vec.len() >= MAX_TRAJECTORY_PERIODS {
                return Err(EnsembleRolloutError::Rollout(RolloutError::Trajectory(
                    InvalidTrajectory::TooManyPeriods {
                        limit: MAX_TRAJECTORY_PERIODS,
                    },
                )));
            }
            if let Some(&prev) = period_vec.last() {
                if period.start() <= prev.end() {
                    return Err(EnsembleRolloutError::Rollout(RolloutError::Trajectory(
                        InvalidTrajectory::OverlappingPeriods {
                            previous: prev,
                            next: period,
                        },
                    )));
                }
            } else if period.start() <= initial_state.as_of() {
                return Err(EnsembleRolloutError::Rollout(RolloutError::Trajectory(
                    InvalidTrajectory::Transition(InadmissibleTransition::NonAdvancingPeriod {
                        beginning_as_of: initial_state.as_of(),
                        period_start: period.start(),
                    }),
                )));
            }
            validate_annual_contiguous_period(expected_prev_end, period)
                .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;
            expected_prev_end = period.end();
            period_vec.push(period);
        }

        let mut samplers: Vec<SplitMixUnitSampler> = (0..num_paths)
            .map(|idx| SplitMixUnitSampler::for_path(base_seed, idx))
            .collect();
        let mut currents: Vec<FirmFundamentalState> = vec![initial_state.clone(); num_paths];
        let mut path_transitions: Vec<Vec<AdmissiblePeriodTransition>> =
            (0..num_paths).map(|_| Vec::new()).collect();
        let mut statuses = vec![TrajectoryStatus::GoingConcern; num_paths];
        let mut settlements: Vec<Option<InsolvencySettlement>> = vec![None; num_paths];
        let mut active: Vec<usize> = (0..num_paths).collect();

        let device = self.latent_z.device();
        let expected_dtype = self.decoder.latent_proj.weight.dtype();
        let bounds = self.decoder.driver_bounds().as_array();

        for period in period_vec {
            if active.is_empty() {
                break;
            }
            for chunk in active.chunks(MAX_NEURAL_BATCH_FIRMS) {
                let chunk_len = chunk.len();
                let mut feat_buf = Vec::with_capacity(chunk_len * STATE_FEATURE_DIM);
                let mut normal_buf = Vec::with_capacity(chunk_len * FREE_DRIVER_COUNT);

                for &path_idx in chunk {
                    let feats = extract_state_features(
                        &currents[path_idx],
                        &path_transitions[path_idx],
                        self.initial_revenue,
                        self.initial_operating_margin,
                    )
                    .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;
                    feat_buf.extend_from_slice(&feats);

                    let normals =
                        sample_standard_normals(FREE_DRIVER_COUNT, &mut samplers[path_idx])
                            .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;
                    normal_buf.extend_from_slice(&normals);
                }

                let z_batch = self.latent_z.clone().repeat_dim(0, chunk_len);
                let state_tensor = Tensor::<B, 2>::from_data(
                    TensorData::new(feat_buf, [chunk_len, STATE_FEATURE_DIM]),
                    (&device, expected_dtype),
                );
                let normal_tensor = Tensor::<B, 2>::from_data(
                    TensorData::new(normal_buf, [chunk_len, FREE_DRIVER_COUNT]),
                    (&device, expected_dtype),
                );

                let dist = self
                    .decoder
                    .predict_distribution(z_batch, state_tensor)
                    .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;
                let driver_tensor = dist
                    .sample_drivers(normal_tensor, self.temperature)
                    .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;
                let driver_vals = read_tensor_f64(&driver_tensor)
                    .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;
                if driver_vals.len() != chunk_len * FREE_DRIVER_COUNT {
                    return Err(EnsembleRolloutError::Rollout(RolloutError::Model(
                        NeuralTransitionError::BackendExecution,
                    )));
                }

                for (row_idx, &path_idx) in chunk.iter().enumerate() {
                    let row_slice = &driver_vals
                        [row_idx * FREE_DRIVER_COUNT..(row_idx + 1) * FREE_DRIVER_COUNT];
                    let mut drivers = [Decimal::ZERO; FREE_DRIVER_COUNT];
                    for (j, (&raw, &(lo, hi))) in row_slice.iter().zip(bounds.iter()).enumerate() {
                        drivers[j] = bounded_f64_to_decimal(raw, lo, hi)
                            .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Model(e)))?;
                    }
                    let prev_rev = path_transitions[path_idx]
                        .last()
                        .map_or(self.initial_revenue.amount(), |last| {
                            last.proposal().revenue.amount()
                        });
                    let proposal =
                        drivers_to_flow_proposal(&currents[path_idx], prev_rev, &drivers).map_err(
                            |e| {
                                EnsembleRolloutError::Rollout(RolloutError::Model(
                                    NeuralTransitionError::from(e),
                                ))
                            },
                        )?;
                    match AdmissiblePeriodTransition::try_apply_or_settle(
                        &currents[path_idx],
                        cutoff,
                        period,
                        &proposal,
                    )
                    .map_err(|e| {
                        EnsembleRolloutError::Rollout(RolloutError::Trajectory(
                            InvalidTrajectory::Transition(e),
                        ))
                    })? {
                        StepOutcome::Admissible(transition) => {
                            let transition = *transition;
                            currents[path_idx] = transition.ending().clone();
                            path_transitions[path_idx].push(transition);
                        }
                        StepOutcome::LiquidityInsolvency {
                            currency,
                            cash_shortfall,
                            settlement_state,
                            net_common_cash_distribution,
                        } => {
                            statuses[path_idx] = TrajectoryStatus::LiquidityInsolvency {
                                failed_period: period,
                                currency,
                                cash_shortfall,
                            };
                            settlements[path_idx] = Some(InsolvencySettlement {
                                state: *settlement_state,
                                net_common_cash_distribution,
                            });
                        }
                    }
                }
            }
            active.retain(|&idx| matches!(statuses[idx], TrajectoryStatus::GoingConcern));
        }

        let mut trajectories = Vec::with_capacity(num_paths);
        for ((transitions, status), settlement) in
            path_transitions.into_iter().zip(statuses).zip(settlements)
        {
            let traj = FundamentalTrajectory::from_validated_parts(
                cutoff,
                initial_state.clone(),
                transitions,
                status,
                settlement,
            )
            .map_err(|e| EnsembleRolloutError::Rollout(RolloutError::Trajectory(e)))?;
            trajectories.push(traj);
        }

        TrajectoryEnsemble::try_new(trajectories).map_err(EnsembleRolloutError::Ensemble)
    }
}

impl<B: Backend> BurnTransitionModel<'_, B> {
    fn validate_state_identity(
        &self,
        cutoff: KnowledgeTime,
        state: &FirmFundamentalState,
    ) -> Result<(), NeuralTransitionError> {
        if state.firm() != &self.firm {
            return Err(NeuralTransitionError::FirmMismatch);
        }
        if cutoff != self.cutoff {
            return Err(NeuralTransitionError::CutoffMismatch {
                anchor: cutoff,
                batch: self.cutoff,
            });
        }
        if state.known_at() != self.cutoff {
            return Err(NeuralTransitionError::CutoffMismatch {
                anchor: state.known_at(),
                batch: self.cutoff,
            });
        }
        if self.initial_revenue.currency() != state.currency() {
            return Err(NeuralTransitionError::CurrencyMismatch {
                expected: self.initial_revenue.currency(),
                actual: state.currency(),
            });
        }
        Ok(())
    }

    fn validate_history(
        &self,
        current_state: &FirmFundamentalState,
        history: &[AdmissiblePeriodTransition],
    ) -> Result<(), NeuralTransitionError> {
        if history.is_empty() {
            if let Some(expected_opening) = &self.opening_state
                && current_state != expected_opening
            {
                return Err(NeuralTransitionError::OpeningStateMismatch);
            }
            return Ok(());
        }
        let currency = self.initial_revenue.currency();
        for pair in history.windows(2) {
            if pair[0].ending() != pair[1].beginning() {
                return Err(NeuralTransitionError::IncoherentHistory);
            }
        }
        for transition in history {
            let beg = transition.beginning();
            let end = transition.ending();
            let period = transition.period();
            if beg.firm() != &self.firm
                || beg.currency() != currency
                || beg.known_at() != self.cutoff
                || end.firm() != &self.firm
                || end.currency() != currency
                || end.known_at() != self.cutoff
            {
                return Err(NeuralTransitionError::IncoherentHistory);
            }
            let hist_days = period.end().days_since(period.start()) + 1;
            if !(MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS).contains(&hist_days) {
                return Err(NeuralTransitionError::IncoherentHistory);
            }
            if beg.as_of().next_day() != Some(period.start()) {
                return Err(NeuralTransitionError::IncoherentHistory);
            }
        }
        if let Some(expected_opening) = &self.opening_state
            && history[0].beginning() != expected_opening
        {
            return Err(NeuralTransitionError::OpeningStateMismatch);
        }
        if let Some(last) = history.last()
            && last.ending() != current_state
        {
            return Err(NeuralTransitionError::IncoherentHistory);
        }
        Ok(())
    }
}

fn validate_annual_contiguous_period(
    previous_end: CivilDate,
    period: FiscalPeriod,
) -> Result<(), NeuralTransitionError> {
    let period_days = period.end().days_since(period.start()) + 1;
    if !(MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS).contains(&period_days) {
        return Err(NeuralTransitionError::NonAnnualPeriod { period_days });
    }
    let expected_start =
        previous_end
            .next_day()
            .ok_or(NeuralTransitionError::NonContiguousPeriod {
                expected_start: previous_end,
                actual_start: period.start(),
            })?;
    if period.start() != expected_start {
        return Err(NeuralTransitionError::NonContiguousPeriod {
            expected_start,
            actual_start: period.start(),
        });
    }
    Ok(())
}

impl<B: Backend> FundamentalTransitionModel for BurnTransitionModel<'_, B> {
    type Error = NeuralTransitionError;

    fn validate_rollout(
        &self,
        cutoff: KnowledgeTime,
        initial_state: &FirmFundamentalState,
    ) -> Result<(), Self::Error> {
        self.validate_state_identity(cutoff, initial_state)?;
        if let Some(expected_opening) = &self.opening_state
            && initial_state != expected_opening
        {
            return Err(NeuralTransitionError::OpeningStateMismatch);
        }
        Ok(())
    }

    fn propose_period<S: DeterministicUnitSampler>(
        &self,
        current_state: &FirmFundamentalState,
        history: &[AdmissiblePeriodTransition],
        period: FiscalPeriod,
        sampler: &mut S,
    ) -> Result<PeriodFlowProposal, Self::Error> {
        self.validate_state_identity(self.cutoff, current_state)?;
        self.validate_history(current_state, history)?;
        validate_annual_contiguous_period(current_state.as_of(), period)?;

        let state_feats = extract_state_features(
            current_state,
            history,
            self.initial_revenue,
            self.initial_operating_margin,
        )?;
        let normal_vals = sample_standard_normals(FREE_DRIVER_COUNT, sampler)?;

        let device = self.latent_z.device();
        let expected_dtype = self.decoder.latent_proj.weight.dtype();
        let state_tensor = Tensor::<B, 2>::from_data(
            TensorData::new(state_feats.to_vec(), [1, STATE_FEATURE_DIM]),
            (&device, expected_dtype),
        );
        let normal_tensor = Tensor::<B, 2>::from_data(
            TensorData::new(normal_vals, [1, FREE_DRIVER_COUNT]),
            (&device, expected_dtype),
        );

        let dist = self
            .decoder
            .predict_distribution(self.latent_z.clone(), state_tensor)?;
        let driver_tensor = dist.sample_drivers(normal_tensor, self.temperature)?;
        let driver_vec = read_tensor_f64(&driver_tensor)?;
        if driver_vec.len() != FREE_DRIVER_COUNT {
            return Err(NeuralTransitionError::BackendExecution);
        }

        let bounds = self.decoder.driver_bounds().as_array();
        let mut drivers = [Decimal::ZERO; FREE_DRIVER_COUNT];
        for (idx, (&raw, &(lo, hi))) in driver_vec.iter().zip(bounds.iter()).enumerate() {
            drivers[idx] = bounded_f64_to_decimal(raw, lo, hi)?;
        }

        let prev_rev = history
            .last()
            .map_or(self.initial_revenue.amount(), |last| {
                last.proposal().revenue.amount()
            });
        Ok(drivers_to_flow_proposal(current_state, prev_rev, &drivers)?)
    }
}

pub(crate) fn read_tensor_f64<B: Backend, const D: usize>(
    tensor: &Tensor<B, D>,
) -> Result<Vec<f64>, NeuralTransitionError> {
    let data = tensor
        .clone()
        .try_into_data()
        .map_err(|_| NeuralTransitionError::BackendExecution)?;
    data.convert::<f64>()
        .into_vec::<f64>()
        .map_err(|_| NeuralTransitionError::BackendExecution)
}

fn ensure_finite_tensor<B: Backend, const D: usize>(
    tensor: &Tensor<B, D>,
    non_finite_error: NeuralTransitionError,
) -> Result<(), NeuralTransitionError> {
    let vals = read_tensor_f64(tensor)?;
    if vals.iter().all(|v| v.is_finite()) {
        Ok(())
    } else {
        Err(non_finite_error)
    }
}

/// Deterministic Box-Muller transform mapping `[0.0, 1.0)` unit draws into
/// finite standard-normal variates via pinned `libm` elementary functions.
fn sample_standard_normals<S: DeterministicUnitSampler>(
    count: usize,
    sampler: &mut S,
) -> Result<Vec<f32>, NeuralTransitionError> {
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let u1 = sampler.next_unit();
        let u2 = sampler.next_unit();
        if !(0.0..1.0).contains(&u1) || !(0.0..1.0).contains(&u2) {
            return Err(NeuralTransitionError::InvalidSamplerDraw);
        }
        let radius = libm::sqrt(-2.0_f64 * libm::log(u1.max(1e-12_f64)));
        let angle = core::f64::consts::TAU * u2;
        #[allow(clippy::cast_possible_truncation)]
        let z0 = (radius * libm::cos(angle)) as f32;
        #[allow(clippy::cast_possible_truncation)]
        let z1 = (radius * libm::sin(angle)) as f32;
        if !z0.is_finite() || !z1.is_finite() {
            return Err(NeuralTransitionError::InvalidSamplerDraw);
        }
        out.push(z0);
        if out.len() < count {
            out.push(z1);
        }
    }
    Ok(out)
}

fn bounded_f64_to_decimal(value: f64, lo: f32, hi: f32) -> Result<Decimal, NeuralTransitionError> {
    if !value.is_finite() {
        return Err(NeuralTransitionError::NonFiniteDriverOutput);
    }
    let (lo_q, hi_q) = inward_quantized_bounds(lo, hi);
    let clamped = value.clamp(f64::from(lo), f64::from(hi));
    #[allow(clippy::cast_possible_truncation)]
    let quantized = (clamped * DRIVER_DECIMAL_MULT).round() as i64;
    Ok(Decimal::new(
        quantized.clamp(lo_q, hi_q),
        DRIVER_DECIMAL_SCALE,
    ))
}

pub(crate) fn decimal_to_f64(value: Decimal) -> f64 {
    let mantissa = value.mantissa();
    #[allow(clippy::cast_precision_loss)]
    let base = mantissa as f64;
    base * libm::pow(10.0_f64, -f64::from(value.scale()))
}

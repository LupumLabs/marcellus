use helena::{Error, Result};
use serde::{Deserialize, Serialize};

/// Lower bound on `latent_spread.covariance_weight`, preventing subnormal `f32`
/// underflow in covariance loss and gradient scaling.
const MIN_COVARIANCE_WEIGHT: f32 = 1.0e-6;
/// Upper bound on `latent_spread.covariance_weight`, bounding the off-diagonal
/// covariance penalty's scaling coefficient cleanly inside `f32` range.
const MAX_COVARIANCE_WEIGHT: f32 = 1.0e6;
/// Upper bound on `latent_dim` when off-diagonal covariance regularization is enabled,
/// matching the largest width feasible at the minimum two observations under the
/// directed iteration budget (`2 * 2048 * 2047 * 2 = 16_769_024 <= 16_777_216`).
const MAX_COVARIANCE_LATENT_DIM: usize = 2048;
/// Upper bound on host workspace bytes allocated during covariance scoring.
/// Live host buffers stay within `24 * D * N` (covering `raw: f32` + `rows: f64` during
/// unpack, or `finite_grad` + optional `overflow_grad` + CPU `delta`/surrogate `f32`
/// tensors after dropping `rows`) plus `<= 1024 * D` bytes for per-axis expansions.
const MAX_COVARIANCE_WORKSPACE_BYTES: usize = 64 * 1024 * 1024;
const COVARIANCE_BYTES_PER_ELEMENT: usize = 24;
const COVARIANCE_BYTES_PER_AXIS: usize = 1024;
/// Upper bound on directed pair-observation iterations `2 * D * (D - 1) * N` across
/// the covariance and gradient passes per scoring step.
const MAX_COVARIANCE_PAIR_OBSERVATIONS: usize = 16_777_216;

/// Training policy that keeps posterior means from collapsing to too few latent axes.
///
/// The active-rank diagnostic measures covariance of posterior means, so this policy
/// regularizes that same signal: each latent coordinate should expose at least `min_std`
/// standard deviation over the training observation window, and an optional
/// `covariance_weight` adds a VICReg-style off-diagonal covariance penalty so high-variance
/// coordinates cannot collapse onto a single collinear direction. Omit the policy to keep
/// the plain beta-VAE objective.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "VaeLatentSpreadRepr", into = "VaeLatentSpreadRepr")]
pub struct VaeLatentSpread {
    min_std: f64,
    weight: f64,
    covariance_weight: Option<f32>,
}

impl VaeLatentSpread {
    /// Build a latent-spread policy.
    ///
    /// Both values are strictly positive and finite. A zero-weight or zero-floor policy is
    /// the disabled state, represented as `None` at the surrounding config boundary.
    pub fn new(min_std: f64, weight: f64) -> Result<Self> {
        if !min_std.is_finite() || min_std <= 0.0 {
            return Err(Error::validation(format!(
                "latent_spread.min_std must be finite and positive, got {min_std}"
            )));
        }
        if !weight.is_finite() || weight <= 0.0 {
            return Err(Error::validation(format!(
                "latent_spread.weight must be finite and positive, got {weight}"
            )));
        }
        Ok(Self {
            min_std,
            weight,
            covariance_weight: None,
        })
    }

    /// Attach a strictly positive, finite VICReg off-diagonal covariance penalty weight.
    ///
    /// Must lie in `[1e-6, 1e6]`, keeping both loss and gradient scaling well inside
    /// normal `f32` range and guaranteeing bit-identical JSON round-trips across
    /// standalone and embedded checkpoint sidecars. Omit (leave `None`) to keep
    /// marginal-only spread regularization.
    pub fn with_covariance_weight(mut self, covariance_weight: f32) -> Result<Self> {
        if !covariance_weight.is_finite()
            || !(MIN_COVARIANCE_WEIGHT..=MAX_COVARIANCE_WEIGHT).contains(&covariance_weight)
        {
            return Err(Error::validation(format!(
                "latent_spread.covariance_weight must be finite and in {MIN_COVARIANCE_WEIGHT}..={MAX_COVARIANCE_WEIGHT}, got {covariance_weight}"
            )));
        }
        self.covariance_weight = Some(covariance_weight);
        Ok(self)
    }

    /// Minimum posterior-mean standard deviation per latent coordinate.
    pub const fn min_std(self) -> f64 {
        self.min_std
    }

    /// Penalty weight applied to squared deficits below [`min_std`](Self::min_std).
    pub const fn weight(self) -> f64 {
        self.weight
    }

    /// Optional penalty weight applied to squared off-diagonal posterior-mean covariances.
    pub const fn covariance_weight(self) -> Option<f32> {
        self.covariance_weight
    }

    /// Validate that `latent_dim` fits within the covariance computational width limit
    /// when off-diagonal covariance regularization is enabled.
    pub fn validate_latent_dim(self, latent_dim: usize) -> Result<()> {
        if self.covariance_weight.is_some() && latent_dim > MAX_COVARIANCE_LATENT_DIM {
            return Err(Error::validation(format!(
                "latent_spread covariance latent_dim {latent_dim} exceeds the maximum \
                 workspace budget width of {MAX_COVARIANCE_LATENT_DIM}"
            )));
        }
        Ok(())
    }

    /// Validate observation count, width, host workspace, and pairwise compute budgets
    /// before reading posterior tensors back or allocating covariance buffers.
    pub fn validate_covariance_workload(
        self,
        latent_dim: usize,
        observations: usize,
    ) -> Result<()> {
        self.validate_latent_dim(latent_dim)?;
        if self.covariance_weight.is_none() {
            return Ok(());
        }
        if observations < 2 {
            return Err(Error::validation(format!(
                "latent_spread covariance requires at least 2 latent observations, got {observations}"
            )));
        }
        if latent_dim < 2 {
            return Ok(());
        }
        let workspace_bytes = latent_dim
            .checked_mul(observations)
            .and_then(|elems| elems.checked_mul(COVARIANCE_BYTES_PER_ELEMENT))
            .and_then(|elem_bytes| {
                latent_dim
                    .checked_mul(COVARIANCE_BYTES_PER_AXIS)
                    .and_then(|axis_bytes| elem_bytes.checked_add(axis_bytes))
            });
        if workspace_bytes.is_none_or(|bytes| bytes > MAX_COVARIANCE_WORKSPACE_BYTES) {
            return Err(Error::validation(format!(
                "latent_spread covariance host workspace for {latent_dim}x{observations} \
                 observations exceeds the {MAX_COVARIANCE_WORKSPACE_BYTES}-byte workspace budget"
            )));
        }
        let training_iterations = latent_dim
            .checked_mul(latent_dim - 1)
            .and_then(|directed_pairs| directed_pairs.checked_mul(2))
            .and_then(|passes| passes.checked_mul(observations));
        if training_iterations.is_none_or(|work| work > MAX_COVARIANCE_PAIR_OBSERVATIONS) {
            return Err(Error::validation(format!(
                "latent_spread covariance pairwise work for {latent_dim}x{observations} \
                 observations exceeds the {MAX_COVARIANCE_PAIR_OBSERVATIONS} workspace budget"
            )));
        }
        Ok(())
    }
}

fn deserialize_present_f32<'de, D>(deserializer: D) -> std::result::Result<Option<f32>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    let value = f64::deserialize(deserializer)?;
    if !value.is_finite()
        || !(f64::from(MIN_COVARIANCE_WEIGHT)..=f64::from(MAX_COVARIANCE_WEIGHT)).contains(&value)
    {
        return Err(serde::de::Error::custom(format!(
            "latent_spread.covariance_weight must be finite and in {MIN_COVARIANCE_WEIGHT}..={MAX_COVARIANCE_WEIGHT}, got {value}"
        )));
    }
    Ok(Some(value as f32))
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct VaeLatentSpreadRepr {
    min_std: f64,
    weight: f64,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "deserialize_present_f32"
    )]
    covariance_weight: Option<f32>,
}

impl TryFrom<VaeLatentSpreadRepr> for VaeLatentSpread {
    type Error = Error;

    fn try_from(repr: VaeLatentSpreadRepr) -> Result<Self> {
        let policy = Self::new(repr.min_std, repr.weight)?;
        match repr.covariance_weight {
            Some(covariance_weight) => policy.with_covariance_weight(covariance_weight),
            None => Ok(policy),
        }
    }
}

impl From<VaeLatentSpread> for VaeLatentSpreadRepr {
    fn from(policy: VaeLatentSpread) -> Self {
        Self {
            min_std: policy.min_std,
            weight: policy.weight,
            covariance_weight: policy.covariance_weight,
        }
    }
}

/// Free-bits KL floor: the per-dimension KL the objective leaves unpenalized.
///
/// Posterior collapse drives the β·KL term to squeeze most latent coordinates onto the
/// prior, leaving only a few active (the active-rank collapse a control surface cannot
/// afford). Free bits reserve `nats_per_dim` of KL per coordinate before the penalty
/// applies: the objective floors each coordinate's KL at this value, so a coordinate
/// already below the floor feels no gradient pressure to collapse further and stays free
/// to carry information. Omit the policy to keep the plain β-VAE KL.
///
/// The floor is in nats, matching the natural-log KL from `Posterior::kl_divergence`.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "VaeFreeBitsRepr", into = "VaeFreeBitsRepr")]
pub struct VaeFreeBits {
    nats_per_dim: f64,
}

impl VaeFreeBits {
    /// Build a free-bits policy from the per-dimension KL floor in nats.
    ///
    /// `nats_per_dim` is strictly positive and finite. A zero floor is the disabled state,
    /// represented as `None` at the surrounding config boundary; the objective then leaves
    /// the KL untouched rather than clamping a KL that is only nominally non-negative, so a
    /// disabled policy stays bit-identical to the plain β-VAE objective.
    pub fn new(nats_per_dim: f64) -> Result<Self> {
        if !nats_per_dim.is_finite() || nats_per_dim <= 0.0 {
            return Err(Error::validation(format!(
                "free_bits.nats_per_dim must be finite and positive, got {nats_per_dim}"
            )));
        }
        Ok(Self { nats_per_dim })
    }

    /// The per-dimension KL floor in nats.
    pub const fn nats_per_dim(self) -> f64 {
        self.nats_per_dim
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct VaeFreeBitsRepr {
    nats_per_dim: f64,
}

impl TryFrom<VaeFreeBitsRepr> for VaeFreeBits {
    type Error = Error;

    fn try_from(repr: VaeFreeBitsRepr) -> Result<Self> {
        Self::new(repr.nats_per_dim)
    }
}

impl From<VaeFreeBits> for VaeFreeBitsRepr {
    fn from(policy: VaeFreeBits) -> Self {
        Self {
            nats_per_dim: policy.nats_per_dim,
        }
    }
}

/// Lower safety bound on posterior `logvar` clamping (`exp(-30) ~ 9.4e-14 > f32::MIN_POSITIVE`).
pub const MIN_LOGVAR_CLAMP_BOUND: f32 = -30.0;
/// Upper safety bound on posterior `logvar` clamping (`exp(20) ~ 4.85e8`, finite in `f32`).
pub const MAX_LOGVAR_CLAMP_BOUND: f32 = 20.0;

/// Optional training-time clamp applied to encoder `posterior.logvar` before
/// reparameterization and KL evaluation, preventing posterior-variance underflow
/// or `exp(logvar)` overflow under small `beta`.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "VaeLogvarClampRepr", into = "VaeLogvarClampRepr")]
pub struct VaeLogvarClamp {
    min: f32,
    max: f32,
}

impl VaeLogvarClamp {
    /// Build a validated `[min, max]` log-variance clamp.
    pub fn new(min: f32, max: f32) -> Result<Self> {
        let range = MIN_LOGVAR_CLAMP_BOUND..=MAX_LOGVAR_CLAMP_BOUND;
        if !min.is_finite() || !range.contains(&min) {
            return Err(Error::validation(format!(
                "VAE logvar_clamp.min must be finite and in {MIN_LOGVAR_CLAMP_BOUND}..={MAX_LOGVAR_CLAMP_BOUND}, got {min}"
            )));
        }
        if !max.is_finite() || !range.contains(&max) {
            return Err(Error::validation(format!(
                "VAE logvar_clamp.max must be finite and in {MIN_LOGVAR_CLAMP_BOUND}..={MAX_LOGVAR_CLAMP_BOUND}, got {max}"
            )));
        }
        if min >= max {
            return Err(Error::validation(format!(
                "VAE logvar_clamp.min {min} must be strictly less than logvar_clamp.max {max}"
            )));
        }
        Ok(Self { min, max })
    }

    /// Lower bound applied to `posterior.logvar`.
    pub const fn min(self) -> f32 {
        self.min
    }

    /// Upper bound applied to `posterior.logvar`.
    pub const fn max(self) -> f32 {
        self.max
    }
}

/// Deserialize a present `logvar_clamp` field as `Some(VaeLogvarClamp)`, failing closed
/// on explicit `null` (such as TOML `nan` converted via JSON) while still allowing field
/// omission via `#[serde(default)]`.
pub fn deserialize_present_logvar_clamp<'de, D>(
    deserializer: D,
) -> std::result::Result<Option<VaeLogvarClamp>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    VaeLogvarClamp::deserialize(deserializer).map(Some)
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct VaeLogvarClampRepr {
    min: f64,
    max: f64,
}

impl TryFrom<VaeLogvarClampRepr> for VaeLogvarClamp {
    type Error = Error;

    fn try_from(repr: VaeLogvarClampRepr) -> Result<Self> {
        let range = f64::from(MIN_LOGVAR_CLAMP_BOUND)..=f64::from(MAX_LOGVAR_CLAMP_BOUND);
        if !repr.min.is_finite() || !range.contains(&repr.min) {
            return Err(Error::validation(format!(
                "VAE logvar_clamp.min must be finite and in {MIN_LOGVAR_CLAMP_BOUND}..={MAX_LOGVAR_CLAMP_BOUND}, got {}",
                repr.min
            )));
        }
        if !repr.max.is_finite() || !range.contains(&repr.max) {
            return Err(Error::validation(format!(
                "VAE logvar_clamp.max must be finite and in {MIN_LOGVAR_CLAMP_BOUND}..={MAX_LOGVAR_CLAMP_BOUND}, got {}",
                repr.max
            )));
        }
        Self::new(repr.min as f32, repr.max as f32)
    }
}

impl From<VaeLogvarClamp> for VaeLogvarClampRepr {
    fn from(clamp: VaeLogvarClamp) -> Self {
        Self {
            min: f64::from(clamp.min),
            max: f64::from(clamp.max),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn latent_spread_validates_and_omits_disabled_covariance_weight() {
        let plain = VaeLatentSpread::new(0.05, 0.25).unwrap();
        assert_eq!(plain.covariance_weight(), None);
        let plain_json = serde_json::to_value(plain).unwrap();
        assert_eq!(
            plain_json,
            serde_json::json!({ "min_std": 0.05, "weight": 0.25 })
        );
        assert_eq!(
            serde_json::from_value::<VaeLatentSpread>(plain_json).unwrap(),
            plain
        );

        let with_cov = plain.with_covariance_weight(1.5).unwrap();
        assert_eq!(with_cov.covariance_weight(), Some(1.5));
        let cov_json = serde_json::to_value(with_cov).unwrap();
        assert_eq!(
            cov_json,
            serde_json::json!({ "min_std": 0.05, "weight": 0.25, "covariance_weight": 1.5 })
        );
        assert_eq!(
            serde_json::from_value::<VaeLatentSpread>(cov_json).unwrap(),
            with_cov
        );

        // Every valid f32 covariance_weight round-trips bit-identically through serialized
        // JSON bytes without needing workspace-wide serde_json/float_roundtrip.
        for precise_weight in [
            MIN_COVARIANCE_WEIGHT,
            MIN_COVARIANCE_WEIGHT.next_up(),
            1.0_f32.next_down(),
            1.0_f32.next_up(),
            MAX_COVARIANCE_WEIGHT.next_down(),
            MAX_COVARIANCE_WEIGHT,
        ] {
            let precise = plain.with_covariance_weight(precise_weight).unwrap();
            let bytes = serde_json::to_vec(&precise).unwrap();
            let reloaded: VaeLatentSpread = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(reloaded, precise);
            assert_eq!(
                reloaded.covariance_weight().unwrap().to_bits(),
                precise_weight.to_bits()
            );
        }

        // Positional JSON sequences validate and preserve the exact same f32 bounds.
        let seq_ok: VaeLatentSpread = serde_json::from_slice(b"[0.05,0.25,0.99999994]").unwrap();
        assert_eq!(
            seq_ok.covariance_weight().unwrap().to_bits(),
            1.0_f32.next_down().to_bits()
        );
        for bad_json in [
            r#"{"min_std":0.05,"weight":0.25,"covariance_weight":9.999999e-7}"#,
            r#"{"min_std":0.05,"weight":0.25,"covariance_weight":1000000.0625}"#,
            r#"[0.05,0.25,9.999999e-7]"#,
            r#"[0.05,0.25,1000000.0625]"#,
        ] {
            assert!(
                serde_json::from_str::<VaeLatentSpread>(bad_json).is_err(),
                "out-of-range JSON {bad_json} must be rejected"
            );
        }

        for bad in [
            0.0_f32,
            -0.5,
            1.0e-7,
            MIN_COVARIANCE_WEIGHT.next_down(),
            f32::MIN_POSITIVE,
            f32::NAN,
            f32::INFINITY,
            MAX_COVARIANCE_WEIGHT.next_up(),
            1.0e7,
            f32::MAX,
        ] {
            let err = plain.with_covariance_weight(bad).unwrap_err();
            assert!(
                err.to_string().contains("latent_spread.covariance_weight"),
                "unexpected error for {bad}: {err}"
            );
        }

        // Explicit null (e.g. TOML nan/inf converted through JSON) must fail closed
        // instead of silently disabling the requested penalty.
        let explicit_null =
            serde_json::json!({ "min_std": 0.05, "weight": 0.25, "covariance_weight": null });
        assert!(serde_json::from_value::<VaeLatentSpread>(explicit_null).is_err());

        // Covariance workspace and compute budgets bound both width and observations.
        assert!(with_cov.validate_latent_dim(2048).is_ok());
        assert!(with_cov.validate_latent_dim(2049).is_err());
        assert!(plain.validate_latent_dim(2049).is_ok());
        assert!(with_cov.validate_covariance_workload(16, 128).is_ok());
        assert!(with_cov.validate_covariance_workload(16, 1).is_err());
        assert!(with_cov.validate_covariance_workload(1, 1).is_err());
        assert!(with_cov.validate_covariance_workload(16, 0).is_err());
        assert!(plain.validate_covariance_workload(16, 1).is_ok());
        assert!(with_cov.validate_covariance_workload(8, 131_072).is_ok());
        assert!(with_cov.validate_covariance_workload(512, 32).is_ok());
        assert!(with_cov.validate_covariance_workload(512, 33).is_err());
        assert!(with_cov.validate_covariance_workload(512, 128).is_err());
        assert!(with_cov.validate_covariance_workload(4096, 8192).is_err());
        assert!(with_cov.validate_covariance_workload(2, 3_000_000).is_err());
        assert!(plain.validate_covariance_workload(4096, 8192).is_ok());
    }

    #[test]
    fn free_bits_requires_finite_positive_nats() {
        assert_eq!(VaeFreeBits::new(0.1).unwrap().nats_per_dim(), 0.1);
        // The disabled state is `None` at the config boundary, never a zero floor.
        assert!(VaeFreeBits::new(0.0).is_err());
        assert!(VaeFreeBits::new(-0.5).is_err());
        assert!(VaeFreeBits::new(f64::NAN).is_err());
        assert!(VaeFreeBits::new(f64::INFINITY).is_err());
    }
}

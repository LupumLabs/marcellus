//! Untrusted witness synthesis for `DualArc` lower bounds and `PrimalPath` upper bounds.
//!
//! Nothing in this module is trusted:
//! - [`certify_raw_dual`] and [`certify_raw_primal`] synthesize candidates and
//!   submit them to [`crate::checker::verify_dual_arc`] or
//!   [`crate::checker::verify_primal_path`], returning certified bounds only after
//!   exact `navier_arith::unit_sign` replay succeeds.
//! - [`synthesize_dual_certificate`], [`synthesize_primal_witness`],
//!   [`synthesize_sign_evidence`], [`chebyshev_fit_unit`], [`quantize_f64`], and
//!   [`lift_piece_envelope`] construct unverified candidates that callers must
//!   submit to the trusted checkers before relying on them.

use core::f64::consts::PI;

use navier_arith::unit_sign::{
    DyadicLeaf, LeafProposalFailure, UNIT_SIGN_MAX_DEGREE, UNIT_SIGN_MAX_DEPTH,
    UNIT_SIGN_MAX_LEAVES, propose_leaves,
};
use navier_core::{Verdict, WorkBudget, WorkUsage};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use thiserror::Error;

use crate::checker::{
    ActionError, CertifiedBracket, CertifiedLowerBound, CertifiedUpperBound, DualArcCertificate,
    DualArcPiece, DualArcRefusal, PrimalPathWitness, PrimalPiece, PrimalRefusal, SignEvidence,
    verify_dual_arc, verify_primal_path,
};
use crate::model::{ModelError, SlabModel, convex_hull_halfspaces};
use crate::poly::{
    ClearDenomError, PolyPair, RatPoly, cmp_canonical_rational, eq_canonical_rational, rat128,
    validate_rational,
};

/// Maximum polynomial degree accepted by untrusted Chebyshev synthesis helpers.
pub const MAX_PRODUCER_DEGREE: usize = UNIT_SIGN_MAX_DEGREE;

/// Untrusted producer errors.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ProducerError {
    #[error("invalid slab model: {0}")]
    Model(#[from] ModelError),
    #[error("invalid producer input: {0}")]
    InvalidInput(&'static str),
    #[error("nonfinite or out-of-range float during untrusted quantization")]
    NonFiniteFloat,
    #[error("polynomial could not be cleared to i128 coefficients: {0:?}")]
    ClearDenom(ClearDenomError),
    #[error("polynomial has an odd-order zero or negative value on [0, 1]")]
    NotNonnegative,
    #[error("polynomial is not strictly positive on [0, 1]")]
    NotStrictlyPositive,
    #[error("unit_sign leaf bisection failed: {0:?}")]
    LeafProposal(LeafProposalFailure),
    #[error("dual certificate rejected by trusted checker: {refusal}")]
    DualRejected {
        #[source]
        refusal: DualArcRefusal,
        usage: WorkUsage,
    },
    #[error("primal witness rejected by trusted checker: {refusal}")]
    PrimalRejected {
        #[source]
        refusal: PrimalRefusal,
        usage: WorkUsage,
    },
    #[error("bracket assembly failed: {error}")]
    Bracket {
        #[source]
        error: ActionError,
        usage: WorkUsage,
    },
    #[error("subsequent stage failed after replay work was spent: {source}")]
    AfterReplay {
        usage: WorkUsage,
        #[source]
        source: Box<ProducerError>,
    },
}

impl ProducerError {
    /// Cumulative trusted-checker replay usage spent before this error was returned.
    ///
    /// Callers integrating with [`navier_core::Owner`] should debit this usage
    /// even on refusal so retries cannot reuse spent replay allowance.
    pub fn replay_usage(&self) -> WorkUsage {
        match self {
            Self::DualRejected { usage, .. }
            | Self::PrimalRejected { usage, .. }
            | Self::Bracket { usage, .. }
            | Self::AfterReplay { usage, .. } => *usage,
            _ => WorkUsage::ZERO,
        }
    }

    /// Adds prior replay usage (for example from a completed lower replay before
    /// a subsequent upper synthesis, upper replay, or bracket check failed),
    /// preserving cumulative usage across every error variant.
    pub fn with_prior_usage(self, prior: WorkUsage) -> Self {
        if prior == WorkUsage::ZERO {
            return self;
        }
        let add = |u: WorkUsage| WorkUsage {
            read_words: prior.read_words.saturating_add(u.read_words),
            rounds: prior.rounds.saturating_add(u.rounds),
            actions: prior.actions.saturating_add(u.actions),
        };
        match self {
            Self::DualRejected { refusal, usage } => Self::DualRejected {
                refusal,
                usage: add(usage),
            },
            Self::PrimalRejected { refusal, usage } => Self::PrimalRejected {
                refusal,
                usage: add(usage),
            },
            Self::Bracket { error, usage } => Self::Bracket {
                error,
                usage: add(usage),
            },
            Self::AfterReplay { usage, source } => Self::AfterReplay {
                usage: add(usage),
                source,
            },
            other => Self::AfterReplay {
                usage: prior,
                source: Box::new(other),
            },
        }
    }
}

impl From<ActionError> for ProducerError {
    fn from(error: ActionError) -> Self {
        Self::Bracket {
            error,
            usage: WorkUsage::ZERO,
        }
    }
}

/// Raw dual piece before unit-sign leaf certificates are synthesized.
#[derive(Clone, Debug)]
pub struct RawDualPiece {
    pub stop: BigRational,
    pub costate: PolyPair,
    pub tests: Vec<PolyPair>,
    pub envelope: RatPoly,
}

/// Raw primal piece before unit-sign leaf certificates are synthesized.
#[derive(Clone, Debug)]
pub struct RawPrimalPiece {
    pub stop: BigRational,
    pub path: PolyPair,
    pub term_upper: Vec<RatPoly>,
}

/// Divides an ascending `BigInt` polynomial by `(1 - u)` exactly when `p(1) == 0`.
///
/// Uses synthetic division in arbitrary precision so intermediate quotients
/// that temporarily exceed `i128` do not block extracting higher-order `(1 - u)`
/// endpoint factors whose final residual fits in `i128`.
fn div_by_one_minus_u_bigint(coeffs: &[BigInt]) -> Option<Vec<BigInt>> {
    if coeffs.len() < 2 {
        return None;
    }
    let mut q = Vec::with_capacity(coeffs.len() - 1);
    let mut acc = BigInt::zero();
    for c in &coeffs[..coeffs.len() - 1] {
        acc += c;
        q.push(acc.clone());
    }
    if (acc + coeffs.last().unwrap()).is_zero() {
        Some(q)
    } else {
        None
    }
}

/// Synthesizes a [`SignEvidence::Subdivision`] certificate for `poly >= 0`
/// (or `poly > 0` when `strict_positive` is true) on `[0, 1]`.
///
/// For nonnegativity, this helper extracts endpoint factors `u^alpha (1 - u)^beta`
/// automatically. Valid polynomials with interior even-multiplicity zeros (such as
/// `(2u - 1)^2` or `(2u^2 - 1)^2`) are not synthesized automatically; callers can
/// submit either a factored [`SignEvidence::Subdivision`] certificate (with an
/// explicit `root`) or a [`SignEvidence::Weighted`] certificate directly to the
/// checker.
pub fn synthesize_sign_evidence(
    poly: &RatPoly,
    strict_positive: bool,
) -> Result<SignEvidence, ProducerError> {
    poly.validate_input(UNIT_SIGN_MAX_DEGREE)
        .map_err(|e| match e {
            crate::poly::PolyInputError::DegreeCap { degree, max_degree } => {
                ProducerError::ClearDenom(ClearDenomError::DegreeCap { degree, max_degree })
            }
            crate::poly::PolyInputError::InvalidRational { coeff_index, error } => {
                ProducerError::ClearDenom(ClearDenomError::InvalidRational { coeff_index, error })
            }
        })?;
    if poly.is_zero() {
        if strict_positive {
            return Err(ProducerError::NotStrictlyPositive);
        }
        return Ok(SignEvidence::zero_nonnegative());
    }
    let mut coeffs = poly
        .to_primitive_i128(UNIT_SIGN_MAX_DEGREE)
        .map_err(ProducerError::ClearDenom)?;
    let mut left_order = 0usize;
    let mut right_order = 0usize;

    if !strict_positive {
        // Factor out u^alpha.
        let zeros = coeffs.iter().take_while(|&&c| c == 0).count();
        if zeros > 0 {
            left_order = zeros;
            coeffs.drain(0..zeros);
        }
        // Factor out all (1 - u)^beta in BigInt, then narrow the final residual
        // back to i128 so intermediate quotients that exceed i128 do not stop
        // extraction when the final positive factor fits.
        let mut big_coeffs: Vec<BigInt> = coeffs.iter().copied().map(BigInt::from).collect();
        while let Some(q) = div_by_one_minus_u_bigint(&big_coeffs) {
            right_order += 1;
            big_coeffs = q;
        }
        if right_order > 0 {
            let mut narrowed = Vec::with_capacity(big_coeffs.len());
            for (idx, c) in big_coeffs.into_iter().enumerate() {
                let v =
                    c.to_i128()
                        .ok_or(ProducerError::ClearDenom(ClearDenomError::WidthCap {
                            coeff_index: idx,
                        }))?;
                narrowed.push(v);
            }
            coeffs = narrowed;
        }
    }

    let mut scratch = vec![DyadicLeaf { depth: 0, index: 0 }; UNIT_SIGN_MAX_LEAVES];
    let count = propose_leaves(&coeffs, UNIT_SIGN_MAX_DEPTH, &mut scratch)
        .map_err(ProducerError::LeafProposal)?;

    Ok(SignEvidence::Subdivision {
        scale: 1,
        left_order,
        right_order,
        root: vec![1],
        factor: coeffs,
        leaves: scratch[..count].to_vec(),
    })
}

fn validate_stop_schedule<'a>(
    model: &SlabModel,
    cut: usize,
    stops: impl ExactSizeIterator<Item = &'a BigRational>,
) -> Result<Vec<BigRational>, ProducerError> {
    let n = stops.len();
    if cut == 0 || cut >= n {
        return Err(ProducerError::InvalidInput(
            "cut must satisfy 0 < cut < pieces.len()",
        ));
    }
    let mut times = Vec::with_capacity(n + 1);
    times.push(BigRational::zero());
    for stop in stops {
        validate_rational(stop)
            .map_err(|_| ProducerError::InvalidInput("non-canonical piece stop time"))?;
        if !cmp_canonical_rational(stop, times.last().expect("times non-empty")).is_gt() {
            return Err(ProducerError::InvalidInput(
                "piece stop times must be strictly increasing",
            ));
        }
        times.push(stop.clone());
    }
    if !eq_canonical_rational(&times[cut], &model.contact) {
        return Err(ProducerError::InvalidInput(
            "piece stop at cut must equal model.contact",
        ));
    }
    if !eq_canonical_rational(&times[n], &model.horizon) {
        return Err(ProducerError::InvalidInput(
            "final piece stop must equal model.horizon",
        ));
    }
    Ok(times)
}

/// Synthesizes all sign certificates for `raw_pieces` into an unverified
/// [`DualArcCertificate`] without running checker replay.
pub fn synthesize_dual_certificate(
    model: &SlabModel,
    cut: usize,
    raw_pieces: Vec<RawDualPiece>,
) -> Result<DualArcCertificate, ProducerError> {
    model.validate()?;
    let times = validate_stop_schedule(model, cut, raw_pieces.iter().map(|p| &p.stop))?;
    let two = BigRational::from_integer(2.into());
    for p in &raw_pieces {
        if p.tests.len() != model.terms.len() {
            return Err(ProducerError::InvalidInput(
                "piece tests count must match model.terms.len()",
            ));
        }
        for coord in &p.costate {
            coord.validate_input(MAX_PRODUCER_DEGREE).map_err(|_| {
                ProducerError::InvalidInput("non-canonical or over-degree costate polynomial")
            })?;
        }
        p.envelope
            .validate_input(MAX_PRODUCER_DEGREE)
            .map_err(|_| {
                ProducerError::InvalidInput("non-canonical or over-degree envelope polynomial")
            })?;
        for z in &p.tests {
            for coord in z {
                coord.validate_input(MAX_PRODUCER_DEGREE).map_err(|_| {
                    ProducerError::InvalidInput("non-canonical or over-degree test polynomial")
                })?;
            }
        }
    }

    let mut pieces = Vec::with_capacity(raw_pieces.len());
    for (j, raw) in raw_pieces.into_iter().enumerate() {
        let mut sum_sz = [RatPoly::zero(), RatPoly::zero()];
        for (term, z) in model.terms.iter().zip(raw.tests.iter()) {
            let sz = term.apply(z);
            sum_sz[0] = sum_sz[0].add(&sz[0]);
            sum_sz[1] = sum_sz[1].add(&sz[1]);
        }
        let rate_test = [
            sum_sz[0].scale(&two).sub(&raw.costate[0]),
            sum_sz[1].scale(&two).sub(&raw.costate[1]),
        ];
        let rate_evidence = [
            synthesize_sign_evidence(&rate_test[0], false)?,
            synthesize_sign_evidence(&rate_test[1], false)?,
        ];

        let slab = if j < cut { &model.first } else { &model.second };
        let duration = &times[j + 1] - &times[j];
        let d_q = raw.envelope.scale(&duration);
        let dp = [raw.costate[0].derivative(), raw.costate[1].derivative()];
        let term_quads: Vec<RatPoly> = model
            .terms
            .iter()
            .zip(raw.tests.iter())
            .map(|(t, z)| t.quad(z))
            .collect();

        let mut vertex_evidence = Vec::with_capacity(slab.len());
        for w in slab {
            let dp_dot_w = dp[0].scale(&w.x).add(&dp[1].scale(&w.y));
            let mut quad_sum = RatPoly::zero();
            for (term, q_poly) in model.terms.iter().zip(term_quads.iter()) {
                quad_sum = quad_sum.add(&q_poly.scale(&term.mass(w)));
            }
            let vertex_poly = d_q.sub(&dp_dot_w).sub(&quad_sum.scale(&duration));
            vertex_evidence.push(synthesize_sign_evidence(&vertex_poly, false)?);
        }

        pieces.push(DualArcPiece {
            stop: raw.stop,
            costate: raw.costate,
            tests: raw.tests,
            envelope: raw.envelope,
            rate_evidence,
            vertex_evidence,
        });
    }

    Ok(DualArcCertificate { cut, pieces })
}

/// Synthesizes all sign certificates for `raw_pieces` and runs [`verify_dual_arc`].
///
/// Untrusted synthesis runs before `budget` takes effect; `budget` governs
/// checker replay in [`verify_dual_arc`], and the returned [`WorkUsage`]
/// reflects replay usage only.
pub fn certify_raw_dual(
    model: &SlabModel,
    cut: usize,
    raw_pieces: Vec<RawDualPiece>,
    budget: WorkBudget,
) -> Result<(CertifiedLowerBound, WorkUsage), ProducerError> {
    let cert = synthesize_dual_certificate(model, cut, raw_pieces)?;
    let checked = verify_dual_arc(model, &cert, budget);
    match checked.verdict {
        Verdict::Certified(bound) => Ok((bound, checked.usage)),
        Verdict::Refused(refusal) => Err(ProducerError::DualRejected {
            refusal,
            usage: checked.usage,
        }),
        Verdict::Refuted(x) | Verdict::Inconclusive(x) => match x {},
    }
}

/// Synthesizes all sign certificates for `raw_pieces` into an unverified
/// [`PrimalPathWitness`] without running checker replay.
pub fn synthesize_primal_witness(
    model: &SlabModel,
    cut: usize,
    raw_pieces: Vec<RawPrimalPiece>,
) -> Result<PrimalPathWitness, ProducerError> {
    model.validate()?;
    let _times = validate_stop_schedule(model, cut, raw_pieces.iter().map(|p| &p.stop))?;
    for p in &raw_pieces {
        if p.term_upper.len() != model.terms.len() {
            return Err(ProducerError::InvalidInput(
                "piece term_upper count must match model.terms.len()",
            ));
        }
        for coord in &p.path {
            coord.validate_input(MAX_PRODUCER_DEGREE).map_err(|_| {
                ProducerError::InvalidInput("non-canonical or over-degree path polynomial")
            })?;
        }
        for u_poly in &p.term_upper {
            u_poly.validate_input(MAX_PRODUCER_DEGREE).map_err(|_| {
                ProducerError::InvalidInput("non-canonical or over-degree term_upper polynomial")
            })?;
        }
    }
    let first_hs =
        convex_hull_halfspaces(&model.first).expect("validated model.first is non-empty");
    let second_hs =
        convex_hull_halfspaces(&model.second).expect("validated model.second is non-empty");
    let mut pieces = Vec::with_capacity(raw_pieces.len());

    for (j, raw) in raw_pieces.into_iter().enumerate() {
        let dr = [raw.path[0].derivative(), raw.path[1].derivative()];
        let rate_evidence = [
            synthesize_sign_evidence(&dr[0], false)?,
            synthesize_sign_evidence(&dr[1], false)?,
        ];
        let hs_list = if j < cut { &first_hs } else { &second_hs };
        let mut hull_evidence = Vec::with_capacity(hs_list.len());
        for hs in hs_list {
            let slack = hs.slack_along(&raw.path);
            hull_evidence.push(synthesize_sign_evidence(&slack, false)?);
        }

        let mut mass_pos_evidence = Vec::with_capacity(model.terms.len());
        let mut upper_evidence = Vec::with_capacity(model.terms.len());
        for (term, upper_poly) in model.terms.iter().zip(raw.term_upper.iter()) {
            let mass_poly = term.mass_along(&raw.path);
            mass_pos_evidence.push(synthesize_sign_evidence(&mass_poly, true)?);
            let dr_quad = term.quad(&dr);
            let gap = upper_poly.mul(&mass_poly).sub(&dr_quad);
            upper_evidence.push(synthesize_sign_evidence(&gap, false)?);
        }

        pieces.push(PrimalPiece {
            stop: raw.stop,
            path: raw.path,
            term_upper: raw.term_upper,
            rate_evidence,
            hull_evidence,
            mass_pos_evidence,
            upper_evidence,
        });
    }

    Ok(PrimalPathWitness { cut, pieces })
}

/// Synthesizes all sign certificates for `raw_pieces` and runs [`verify_primal_path`].
///
/// Untrusted synthesis runs before `budget` takes effect; `budget` governs
/// checker replay in [`verify_primal_path`], and the returned [`WorkUsage`]
/// reflects replay usage only.
pub fn certify_raw_primal(
    model: &SlabModel,
    cut: usize,
    raw_pieces: Vec<RawPrimalPiece>,
    budget: WorkBudget,
) -> Result<(CertifiedUpperBound, WorkUsage), ProducerError> {
    let witness = synthesize_primal_witness(model, cut, raw_pieces)?;
    let checked = verify_primal_path(model, &witness, budget);
    match checked.verdict {
        Verdict::Certified(bound) => Ok((bound, checked.usage)),
        Verdict::Refused(refusal) => Err(ProducerError::PrimalRejected {
            refusal,
            usage: checked.usage,
        }),
        Verdict::Refuted(x) | Verdict::Inconclusive(x) => match x {},
    }
}

/// Converts a finite `f64` to an exact compact rational `round(x * den) / den`.
///
/// Requires a strictly positive `den`. Multiplies the exact binary rational
/// value of `x` by `den`, rounds with ties away from zero, and accepts any
/// rounded numerator in the full `i128` range.
pub fn quantize_f64(x: f64, den: i128) -> Result<BigRational, ProducerError> {
    if den <= 0 {
        return Err(ProducerError::InvalidInput(
            "quantization denominator must be positive",
        ));
    }
    if !x.is_finite() {
        return Err(ProducerError::NonFiniteFloat);
    }
    if x == 0.0 {
        return Ok(BigRational::zero());
    }
    let bits = x.to_bits();
    let neg = (bits >> 63) != 0;
    let raw_exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    let (mantissa, exp) = if raw_exp == 0 {
        (frac, -1074i32)
    } else {
        ((1u64 << 52) | frac, raw_exp - 1023 - 52)
    };

    let mag = BigInt::from(mantissa) * BigInt::from(den);
    let rounded_mag = if exp >= 0 {
        // Any value with > 128 bits exceeds |i128::MIN| = 2^127; reject before shifting.
        if mag.bits().saturating_add(exp as u64) > 128 {
            return Err(ProducerError::NonFiniteFloat);
        }
        mag << (exp as usize)
    } else {
        let shift = (-exp) as u64;
        if shift > mag.bits().saturating_add(1) {
            // Strictly smaller than 1/2, so exact rounding yields 0.
            BigInt::from(0u8)
        } else {
            let s = shift as usize;
            let mut q = &mag >> s;
            // Fractional part >= 1/2 iff bit (s - 1) of `mag` is set (ties away from zero).
            if ((&mag >> (s - 1)) & BigInt::from(1u8)) != BigInt::from(0u8) {
                q += 1u8;
            }
            q
        }
    };

    let signed = if neg { -rounded_mag } else { rounded_mag };
    let num_i128 = signed.to_i128().ok_or(ProducerError::NonFiniteFloat)?;
    Ok(rat128(num_i128, den))
}

/// Fits a degree-`deg` Chebyshev interpolant of `f(u)` on `u in [0, 1]` in monomial
/// basis and quantizes its coefficients over denominator `den`.
pub fn chebyshev_fit_unit(
    f: impl Fn(f64) -> f64,
    deg: usize,
    den: i128,
) -> Result<RatPoly, ProducerError> {
    if deg > MAX_PRODUCER_DEGREE {
        return Err(ProducerError::InvalidInput(
            "degree exceeds MAX_PRODUCER_DEGREE",
        ));
    }
    if den <= 0 {
        return Err(ProducerError::InvalidInput(
            "quantization denominator must be positive",
        ));
    }
    let n = deg + 1;
    // Chebyshev-Gauss nodes on [-1, 1] mapped to u = (1 + t)/2 in [0, 1].
    let mut vals = Vec::with_capacity(n);
    for k in 0..n {
        let theta = PI * (2 * k + 1) as f64 / (2 * n) as f64;
        let t = theta.cos();
        let u = 0.5 * (1.0 + t);
        let v = f(u);
        if !v.is_finite() {
            return Err(ProducerError::NonFiniteFloat);
        }
        vals.push(v);
    }
    let mut cheb = vec![0.0f64; n];
    for (j, cj) in cheb.iter_mut().enumerate() {
        let mut s = 0.0;
        for (k, &v) in vals.iter().enumerate() {
            let theta = PI * (2 * k + 1) as f64 / (2 * n) as f64;
            s += v * ((j as f64) * theta).cos();
        }
        *cj = if j == 0 {
            s / (n as f64)
        } else {
            2.0 * s / (n as f64)
        };
    }

    // Expand T_j(2u - 1) in the monomial basis of u.
    let mut t_prev = vec![1.0f64];
    let mut t_curr = vec![-1.0f64, 2.0f64];
    let mut mono = vec![0.0f64; n];
    mono[0] += cheb[0];
    if n > 1 {
        mono[0] += cheb[1] * t_curr[0];
        mono[1] += cheb[1] * t_curr[1];
    }
    for &cj in cheb.iter().skip(2) {
        let mut t_next = vec![0.0f64; t_curr.len() + 1];
        for (idx, &a) in t_curr.iter().enumerate() {
            t_next[idx] -= 2.0 * a;
            t_next[idx + 1] += 4.0 * a;
        }
        for (idx, &a) in t_prev.iter().enumerate() {
            t_next[idx] -= a;
        }
        for (idx, &a) in t_next.iter().enumerate() {
            mono[idx] += cj * a;
        }
        t_prev = t_curr;
        t_curr = t_next;
    }

    let mut coeffs = Vec::with_capacity(n);
    for c in mono {
        coeffs.push(quantize_f64(c, den)?);
    }
    Ok(RatPoly::from_coeffs(coeffs))
}

/// Evaluates `RatPoly` in `f64` for untrusted margin estimation only.
fn eval_poly_f64(p: &RatPoly, u: f64) -> f64 {
    let mut acc = 0.0f64;
    for c in p.coeffs().iter().rev() {
        acc = acc * u + c.to_f64().unwrap_or(0.0);
    }
    acc
}

/// Estimates the worst negative deficit of a rational polynomial on `[0, 1]`
/// across a uniform `f64` sample grid.
///
/// This is only an untrusted heuristic starting point for the lift cushion; the
/// subsequent exact [`synthesize_sign_evidence`] replay determines feasibility.
fn sample_max_deficit(p: &RatPoly, samples: usize) -> f64 {
    let mut min_val = f64::INFINITY;
    for k in 0..=samples {
        let u = (k as f64) / (samples as f64);
        let v = eval_poly_f64(p, u);
        if v < min_val {
            min_val = v;
        }
    }
    if min_val < 0.0 { -min_val } else { 0.0 }
}

/// Builds an untrusted polynomial envelope candidate `Q(u)` on one piece given
/// `costate`, `tests`, and `duration` by fitting the pointwise maximum over
/// slab vertices, then verifies every vertex inequality via
/// [`synthesize_sign_evidence`] (retrying with doubled cushion if an interior
/// maximum was missed on the sample grid).
///
/// The returned polynomial is still an untrusted candidate and must be checked
/// as part of a full [`crate::checker::verify_dual_arc`] replay.
pub fn lift_piece_envelope(
    model: &SlabModel,
    slab_is_first: bool,
    duration: &BigRational,
    costate: &PolyPair,
    tests: &[PolyPair],
    env_degree: usize,
    quant_den: i128,
) -> Result<RatPoly, ProducerError> {
    model.validate()?;
    validate_rational(duration)
        .map_err(|_| ProducerError::InvalidInput("non-canonical piece duration"))?;
    if !duration.is_positive() {
        return Err(ProducerError::InvalidInput(
            "piece duration must be strictly positive",
        ));
    }
    if tests.len() != model.terms.len() {
        return Err(ProducerError::InvalidInput(
            "tests count must match model.terms.len()",
        ));
    }
    if env_degree > MAX_PRODUCER_DEGREE {
        return Err(ProducerError::InvalidInput(
            "envelope degree exceeds MAX_PRODUCER_DEGREE",
        ));
    }
    if quant_den <= 0 {
        return Err(ProducerError::InvalidInput(
            "quantization denominator must be positive",
        ));
    }
    for coord in costate {
        coord.validate_input(MAX_PRODUCER_DEGREE).map_err(|_| {
            ProducerError::InvalidInput("non-canonical or over-degree costate polynomial")
        })?;
    }
    for z in tests {
        for coord in z {
            coord.validate_input(MAX_PRODUCER_DEGREE).map_err(|_| {
                ProducerError::InvalidInput("non-canonical or over-degree test polynomial")
            })?;
        }
    }
    let slab = if slab_is_first {
        &model.first
    } else {
        &model.second
    };
    let dp = [costate[0].derivative(), costate[1].derivative()];
    let term_quads: Vec<RatPoly> = model
        .terms
        .iter()
        .zip(tests.iter())
        .map(|(t, z)| t.quad(z))
        .collect();
    let d_f = duration.to_f64().ok_or(ProducerError::NonFiniteFloat)?;

    // Target RHS_w(u) = (dp(u) . w) / d + sum_i m_i(w) z_i^T S_i z_i.
    let rhs_polys: Vec<RatPoly> = slab
        .iter()
        .map(|w| {
            let dp_dot_w = dp[0].scale(&w.x).add(&dp[1].scale(&w.y));
            let mut q_sum = RatPoly::zero();
            for (term, qp) in model.terms.iter().zip(term_quads.iter()) {
                q_sum = q_sum.add(&qp.scale(&term.mass(w)));
            }
            dp_dot_w
                .scale(&(BigRational::from_integer(BigInt::from(1)) / duration))
                .add(&q_sum)
        })
        .collect();

    let base_q = chebyshev_fit_unit(
        |u| {
            rhs_polys
                .iter()
                .map(|rp| eval_poly_f64(rp, u))
                .fold(f64::NEG_INFINITY, f64::max)
        },
        env_degree,
        quant_den,
    )?;

    // Measure worst deficit over dense grid and verify exact vertex feasibility,
    // doubling the cushion if a narrow interior maximum was missed between samples.
    let mut worst = 0.0f64;
    for rp in &rhs_polys {
        let gap = base_q.sub(rp);
        worst = worst.max(sample_max_deficit(&gap, 256));
    }
    let cushion = worst * 1.25 + (4.0 / (quant_den as f64)) + 1e-12 * d_f.max(1.0);
    let mut lift_num = ((cushion * (quant_den as f64)).ceil() as i128).max(1);

    let mut last_err: Option<ProducerError> = None;
    for attempt in 0..32 {
        let candidate = base_q.add(&RatPoly::constant(rat128(lift_num, quant_den)));
        let mut failed_err: Option<ProducerError> = None;
        for rp in &rhs_polys {
            let vertex_poly = candidate.sub(rp).scale(duration);
            match synthesize_sign_evidence(&vertex_poly, false) {
                Ok(_) => {}
                Err(err @ (ProducerError::NotNonnegative | ProducerError::LeafProposal(_))) => {
                    failed_err = Some(err);
                    break;
                }
                Err(structural) => return Err(structural),
            }
        }
        if failed_err.is_none() {
            return Ok(candidate);
        }
        last_err = failed_err;
        if attempt + 1 < 32 {
            lift_num = lift_num.checked_mul(2).ok_or(ProducerError::InvalidInput(
                "envelope lift overflowed i128 before achieving feasibility",
            ))?;
        }
    }
    Err(last_err.unwrap_or(ProducerError::NotNonnegative))
}

/// Combines certified lower and upper bounds into a [`CertifiedBracket`].
pub fn pair_bracket(
    lower: CertifiedLowerBound,
    upper: CertifiedUpperBound,
) -> Result<CertifiedBracket, ProducerError> {
    Ok(CertifiedBracket::new(lower, upper)?)
}

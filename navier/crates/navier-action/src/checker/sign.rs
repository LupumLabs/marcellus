//! Unit-interval polynomial sign evidence types, metered kernel preflight,
//! and replay delegation into Charon/Aeneas-captured `navier_arith::unit_sign`.

use hce::{BudgetExceeded, WorkMeter};
use navier_arith::unit_sign::{
    DyadicLeaf, UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_DEGREE, UNIT_SIGN_MAX_DEPTH,
    UNIT_SIGN_MAX_LEAVES, UNIT_SIGN_MAX_TERMS, UnitMultiplier, UnitSignCertificate, UnitSignClaim,
    UnitSignOperand, UnitSignRefusal, UnitSignShape, UnitSquareTerm, UnitWeightedCertificate,
    UnitWeightedOperand, UnitWeightedRefusal, verify_unit_sign, verify_weighted_unit_sign,
};
use thiserror::Error;

use crate::poly::{ClearDenomError, RatPoly};

use super::work::poly_words;

/// Maximum degree permitted for any raw input polynomial submitted to a checker.
pub const MAX_INPUT_POLY_DEGREE: usize = UNIT_SIGN_MAX_DEGREE;

/// Untrusted unit-interval sign certificate supplied for one polynomial obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignEvidence {
    /// Dyadic Bernstein subdivision certificate replayed via [`verify_unit_sign`].
    Subdivision {
        scale: u64,
        left_order: usize,
        right_order: usize,
        root: Vec<i128>,
        factor: Vec<i128>,
        leaves: Vec<DyadicLeaf>,
    },
    /// Weighted sum-of-squares certificate
    /// `scale * p = u^left_order * (1 - u)^right_order * root^2 * (offset + sum w_i m_i F_i^2)`
    /// replayed via [`verify_weighted_unit_sign`], where `p` is the primitive
    /// integer polynomial obtained from the rational obligation after clearing
    /// denominators and dividing out common positive integer content. Certifies
    /// grazing or irrational interior zeros directly without dyadic leaf
    /// subdivision.
    Weighted {
        scale: i128,
        left_order: usize,
        right_order: usize,
        root: Vec<i128>,
        offset: i128,
        terms: Vec<UnitSquareTerm>,
    },
}

/// Typed refusal from either Charon/Aeneas-captured `unit_sign` kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum SignRefusal {
    #[error("subdivision sign certificate refused: {0:?}")]
    Subdivision(UnitSignRefusal),
    #[error("weighted sign certificate refused: {0:?}")]
    Weighted(UnitWeightedRefusal),
}

impl From<UnitSignRefusal> for SignRefusal {
    fn from(refusal: UnitSignRefusal) -> Self {
        Self::Subdivision(refusal)
    }
}

impl From<UnitWeightedRefusal> for SignRefusal {
    fn from(refusal: UnitWeightedRefusal) -> Self {
        Self::Weighted(refusal)
    }
}

/// Fixed header words read for [`SignEvidence::Weighted`]:
/// `scale` (2) + `left_order` (1) + `right_order` (1) + `offset` (2) +
/// `root.len()` (1) + `terms.len()` (1).
const WEIGHTED_HEADER_READ_WORDS: u64 = 8;
const WEIGHTED_TERM_READ_WORDS: u64 = 3u64 + (UNIT_SIGN_COEFFICIENTS as u64) * 2;

impl SignEvidence {
    /// Canonical evidence certifying the identically zero polynomial as `Nonnegative`.
    pub fn zero_nonnegative() -> Self {
        Self::Subdivision {
            scale: 1,
            left_order: 0,
            right_order: 0,
            root: Vec::new(),
            factor: vec![1],
            leaves: vec![DyadicLeaf { depth: 0, index: 0 }],
        }
    }

    fn read_words(&self) -> u64 {
        match self {
            Self::Subdivision {
                root,
                factor,
                leaves,
                ..
            } => 1u64
                .saturating_add((root.len() as u64).saturating_mul(2))
                .saturating_add((factor.len() as u64).saturating_mul(2))
                .saturating_add((leaves.len() as u64).saturating_mul(2)),
            Self::Weighted { root, terms, .. } => WEIGHTED_HEADER_READ_WORDS
                .saturating_add((root.len() as u64).saturating_mul(2))
                .saturating_add((terms.len() as u64).saturating_mul(WEIGHTED_TERM_READ_WORDS)),
        }
    }
}

/// Fixed 64-bit limb count per `Word` inside `navier_arith::unit_sign::kernel`.
const KERNEL_LIMBS: u64 = 35;
/// Limbs of `wide: [u64; PRODUCT_LIMBS]` inside `navier_arith::unit_sign::kernel`.
const KERNEL_PRODUCT_LIMBS: u64 = 2 * KERNEL_LIMBS;
/// Upper bound on limb reads and writes in one `word_add` (2 `Word` args +
/// `magnitude_less` <= 3L + `magnitude_sub` zero-init/2-read/1-write 4L +
/// `signed::length` L + `Word` return L).
const KERNEL_WORD_ADD_OPS: u64 = 11 * KERNEL_LIMBS;
/// Fixed limb reads and writes in one `word_mul` (2 `Word` args + `length` x2 +
/// `wide` zero-init 2L + `high_zero` L + `low_half` init/read/write 3L +
/// `signed::length` L + `Word` return L).
const KERNEL_WORD_MUL_FIXED_OPS: u64 = 12 * KERNEL_LIMBS;
/// Fixed limb reads and writes in one `step` slot (3 `word_mul` fixed + 2 `word_add`
/// + `poly[k]`/`other[k]`/`out[k]` slot accesses, zero-init, and `Poly` return copy).
const KERNEL_STEP_FIXED_OPS: u64 =
    3 * KERNEL_WORD_MUL_FIXED_OPS + 2 * KERNEL_WORD_ADD_OPS + 4 * KERNEL_LIMBS;

/// Unconditional limb reads and writes per `convolve(left, right)` outside
/// `step`'s slot arithmetic: `acc = [ZERO; N]` init (`N*L`), `N` loop copies
/// `acc = next` (`N*N*L`) plus `right[j]` reads (`N*L`), and return copy (`N*L`).
const KERNEL_CONVOLVE_OVERHEAD: u64 = ((UNIT_SIGN_COEFFICIENTS as u64)
    * (UNIT_SIGN_COEFFICIENTS as u64)
    + 3 * (UNIT_SIGN_COEFFICIENTS as u64))
    * KERNEL_LIMBS;
/// Unconditional limb reads and writes for the pair of `power` calls inside
/// `product` even when `left_order == 0` and `right_order == 0`: each `power`
/// initializes `zero = [ZERO; N]`, copies `acc = *poly`, and returns `acc`.
const KERNEL_POWER_PAIR_FIXED_OPS: u64 = 6 * (UNIT_SIGN_COEFFICIENTS as u64) * KERNEL_LIMBS;

/// Schoolbook `mul_row` limb reads and writes for `a_limbs x b_limbs`:
/// each row passes and returns the 70-limb `wide` array by value (`2 * PRODUCT_LIMBS`),
/// reads `left[row]`, performs `b_limbs` column iterations of
/// (read `right[col]`, read `wide[slot]`, write `wide[slot]`), and writes the carry.
const fn kernel_mul_row_ops(a_limbs: u64, b_limbs: u64) -> u64 {
    a_limbs.saturating_mul(
        2u64.saturating_mul(KERNEL_PRODUCT_LIMBS)
            .saturating_add(b_limbs.saturating_mul(3))
            .saturating_add(2),
    )
}

fn multiplier_orders(m: UnitMultiplier) -> (usize, usize) {
    match m {
        UnitMultiplier::One => (0, 0),
        UnitMultiplier::Left => (1, 0),
        UnitMultiplier::Right => (0, 1),
        UnitMultiplier::Both => (1, 1),
    }
}

fn square_degree(poly: &[i128; UNIT_SIGN_COEFFICIENTS]) -> usize {
    let mut deg = 0usize;
    for (k, &c) in poly.iter().enumerate() {
        if c != 0 {
            deg = k;
        }
    }
    deg
}

/// Validates evidence shape against `navier_arith::unit_sign::kernel` caps and
/// bills evidence read words before any linear scan of coefficient slices.
///
/// Weighted preflight matches the refusal priority order of
/// [`verify_weighted_unit_sign`]; subdivision preflight checks `LeafCount`
/// before reserving per-leaf work (whereas [`verify_unit_sign`] checks
/// `Identity` before `LeafCount`).
fn check_and_charge_evidence_preflight(
    meter: &mut WorkMeter,
    claim: UnitSignClaim,
    ev: &SignEvidence,
) -> Result<(), Result<BudgetExceeded, SignRefusal>> {
    match ev {
        SignEvidence::Subdivision {
            scale,
            left_order,
            right_order,
            root,
            factor,
            leaves,
        } => {
            let constant_root = root.len() == 1 && root[0] != 0;
            match claim {
                UnitSignClaim::Nonnegative => {}
                UnitSignClaim::Positive => {
                    if *left_order != 0 {
                        return Err(Err(UnitSignRefusal::ClaimShape {
                            shape: UnitSignShape::LeftOrder,
                        }
                        .into()));
                    }
                    if *right_order != 0 {
                        return Err(Err(UnitSignRefusal::ClaimShape {
                            shape: UnitSignShape::RightOrder,
                        }
                        .into()));
                    }
                    if !constant_root {
                        return Err(Err(UnitSignRefusal::ClaimShape {
                            shape: UnitSignShape::Root,
                        }
                        .into()));
                    }
                }
                UnitSignClaim::FirstContact => {
                    if *left_order != 0 {
                        return Err(Err(UnitSignRefusal::ClaimShape {
                            shape: UnitSignShape::LeftOrder,
                        }
                        .into()));
                    }
                    if *right_order == 0 {
                        return Err(Err(UnitSignRefusal::ClaimShape {
                            shape: UnitSignShape::RightOrder,
                        }
                        .into()));
                    }
                    if !constant_root {
                        return Err(Err(UnitSignRefusal::ClaimShape {
                            shape: UnitSignShape::Root,
                        }
                        .into()));
                    }
                }
            }
            if root.len() > UNIT_SIGN_COEFFICIENTS {
                return Err(Err(UnitSignRefusal::DegreeCap {
                    operand: UnitSignOperand::Root,
                }
                .into()));
            }
            if factor.len() > UNIT_SIGN_COEFFICIENTS {
                return Err(Err(UnitSignRefusal::DegreeCap {
                    operand: UnitSignOperand::Factor,
                }
                .into()));
            }
            if *scale == 0 {
                return Err(Err(UnitSignRefusal::ZeroScale.into()));
            }
            let root_deg = root.len().saturating_sub(1);
            let factor_deg = factor.len().saturating_sub(1);
            if *left_order > UNIT_SIGN_MAX_DEGREE
                || *right_order > UNIT_SIGN_MAX_DEGREE
                || left_order
                    .saturating_add(*right_order)
                    .saturating_add(root_deg.saturating_mul(2))
                    .saturating_add(factor_deg)
                    > UNIT_SIGN_MAX_DEGREE
            {
                return Err(Err(UnitSignRefusal::ProductDegreeCap.into()));
            }
            if leaves.is_empty() || leaves.len() > UNIT_SIGN_MAX_LEAVES {
                return Err(Err(UnitSignRefusal::LeafCount.into()));
            }
            meter.charge_read_words(ev.read_words()).map_err(Ok)?;
            Ok(())
        }
        SignEvidence::Weighted {
            scale,
            left_order,
            right_order,
            root,
            offset,
            terms,
        } => {
            // Bill every fixed header field (`scale`, `left_order`, `right_order`,
            // `offset`, `root.len()`, `terms.len()`) upfront before inspecting any
            // field; then bill `root` and `terms` slices strictly before reading them.
            meter
                .charge_read_words(WEIGHTED_HEADER_READ_WORDS)
                .map_err(Ok)?;
            match claim {
                UnitSignClaim::Nonnegative => {
                    if root.len() > UNIT_SIGN_COEFFICIENTS {
                        if *offset < 0 {
                            return Err(Err(UnitWeightedRefusal::Offset.into()));
                        }
                        return Err(Err(UnitWeightedRefusal::DegreeCap {
                            operand: UnitWeightedOperand::Root,
                        }
                        .into()));
                    }
                    let root_words = (root.len() as u64).saturating_mul(2);
                    meter.charge_read_words(root_words).map_err(Ok)?;
                    if root.iter().all(|&c| c == 0) {
                        return Err(Err(UnitWeightedRefusal::ClaimShape {
                            shape: UnitSignShape::Root,
                        }
                        .into()));
                    }
                    if *offset < 0 {
                        return Err(Err(UnitWeightedRefusal::Offset.into()));
                    }
                    if terms.len() > UNIT_SIGN_MAX_TERMS {
                        return Err(Err(UnitWeightedRefusal::TermCount.into()));
                    }
                    let terms_words = (terms.len() as u64).saturating_mul(WEIGHTED_TERM_READ_WORDS);
                    meter.charge_read_words(terms_words).map_err(Ok)?;
                }
                UnitSignClaim::Positive | UnitSignClaim::FirstContact => {
                    if *left_order != 0 {
                        return Err(Err(UnitWeightedRefusal::ClaimShape {
                            shape: UnitSignShape::LeftOrder,
                        }
                        .into()));
                    }
                    let bad_right = matches!(claim, UnitSignClaim::Positive) && *right_order != 0
                        || matches!(claim, UnitSignClaim::FirstContact) && *right_order == 0;
                    if bad_right {
                        return Err(Err(UnitWeightedRefusal::ClaimShape {
                            shape: UnitSignShape::RightOrder,
                        }
                        .into()));
                    }
                    if root.len() != 1 {
                        return Err(Err(UnitWeightedRefusal::ClaimShape {
                            shape: UnitSignShape::Root,
                        }
                        .into()));
                    }
                    // Charge `root[0]` (2 words) before reading it.
                    meter.charge_read_words(2).map_err(Ok)?;
                    if root[0] == 0 {
                        return Err(Err(UnitWeightedRefusal::ClaimShape {
                            shape: UnitSignShape::Root,
                        }
                        .into()));
                    }
                    if *offset < 1 {
                        return Err(Err(UnitWeightedRefusal::Offset.into()));
                    }
                    if terms.len() > UNIT_SIGN_MAX_TERMS {
                        return Err(Err(UnitWeightedRefusal::TermCount.into()));
                    }
                    let terms_words = (terms.len() as u64).saturating_mul(WEIGHTED_TERM_READ_WORDS);
                    meter.charge_read_words(terms_words).map_err(Ok)?;
                }
            }
            let mut core_degree = 0usize;
            for (term_idx, term) in terms.iter().enumerate() {
                if term.weight < 0 {
                    return Err(Err(UnitWeightedRefusal::Weight { term: term_idx }.into()));
                }
                let (l, r) = multiplier_orders(term.multiplier);
                let term_deg = square_degree(&term.square)
                    .saturating_mul(2)
                    .saturating_add(l)
                    .saturating_add(r);
                if term_deg > core_degree {
                    core_degree = term_deg;
                }
            }
            if *scale <= 0 {
                return Err(Err(UnitWeightedRefusal::Scale.into()));
            }
            let root_deg = root.len().saturating_sub(1);
            if *left_order > UNIT_SIGN_MAX_DEGREE
                || *right_order > UNIT_SIGN_MAX_DEGREE
                || left_order
                    .saturating_add(*right_order)
                    .saturating_add(root_deg.saturating_mul(2))
                    .saturating_add(core_degree)
                    > UNIT_SIGN_MAX_DEGREE
            {
                return Err(Err(UnitWeightedRefusal::ProductDegreeCap.into()));
            }
            Ok(())
        }
    }
}

/// Reserves one sign-replay round, checks evidence shape caps, and bills
/// evidence read words plus a provable limb read/write upper bound on
/// `navier_arith::unit_sign` fixed-width convolutions, endpoint powers, and
/// per-leaf Bernstein or weighted-SOS construction BEFORE constructing the
/// derived polynomial or invoking the kernel.
pub(super) fn reserve_replay_round(
    meter: &mut WorkMeter,
    claim: UnitSignClaim,
    ev: &SignEvidence,
) -> Result<(), Result<BudgetExceeded, SignRefusal>> {
    meter.charge_rounds(1).map_err(Ok)?;
    meter.charge_read_words(1).map_err(Ok)?;
    check_and_charge_evidence_preflight(meter, claim, ev)?;

    let n = UNIT_SIGN_COEFFICIENTS as u64;
    match ev {
        SignEvidence::Subdivision {
            left_order,
            right_order,
            factor,
            leaves,
            ..
        } => {
            let left_order = *left_order as u64;
            let right_order = *right_order as u64;
            let load_ops = 3u64.saturating_mul(n).saturating_mul(KERNEL_LIMBS);
            let scaled_ops =
                n.saturating_mul(KERNEL_STEP_FIXED_OPS.saturating_add(kernel_mul_row_ops(1, 2)));
            let square_ops = n.saturating_mul(n).saturating_mul(
                KERNEL_STEP_FIXED_OPS
                    .saturating_add(kernel_mul_row_ops(1, 5))
                    .saturating_add(kernel_mul_row_ops(2, 2)),
            );
            let core_ops = n.saturating_mul(n).saturating_mul(
                KERNEL_STEP_FIXED_OPS
                    .saturating_add(kernel_mul_row_ops(1, 7))
                    .saturating_add(kernel_mul_row_ops(2, 5)),
            );
            let power_ops = left_order
                .saturating_add(right_order)
                .saturating_mul(n)
                .saturating_mul(
                    KERNEL_STEP_FIXED_OPS
                        .saturating_add(2u64.saturating_mul(kernel_mul_row_ops(1, 8))),
                );
            let diff_ops = 2u64.saturating_mul(n).saturating_mul(KERNEL_LIMBS);
            let identity_ops = load_ops
                .saturating_add(scaled_ops)
                .saturating_add(square_ops)
                .saturating_add(core_ops)
                .saturating_add(power_ops)
                .saturating_add(diff_ops);
            meter.charge_read_words(identity_ops).map_err(Ok)?;

            let factor_deg = factor.len().saturating_sub(1) as u64;
            let cursor_ops = 4u64
                .saturating_mul(KERNEL_WORD_MUL_FIXED_OPS.saturating_add(kernel_mul_row_ops(2, 2)))
                .saturating_add(16u64.saturating_mul(KERNEL_LIMBS));
            let leaf_setup_ops = 4u64
                .saturating_mul(n)
                .saturating_mul(KERNEL_LIMBS)
                .saturating_add(KERNEL_WORD_ADD_OPS)
                .saturating_add(2u64.saturating_mul(KERNEL_LIMBS));
            let bad_ctrl_ops = n.saturating_mul(KERNEL_LIMBS);
            for (leaf_idx, leaf) in leaves.iter().enumerate() {
                if leaf.depth > UNIT_SIGN_MAX_DEPTH {
                    return Err(Err(UnitSignRefusal::LeafRange { leaf: leaf_idx }.into()));
                }
                let depth = leaf.depth as u64;
                let pow2_ops = depth.saturating_mul(
                    KERNEL_WORD_MUL_FIXED_OPS.saturating_add(kernel_mul_row_ops(1, 1)),
                );
                let leaf_bits = 128u64
                    .saturating_add(factor_deg.saturating_mul(depth.saturating_add(2)))
                    .saturating_add(6);
                let leaf_limbs = leaf_bits.div_ceil(64).min(KERNEL_LIMBS);
                let per_iter_mul_ops = 4u64
                    .saturating_mul(kernel_mul_row_ops(1, leaf_limbs))
                    .saturating_add(kernel_mul_row_ops(2, leaf_limbs));
                let per_iter_slot_ops = 2u64
                    .saturating_mul(KERNEL_STEP_FIXED_OPS)
                    .saturating_add(per_iter_mul_ops);
                let controls_ops = factor_deg
                    .saturating_mul(n)
                    .saturating_mul(per_iter_slot_ops);
                let leaf_work = pow2_ops
                    .saturating_add(cursor_ops)
                    .saturating_add(leaf_setup_ops)
                    .saturating_add(controls_ops)
                    .saturating_add(bad_ctrl_ops);
                meter.charge_read_words(leaf_work).map_err(Ok)?;
            }
            Ok(())
        }
        SignEvidence::Weighted {
            left_order,
            right_order,
            terms,
            ..
        } => {
            let left_order = *left_order as u64;
            let right_order = *right_order as u64;
            // Fixed setup: `load(p)` (init + write), `load(root)` (init + write),
            // `zero = [ZERO; N]`, and `weighted_core` `sum = [ZERO; N]` + `sum[0]`.
            let load_ops = 6u64
                .saturating_mul(n)
                .saturating_mul(KERNEL_LIMBS)
                .saturating_add(KERNEL_LIMBS);
            let scaled_ops =
                n.saturating_mul(KERNEL_STEP_FIXED_OPS.saturating_add(kernel_mul_row_ops(2, 2)));
            // Conservative upper bound per weighted square term:
            //   - setup/copies: `weight = [ZERO; N]` + `weight[0]` + `widen` (init + N writes +
            //     return copy) + `sum = next` copy = (5*N + 1) * KERNEL_LIMBS
            //   - `product(&widen(&term.square), &weight, left, right)`: F*F + F^2*weight +
            //     up to 2 multiplier power steps
            //   - `step(&sum, ONE, ZERO, ONE, &value)` accumulation
            let term_setup_ops = 5u64
                .saturating_mul(n)
                .saturating_mul(KERNEL_LIMBS)
                .saturating_add(KERNEL_LIMBS);
            let term_square_ops = KERNEL_CONVOLVE_OVERHEAD.saturating_add(
                n.saturating_mul(n).saturating_mul(
                    KERNEL_STEP_FIXED_OPS
                        .saturating_add(kernel_mul_row_ops(1, 5))
                        .saturating_add(kernel_mul_row_ops(2, 2)),
                ),
            );
            let term_weight_ops = KERNEL_CONVOLVE_OVERHEAD.saturating_add(
                n.saturating_mul(n).saturating_mul(
                    KERNEL_STEP_FIXED_OPS
                        .saturating_add(kernel_mul_row_ops(1, 7))
                        .saturating_add(kernel_mul_row_ops(2, 5)),
                ),
            );
            let term_power_ops = KERNEL_POWER_PAIR_FIXED_OPS.saturating_add(
                2u64.saturating_mul(n).saturating_mul(
                    KERNEL_STEP_FIXED_OPS
                        .saturating_add(KERNEL_LIMBS)
                        .saturating_add(2u64.saturating_mul(kernel_mul_row_ops(1, 8))),
                ),
            );
            let term_accum_ops = n.saturating_mul(
                KERNEL_STEP_FIXED_OPS
                    .saturating_add(kernel_mul_row_ops(1, KERNEL_LIMBS))
                    .saturating_add(kernel_mul_row_ops(1, KERNEL_LIMBS)),
            );
            let per_term_ops = term_setup_ops
                .saturating_add(term_square_ops)
                .saturating_add(term_weight_ops)
                .saturating_add(term_power_ops)
                .saturating_add(term_accum_ops);
            let all_terms_ops = (terms.len() as u64).saturating_mul(per_term_ops);

            // Outer `product(&root, &sum, left_order, right_order)` + `first_difference`:
            // `convolve(&square, &sum)` multiplies `sum[k]` (first operand, up to
            // `KERNEL_LIMBS` limbs) by `square[j]` (second operand, up to 5 limbs).
            // Both `convolve` calls include `KERNEL_CONVOLVE_OVERHEAD` and both
            // `power` calls include `KERNEL_POWER_PAIR_FIXED_OPS` even at zero order.
            let outer_square_ops = term_square_ops;
            let outer_core_ops = KERNEL_CONVOLVE_OVERHEAD.saturating_add(
                n.saturating_mul(n).saturating_mul(
                    KERNEL_STEP_FIXED_OPS
                        .saturating_add(kernel_mul_row_ops(1, KERNEL_LIMBS))
                        .saturating_add(kernel_mul_row_ops(KERNEL_LIMBS, 5)),
                ),
            );
            let outer_power_ops = KERNEL_POWER_PAIR_FIXED_OPS.saturating_add(
                left_order
                    .saturating_add(right_order)
                    .saturating_mul(n)
                    .saturating_mul(
                        KERNEL_STEP_FIXED_OPS
                            .saturating_add(KERNEL_LIMBS)
                            .saturating_add(
                                2u64.saturating_mul(kernel_mul_row_ops(1, KERNEL_LIMBS)),
                            ),
                    ),
            );
            let diff_ops = 2u64.saturating_mul(n).saturating_mul(KERNEL_LIMBS);
            let total_ops = load_ops
                .saturating_add(scaled_ops)
                .saturating_add(all_terms_ops)
                .saturating_add(outer_square_ops)
                .saturating_add(outer_core_ops)
                .saturating_add(outer_power_ops)
                .saturating_add(diff_ops);
            meter.charge_read_words(total_ops).map_err(Ok)?;
            Ok(())
        }
    }
}

/// Most obligations one replay remembers, so a lookup stays far below one kernel call.
const MAX_REMEMBERED: usize = 16;

/// Obligations the kernel accepted earlier in the same certificate replay.
///
/// Many obligations clear to one primitive polynomial: every zero one, and every
/// positive constant. The kernel is a pure function of the claim, the coefficients
/// and the evidence, so an equal triple needs no second call. Only that call is
/// skipped. Every charge and cap precedes it, and refusals are never remembered.
#[derive(Default)]
pub(super) struct AcceptedSigns<'c>(Vec<(UnitSignClaim, Vec<i128>, &'c SignEvidence)>);

/// Replays a polynomial sign obligation whose round was already reserved by
/// [`reserve_replay_round`], charging the actual limb width of `poly` before
/// clearing denominators and invoking `unit_sign`, unless `accepted` already
/// holds the same obligation.
pub(super) fn replay_sign_reserved<'c>(
    meter: &mut WorkMeter,
    accepted: &mut AcceptedSigns<'c>,
    claim: UnitSignClaim,
    poly: &RatPoly,
    ev: &'c SignEvidence,
) -> Result<Result<(), SignRefusal>, Result<BudgetExceeded, ClearDenomError>> {
    if let Err(b) = meter.charge_read_words(poly_words(poly)) {
        return Err(Ok(b));
    }
    let coeffs =
        poly.to_primitive_i128_metered(UNIT_SIGN_MAX_DEGREE, |w| meter.charge_read_words(w))?;
    if accepted
        .0
        .iter()
        .any(|(c, p, e)| *c == claim && *p == coeffs && *e == ev)
    {
        return Ok(Ok(()));
    }
    let verdict = call_kernel(claim, &coeffs, ev);
    if verdict.is_ok() && accepted.0.len() < MAX_REMEMBERED {
        accepted.0.push((claim, coeffs, ev));
    }
    Ok(verdict)
}

/// Runs the captured `unit_sign` kernel on one obligation.
fn call_kernel(
    claim: UnitSignClaim,
    coeffs: &[i128],
    ev: &SignEvidence,
) -> Result<(), SignRefusal> {
    match ev {
        SignEvidence::Subdivision {
            scale,
            left_order,
            right_order,
            root,
            factor,
            leaves,
        } => {
            let cert = UnitSignCertificate {
                scale: *scale,
                left_order: *left_order,
                right_order: *right_order,
                root,
                factor,
                leaves,
            };
            verify_unit_sign(claim, coeffs, &cert)?;
        }
        SignEvidence::Weighted {
            scale,
            left_order,
            right_order,
            root,
            offset,
            terms,
        } => {
            let cert = UnitWeightedCertificate {
                scale: *scale,
                left_order: *left_order,
                right_order: *right_order,
                root,
                offset: *offset,
                terms,
            };
            verify_weighted_unit_sign(claim, coeffs, &cert)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use hce::WorkBudget;

    use super::*;
    use crate::poly::try_rat;

    #[test]
    fn a_remembered_obligation_bills_in_full_and_vouches_only_for_itself() {
        let constant = |n| RatPoly::constant(try_rat(n, 3).unwrap());
        let (zero, one) = (
            SignEvidence::zero_nonnegative(),
            SignEvidence::Subdivision {
                scale: 1,
                left_order: 0,
                right_order: 0,
                root: vec![1],
                factor: vec![1],
                leaves: vec![DyadicLeaf { depth: 0, index: 0 }],
            },
        );
        let mut meter = WorkMeter::new(WorkBudget::new(u64::MAX, u64::MAX, 0));
        let mut accepted = AcceptedSigns::default();
        let mut replay = |claim, poly: &RatPoly, ev| {
            let before = meter.used().read_words;
            let verdict = replay_sign_reserved(&mut meter, &mut accepted, claim, poly, ev);
            let held = accepted.0.len();
            (verdict, meter.used().read_words - before, held)
        };
        use UnitSignClaim::{Nonnegative, Positive};
        let first = replay(Nonnegative, &constant(2), &one);
        assert_eq!((&first.0, first.2), (&Ok(Ok(())), 1));
        // `2/3` and `5/3` both clear to the constant one.
        assert_eq!(replay(Nonnegative, &constant(2), &one), first);
        assert_eq!(replay(Nonnegative, &constant(5), &one), first);
        // Another polynomial, evidence or claim goes to the kernel.
        assert!(matches!(
            replay(Nonnegative, &constant(-2), &one),
            (Ok(Err(_)), _, 1)
        ));
        assert!(matches!(
            replay(Nonnegative, &constant(2), &zero),
            (Ok(Err(_)), _, 1)
        ));
        assert!(matches!(
            replay(Nonnegative, &RatPoly::zero(), &zero),
            (Ok(Ok(())), _, 2)
        ));
        assert!(matches!(
            replay(Positive, &RatPoly::zero(), &zero),
            (Ok(Err(_)), _, 2)
        ));
        assert!(matches!(
            replay(Positive, &constant(2), &one),
            (Ok(Ok(())), _, 3)
        ));
    }
}

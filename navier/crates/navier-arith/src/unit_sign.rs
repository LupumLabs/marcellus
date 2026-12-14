//! Exact sign certificates for integer polynomials on the closed unit interval.
//!
//! A certificate for `p` (ascending integer coefficients, variable `u` in `[0, 1]`) is
//! `(k, α, β, s, h, leaves)` with the exact identity `k p = u^α (1 − u)^β s² h`, `k > 0`,
//! and dyadic leaves that tile `[0, 1]` in order. On each leaf `[a / 2^D, (a + 1) / 2^D]`
//! the kernel forms the scaled Bernstein coefficients `c_j = Σ_{i ≤ j} C(n − i, j − i) q_i`
//! of `q(v) = 2^(Dn) h((a + v) / 2^D)`, with `n` the formal degree of `h`, and accepts the
//! leaf when every `c_j ≥ 0`, `c_0 > 0` and `c_n > 0`; then `h > 0` on the closed leaf.
//!
//! - [`UnitSignClaim::Nonnegative`] accepts any `α`, `β`, `s`; `s = 0` certifies the zero
//!   polynomial.
//! - [`UnitSignClaim::Positive`] needs `α = β = 0` and `s` a nonzero constant.
//! - [`UnitSignClaim::FirstContact`] needs `α = 0`, `β ≥ 1` and `s` a nonzero constant,
//!   the strict prefix guard `(1 − u)^β g(u)` with `g > 0`.
//!
//! [`verify_unit_sign`] replays a certificate without division and returns a
//! [`UnitSignProof`] naming the claim and borrowing the checked coefficients, or a
//! [`UnitSignRefusal`] naming the failed check. [`refute_unit_sign`] proves a claim false at
//! a rational point, returning a [`UnitSignRefutation`] that also borrows the coefficients;
//! its refusals, including [`UnitRefutationRefusal::NoViolation`], prove nothing.
//! [`refute_unit_sign_bracket`] proves `Positive` or `FirstContact` false by a root strictly
//! between two rational points, `k p = f g` with `f` of opposite signs at the ends, which no
//! rational point need witness; it returns a [`UnitSignBracketRefutation`].
//! [`verify_weighted_unit_sign`] replays the identity form `K p = u^α (1 − u)^β S² R` with
//! `R = E + Σ weight · multiplier · F²` and `S ≠ 0` on every claim, as both Lean weighted
//! languages require, and returns the same [`UnitSignProof`]; it reads no leaves. Every
//! intermediate is an exact signed integer of 35 limbs of 64 bits, `|x| < 2^2240`. Leaving that
//! range refuses with `WidthCap`, and within the caps no input reaches it: the Lean capture
//! proves that no entry point returns `WidthCap`, for any input. A polynomial is 33 such words
//! on the stack, about 9.5 KB; on inputs at the caps the entry points needed about 330 KiB of
//! stack in optimized builds and 460 KiB unoptimized (aarch64), and the tests run such inputs
//! on a 512 KiB thread.
//!
//! [`propose_leaves`] is an untrusted producer: it bisects until the kernel's leaf test
//! passes and its output must still pass [`verify_unit_sign`]. The Lean capture of the
//! kernel and its soundness theorems live in `proofs/Navier/UnitSignCapture`.

mod kernel;

pub use kernel::{
    DyadicLeaf, UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_DEGREE, UNIT_SIGN_MAX_DEPTH,
    UNIT_SIGN_MAX_LEAVES, UNIT_SIGN_MAX_TERMS, UnitBracketClaim, UnitBracketEnd,
    UnitBracketOperand, UnitBracketRefusal, UnitBracketStage, UnitMultiplier, UnitPoint,
    UnitRefutationRefusal, UnitSignBracket, UnitSignBracketRefutation, UnitSignCertificate,
    UnitSignClaim, UnitSignOperand, UnitSignProof, UnitSignRefusal, UnitSignRefutation,
    UnitSignShape, UnitSignStage, UnitSquareTerm, UnitWeightedCertificate, UnitWeightedOperand,
    UnitWeightedRefusal, UnitWeightedStage, refute_unit_sign, refute_unit_sign_bracket,
    verify_unit_sign, verify_weighted_unit_sign,
};

const _: () = assert!(UNIT_SIGN_COEFFICIENTS == UNIT_SIGN_MAX_DEGREE + 1);

/// Why [`propose_leaves`] found no cover.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LeafProposalFailure {
    /// The factor has more than `UNIT_SIGN_COEFFICIENTS` coefficients.
    DegreeCap,
    /// The leaf still fails the test at the depth cap.
    DepthCap { leaf: DyadicLeaf },
    /// The output holds no further leaf.
    LeafCap,
    /// The leaf test left the kernel word on this leaf. Unreachable: the producer caps the depth
    /// at `UNIT_SIGN_MAX_DEPTH`, where the leaf arithmetic is at most `2^2082` in absolute value
    /// (`leaf_caps` in the Lean capture).
    WidthCap { leaf: DyadicLeaf },
}

/// Proposes leaves for `factor` by bisection from `[0, 1]`, left to right, refining a leaf
/// only while it fails the kernel's leaf test. Writes the leaves to the front of `out` and
/// returns their number. On failure the front of `out` may hold the leaves found so far.
///
/// Untrusted: the result is evidence for [`verify_unit_sign`], which decides. The depth
/// is capped at `max_depth.min(UNIT_SIGN_MAX_DEPTH)` and the count at
/// `out.len().min(UNIT_SIGN_MAX_LEAVES)`. A factor with a zero in `[0, 1]` always fails.
pub fn propose_leaves(
    factor: &[i128],
    max_depth: u32,
    out: &mut [DyadicLeaf],
) -> Result<usize, LeafProposalFailure> {
    match propose_leaves_with_checkpoint(factor, max_depth, out, || {
        Ok::<(), core::convert::Infallible>(())
    }) {
        Ok(res) => res,
        Err(never) => match never {},
    }
}

/// Like [`propose_leaves`], calling `checkpoint` before each leaf test so callers can cancel
/// long bisections cooperatively without mutating the pinned `kernel` module.
pub fn propose_leaves_with_checkpoint<E>(
    factor: &[i128],
    max_depth: u32,
    out: &mut [DyadicLeaf],
    mut checkpoint: impl FnMut() -> Result<(), E>,
) -> Result<Result<usize, LeafProposalFailure>, E> {
    const STACK: usize = UNIT_SIGN_MAX_DEPTH as usize + 2;
    let Some(poly) = kernel::load(factor) else {
        return Ok(Err(LeafProposalFailure::DegreeCap));
    };
    let degree = kernel::formal_degree(factor.len());
    let max_depth = max_depth.min(UNIT_SIGN_MAX_DEPTH);
    let capacity = out.len().min(UNIT_SIGN_MAX_LEAVES);
    // Depth-first, left child on top: one pending sibling per level plus the current leaf.
    let mut stack = [DyadicLeaf { depth: 0, index: 0 }; STACK];
    let mut top = 1;
    let mut count = 0;
    while top > 0 {
        checkpoint()?;
        top -= 1;
        let leaf = stack[top];
        match leaf_passes(&poly, degree, leaf) {
            None => return Ok(Err(LeafProposalFailure::WidthCap { leaf })),
            Some(true) => {
                if count == capacity {
                    return Ok(Err(LeafProposalFailure::LeafCap));
                }
                out[count] = leaf;
                count += 1;
            }
            Some(false) => {
                if leaf.depth >= max_depth {
                    return Ok(Err(LeafProposalFailure::DepthCap { leaf }));
                }
                let depth = leaf.depth + 1;
                let index = 2 * leaf.index;
                stack[top] = DyadicLeaf {
                    depth,
                    index: index + 1,
                };
                stack[top + 1] = DyadicLeaf { depth, index };
                top += 2;
            }
        }
    }
    Ok(Ok(count))
}

/// The kernel's test of one leaf of depth at most `UNIT_SIGN_MAX_DEPTH`, or `None` when it
/// leaves the kernel word.
fn leaf_passes(factor: &kernel::Poly, degree: usize, leaf: DyadicLeaf) -> Option<bool> {
    let scale = kernel::pow2(leaf.depth)?;
    let controls = kernel::leaf_controls(factor, degree, kernel::word_from_u64(leaf.index), scale)?;
    Some(kernel::first_bad_control(&controls, degree).is_none())
}

#[cfg(test)]
mod tests;

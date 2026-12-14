//! Fixed-point scalar comparison for a finite-wave certificate.

/// Common denominator of all finite-wave operand words.
pub const FINITE_WAVE_SCALE: u128 = 1_000_000_000_000;

/// Nonnegative operands for one realization of the generator `G` on the
/// physical `L²` splitting `P ⊕ Q`. Here `P` is the transverse mean, `Q` is
/// its complement, and `j: D -> Q` embeds the strong complement domain.
/// The generator on `P ⊕ D` is `G(p, u) = (D0 p + C j u, B p + H u)`,
/// with `D0: P -> P`, `C: Q -> P`, `B: P -> Q`, and `H: D -> Q`.
///
/// Choose one fixed strong-domain response `Y: P -> D` and comparison
/// `T: P -> P` for these blocks. Use the same `Y` in `y`, `r`, and `a`,
/// and the same `T` in `mu`, `t`, and `a`. All operator norms used in the
/// bounds are physical `L²` norms on the indicated mean or complement spaces.
///
/// At every complex `z` with `Re(z) >= -sigma`, the complement pencil
/// `z j - H` must have a continuous two-sided inverse `E(z): Q -> D` and
/// `R(z) = j E(z)` must satisfy `||R(z)|| <= 1 / (c - sigma)`. The exact
/// Schur pencil is `S(z) = z I_P - D0 - C R(z) B`. With `F = B + HY` and
/// `Delta = D0 + CjY - T`, it equals
/// `(z I_P - T) + z C R(z) jY - C R(z) F - Delta` throughout that region.
///
/// For example, take scalar blocks `j = 1`, `D0 = 4`, `C = -6`, `B = 1`,
/// `H = -1`, and `T = -2`. The response `Y = 1` gives zero defects but
/// requires `y >= 1`. Combining its zero defects with `y = 0` from `Y = 0`
/// would give a zero budget even though `S(1) = 0`.
///
/// Decode each word by dividing it by [`FINITE_WAVE_SCALE`]. The response
/// bound `y` is dimensionless. The shift and the other six bounds use inverse
/// physical seconds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FiniteWaveOperands {
    /// Lower bound on complement coercivity, `Re <j u, H u> <= -c ||j u||²`.
    pub c: u64,
    /// Requested spectral shift.
    pub sigma: u64,
    /// Lower bound on comparison dissipativity, `Re <p, T p> <= -mu ||p||²`.
    pub mu: u64,
    /// Comparison norm upper bound, `t >= ||T||`.
    pub t: u64,
    /// Return norm upper bound, `C_R >= ||C||`.
    pub return_bound: u64,
    /// Physical response norm upper bound, `y >= ||jY||`.
    pub response_norm: u64,
    /// Full response defect upper bound, `r >= ||B + HY||`.
    pub full_defect: u64,
    /// Mean comparison error upper bound, `a >= ||D0 + CjY - T||`.
    pub mean_error: u64,
}

/// Outcome of comparing the supplied scalar operands.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FiniteWaveDecision {
    /// The encoded operands give positive shifted poles and `eta_sigma < 1`.
    Accepted,
    /// The shift reaches or exceeds one of the poles.
    InvalidPole,
    /// An intermediate exceeds the fixed arithmetic width.
    Overflow,
    /// The encoded `eta_sigma` reaches or exceeds one.
    InsufficientMargin,
}

/// Check the exact scalar budget
/// `eta_sigma = C_R*y/(c-sigma) * (1+t/(mu-sigma)) + a/(mu-sigma)
///              + C_R*r/((c-sigma)*(mu-sigma))`.
///
/// Acceptance certifies the scalar comparison. Spectral exclusion requires
/// the operator bounds and independent complement inverse in
/// [`FiniteWaveOperands`].
pub fn check_finite_wave(operands: FiniteWaveOperands) -> FiniteWaveDecision {
    if operands.sigma >= operands.c || operands.sigma >= operands.mu {
        return FiniteWaveDecision::InvalidPole;
    }
    match cross_products(operands) {
        Some((left, right)) if left < right => FiniteWaveDecision::Accepted,
        Some(_) => FiniteWaveDecision::InsufficientMargin,
        None => FiniteWaveDecision::Overflow,
    }
}

#[expect(
    clippy::question_mark,
    reason = "Keep the Option branches transparent in the capture"
)]
fn cross_products(operands: FiniteWaveOperands) -> Option<(u128, u128)> {
    let Some(c_gap) = (operands.c as u128).checked_sub(operands.sigma as u128) else {
        return None;
    };
    let Some(mu_gap) = (operands.mu as u128).checked_sub(operands.sigma as u128) else {
        return None;
    };
    let return_bound = operands.return_bound as u128;

    // These products of widened u64 operands fit in u128, as does the sum
    // of the two words forming the response factor.
    let response_factor = mu_gap + operands.t as u128;
    let response = return_bound * operands.response_norm as u128;
    let mean = FINITE_WAVE_SCALE * operands.mean_error as u128;
    let defect = FINITE_WAVE_SCALE * return_bound;
    let right = FINITE_WAVE_SCALE * c_gap;

    let Some(response) = response.checked_mul(response_factor) else {
        return None;
    };
    let Some(mean) = mean.checked_mul(c_gap) else {
        return None;
    };
    let Some(defect) = defect.checked_mul(operands.full_defect as u128) else {
        return None;
    };
    let Some(left) = response.checked_add(mean) else {
        return None;
    };
    let Some(left) = left.checked_add(defect) else {
        return None;
    };
    let Some(right) = right.checked_mul(mu_gap) else {
        return None;
    };
    Some((left, right))
}

#[cfg(test)]
mod tests {
    use super::*;

    const PRINCIPAL: FiniteWaveOperands = FiniteWaveOperands {
        c: 110_000_000_000,
        sigma: 0,
        mu: 60_000_000,
        t: 301_000_000,
        return_bound: 11_700_000_000,
        response_norm: 916_000_000_000,
        full_defect: 60_567_200,
        mean_error: 10_072,
    };

    const ONE_WORD_GAPS: FiniteWaveOperands = FiniteWaveOperands {
        c: 1,
        sigma: 0,
        mu: 1,
        t: 0,
        return_bound: 0,
        response_norm: 0,
        full_defect: 0,
        mean_error: 0,
    };

    #[test]
    fn accepts_rounded_principal_ledger() {
        for sigma in [0, 10_000_000] {
            assert_eq!(
                check_finite_wave(FiniteWaveOperands { sigma, ..PRINCIPAL }),
                FiniteWaveDecision::Accepted
            );
        }
    }

    #[test]
    fn shift_must_be_strictly_below_both_poles() {
        for (c, sigma, mu) in [(10, 10, 11), (11, 10, 10), (9, 10, 11)] {
            assert_eq!(
                check_finite_wave(FiniteWaveOperands {
                    c,
                    sigma,
                    mu,
                    ..ONE_WORD_GAPS
                }),
                FiniteWaveDecision::InvalidPole
            );
        }
    }

    #[test]
    fn strict_margin_at_one_word_precision() {
        let one = FINITE_WAVE_SCALE as u64;
        for (mean_error, decision) in [
            (one - 1, FiniteWaveDecision::Accepted),
            (one, FiniteWaveDecision::InsufficientMargin),
            (one + 1, FiniteWaveDecision::InsufficientMargin),
        ] {
            assert_eq!(
                check_finite_wave(FiniteWaveOperands {
                    c: one,
                    mu: one,
                    mean_error,
                    ..ONE_WORD_GAPS
                }),
                decision
            );
        }
    }

    #[test]
    fn refuses_overflow_in_products_and_sums() {
        let max = u64::MAX;
        let large_response = FiniteWaveOperands {
            return_bound: max,
            response_norm: max,
            ..ONE_WORD_GAPS
        };
        for operands in [
            FiniteWaveOperands {
                t: 1,
                ..large_response
            },
            FiniteWaveOperands {
                mean_error: max,
                ..large_response
            },
            FiniteWaveOperands {
                c: max,
                mu: max,
                ..ONE_WORD_GAPS
            },
        ] {
            assert_eq!(check_finite_wave(operands), FiniteWaveDecision::Overflow);
        }
    }
}

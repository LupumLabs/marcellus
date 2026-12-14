//! Exact scalar tests for a preconditioned Hall midpoint correction.
//!
//! Trial minus initial field must be a curl. Bounds must hold in one norm
//! on the full curl sector. The check verifies neither these premises nor
//! the proposed inverse. Rejection leaves uniqueness undecided.

/// Numerators with a common denominator. Round upper bounds up and the
/// trial margin down. The radius is the exact radius of the proposed ball.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    /// Positive common denominator.
    pub scale: u32,
    /// Positive correction radius.
    pub radius: u32,
    /// Upper bound on the norm of the preconditioned midpoint residual.
    pub residual: u32,
    /// Operator norm bound on identity minus preconditioner times trial derivative.
    pub defect: u32,
    /// Upper bound on the preconditioned diagonal quadratic coefficient, including the half-step.
    pub quadratic: u32,
    /// Lower bound on the symmetric directional margin at the trial.
    pub margin: u32,
    /// Upper bound on directional margin loss per unit correction, including time scaling.
    pub loss: u32,
}

/// Failed scalar premise in the correction proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejection {
    /// Zero common denominator or radius.
    Domain,
    /// The defect does not establish injectivity.
    Inverse,
    /// The preconditioned correction may leave the ball.
    Enclosure,
    /// The directional margin can vanish within the ball.
    Margin,
}

// Each product is below 2^96. Even their three-term sum fits in u128.
fn product(a: u32, b: u32, c: u32) -> u128 {
    u128::from(a) * u128::from(b) * u128::from(c)
}

/// In decoded units require `defect < 1`, `loss * radius < margin`, and
/// `residual + defect * radius + quadratic * radius² ≤ radius`.
/// No contraction bound on the nonlinear iteration is required.
pub fn check(bounds: Bounds) -> Result<(), Rejection> {
    let s = bounds.scale;
    let r = bounds.radius;
    if s == 0 || r == 0 {
        return Err(Rejection::Domain);
    }
    if bounds.defect >= s {
        return Err(Rejection::Inverse);
    }
    let image = product(bounds.residual, s, s)
        + product(bounds.defect, r, s)
        + product(bounds.quadratic, r, r);
    if image > product(r, s, s) {
        return Err(Rejection::Enclosure);
    }
    if product(bounds.loss, r, 1) >= product(bounds.margin, s, 1) {
        return Err(Rejection::Margin);
    }
    Ok(())
}

impl core::fmt::Display for Rejection {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Domain => "correction scale and radius must be positive",
            Self::Inverse => "inverse defect bound must be below one",
            Self::Enclosure => "correction image bound exceeds the radius",
            Self::Margin => "directional margin bound is exhausted within the radius",
        })
    }
}

impl std::error::Error for Rejection {}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use proptest::prelude::*;

    // At radius one the image bound is exactly one. The usual contraction
    // majorant is 1/4 + 2(1/2) > 1, but the margin remains positive.
    const CLOSED: Bounds = Bounds {
        scale: 4,
        radius: 4,
        residual: 1,
        defect: 1,
        quadratic: 2,
        margin: 3,
        loss: 2,
    };

    #[test]
    fn closed_ball_and_strict_margins() {
        assert_eq!(check(CLOSED), Ok(()));
        assert_eq!(
            check(Bounds {
                residual: 2,
                ..CLOSED
            }),
            Err(Rejection::Enclosure)
        );
        assert_eq!(check(Bounds { loss: 3, ..CLOSED }), Err(Rejection::Margin));
        assert_eq!(
            check(Bounds {
                margin: 0,
                loss: 0,
                ..CLOSED
            }),
            Err(Rejection::Margin)
        );
        assert_eq!(
            check(Bounds {
                defect: 4,
                residual: 0,
                quadratic: 0,
                ..CLOSED
            }),
            Err(Rejection::Inverse)
        );
        assert_eq!(check(Bounds { scale: 0, ..CLOSED }), Err(Rejection::Domain));
        assert_eq!(
            check(Bounds {
                radius: 0,
                ..CLOSED
            }),
            Err(Rejection::Domain)
        );
    }

    #[test]
    fn full_width_products_preserve_one_unit_of_slack() {
        let m = u32::MAX;
        let bounds = Bounds {
            scale: m,
            radius: m,
            residual: 1,
            defect: m - 1,
            quadratic: 0,
            margin: m,
            loss: m - 1,
        };
        assert_eq!(check(bounds), Ok(()));
        assert_eq!(
            check(Bounds {
                residual: m,
                quadratic: m,
                ..bounds
            }),
            Err(Rejection::Enclosure)
        );
    }

    proptest! {
        #[test]
        fn agrees_with_unbounded_polynomial(words in any::<[u32; 7]>()) {
            let [scale, radius, residual, defect, quadratic, margin, loss] = words;
            let b = Bounds { scale, radius, residual, defect, quadratic, margin, loss };
            let [s, r, eta, eps, q, alpha, ell] = words.map(BigUint::from);
            let image = eta * s.pow(2) + eps * &r * &s + q * r.pow(2);
            let valid = scale > 0 && radius > 0 && defect < scale
                && image <= &r * s.pow(2) && ell * &r < alpha * &s;
            prop_assert_eq!(check(b).is_ok(), valid);
        }
    }
}

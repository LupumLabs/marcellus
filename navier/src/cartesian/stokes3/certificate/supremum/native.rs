//! The exact native norming factor `Lambda_M`.
//!
//! Fix the normal axis and take each final plane or start coordinate on the
//! native grid `j/M`, `M = 2^32 - 1`; these are admitted Q32 coordinates, and
//! the translations form a tensor grid shifted by the base coordinates. For a
//! real trigonometric polynomial of degree `n < M/2` in one variable, the
//! supplied norming theorem bounds `sup |p|` by `sec(pi n/M)` times its
//! maximum over any `M` equispaced nodes. A vector `G` has
//! `||G(x)|| = max_(||u|| = 1) u·G(x)`, a scalar polynomial of the same
//! degree for each `u`, so the bound holds for `||G||`; applied one
//! coordinate at a time it gives
//!
//! ```text
//! sup ||G|| <= (prod_j sec(pi n_j/M)) max_(grid) ||G||.
//! ```
//!
//! With `x = pi n/M < 22 n/(7 M)` from `pi < 22/7` and `cos x >= 1 - x^2/2`,
//! `cos x > 1 - (22 n/(7 M))^2/2 = (49 M^2 - 242 n^2)/(49 M^2)`, positive iff
//! `242 n^2 < 49 M^2`, so
//!
//! ```text
//! Lambda_M = prod_j 49 M^2/(49 M^2 - 242 n_j^2) >= prod_j sec(pi n_j/M).
//! ```
//!
//! Hence the native maximum of `||G||` is at least `R/Lambda_M` for any
//! `R <= sup ||G||`. Positivity implies `2 n < M`, the theorem's
//! hypothesis, since `49/242 < 1/4`. At the fine band `(8, 9, 10)`
//! `Lambda_M - 1 < 7e-17`; it is kept exact, never rounded to one.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;

/// `M = 2^32 - 1`, the denominator of the native grid `j/M`.
pub const NATIVE_GRID: u64 = (1 << 32) - 1;

/// `Lambda_M` for an admitted band, with its per-coordinate factors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormingFactor {
    degree: [u32; 3],
    factors: [CertificateRational; 3],
    value: CertificateRational,
}

impl NormingFactor {
    /// Refuses a band with `242 n_j^2 >= 49 M^2` (which covers `2 n_j >= M`) as
    /// `NativeBand`; the second implies the first.
    pub fn new(degree: [u32; 3]) -> Result<Self, CertificateRefusal> {
        let m = u128::from(NATIVE_GRID);
        let scale = 49 * m * m;
        let factor = |n: u32| {
            let n = u128::from(n);
            if 2 * n >= m || 242 * n * n >= scale {
                return Err(CertificateRefusal::NativeBand { degree });
            }
            let numerator = i128::try_from(scale).map_err(|_| CertificateRefusal::Capacity)?;
            CertificateRational::new(numerator, scale - 242 * n * n)
        };
        let [x, y, z] = degree.map(factor);
        let factors = [x?, y?, z?];
        let value = factors[0].multiply(&factors[1])?.multiply(&factors[2])?;
        Ok(Self {
            degree,
            factors,
            value,
        })
    }

    /// The band `(n_x, n_y, n_z)`.
    pub fn degree(&self) -> [u32; 3] {
        self.degree
    }
    /// `49 M^2/(49 M^2 - 242 n_j^2)`, reduced.
    pub fn factors(&self) -> &[CertificateRational; 3] {
        &self.factors
    }
    /// `Lambda_M`, their product.
    pub fn value(&self) -> &CertificateRational {
        &self.value
    }
}

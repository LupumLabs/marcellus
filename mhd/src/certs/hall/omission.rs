//! Loss estimates from a partial Hall wave record.
//!
//! This certifies an error budget for a scalar prediction. Continuing a
//! wave still requires its complex state. All inputs use the same scale.

/// Exact initial squared norms for an orthogonal decomposition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MassRecord {
    /// Positive denominator for the record, bounds and tolerance.
    pub scale: u32,
    /// Total initial mass, at most one in decoded units.
    pub total: u32,
    /// Initial mass in the measured subspace.
    pub retained: u32,
}

/// Outward upper numerators valid throughout the requested time window.
///
/// For evolution S, retained orthogonal projection F and A = S* S, these
/// concern the same experiment, time origin, model and projection as the
/// record. The caller must establish the bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SurvivalBounds {
    /// Absolute error of modeled retained survival per unit retained mass.
    pub model_error: u32,
    /// Bound for ‖F A (I − F)‖. Half, rounded up, suffices for contractions.
    pub coupling: u32,
    /// Squared norm bound for S (I − F). Use the scale for contraction alone.
    pub tail_survival: u32,
}

/// A refusal does not establish a lower bound on the true loss error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// No common denominator.
    ZeroScale,
    /// The normalized total exceeds one.
    TotalMass,
    /// An orthogonal component cannot have more mass than the whole.
    RetainedMass,
    /// The supplied tail fraction exceeds the contractive range.
    TailSurvival,
    /// The supplied bounds do not establish the requested tolerance.
    Tolerance,
}

impl core::fmt::Display for Refusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ZeroScale => "zero omission scale",
            Self::TotalMass => "total mass exceeds the unit budget",
            Self::RetainedMass => "retained mass exceeds initial mass",
            Self::TailSurvival => "tail survival exceeds one",
            Self::Tolerance => "omission bound exceeds the requested tolerance",
        })
    }
}

impl std::error::Error for Refusal {}

/// Subtract modeled retained survival from the offset to predict loss since restart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LossEstimate {
    record: MassRecord,
    bounds: SurvivalBounds,
    tolerance: u32,
    numerator: u128,
    denominator: u128,
}

impl LossEstimate {
    /// Exact mass minus half the upper bound on omitted survival, as a ratio.
    pub fn offset(self) -> (u128, u128) {
        (self.numerator, self.denominator)
    }

    /// Record, survival bounds and accepted tolerance numerator.
    pub fn inputs(self) -> (MassRecord, SurvivalBounds, u32) {
        (self.record, self.bounds, self.tolerance)
    }
}

// The slack can need 65 bits. Compute floor(slack² / 16) without
// forming its square. The quotient is below 2^63 and the remainder below 4.
fn quarter_square(slack: u128) -> u128 {
    let q = slack / 4;
    let r = slack % 4;
    q * q + (8 * q * r + r * r) / 16
}

/// Check whether the unrecorded field can be omitted from a loss estimate.
///
/// For retained and omitted masses a and r, the absolute error is bounded
/// by `model_error * a + 2 * coupling * sqrt(a * r) + tail_survival * r / 2`
/// in decoded units. Equality at the tolerance is admissible. The caller
/// supplies exact masses and bounds for the requested window. Physical
/// dissipation additionally requires the norm balance.
///
/// # Errors
/// Returns the first invalid scale, mass or survival fraction, or
/// [`Refusal::Tolerance`] if the bound cannot justify omission.
pub fn certify(
    record: MassRecord,
    bounds: SurvivalBounds,
    tolerance: u32,
) -> Result<LossEstimate, Refusal> {
    if record.scale == 0 {
        return Err(Refusal::ZeroScale);
    }
    if record.total > record.scale {
        return Err(Refusal::TotalMass);
    }
    if record.retained > record.total {
        return Err(Refusal::RetainedMass);
    }
    if bounds.tail_survival > record.scale {
        return Err(Refusal::TailSurvival);
    }
    let s = record.scale as u128;
    let m = record.total as u128;
    let a = record.retained as u128;
    let r = m - a;
    let w = bounds.tail_survival as u128 * r;
    let base = 2 * (bounds.model_error as u128) * a + w;
    let limit = 2 * s * (tolerance as u128);
    if limit < base {
        return Err(Refusal::Tolerance);
    }
    let c = bounds.coupling as u128;
    // Four 32-bit factors fit. The right side is integral, so flooring
    // the squared slack loses no decisions, including at equality.
    if quarter_square(limit - base) < c * c * a * r {
        return Err(Refusal::Tolerance);
    }
    Ok(LossEstimate {
        record,
        bounds,
        tolerance,
        numerator: 2 * s * m - w,
        denominator: 2 * s * s,
    })
}

#[cfg(test)]
mod tests;

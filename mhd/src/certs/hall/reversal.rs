//! A two-column lift error for a signed Hall cell.
//!
//! For the visible and companion columns of J − E, supply outward bounds
//! in the physical inner product. The caller must establish these bounds
//! and the microscopic generator identity on both lifted columns.

/// Upper bounds on the Hermitian Gram entries, divided by one common scale.
/// Each diagonal bounds a squared norm. The mixed bounds are absolute.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiftGram {
    /// Positive common denominator, also used for the squared error budget.
    pub scale: u32,
    /// Visible squared norm numerator.
    pub visible: u32,
    /// Companion squared norm numerator.
    pub companion: u32,
    /// Absolute real part of the inner product.
    pub cross_re: u32,
    /// Absolute imaginary part of the inner product.
    pub cross_im: u32,
}

/// A checked upper bound on the squared operator norm for the supplied enclosure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiftBound {
    gram: LiftGram,
    limit: u32,
}

impl LiftBound {
    /// The enclosure for which this bound was checked.
    pub fn gram(self) -> LiftGram {
        self.gram
    }

    /// Squared error budget as a numerator and positive denominator.
    pub fn squared(self) -> (u32, u32) {
        (self.limit, self.gram.scale)
    }
}

/// Why the enclosure could not certify the requested budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiftError {
    /// The supplied scale does not define a ratio.
    ZeroScale,
    /// A single squared column bound exceeds the budget.
    Column,
    /// The complex cross term can exceed the joint allowance.
    Correlation,
}

impl core::fmt::Display for LiftError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ZeroScale => "zero lift Gram scale",
            Self::Column => "lift column bound exceeds squared budget",
            Self::Correlation => "lift correlation exceeds remaining joint budget",
        })
    }
}

impl std::error::Error for LiftError {}

/// Check both principal minors of order one and the determinant of limit I − Gram.
///
/// Equality is admissible even for a zero budget. Rejection can reflect
/// loose enclosures. It does not establish a lower bound on the true error.
///
/// # Errors
/// Rejects zero scale, an excessive diagonal or insufficient joint slack.
pub fn certify(gram: LiftGram, limit: u32) -> Result<LiftBound, LiftError> {
    if gram.scale == 0 {
        return Err(LiftError::ZeroScale);
    }
    let left = limit as i128 - gram.visible as i128;
    let right = limit as i128 - gram.companion as i128;
    if left < 0 || right < 0 {
        return Err(LiftError::Column);
    }
    // Two squared 32-bit words can require 65 bits.
    let re = gram.cross_re as i128;
    let im = gram.cross_im as i128;
    if left * right < re * re + im * im {
        return Err(LiftError::Correlation);
    }
    Ok(LiftBound { gram, limit })
}

/// Squared norms of the two columns of J − E, rounded outward at one scale.
///
/// These suffice for the prepared incident orbit. They do not certify a
/// joint operator norm for arbitrary complex data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ColumnSquares {
    /// Common positive denominator.
    pub scale: u32,
    /// Upper numerator for the visible column.
    pub visible: u32,
    /// Upper numerator for the companion column.
    pub companion: u32,
}

impl From<LiftGram> for ColumnSquares {
    fn from(gram: LiftGram) -> Self {
        Self {
            scale: gram.scale,
            visible: gram.visible,
            companion: gram.companion,
        }
    }
}

/// Reference trajectory with positive frequency ω, zero detuning and initial pair (1, 0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IncidentOrbit {
    /// Zero damping, with full transfer to the companion at the quarter turn.
    Abrupt,
    /// Critical damping 2ω. Companion magnitude peaks before the quarter turn.
    Critical,
}

/// A column enclosure with zero denominator cannot bound a physical field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroScale;

impl core::fmt::Display for ZeroScale {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("zero lift column scale")
    }
}

impl std::error::Error for ZeroScale {}

const FIELD_SCALE: u64 = 1_000_000_000;
const LOSS_SCALE: u64 = FIELD_SCALE * FIELD_SCALE;

/// Uniform field radius and terminal loss for the prepared incident orbit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuarterBound {
    orbit: IncidentOrbit,
    columns: ColumnSquares,
    field: u64,
    lower: u64,
    upper: u64,
}

impl QuarterBound {
    /// Reference and column bounds used for this comparison.
    pub fn inputs(self) -> (IncidentOrbit, ColumnSquares) {
        (self.orbit, self.columns)
    }

    /// Upper numerator and denominator for field error throughout 0 ≤ ωt ≤ π/2.
    pub fn field_radius(self) -> (u64, u64) {
        (self.field, FIELD_SCALE)
    }

    /// Inclusive lower and upper numerators and common denominator for loss at ωt = π/2.
    pub fn loss(self) -> (u64, u64, u64) {
        (self.lower, self.upper, LOSS_SCALE)
    }
}

// Least millionths covering the column norm. With a positive scale the
// largest possible norm is below 2^16. All products fit in 104 bits.
fn column_radius(square: u32, scale: u32) -> u64 {
    let target = square as u128 * 1_000_000_000_000;
    let mut lo = 0_u64;
    let mut hi = 65_536_000_000_u64;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let r = mid as u128;
        if r * r * (scale as u128) < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Enclose the full field error and loss of squared norm at a quarter turn.
///
/// Requires true column bounds for this orbit's domain lift, an isometric
/// reconstruction E, the generator identity AJ = EH and microscopic contraction.
/// Interpreting the norm deficit as integrated dissipation additionally
/// requires the energy identity. Overlapping intervals are inconclusive.
///
/// # Errors
/// Returns [`ZeroScale`] if the supplied denominator is zero.
pub fn quarter_turn(
    orbit: IncidentOrbit,
    columns: ColumnSquares,
) -> Result<QuarterBound, ZeroScale> {
    if columns.scale == 0 {
        return Err(ZeroScale);
    }
    Ok(enclose(orbit, columns))
}

/// Exact unit-cell profiles at resistivity 1/M², with M physical periods.
/// Sharp cells alternate +1 and −1 on successive halves. Ramps replace
/// both jumps by linear transitions of full width 1/(M√3) in cell coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GradedCell {
    /// Sharp reversal, M = 64.
    Sharp64,
    /// Critical ramp, M = 64.
    Ramp64,
    /// Sharp reversal, M = 32.
    Sharp32,
    /// Critical ramp, M = 32.
    Ramp32,
}

/// Quarter-turn comparison for the registered profiles and incident field.
///
/// The two column budgets are replayed against periodic polynomial witnesses
/// in Lean. The phase is 2π/M and the companion is 4√3 (1/4 − |s − 1/2|).
/// Physical dissipation requires a contractive realization of the cell
/// generator and the energy identity, as in [`quarter_turn`].
pub fn graded_quarter(cell: GradedCell) -> QuarterBound {
    let (orbit, visible, companion) = match cell {
        GradedCell::Sharp64 => (IncidentOrbit::Abrupt, 2, 54),
        GradedCell::Ramp64 => (IncidentOrbit::Critical, 2, 166),
        GradedCell::Sharp32 => (IncidentOrbit::Abrupt, 5, 216),
        GradedCell::Ramp32 => (IncidentOrbit::Critical, 6, 646),
    };
    enclose(
        orbit,
        ColumnSquares {
            scale: 100_000,
            visible,
            companion,
        },
    )
}

// Both callers establish a positive denominator.
fn enclose(orbit: IncidentOrbit, columns: ColumnSquares) -> QuarterBound {
    let a = column_radius(columns.visible, columns.scale);
    let b = column_radius(columns.companion, columns.scale);
    // Companion variation costs twice its peak. For the critical orbit,
    // 1/e < 0.368 and the terminal reference norm is in [0.626, 0.627].
    let (weight, norm_lo, norm_hi) = match orbit {
        IncidentOrbit::Abrupt => (1000, FIELD_SCALE, FIELD_SCALE),
        IncidentOrbit::Critical => (368, 626_000_000, 627_000_000),
    };
    let field = 2 * (1000 * a + weight * b);
    // Intersect the surviving norm with [0, 1] before squaring.
    let lo = norm_lo.saturating_sub(field);
    let sum = norm_hi + field;
    let hi = if sum < FIELD_SCALE { sum } else { FIELD_SCALE };
    QuarterBound {
        orbit,
        columns,
        field,
        lower: LOSS_SCALE - hi * hi,
        upper: LOSS_SCALE - lo * lo,
    }
}

#[cfg(test)]
mod tests;

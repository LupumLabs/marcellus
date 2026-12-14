//! Exact local mass completions for a Hall link with one or two internal amplitudes.
//!
//! These dimensionless observations belong to a separate enriched model.
//! The caller supplies their material provenance, the forward orientation
//! and the physical resistance. The prepared Hall step is unchanged.

/// Numerators in one positive scale, in the forward resistance coordinate y.
/// The endpoint tests are 1 and y − 1/2. For density p and the zero-endpoint
/// solution of −u″ = p, the mass integrates test products against p and
/// the dynamic column integrates each test against p u.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkMoments {
    /// Common denominator, also the numerator of the unit constant mass.
    pub scale: u32,
    /// Mixed mass M01.
    pub first: i32,
    /// Linear test mass M11.
    pub second: u32,
    /// Constant-load compliance W00.
    pub compliance: u32,
    /// Signed coupling W01. Reversal negates this and the first moment.
    pub coupling: i32,
}

/// A positive local pencil with a fixed normalized mass Schur complement of 1/60.
///
/// Use the endpoint mean, right minus left, and an internal coordinate a.
/// In the common scale the mass rows are (scale, first, compliance),
/// (first, second, coupling), (compliance, coupling, μ compliance).
/// The stiffness diagonal is (0, scale, compliance). Divide both forms by
/// scale before multiplying by link width and inverse resistance respectively.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkPencil {
    moments: LinkMoments,
    numerator: i128,
    denominator: i128,
}

impl LinkPencil {
    /// The exact observations used by this completion.
    pub fn moments(self) -> LinkMoments {
        self.moments
    }

    /// Normalized bubble mass μ as a positive, possibly unreduced ratio.
    pub fn bubble_mass(self) -> (i128, i128) {
        (self.numerator, self.denominator)
    }
}

/// Failed precondition for the positive completion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PencilError {
    /// The observations lack a positive common denominator.
    ZeroScale,
    /// The constant and linear tests have a singular or indefinite Gram matrix.
    NonPositiveMass,
    /// The internal stiffness would vanish.
    ZeroCompliance,
}

impl core::fmt::Display for PencilError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ZeroScale => "zero link moment scale",
            Self::NonPositiveMass => "link mass must be positive definite",
            Self::ZeroCompliance => "zero link compliance",
        })
    }
}

impl std::error::Error for PencilError {}

fn determinant(d: i128, t: i128, v: i128) -> i128 {
    d * v - t * t
}

// Contraction of (a,b) and (c,e) against the endpoint mass adjugate.
fn adjugate(d: i128, t: i128, v: i128, a: i128, b: i128, c: i128, e: i128) -> i128 {
    v * a * c - t * (a * e + b * c) + d * b * e
}

/// Complete the measured column without forming a square root or rounding.
///
/// This certifies algebraic positivity only. Physical realizability and
/// uniform conditioning across a family require separate material bounds.
///
/// # Errors
/// Rejects a zero scale, nonpositive mass determinant or zero compliance.
pub fn complete(moments: LinkMoments) -> Result<LinkPencil, PencilError> {
    let d = moments.scale as i128;
    let t = i128::from(moments.first);
    let v = moments.second as i128;
    let w = moments.compliance as i128;
    let z = i128::from(moments.coupling);
    if d == 0 {
        return Err(PencilError::ZeroScale);
    }
    let det = determinant(d, t, v);
    if det <= 0 {
        return Err(PencilError::NonPositiveMass);
    }
    if w == 0 {
        return Err(PencilError::ZeroCompliance);
    }

    // The adjugate contraction and w det are cubic in 32-bit words.
    // Even after the factor of 60, all magnitudes are below 2^105.
    let projection = adjugate(d, t, v, w, z, w, z);
    let base = w * det;
    Ok(LinkPencil {
        moments,
        numerator: 60 * projection + base,
        denominator: 60 * base,
    })
}

/// Two Dirichlet loads in the same forward coordinate and scale as `link`.
///
/// With tests ℓ = (1, y − 1/2), solve −f″ = p ℓ with zero endpoint values.
/// W integrates ℓᵀ f and Z integrates fᵀ f against the density p.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairMoments {
    /// Endpoint mass M and the first column of W.
    pub link: LinkMoments,
    /// W11, the compliance of the linear load.
    pub linear_compliance: u32,
    /// Z00, the squared mass norm of the constant-load bubble.
    pub bubble_mass: u32,
    /// Z01, the signed mass coupling of the two bubbles.
    pub bubble_coupling: i32,
}

/// Calibrated Z11 numerator in the common scale, expressed exactly as
/// `(projection + mixed² / pivot) / determinant + margin / divisor`.
///
/// Interpret divisions as rational. Widen before squaring `mixed`.
/// The factored form keeps each word within i128 even for extreme inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SecondMass {
    /// Second diagonal of W adj(M) W.
    pub projection: i128,
    /// Mixed Schur entry times det(M).
    pub mixed: i128,
    /// First Schur pivot times det(M).
    pub pivot: i128,
    /// det(M).
    pub determinant: i128,
    /// det(W).
    pub margin: i128,
    /// 140 W00.
    pub divisor: i128,
}

/// Positive four-coordinate mass in the original, unnormalized bubble basis.
///
/// In endpoint mean, difference and bubble coordinates the mass blocks
/// are [M W / W Z]. The stiffness is block diagonal with entries 0, scale
/// and W. Divide both forms by scale before applying the physical factors
/// of cell length and inverse resistance respectively.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairPencil {
    moments: PairMoments,
    second_mass: SecondMass,
}

impl PairPencil {
    /// Retained data, including both signed couplings.
    pub fn moments(self) -> PairMoments {
        self.moments
    }

    /// The calibrated diagonal in the same units as `moments().bubble_mass`.
    pub fn second_mass(self) -> SecondMass {
        self.second_mass
    }
}

/// Failed precondition for the two-load completion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairError {
    /// The common denominator vanishes.
    ZeroScale,
    /// M fails the endpoint mass test.
    NonPositiveMass,
    /// W fails the independent load test.
    NonPositiveResponse,
    /// Z00 leaves no positive mass after eliminating the endpoints.
    NonPositivePivot,
}

impl core::fmt::Display for PairError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::ZeroScale => "zero link moment scale",
            Self::NonPositiveMass => "link mass must be positive definite",
            Self::NonPositiveResponse => "link compliance must be positive definite",
            Self::NonPositivePivot => "constant-load bubble lacks positive residual mass",
        })
    }
}

impl std::error::Error for PairError {}

/// Preserve W and the signed first column of Z with normalized margin 1/140.
///
/// This checks local algebra. Material realizability, measurement error and
/// uniform conditioning across a family require independent evidence.
///
/// # Errors
/// Rejects zero scale, nonpositive M or W, or a nonpositive first Schur pivot.
pub fn complete_pair(moments: PairMoments) -> Result<PairPencil, PairError> {
    let d = moments.link.scale as i128;
    let t = i128::from(moments.link.first);
    let v = moments.link.second as i128;
    let w = moments.link.compliance as i128;
    let z = i128::from(moments.link.coupling);
    let u = moments.linear_compliance as i128;
    let p = moments.bubble_mass as i128;
    let q = i128::from(moments.bubble_coupling);
    if d == 0 {
        return Err(PairError::ZeroScale);
    }
    let mass = determinant(d, t, v);
    if mass <= 0 {
        return Err(PairError::NonPositiveMass);
    }
    let response = determinant(w, z, u);
    // Both diagonal inputs are unsigned, so a positive determinant suffices.
    if response <= 0 {
        return Err(PairError::NonPositiveResponse);
    }
    let pivot = mass * p - adjugate(d, t, v, w, z, w, z);
    if pivot <= 0 {
        return Err(PairError::NonPositivePivot);
    }
    let mixed = mass * q - adjugate(d, t, v, w, z, z, u);
    Ok(PairPencil {
        moments,
        second_mass: SecondMass {
            projection: adjugate(d, t, v, z, u, z, u),
            mixed,
            pivot,
            determinant: mass,
            margin: response,
            divisor: 140 * w,
        },
    })
}

#[cfg(test)]
mod layer_tests;

#[cfg(test)]
mod pair_layer_tests;

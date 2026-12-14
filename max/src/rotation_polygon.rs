mod compiler;
mod error;
mod replay;
mod words;

pub use compiler::{CompiledPolygonWitness, PolygonCompileError};
pub use error::{PolygonRegistrationError, PolygonReplayError, PolygonRowError};
pub use words::PolygonWord;

/// A signed magnitude in a decoded polygon certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolygonInteger {
    /// Whether to negate the magnitude. Both signs encode zero for a zero magnitude.
    pub negative: bool,
    /// The absolute value.
    pub magnitude: PolygonWord,
}

/// A vertex with two exact coordinates over a shared positive denominator.
#[derive(Clone, Copy, Debug)]
pub struct PolygonVertex {
    /// Signed numerator of the first coordinate.
    pub x: PolygonInteger,
    /// Signed numerator of the second coordinate.
    pub y: PolygonInteger,
    /// Shared denominator of the coordinates.
    pub denominator: PolygonWord,
}

/// One term of a sparse convex combination.
#[derive(Clone, Copy, Debug)]
pub struct PolygonWeight {
    /// Index in the witness vertex directory.
    pub vertex: usize,
    /// Numerator over the row denominator.
    pub numerator: PolygonInteger,
}

/// Sparse convex representation for one transported vertex.
///
/// The target for `(x, y)` at precision `b` is the transpose of the
/// registered damped planar rotation applied to the vertex,
/// `(1 - 2^-b) * (3x + 4y, -4x + 3y) / 5`.
#[derive(Clone, Copy, Debug)]
pub struct PolygonRotationRow {
    /// Shared positive denominator of the row weights.
    pub denominator: PolygonWord,
    /// Number of used entries in `terms`, from one to three.
    pub term_count: u8,
    /// Weighted vertex indices. Indices may repeat. The unused suffix is ignored.
    pub terms: [PolygonWeight; 3],
}

/// Decoded sparse polygon certificate tied to one damping precision.
#[derive(Clone, Copy, Debug)]
pub struct PolygonWitness<'a> {
    /// Precision `b` in the damping factor `1 - 2^-b`.
    pub precision: u8,
    /// Vertex directory. It must contain the exact reset anchor `(1/4, 0)`.
    pub vertices: &'a [PolygonVertex],
    /// Exactly one row per vertex, in the same order as the directory.
    pub rotation: &'a [PolygonRotationRow],
}

/// Complete rational matrix in the original `(x, y, t)` coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolygonMatrix {
    /// Nine numerators in row-major order, including structural zeros.
    pub numerator: [i64; 9],
    /// Shared positive denominator.
    pub denominator: u64,
}

/// Original rotation and reset actions and the original squared energy metric.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolygonRegistration {
    /// Precision `b` in the damping factor `1 - 2^-b`.
    pub precision: u8,
    /// Action that rotates and damps `(x, y)` while preserving `t`.
    pub rotation: PolygonMatrix,
    /// Action taking `(x, y, t)` to `(0, 0, t + x/4)`.
    pub reset: PolygonMatrix,
    /// Matrix defining the squared physical energy in the original coordinates.
    pub metric: PolygonMatrix,
}

/// Resource limits fixed at registration, before processing witness words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolygonLimits {
    /// Largest allowed damping precision, from 1 to 32.
    pub max_precision: u8,
    /// Largest allowed vertex count, from 1 to 4096.
    pub max_vertices: usize,
    /// Maximum 32-bit limbs per vertex numerator magnitude or denominator, from 1 to 4.
    pub coordinate_words: u8,
    /// Maximum 32-bit limbs per row numerator magnitude or denominator, from 1 to 10.
    pub weight_words: u8,
}

/// An admitted rotation and reset model with fixed replay limits.
#[derive(Clone, Debug)]
pub struct RotationResetPolygon {
    registration: PolygonRegistration,
    limits: PolygonLimits,
    damping: Damping,
}

#[derive(Clone, Copy, Debug)]
struct Damping {
    numerator: u64,
    rotation_denominator: u64,
}

impl RotationResetPolygon {
    /// Bind the complete original action and metric matrices before replay.
    ///
    /// The squared energy metric is the identity. The planar block of the
    /// rotation is `(1 - 2^-b) * [[3, -4], [4, 3]] / 5`. Both actions are
    /// available at every step. Equivalent rational matrix encodings are accepted.
    pub fn register(
        registration: PolygonRegistration,
        limits: PolygonLimits,
    ) -> Result<Self, PolygonRegistrationError> {
        if !limits.valid() {
            return Err(PolygonRegistrationError::Limits);
        }
        let precision = registration.precision;
        if precision == 0 || precision > limits.max_precision {
            return Err(PolygonRegistrationError::Precision);
        }
        let m = 1u64 << precision;
        let numerator = m - 1;
        let rotation_denominator = 5 * m;
        let a = 3 * numerator as i64;
        let b = 4 * numerator as i64;
        if !registration.rotation.matches(
            [a, -b, 0, b, a, 0, 0, 0, rotation_denominator as i64],
            rotation_denominator,
        ) {
            return Err(PolygonRegistrationError::Rotation);
        }
        if !registration.reset.matches([0, 0, 0, 0, 0, 0, 1, 0, 4], 4) {
            return Err(PolygonRegistrationError::Reset);
        }
        if !registration.metric.matches([1, 0, 0, 0, 1, 0, 0, 0, 1], 1) {
            return Err(PolygonRegistrationError::Metric);
        }
        Ok(Self {
            registration,
            limits,
            damping: Damping {
                numerator,
                rotation_denominator,
            },
        })
    }

    /// Return the original matrices checked at registration.
    pub const fn registration(&self) -> &PolygonRegistration {
        &self.registration
    }

    /// Return the fixed witness limits.
    pub const fn limits(&self) -> PolygonLimits {
        self.limits
    }

    /// Check the exact sparse certificate for all finite words of the registered actions.
    ///
    /// Success bounds squared energy by `17/16` times its initial value. Replay
    /// uses fixed scratch space and visits at most three terms per vertex row.
    /// The result applies to the exact maps in the registered matrices.
    #[allow(
        clippy::question_mark,
        reason = "Keep branches explicit for extraction"
    )]
    pub fn verify(&self, witness: &PolygonWitness<'_>) -> Result<(), PolygonReplayError> {
        if witness.precision != self.registration.precision {
            return Err(PolygonReplayError::Precision);
        }
        let count = witness.vertices.len();
        if count == 0 || count > self.limits.max_vertices {
            return Err(PolygonReplayError::VertexCount);
        }
        if witness.rotation.len() != count {
            return Err(PolygonReplayError::RowCount);
        }
        if let Err(error) = replay::check_vertices(witness.vertices, self.limits.coordinate_words) {
            return Err(error);
        }
        replay::check_rotation(
            witness.vertices,
            witness.rotation,
            self.limits.weight_words,
            self.damping,
        )
    }
}

impl PolygonLimits {
    fn valid(self) -> bool {
        self.max_precision != 0
            && self.max_precision <= 32
            && self.max_vertices != 0
            && self.max_vertices <= 4096
            && self.coordinate_words != 0
            && self.coordinate_words <= 4
            && self.weight_words != 0
            && self.weight_words <= 10
    }
}

impl PolygonMatrix {
    fn matches(self, numerator: [i64; 9], denominator: u64) -> bool {
        if self.denominator == 0 {
            return false;
        }
        let mut i = 0;
        while i < 9 {
            if self.numerator[i] as i128 * denominator as i128
                != numerator[i] as i128 * self.denominator as i128
            {
                return false;
            }
            i += 1;
        }
        true
    }
}

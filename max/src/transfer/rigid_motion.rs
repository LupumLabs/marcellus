use std::{fmt, num::NonZeroU64};

use crate::Axis;

/// Caller declaration for the shared Cartesian coordinates used to read torque.
///
/// Coordinates use one origin and one positive length per tick on both layouts.
/// The caller supplies their correspondence to the physical grid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RigidMotionChart {
    /// Ordinary Cartesian coordinates with no periodic wrap in the represented geometry.
    Cartesian,
    /// One common unwrapped Cartesian chart, including the chosen images of seam samples.
    /// Each native slot has one position throughout the checked transfer.
    UnwrappedPeriodic,
}

/// Location and orientation of a scalar velocity coordinate and its dual force.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RigidMotionSample {
    /// Position in integer ticks of the declared chart, in x, y, z order.
    pub position: [i64; 3],
    /// Cartesian component measured by the velocity coordinate.
    pub axis: Axis,
    /// The coordinate measures the negative direction of `axis` when true.
    pub reversed: bool,
}

/// One coefficient of native velocity in a target interpolation row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RigidMotionTerm {
    /// Index in the supplied native sample slice. Repeated indices add their coefficients.
    pub native: usize,
    /// Signed coefficient numerator over the common denominator.
    pub numerator: i64,
}

/// Interpolation row for one scalar target velocity and its conjugate integrated force.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RigidMotionRow<'a> {
    /// Target position and signed component. Its force uses the same orientation.
    pub target: RigidMotionSample,
    /// Sparse coefficients mapping native velocity coordinates into this target coordinate.
    pub terms: &'a [RigidMotionTerm],
}

/// Rigid velocity used to read a resultant or torque component from integrated work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RigidMotionProbe {
    /// Unit translation along the positive axis.
    Translation(Axis),
    /// Positive unit angular velocity about the axis through the chart origin.
    Rotation(Axis),
}

const PROBES: [RigidMotionProbe; 6] = [
    RigidMotionProbe::Translation(Axis::X),
    RigidMotionProbe::Translation(Axis::Y),
    RigidMotionProbe::Translation(Axis::Z),
    RigidMotionProbe::Rotation(Axis::X),
    RigidMotionProbe::Rotation(Axis::Y),
    RigidMotionProbe::Rotation(Axis::Z),
];

/// Refusal to certify a represented rigid-motion transfer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RigidMotionError {
    /// A row term refers outside the native sample slice.
    NativeIndex {
        /// Target row index.
        row: usize,
        /// Term index within the row.
        term: usize,
        /// Out-of-range native sample index.
        native: usize,
    },
    /// A running numerator exceeds signed 128-bit range in the supplied term order.
    ArithmeticRange {
        /// Target row index.
        row: usize,
        /// Term index within the row.
        term: usize,
        /// Probe being accumulated.
        probe: RigidMotionProbe,
    },
    /// The transferred probe value differs from the target sample's value.
    Mismatch {
        /// Target row index.
        row: usize,
        /// Probe that fails to reproduce.
        probe: RigidMotionProbe,
        /// Exact numerator computed from the native samples.
        actual: i128,
        /// Exact target numerator over the same common denominator.
        expected: i128,
    },
}

impl fmt::Display for RigidMotionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NativeIndex { row, term, native } => write!(
                f,
                "rigid-motion row {row} term {term} references absent native sample {native}"
            ),
            Self::ArithmeticRange { row, term, probe } => write!(
                f,
                "rigid-motion row {row} term {term} exceeds the numerator range for {probe:?}"
            ),
            Self::Mismatch {
                row,
                probe,
                actual,
                expected,
            } => write!(
                f,
                "rigid-motion row {row} gives {probe:?} numerator {actual}, expected {expected}"
            ),
        }
    }
}

impl std::error::Error for RigidMotionError {}

/// Exact six-probe evidence for the borrowed interpolation and the declared chart.
///
/// The transpose of these rows maps arbitrary independent integrated loads on
/// the represented target coordinates to native integrated loads. It preserves
/// work, net force and torque about any common origin in the chart. Use the
/// certified coefficients in both actions. A weighted adapter uses its own
/// quadrature to convert force densities to integrated loads before the transpose
/// and to convert back at the native coordinates when needed.
///
/// Each row represents one force component. Include every component on which
/// admissible loads can act. The evidence is for the exact supplied positions,
/// orientations and coefficients. The caller registers them to its grid, supplies
/// a common periodic lift where applicable, and accounts for application roundoff.
#[derive(Clone, Copy, Debug)]
pub struct RigidMotionTransfer<'a> {
    chart: RigidMotionChart,
    native: &'a [RigidMotionSample],
    denominator: NonZeroU64,
    rows: &'a [RigidMotionRow<'a>],
}

impl<'a> RigidMotionTransfer<'a> {
    /// Check reproduction of three translations and three rotations exactly.
    ///
    /// A probe at a sample is the projection of its rigid velocity onto the
    /// sample's signed axis. Interpolation must reproduce the target probe in
    /// every row. This checks all terms in slice order, with constant scratch
    /// and no allocation. An empty row slice represents the zero load space.
    pub fn check(
        chart: RigidMotionChart,
        native: &'a [RigidMotionSample],
        denominator: NonZeroU64,
        rows: &'a [RigidMotionRow<'a>],
    ) -> Result<Self, RigidMotionError> {
        let scale = i128::from(denominator.get());
        for (row, stencil) in rows.iter().enumerate() {
            let mut actual = [0_i128; 6];
            for (term, coefficient) in stencil.terms.iter().enumerate() {
                let sample =
                    native
                        .get(coefficient.native)
                        .ok_or(RigidMotionError::NativeIndex {
                            row,
                            term,
                            native: coefficient.native,
                        })?;
                let numerator = i128::from(coefficient.numerator);
                for ((sum, value), probe) in
                    actual.iter_mut().zip(probe_values(*sample)).zip(PROBES)
                {
                    *sum = sum
                        .checked_add(numerator * value)
                        .ok_or(RigidMotionError::ArithmeticRange { row, term, probe })?;
                }
            }
            for ((actual, target), probe) in actual
                .into_iter()
                .zip(probe_values(stencil.target))
                .zip(PROBES)
            {
                let expected = scale * target;
                if actual != expected {
                    return Err(RigidMotionError::Mismatch {
                        row,
                        probe,
                        actual,
                        expected,
                    });
                }
            }
        }
        Ok(Self {
            chart,
            native,
            denominator,
            rows,
        })
    }

    /// Chart declared for the checked native and target positions.
    pub fn chart(&self) -> RigidMotionChart {
        self.chart
    }

    /// Checked native samples in the order used by the row terms.
    pub fn native(&self) -> &'a [RigidMotionSample] {
        self.native
    }

    /// Common positive denominator of the checked interpolation coefficients.
    pub fn denominator(&self) -> NonZeroU64 {
        self.denominator
    }

    /// Checked target rows in the order of the admissible load coordinates.
    pub fn rows(&self) -> &'a [RigidMotionRow<'a>] {
        self.rows
    }
}

fn probe_values(sample: RigidMotionSample) -> [i128; 6] {
    let [x, y, z] = sample.position.map(i128::from);
    let sign = if sample.reversed { -1 } else { 1 };
    // The rotational entries are position cross signed axis. Their absolute
    // values are at most 2^63, so either scaled product fits in i128.
    match sample.axis {
        Axis::X => [sign, 0, 0, 0, sign * z, -sign * y],
        Axis::Y => [0, sign, 0, -sign * z, 0, sign * x],
        Axis::Z => [0, 0, sign, sign * y, -sign * x, 0],
    }
}

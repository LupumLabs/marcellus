use core::fmt;

use words::{
    FaceGermSide as Side, FacePolynomialSign as Sign, classify, leading_sign, open_segment,
};

mod words;

/// Exact coefficients in ascending powers of a single scale.
pub type StationaryFacePolynomial = [i32; 3];

pub const MAX_STATIONARY_FACE_PANELS: usize = 256;

/// One axial panel. All words use the family's denominator.
#[derive(Clone, Copy, Debug)]
pub struct StationaryFacePanel {
    pub end_x: i32,
    /// Constant-in-space lateral velocity on the lower and upper sides.
    pub lateral: [StationaryFacePolynomial; 2],
    /// The shared constant-in-space normal velocity.
    pub normal: StationaryFacePolynomial,
}

/// One supplied field and launch germ, evaluated at the same positive scale
/// throughout all panels. Every coordinate, time or rate here is divided by
/// the common positive denominator.
#[derive(Clone, Copy)]
pub struct StationaryFaceFamily<'a> {
    pub denominator: u32,
    /// Lower and upper axial rates, the same on every panel.
    pub axial: [StationaryFacePolynomial; 2],
    pub launch_y: StationaryFacePolynomial,
    pub launch_z: StationaryFacePolynomial,
    pub lateral_strip: [i32; 2],
    pub normal_strip: [i32; 2],
    pub deadline: i32,
    pub gate: [i32; 2],
    /// The first panel starts at x = 0.
    pub panels: &'a [StationaryFacePanel],
}

/// Duration numerators in traversal order (`Single`, or `before` and `after`).
#[derive(Clone, Copy, Debug)]
pub enum StationaryFacePanelDurations {
    Single(StationaryFacePolynomial),
    Crossing {
        before: StationaryFacePolynomial,
        after: StationaryFacePolynomial,
    },
}

/// At scale `ε` each duration is `numerator(ε) / (family.denominator * factor(ε))`.
/// The shared polynomial factor must be positive for all sufficiently small `ε > 0`.
#[derive(Clone, Copy)]
pub struct StationaryFaceSchedule<'a> {
    pub factor: StationaryFacePolynomial,
    pub durations: &'a [StationaryFacePanelDurations],
}

/// The same first-gate label holds along the verified family at every
/// sufficiently small positive scale.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StationaryFaceLimitLabel {
    Deadline,
    Hit,
    Low,
    High,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StationaryFaceLimitError {
    InvalidFamily,
    TooManyPanels,
    WrongScheduleLength,
    InvalidTimeFactor,
    InvalidLaunch,
    InvalidPanel { panel: usize },
    InvalidSegment { panel: usize },
    InvalidCrossing { panel: usize },
    OnInternalBoundary { panel: usize },
    WrongAxialEnd { panel: usize },
    LeavesStrip { panel: usize },
}

impl fmt::Display for StationaryFaceLimitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidFamily => write!(f, "invalid stationary-face family"),
            Self::TooManyPanels => {
                write!(f, "the family exceeds {MAX_STATIONARY_FACE_PANELS} panels")
            }
            Self::WrongScheduleLength => {
                write!(f, "the schedule must give durations for every panel")
            }
            Self::InvalidTimeFactor => {
                write!(f, "the schedule's time factor must be eventually positive")
            }
            Self::InvalidLaunch => {
                write!(f, "the launch must be off the face inside the open strip")
            }
            Self::InvalidPanel { panel } => {
                write!(f, "invalid field or axial boundary at panel {panel}")
            }
            Self::InvalidSegment { panel } => {
                write!(f, "invalid duration or open-side segment at panel {panel}")
            }
            Self::InvalidCrossing { panel } => write!(
                f,
                "the proposed crossing does not reach the face at panel {panel}"
            ),
            Self::OnInternalBoundary { panel } => write!(
                f,
                "panel {panel} reaches the face at an internal axial boundary"
            ),
            Self::WrongAxialEnd { panel } => write!(
                f,
                "the schedule does not reach the axial end of panel {panel}"
            ),
            Self::LeavesStrip { panel } => {
                write!(f, "the trajectory leaves the open strip at panel {panel}")
            }
        }
    }
}

impl std::error::Error for StationaryFaceLimitError {}

/// Verifies an exact schedule and classifies the first finish or inclusive
/// deadline for all sufficiently small positive scales of the supplied family.
///
/// A shared normal law applies on both sides of each panel. The launch and
/// all internal axial boundaries are strictly off the face. A finish on the face
/// is permitted. Every segment must have positive duration and remain inside
/// the open transverse strip. The returned label concerns this family.
pub fn certify_stationary_face_family(
    family: StationaryFaceFamily<'_>,
    schedule: StationaryFaceSchedule<'_>,
) -> Result<StationaryFaceLimitLabel, StationaryFaceLimitError> {
    use StationaryFaceLimitError::*;

    if family.denominator == 0
        || family.panels.is_empty()
        || family.axial.iter().any(|rate| rate[0] <= 0)
        || family.launch_z[0] != 0
        || family.deadline <= 0
        || family.gate[0] > family.gate[1]
        || family.lateral_strip[0] >= family.lateral_strip[1]
        || family.normal_strip[0] >= family.normal_strip[1]
    {
        return Err(InvalidFamily);
    }
    if family.panels.len() > MAX_STATIONARY_FACE_PANELS {
        return Err(TooManyPanels);
    }
    if family.panels.len() != schedule.durations.len() {
        return Err(WrongScheduleLength);
    }
    if sign(widen(schedule.factor)) != Sign::Positive {
        return Err(InvalidTimeFactor);
    }

    let scale = Scale {
        denominator: i128::from(family.denominator),
        factor: schedule.factor,
    };
    let strip = Strip {
        lateral: family.lateral_strip.map(|word| scale.lift([word, 0, 0])),
        normal: family.normal_strip.map(|word| scale.lift([word, 0, 0])),
    };
    let mut state = State {
        x: [0; 5],
        y: scale.lift(family.launch_y),
        z: scale.lift(family.launch_z),
        clock: [0; 5],
    };
    let mut side = sign(state.z).side().ok_or(InvalidLaunch)?;
    if !strip.contains(state.y, state.z) {
        return Err(InvalidLaunch);
    }

    let mut last_axial_boundary = 0;
    for (index, (panel, duration)) in family.panels.iter().zip(schedule.durations).enumerate() {
        if panel.end_x <= last_axial_boundary || panel.normal[0] != 0 {
            return Err(InvalidPanel { panel: index });
        }
        last_axial_boundary = panel.end_x;
        let advance = |state: &mut State, side: Side, duration| {
            if !state.advance(
                family.axial[side.index()],
                panel,
                side,
                duration,
                scale.denominator,
            ) {
                return Err(InvalidSegment { panel: index });
            }
            if !strip.contains(state.y, state.z) {
                return Err(LeavesStrip { panel: index });
            }
            Ok(())
        };
        match *duration {
            StationaryFacePanelDurations::Single(duration) => advance(&mut state, side, duration)?,
            StationaryFacePanelDurations::Crossing { before, after } => {
                advance(&mut state, side, before)?;
                if state.z != [0; 5] {
                    return Err(InvalidCrossing { panel: index });
                }
                advance(&mut state, side.opposite(), after)?;
            }
        }
        if state.x != scale.lift([panel.end_x, 0, 0]) {
            return Err(WrongAxialEnd { panel: index });
        }
        if index + 1 < family.panels.len() {
            side = sign(state.z)
                .side()
                .ok_or(OnInternalBoundary { panel: index })?;
        }
    }

    let [low, high] = family.gate.map(|word| scale.lift([word, 0, 0]));
    Ok(classify(
        sign(subtract(state.clock, scale.lift([family.deadline, 0, 0]))),
        sign(subtract(state.y, low)),
        sign(subtract(state.y, high)),
    ))
}

impl Side {
    fn index(self) -> usize {
        match self {
            Self::Lower => 0,
            Self::Upper => 1,
        }
    }

    fn opposite(self) -> Self {
        match self {
            Self::Lower => Self::Upper,
            Self::Upper => Self::Lower,
        }
    }
}

impl Sign {
    fn side(self) -> Option<Side> {
        match self {
            Self::Negative => Some(Side::Lower),
            Self::Zero => None,
            Self::Positive => Some(Side::Upper),
        }
    }
}

// All state numerators use D² times the shared time factor as denominator.
type Numerator = [i128; 5];

#[derive(Clone, Copy)]
struct Scale {
    denominator: i128,
    factor: StationaryFacePolynomial,
}

impl Scale {
    fn lift(self, word: StationaryFacePolynomial) -> Numerator {
        product(word, self.factor).map(|coefficient| coefficient * self.denominator)
    }
}

struct Strip {
    lateral: [Numerator; 2],
    normal: [Numerator; 2],
}

impl Strip {
    fn contains(&self, y: Numerator, z: Numerator) -> bool {
        fn strictly_between(value: Numerator, [low, high]: [Numerator; 2]) -> bool {
            sign(subtract(value, low)) == Sign::Positive
                && sign(subtract(high, value)) == Sign::Positive
        }
        strictly_between(y, self.lateral) && strictly_between(z, self.normal)
    }
}

struct State {
    x: Numerator,
    y: Numerator,
    z: Numerator,
    clock: Numerator,
}

impl State {
    fn advance(
        &mut self,
        axial: StationaryFacePolynomial,
        panel: &StationaryFacePanel,
        side: Side,
        duration: StationaryFacePolynomial,
        denominator: i128,
    ) -> bool {
        let dt = widen(duration);
        let next_z = add(self.z, product(panel.normal, duration));
        if !open_segment(side, sign(dt), sign(self.z), sign(next_z)) {
            return false;
        }

        self.z = next_z;
        self.x = add(self.x, product(axial, duration));
        self.y = add(self.y, product(panel.lateral[side.index()], duration));
        self.clock = add(self.clock, dt.map(|coefficient| coefficient * denominator));
        true
    }
}

fn widen([a, b, c]: StationaryFacePolynomial) -> Numerator {
    [i128::from(a), i128::from(b), i128::from(c), 0, 0]
}

// Each product coefficient has at most three i32 products. Lifting a
// coordinate multiplies this by u32. A state sums at most 512 increments.
fn product(left: StationaryFacePolynomial, right: StationaryFacePolynomial) -> Numerator {
    let mut result = [0; 5];
    for (i, left) in left.into_iter().enumerate() {
        for (j, right) in right.into_iter().enumerate() {
            result[i + j] += i128::from(left) * i128::from(right);
        }
    }
    result
}

fn add(left: Numerator, right: Numerator) -> Numerator {
    core::array::from_fn(|i| left[i] + right[i])
}

fn subtract(left: Numerator, right: Numerator) -> Numerator {
    core::array::from_fn(|i| left[i] - right[i])
}

fn sign([c0, c1, c2, c3, c4]: Numerator) -> Sign {
    leading_sign(c0, c1, c2, c3, c4)
}

impl fmt::Debug for StationaryFaceFamily<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StationaryFaceFamily")
            .field("denominator", &self.denominator)
            .field("axial", &self.axial)
            .field("launch_y", &self.launch_y)
            .field("launch_z", &self.launch_z)
            .field("lateral_strip", &self.lateral_strip)
            .field("normal_strip", &self.normal_strip)
            .field("deadline", &self.deadline)
            .field("gate", &self.gate)
            .field("panel_count", &self.panels.len())
            .finish()
    }
}

impl fmt::Debug for StationaryFaceSchedule<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StationaryFaceSchedule")
            .field("factor", &self.factor)
            .field("duration_count", &self.durations.len())
            .finish()
    }
}

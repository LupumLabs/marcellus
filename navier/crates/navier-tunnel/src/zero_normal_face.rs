use core::fmt;

/// The denominator 2^24 of exact words in a [`ZeroNormalFaceInput`].
///
/// Decoded positions, clocks, rates and slopes are in metres, seconds,
/// metres per second and inverse seconds, respectively.
pub const ZERO_NORMAL_FACE_DENOMINATOR: i64 = 16_777_216;

/// One of the two fixed held traces, expressed in the supplied face chart.
///
/// Each component is affine in its own coordinate. The intercepts apply at
/// X = 0, Y = 0 and Z = 0, respectively. Z = 0 is the shared plane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroNormalFaceMode {
    pub axial_at_origin: i64,
    pub axial_slope: i64,
    pub lateral_at_origin: i64,
    pub lateral_slope: i64,
    pub normal_at_face: i64,
    pub normal_slope: i64,
}

/// Open rectangular relative interior of the prescribed shared face.
///
/// The two supplying fluid traces cover the whole patch. Its interior is
/// clear of other live faces and physical guards. A lateral boundary touch
/// ends the scope of the patch, including on the finish plane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroNormalFacePatch {
    pub x_lower: i64,
    pub x_upper: i64,
    pub y_lower: i64,
    pub y_upper: i64,
}

/// Exact absolute physical times, in seconds after decoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroNormalFaceClock {
    pub hold_start: i64,
    pub hold_end: i64,
    pub launch: i64,
    pub deadline: i64,
}

/// A prescribed local field and an admitted launch, expressed in one chart.
///
/// For translations X = x + h and Y = y + k, translate the start, finish,
/// patch and gate together. Transport a physical law `x' = c + a*x` to
/// `X' = (c - a*h) + a*X`, and apply the same rule to Y and to the shared
/// plane using Z = z - z_face. The clock still measures physical time.
///
/// The modes are exact laws, with the held command already included. Each
/// named path uses one measurable choice of supplying cell for all three
/// components. A relaxed path uses a common convex weight instead. The
/// caller supplies the local patch and the launch itself. Applying this
/// packet to a solved tunnel requires separate field and arrival evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroNormalFaceInput {
    pub a: ZeroNormalFaceMode,
    pub b: ZeroNormalFaceMode,
    pub patch: ZeroNormalFacePatch,
    pub clock: ZeroNormalFaceClock,
    pub start_x: i64,
    pub start_y: i64,
    pub start_z: i64,
    pub finish_x: i64,
    pub gate_lower: i64,
    pub gate_upper: i64,
}

/// Conclusions about a first finish in the closed gate by the inclusive deadline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroNormalFaceVerdict {
    /// Every named and every relaxed path in scope misses the hit predicate.
    Excluded,
    /// Every named path misses the hit predicate. The relaxed trajectory which
    /// cancels the two slopes reaches the lower gate endpoint at the deadline.
    RelaxedOnlyHit,
}

/// The first obligation that prevented the local certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroNormalFaceRefusal {
    OffFaceLaunch,
    NonzeroNormalRate,
    InvalidPatch,
    InvalidClock,
    InvalidGate,
    UnsupportedTracePair,
    UncalibratedLaunch,
    NonpositiveAxialRate,
    DeadlineBeyondCalibration,
    GateBelowCalibration,
    UnprovedReferenceClearance,
}

impl fmt::Display for ZeroNormalFaceRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "zero-normal face certificate refused ({self:?})")
    }
}

impl std::error::Error for ZeroNormalFaceRefusal {}

fn product(a: i64, b: i64) -> i128 {
    i128::from(a) * i128::from(b)
}

fn scaled_difference(factor: i64, end: i64, start: i64) -> i128 {
    // The difference has magnitude at most 2^63 * (2^64 - 1).
    product(factor, end) - product(factor, start)
}

fn positive_axial(mode: ZeroNormalFaceMode, x: i64) -> bool {
    // The two terms have magnitude at most 2^87 and 2^126 respectively.
    let speed =
        product(mode.axial_at_origin, ZERO_NORMAL_FACE_DENOMINATOR) + product(mode.axial_slope, x);
    0 < speed
}

fn matching_slope(mode: ZeroNormalFaceMode) -> bool {
    i128::from(mode.axial_slope) == product(2, mode.lateral_slope)
}

/// Checks the singular-frontier certificate for one exact held face problem.
///
/// The admitted tangential family is `X' = v + a_i*X`,
/// `Y' = w + a_i*Y/2`, with `v,w > 0`, opposite nonzero slopes, positive
/// axial progress through the slab and `Y0 = (w/v)*X0` at `X0 > 0`. The
/// critical elapsed time is `(Xf-X0)/v` and the critical gate coordinate
/// is `(w/v)*Xf`. Refusals leave other cases unresolved. A finish at the
/// deadline or hold end is eligible. An attestation of relaxed attainment
/// requires strict lateral clearance through that finish.
///
/// Both accepted results exclude named hits. They allow paths which end at
/// a side or run out of time, alongside completed misses. The claim applies
/// to finishes within this local patch and the specified hold.
pub fn check_zero_normal_face(
    input: ZeroNormalFaceInput,
) -> Result<ZeroNormalFaceVerdict, ZeroNormalFaceRefusal> {
    use ZeroNormalFaceRefusal::*;
    if input.start_z != 0 {
        return Err(OffFaceLaunch);
    }
    if input.a.normal_at_face != 0 || input.b.normal_at_face != 0 {
        return Err(NonzeroNormalRate);
    }
    if !(input.patch.x_lower < input.start_x
        && input.start_x < input.finish_x
        && input.finish_x < input.patch.x_upper
        && input.patch.y_lower < input.start_y
        && input.start_y < input.patch.y_upper)
    {
        return Err(InvalidPatch);
    }
    if !(0 <= input.clock.hold_start
        && input.clock.hold_start <= input.clock.launch
        && input.clock.launch < input.clock.hold_end
        && input.clock.launch <= input.clock.deadline
        && input.clock.deadline <= input.clock.hold_end)
    {
        return Err(InvalidClock);
    }
    if input.gate_upper < input.gate_lower {
        return Err(InvalidGate);
    }

    let v = input.a.axial_at_origin;
    let w = input.a.lateral_at_origin;
    if !(0 < v
        && 0 < w
        && v == input.b.axial_at_origin
        && w == input.b.lateral_at_origin
        && product(input.a.axial_slope, input.b.axial_slope) < 0
        && matching_slope(input.a)
        && matching_slope(input.b))
    {
        return Err(UnsupportedTracePair);
    }
    if input.start_x <= 0 || product(v, input.start_y) != product(w, input.start_x) {
        return Err(UncalibratedLaunch);
    }
    if !(positive_axial(input.a, input.start_x)
        && positive_axial(input.a, input.finish_x)
        && positive_axial(input.b, input.start_x)
        && positive_axial(input.b, input.finish_x))
    {
        return Err(NonpositiveAxialRate);
    }

    let deadline = scaled_difference(v, input.clock.deadline, input.clock.launch);
    let critical_time =
        scaled_difference(ZERO_NORMAL_FACE_DENOMINATOR, input.finish_x, input.start_x);
    if critical_time < deadline {
        return Err(DeadlineBeyondCalibration);
    }
    let gate = product(v, input.gate_lower);
    let critical_y = product(w, input.finish_x);
    if gate < critical_y {
        return Err(GateBelowCalibration);
    }
    if deadline < critical_time || critical_y < gate {
        return Ok(ZeroNormalFaceVerdict::Excluded);
    }

    // The reference trajectory is increasing in Y. Together with the launch
    // margins, this bounds its entire prefix strictly inside the patch.
    if critical_y >= product(v, input.patch.y_upper) {
        return Err(UnprovedReferenceClearance);
    }
    Ok(ZeroNormalFaceVerdict::RelaxedOnlyHit)
}

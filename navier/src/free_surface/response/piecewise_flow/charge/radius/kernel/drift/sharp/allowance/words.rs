//! Input words of the drift allowance: the layer words and the untrusted
//! candidates. Every word is a canonical exact word: layer words
//! are binary64 bit patterns, candidates `RadiusWordsV1`.
use crate::free_surface::response::piecewise_flow::charge::radius::RadiusWordsV1;

/// The layer words of one along-wind mode: binary64 bit patterns of exact
/// values, `+0` or positive and finite, the split level a node of the depth
/// mesh. Held as `DriftLayer::Assumed`, by the drift allowance or as the
/// difference of the declared one, they are a PREMISE, unchecked: on every
/// time of the sharp
/// cell the allowance names, the physical drift coefficients `c(t)` (speed
/// `U`, shear `g`, jet `(J_x, U chi)`, lift kernels, surface speed `U_s`,
/// native depth, physical `h` and wavenumber `k0 |n|`) satisfy Lean
/// `layerAt_model` at these words, and the model coefficients are
/// `modelCoefficients k0 c(t)`; then `LayerAt` holds at `modelWords k0` of
/// them. Words bounding the profile at the cell's end serve only if every
/// functional grows with time on the cell (Lean `layer_ae_of_monotone`);
/// that monotonicity is part of the premise. Inside a `StepLayer` they were
/// checked against the closed forms of the laminar step profile (layer.rs),
/// which bound it at every time `0 < t <= t1` of the cell (Lean
/// `physicalLayerAt_step_full`): the premise then holds for the step
/// profile, with no monotonicity assumed. No `erfc` or profile is evaluated
/// here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DriftLayerWordsV1 {
    /// `s0`, Lean `level`: the curvature is read on `[s0, 1]`, the far
    /// moments on `[0, s0]`.
    pub level: u64,
    /// `>= ||U + h (1 - s) g||^2`, Lean `weight` (`layerWeight`).
    pub weight: u64,
    /// `>= ||Kstar U + Kstar (U chi) + J_x / ((k0 |n|)^2 h)||^2`, Lean `carry`
    /// (`physicalCarry`).
    pub carry: u64,
    /// `>= |<W, V>|`, Lean `cross`.
    pub cross: u64,
    /// `>= int_0^1 (1 - s) U^2`, Lean `speed`.
    pub speed: u64,
    /// `>= int_0^s0 (1 - s) U^2`, Lean `speedFar`.
    pub speed_far: u64,
    /// `>= int_0^1 (1 - s)^3 g^2`, Lean `shear`.
    pub shear: u64,
    /// `>= int_0^s0 (1 - s)^3 g^2`, Lean `shearFar`.
    pub shear_far: u64,
    /// `>= int_0^1 |U| sqrt(1 - s)`, Lean `mass`.
    pub mass: u64,
    /// `>=` the lift kernel norm at wavenumber `k0 |n|`, Lean `lift`.
    pub lift: u64,
    /// `>= |U_s|`, in m/s, Lean `surface`.
    pub surface: u64,
}

/// The layer word a `Layer` refusal names, in field order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DriftLayerWord {
    Weight,
    Carry,
    Cross,
    Speed,
    SpeedFar,
    Shear,
    ShearFar,
    Mass,
    Lift,
    Surface,
}

/// Untrusted words of one along-wind mode: the roots of Lean
/// `AllowanceRoots` and the allowance `a` they support.
#[derive(Clone, Copy, Debug)]
pub struct DriftModeAllowanceV1 {
    /// `>= sqrt(D)`.
    pub duration: RadiusWordsV1,
    /// `>= sqrt(|n|^2 h_m / rho_m)`.
    pub scale: RadiusWordsV1,
    /// `>= sqrt(mu_m |n| / 2)`.
    pub traction: RadiusWordsV1,
    /// `>= sqrt(M_a)`.
    pub slope: RadiusWordsV1,
    /// `>= sqrt(M_z)`.
    pub value: RadiusWordsV1,
    /// `>= sqrt(M_S)`.
    pub slopes: RadiusWordsV1,
    /// `>= sqrt(M_eta)`.
    pub height: RadiusWordsV1,
    /// `>=` the root of the leading Gram form.
    pub lead: RadiusWordsV1,
    /// `>= sqrt(g1 M_t + g1f M_N)`.
    pub speed: RadiusWordsV1,
    /// `>= sqrt((g3 M_t + g3f M_N) / 2)`.
    pub shear: RadiusWordsV1,
    /// The allowance word `a`, in sqrt(J/m^2).
    pub allowance: RadiusWordsV1,
}

/// Untrusted words of one step: the modes of `SHARP_MODES`, in order, and the
/// joint word `B`, in sqrt(J/m^2).
#[derive(Clone, Copy, Debug)]
pub struct DriftAllowanceCandidatesV1 {
    pub modes: [DriftModeAllowanceV1; 2],
    pub joint: RadiusWordsV1,
}

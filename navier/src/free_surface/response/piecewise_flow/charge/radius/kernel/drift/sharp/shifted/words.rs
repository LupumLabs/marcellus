//! The untrusted words of one shifted step and the refusals of the shifted
//! route, one per failing check.
use super::super::radius::DriftRadiusRefusal;
use crate::free_surface::response::MODES;
use crate::free_surface::response::piecewise_flow::charge::ChargeRefusal;
use crate::free_surface::response::piecewise_flow::charge::radius::{RadiusRefusal, RadiusWordsV1};

/// Untrusted words of one shifted step, per mode in catalogue order: the
/// charges `I_m` (J/m^2), the functional words `L_m` (sqrt(J/(m^2 s))), the
/// price words `rho_m`, the size words `N_m` (sqrt(J/m^2) / s) and the
/// mismatch words `Z_m`; and the uppers `S1`, `T1`, `S`, `A`, `Bl`, `Bp`,
/// `B`, `Za`, `Y` and `R_{n+1}` of the module documentation (sqrt(J/m^2)).
#[derive(Clone, Copy, Debug)]
pub struct ShiftedStepCandidatesV1 {
    pub charges: [RadiusWordsV1; MODES],
    pub functionals: [RadiusWordsV1; MODES],
    pub prices: [RadiusWordsV1; MODES],
    pub sizes: [RadiusWordsV1; MODES],
    pub mismatches: [RadiusWordsV1; MODES],
    pub charge_root: RadiusWordsV1,
    pub shift_root: RadiusWordsV1,
    pub charge_sum: RadiusWordsV1,
    pub combined_root: RadiusWordsV1,
    pub height_root: RadiusWordsV1,
    pub profile_root: RadiusWordsV1,
    pub kinematic_sum: RadiusWordsV1,
    pub mismatch_root: RadiusWordsV1,
    pub readout_root: RadiusWordsV1,
    pub next: RadiusWordsV1,
}

/// One refusal per failing check. `step` is the running index `n` of the
/// step, `mode` a catalogue index.
#[derive(Clone, Copy, Debug)]
pub enum ShiftedStepRefusal {
    /// A check the drift radius shares, refused as there:
    /// `InsufficientEntry`, `Foreign`, `Join`, `Time` and `Radius`.
    Drift(DriftRadiusRefusal),
    /// `evaluate_declared_charge` refused the packet, its dual or `Lambda`.
    Charge {
        step: usize,
        refusal: ChargeRefusal,
    },
    /// `evaluate_cell_shift` refused the packet or the restoring words.
    Shift {
        step: usize,
        refusal: ChargeRefusal,
    },
    /// `evaluate_declared_charge` refused the shift packet, its dual or `mu`.
    ShiftCharge {
        step: usize,
        refusal: ChargeRefusal,
    },
    /// `evaluate_shifted_price` refused `Lambda` or the rate words.
    Price {
        step: usize,
        refusal: ChargeRefusal,
    },
    /// `evaluate_declared_price` refused the load words `mu`.
    Size {
        step: usize,
        refusal: ChargeRefusal,
    },
    /// `I_m < modeDeclaredI (C, Lambda)`.
    InsufficientCharge {
        step: usize,
        mode: usize,
    },
    InsufficientChargeRoot {
        step: usize,
    },
    /// `D L_m^2 < modeDeclaredI (shiftPacket, mu)`.
    InsufficientFunctional {
        step: usize,
        mode: usize,
    },
    InsufficientShiftRoot {
        step: usize,
    },
    InsufficientChargeSum {
        step: usize,
    },
    InsufficientCombinedRoot {
        step: usize,
    },
    InsufficientHeightRoot {
        step: usize,
    },
    InsufficientProfileRoot {
        step: usize,
    },
    InsufficientKinematicSum {
        step: usize,
    },
    /// `rho_m^2 < D declaredKinetic (Lambda + shiftWords beta)`.
    InsufficientPrice {
        step: usize,
        mode: usize,
    },
    /// `D^2 N_m^2 < D declaredKinetic (mu)`.
    InsufficientSize {
        step: usize,
        mode: usize,
    },
    /// `Z_m < rho_m + D^2 N_m / 36`.
    InsufficientMismatch {
        step: usize,
        mode: usize,
    },
    InsufficientMismatchRoot {
        step: usize,
    },
    InsufficientNext {
        step: usize,
    },
    InsufficientReadoutRoot {
        step: usize,
    },
    /// The readout of a radius that took no step.
    Unstepped,
    /// `H < R_N + (4/81) D_k Y_k`.
    InsufficientHeight,
}

impl From<DriftRadiusRefusal> for ShiftedStepRefusal {
    fn from(value: DriftRadiusRefusal) -> Self {
        Self::Drift(value)
    }
}

impl From<RadiusRefusal> for ShiftedStepRefusal {
    fn from(value: RadiusRefusal) -> Self {
        Self::Drift(value.into())
    }
}

impl From<ChargeRefusal> for ShiftedStepRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Drift(value.into())
    }
}

impl std::fmt::Display for ShiftedStepRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "shifted radius refusal: {self:?}")
    }
}

impl std::error::Error for ShiftedStepRefusal {}

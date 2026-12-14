use super::{Circuit, Error};
use alloc::vec::Vec;

/// One face's current and integrated force/power, using its dual volume A*d.
#[derive(Debug, Clone, Copy)]
pub struct FaceState {
    pub(super) current: f64,
    pub(super) density: f64,
    pub(super) force: [f64; 3],
    pub(super) ohmic: f64,
    pub(super) electrical: f64,
    pub(super) mechanical: f64,
}
impl FaceState {
    /// Signed tail-to-head current, in amperes.
    pub fn current(self) -> f64 {
        self.current
    }
    /// Normal current density, in A/m².
    pub fn current_density(self) -> f64 {
        self.density
    }
    /// Integrated Lorentz force I*d*(n cross B), in newtons.
    pub fn lorentz_force(self) -> [f64; 3] {
        self.force
    }
    /// Ohmic heating I²/G, evaluated as I times total voltage, in watts.
    pub fn ohmic_heat(self) -> f64 {
        self.ohmic
    }
    /// Electric input I*(phi_tail - phi_head), in watts.
    pub fn electrical_power(self) -> f64 {
        self.electrical
    }
    /// Work rate u dot F performed on the fluid, in watts.
    pub fn mechanical_power(self) -> f64 {
        self.mechanical
    }
}

/// Sums over face dual segments, in watts; not automatically cell quadrature.
#[derive(Debug, Clone, Copy, Default)]
pub struct Power {
    pub(super) ohmic: f64,
    pub(super) electrical: f64,
    pub(super) mechanical: f64,
}
impl Power {
    /// Nonnegative Ohmic heating.
    pub fn ohmic_heat(self) -> f64 {
        self.ohmic
    }
    /// Electric input; for steady cells this equals net electrode electrical input.
    pub fn electrical_power(self) -> f64 {
        self.electrical
    }
    /// Lorentz work performed on the fluid.
    pub fn mechanical_power(self) -> f64 {
        self.mechanical
    }
    /// Measured `electrical - mechanical - ohmic`; ideally zero.
    pub fn balance_residual(self) -> f64 {
        self.electrical - self.mechanical - self.ohmic
    }
}

/// Owned evaluation borrowing its source geometry; fields cannot be reinstalled
/// against a different circuit by this API.
#[derive(Debug)]
pub struct CurrentState<'a> {
    pub(super) circuit: &'a Circuit,
    pub(super) faces: Vec<FaceState>,
    pub(super) rates: Vec<f64>,
    pub(super) density_rates: Vec<f64>,
    pub(super) supply: Vec<f64>,
    pub(super) power: Power,
}
impl CurrentState<'_> {
    /// Source of face ordering, endpoint incidence and geometry.
    pub fn circuit(&self) -> &Circuit {
        self.circuit
    }
    /// Face currents, forces and powers in the source face order.
    pub fn faces(&self) -> &[FaceState] {
        &self.faces
    }
    /// Cell charge accumulation rates, in C/s (= A), positive for net inflow.
    pub fn charge_rates(&self) -> &[f64] {
        &self.rates
    }
    /// Charge-density rates `-div J`, in C/(m³ s), distinct from composition.
    pub fn charge_density_rates(&self) -> &[f64] {
        &self.density_rates
    }
    /// Net electrode supply into the mesh, in amperes; positive means inflow.
    pub fn electrode_supply(&self) -> &[f64] {
        &self.supply
    }
    /// Shared current-based force/energy account.
    pub fn power(&self) -> Power {
        self.power
    }
    /// Check every cell's absolute charge accumulation against a tolerance in A.
    ///
    /// Success is a measured discrete residual check, not a potential solve or
    /// continuum certificate. Finite nonnegative tolerances are caller choices.
    pub fn check_steady(&self, tolerance_amperes: f64) -> Result<(), Error> {
        if !tolerance_amperes.is_finite() || tolerance_amperes < 0.0 {
            return Err(Error::Tolerance);
        }
        for (cell, &amperes) in self.rates.iter().enumerate() {
            if amperes.abs() > tolerance_amperes {
                return Err(Error::Continuity { cell, amperes });
            }
        }
        Ok(())
    }
}

use crate::{Circuit, Error};

/// One face's normal current and integrated force and power for its dual segment.
#[derive(Debug, Clone, Copy)]
pub struct FaceState {
    pub(crate) current: f64,
    pub(crate) density: f64,
    pub(crate) force: [f64; 3],
    pub(crate) ohmic: f64,
    pub(crate) electrical: f64,
    pub(crate) mechanical: f64,
}
impl FaceState {
    /// Signed tail-to-head current, in amperes.
    pub fn current(self) -> f64 {
        self.current
    }
    /// Signed normal current density `I / area`, in A/m².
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

/// Rounded exact sums of binary64 powers over face dual segments, in watts.
#[derive(Debug, Clone, Copy, Default)]
pub struct Power {
    pub(crate) ohmic: f64,
    pub(crate) electrical: f64,
    pub(crate) mechanical: f64,
    pub(crate) balance: f64,
}
impl Power {
    /// Nonnegative Ohmic heating.
    pub fn ohmic_heat(self) -> f64 {
        self.ohmic
    }
    /// Sum of `I * (phi_tail - phi_head)` over represented faces, in watts.
    ///
    /// In exact arithmetic, this is input from prescribed-potential electrodes
    /// minus `sum(phi_cell * charge_rate)`. With zero net inflow in every cell,
    /// it equals the electrode input. Rounded face voltage drops and power
    /// products can make those totals differ even when `check_steady(0.0)` passes.
    pub fn electrical_power(self) -> f64 {
        self.electrical
    }
    /// Lorentz work performed on the fluid.
    pub fn mechanical_power(self) -> f64 {
        self.mechanical
    }
    /// Measured `electrical - mechanical - ohmic`, retaining each exact power
    /// sum until after cancellation and rounding the balance once. Ideally zero.
    pub fn balance_residual(self) -> f64 {
        self.balance
    }
}

/// Readouts from a current evaluation, borrowing the circuit that fixes their order.
#[derive(Debug)]
pub struct CurrentState<'a> {
    pub(crate) circuit: &'a Circuit,
    pub(crate) faces: Vec<FaceState>,
    pub(crate) rates: Vec<f64>,
    pub(crate) rate_rounded_toward_zero: Vec<bool>,
    pub(crate) density_rates: Vec<f64>,
    pub(crate) supply: Vec<f64>,
    pub(crate) power: Power,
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
    /// Net inflow of represented face currents, in A per cell.
    ///
    /// The exact sum of the computed binary64 face currents rounds to
    /// nearest-even. Use [`crate::PotentialSolution::continuity_residual`] for
    /// the sum including ideal ports after a solve.
    pub fn charge_rates(&self) -> &[f64] {
        &self.rates
    }
    /// Charge-density rates `-div J`, in C/(m³ s), obtained by dividing
    /// the rounded [`Self::charge_rates`] by cell volume.
    pub fn charge_density_rates(&self) -> &[f64] {
        &self.density_rates
    }
    /// Rounded exact supply in A per electrode, in electrode index order.
    /// Positive means inflow to the mesh.
    pub fn electrode_supply(&self) -> &[f64] {
        &self.supply
    }
    /// Shared current-based force/energy account.
    pub fn power(&self) -> Power {
        self.power
    }
    /// Check each cell's absolute net inflow from represented faces, in A.
    ///
    /// The comparison uses the sum of represented binary64 currents before
    /// rounding. The reported amperes can therefore equal the tolerance even
    /// when the exact current sum exceeds it. The tolerance must be finite and
    /// nonnegative.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Tolerance`] for an invalid tolerance or
    /// [`Error::Continuity`] for the first failing cell in circuit order.
    pub fn check_steady(&self, tolerance_amperes: f64) -> Result<(), Error> {
        if !tolerance_amperes.is_finite() || tolerance_amperes < 0.0 {
            return Err(Error::Tolerance);
        }
        if let Some(cell) = first_unsteady_row(
            &self.rates,
            &self.rate_rounded_toward_zero,
            tolerance_amperes.to_bits(),
        ) {
            return Err(Error::Continuity {
                cell,
                amperes: self.rates[cell],
            });
        }
        Ok(())
    }
}

fn first_unsteady_row(
    rates: &[f64],
    rounded_toward_zero: &[bool],
    tolerance: u64,
) -> Option<usize> {
    // The producer and the tolerance check supply finite words. Clearing the
    // sign bit orders their magnitudes, including either sign of zero.
    const MAGNITUDE: u64 = 0x7fff_ffff_ffff_ffff;
    let tolerance = tolerance & MAGNITUDE;
    let mut cell = 0;
    while cell < rates.len() {
        let magnitude = rates[cell].to_bits() & MAGNITUDE;
        if magnitude > tolerance || (magnitude == tolerance && rounded_toward_zero[cell]) {
            return Some(cell);
        }
        cell += 1;
    }
    None
}

#[cfg(any(test, feature = "cert"))]
use max::Node;
use max::PotentialSolution;

use crate::EnergyLedger;
#[cfg(any(test, feature = "cert"))]
use crate::signed_current_replay::{
    ReplayLimits,
    midpoint::{FaceInput, MidpointError, MidpointModel},
};

/// Measured data for an accepted step.
///
/// The electrical solution borrows the model's circuit. The receipt can be
/// retained across later advances of the state.
///
/// ```compile_fail,E0616
/// fn rewrite_step(receipt: &mut mhd::StepReceipt<'_>) {
///     receipt.step = 0;
/// }
/// ```
#[derive(Debug)]
pub struct StepReceipt<'a> {
    pub(super) source_time: f64,
    pub(super) endpoint_time: f64,
    pub(super) step: u64,
    pub(super) coupling_iterations: u32,
    pub(super) max_momentum_residual: f64,
    pub(super) max_divergence: f64,
    pub(super) energy: EnergyLedger,
    pub(super) cell_ohmic_heat: Vec<f64>,
    pub(super) electric: PotentialSolution<'a>,
    pub(super) duration: f64,
    pub(super) energy_balance_ceiling: f64,
}

impl<'a> StepReceipt<'a> {
    /// Stored time of the source state, in s.
    pub const fn source_time(&self) -> f64 {
        self.source_time
    }

    /// Rounded time of the installed velocity and pressure, in s.
    pub const fn endpoint_time(&self) -> f64 {
        self.endpoint_time
    }

    /// Monotone installed step number, starting at one.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// Number of Stokes trials needed to accept this endpoint.
    pub const fn coupling_iterations(&self) -> u32 {
        self.coupling_iterations
    }

    /// Maximum momentum residual with the accepted endpoint's own Lorentz load, in m/s².
    pub const fn max_momentum_residual(&self) -> f64 {
        self.max_momentum_residual
    }

    /// Maximum measured absolute divergence, in 1/s.
    pub const fn max_divergence(&self) -> f64 {
        self.max_divergence
    }

    /// Volume-weighted energy and work measurements.
    pub const fn energy(&self) -> &EnergyLedger {
        &self.energy
    }

    /// Allocated Ohmic energy in J, in native cell order.
    ///
    /// Each cell rounds half the timestep times the exact sum of its incident
    /// endpoint face-power words, once to nearest with ties to even.
    pub fn cell_ohmic_heat(&self) -> &[f64] {
        &self.cell_ohmic_heat
    }

    /// Take the cell energies in native order without copying them.
    pub fn into_cell_ohmic_heat(self) -> Vec<f64> {
        self.cell_ohmic_heat
    }

    /// Endpoint potential, signed current, force, heating rate and continuity data.
    pub fn electric(&self) -> &PotentialSolution<'a> {
        &self.electric
    }

    /// Timestep supplied to the accepted solve and energy accounting, in seconds.
    pub const fn duration(&self) -> f64 {
        self.duration
    }

    /// Outward upper bound on the exact full-step energy balance magnitude, in J.
    pub const fn energy_balance_ceiling(&self) -> f64 {
        self.energy_balance_ceiling
    }

    #[cfg(any(test, feature = "cert"))]
    /// Prepare the exact midpoint-heat verifier for this accepted electrical endpoint.
    ///
    /// The current unit is `2^current_exponent` amperes. The verifier uses the exact
    /// reciprocals of the circuit's stored binary64 conductances and the original
    /// timestep. The prepared model owns its encoded operands.
    ///
    /// Successful replay bounds heat from `j - c*`, where `j` is the signed
    /// endpoint current and `c*` is the unique minimum-resistance-energy
    /// correction satisfying `B c* = B j` for the circuit incidence `B`.
    /// [`Self::cell_ohmic_heat`] records the binary64 allocation from `j`.
    ///
    /// # Errors
    ///
    /// Refuses unsupported dimensions, allocations, or a model whose exact
    /// operands need wider current or resistance words.
    pub fn midpoint_replay(
        &self,
        current_exponent: i16,
        limits: ReplayLimits,
    ) -> Result<MidpointModel, MidpointError> {
        let currents = self.electric.currents();
        let circuit = currents.circuit();
        let faces = circuit
            .faces()
            .iter()
            .zip(currents.faces())
            .enumerate()
            .map(|(index, (face, state))| {
                let (Node::Cell(tail), Node::Cell(head)) = (face.tail, face.head) else {
                    return Err(MidpointError::Topology { face: index });
                };
                Ok(FaceInput {
                    tail,
                    head,
                    current: state.current(),
                })
            });
        MidpointModel::bind(
            circuit.volumes().len(),
            faces,
            circuit.conductances(),
            self.duration,
            current_exponent,
            limits,
        )
    }
}

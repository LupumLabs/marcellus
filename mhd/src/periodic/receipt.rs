use max::{Node, PotentialSolution};

use crate::EnergyLedger;
use crate::signed_current_replay::{
    ReplayLimits,
    midpoint::{FaceInput, MidpointError, MidpointModel},
};

/// Measured data for an accepted step.
///
/// The electrical solution borrows the model's circuit. The receipt can be
/// retained across later advances of the state.
#[derive(Debug)]
pub struct StepReceipt<'a> {
    /// Stored time of the source state, in s.
    pub source_time: f64,
    /// Rounded time of the installed velocity and pressure, in s.
    pub endpoint_time: f64,
    /// Monotone installed step number, starting at one.
    pub step: u64,
    /// Number of Stokes trials needed to accept this endpoint.
    pub coupling_iterations: u32,
    /// Maximum momentum residual with the accepted endpoint's own Lorentz load, in m/s².
    pub max_momentum_residual: f64,
    /// Maximum measured absolute divergence, in 1/s.
    pub max_divergence: f64,
    /// Volume-weighted energy and work measurements.
    pub energy: EnergyLedger,
    /// Allocated Ohmic energy in J, in native cell order.
    ///
    /// Each cell rounds half the timestep times the exact sum of its incident
    /// endpoint face-power words, once to nearest with ties to even.
    pub cell_ohmic_heat: Vec<f64>,
    pub(super) electric: PotentialSolution<'a>,
    pub(super) duration: f64,
    pub(super) energy_balance_ceiling: f64,
}

impl<'a> StepReceipt<'a> {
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

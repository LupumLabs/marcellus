use std::fmt;

use crate::{Circuit, PotentialInputs, PotentialSolution, SolveError, SolveOptions};

mod enclosure;
mod forest;

/// A closed interval with finite binary64 endpoints in watts.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct WattInterval {
    lower: f64,
    upper: f64,
}

impl WattInterval {
    /// Lower endpoint, rounded outward.
    pub fn lower(self) -> f64 {
        self.lower
    }

    /// Upper endpoint, rounded outward.
    pub fn upper(self) -> f64 {
        self.upper
    }
}

/// Total heating bounds in watts for the represented discrete circuit.
///
/// [`Self::steady_heat`] encloses the exact steady heating rate.
/// [`Self::reported_error`] encloses the signed difference between the measured
/// binary64 heat and that steady value. A watt budget is certified when the
/// steady upper endpoint is at or below the budget.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct HeatCertificate {
    replay_heat: WattInterval,
    steady_heat: WattInterval,
    reported_error: WattInterval,
    reported_heat: f64,
    gap_upper: f64,
}

impl HeatCertificate {
    /// Heat interval for exact constitutive replay at the accepted potential, in watts.
    pub fn replay_heat(self) -> WattInterval {
        self.replay_heat
    }

    /// Total steady heat interval for the exact discrete circuit, in watts.
    pub fn steady_heat(self) -> WattInterval {
        self.steady_heat
    }

    /// Signed error interval for reported heat minus exact steady heat, in watts.
    pub fn reported_error(self) -> WattInterval {
        self.reported_error
    }

    /// The original potential solution's binary64 total heat word, in watts.
    pub fn reported_heat(self) -> f64 {
        self.reported_heat
    }

    /// Upper bound on the squared resistance-weighted replay current error, in watts.
    pub fn gap_upper(self) -> f64 {
        self.gap_upper
    }
}

/// Refusal to certify heat for an accepted potential solution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeatCertificateError {
    /// Scratch allocation failed.
    Allocation,
    /// The zero-port certificate was requested with a nonzero ideal-port current.
    NonzeroPort {
        /// Cell carrying the first nonzero port in cell order.
        cell: usize,
    },
    /// A floating component's exact prescribed port inflow does not sum to zero.
    IncompatiblePorts {
        /// Lowest cell index of the incompatible component.
        cell: usize,
    },
    /// Exact witness arithmetic exceeded its supported range.
    WitnessRange {
        /// Cell at which witness arithmetic exceeded its range.
        cell: usize,
    },
    /// The independent witness check found an exact mismatch in cell continuity.
    WitnessImbalance {
        /// Cell whose witness outflow differs from the prescribed inflow.
        cell: usize,
    },
    /// Enclosure arithmetic exceeded its supported range.
    EnclosureRange {
        /// Offending face when the failure concerns a face contribution.
        face: Option<usize>,
    },
}

impl fmt::Display for HeatCertificateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Allocation => write!(f, "could not allocate heat certificate scratch space"),
            Self::NonzeroPort { cell } => write!(f, "nonzero ideal current port at cell {cell}"),
            Self::IncompatiblePorts { cell } => {
                write!(
                    f,
                    "incompatible ideal current ports in floating component at cell {cell}"
                )
            }
            Self::WitnessRange { cell } => {
                write!(f, "witness arithmetic out of range at cell {cell}")
            }
            Self::WitnessImbalance { cell } => {
                write!(
                    f,
                    "witness outflow differs from prescribed inflow at cell {cell}"
                )
            }
            Self::EnclosureRange { face: Some(face) } => {
                write!(f, "heat enclosure arithmetic out of range at face {face}")
            }
            Self::EnclosureRange { face: None } => write!(f, "total heat enclosure out of range"),
        }
    }
}

impl std::error::Error for HeatCertificateError {}

/// An accepted measured solution paired with the outcome of its heat certificate.
#[derive(Debug)]
pub struct HeatCheckedSolution<'a> {
    solution: PotentialSolution<'a>,
    certificate: Result<HeatCertificate, HeatCertificateError>,
}

impl<'a> HeatCheckedSolution<'a> {
    /// The original measured solution, available after either certificate outcome.
    pub fn solution(&self) -> &PotentialSolution<'a> {
        &self.solution
    }

    /// The heat enclosure or the reason certification was refused.
    pub fn certificate(&self) -> Result<HeatCertificate, HeatCertificateError> {
        self.certificate
    }

    /// Take ownership of the measured solution and its certificate outcome.
    pub fn into_parts(
        self,
    ) -> (
        PotentialSolution<'a>,
        Result<HeatCertificate, HeatCertificateError>,
    ) {
        (self.solution, self.certificate)
    }
}

impl Circuit {
    /// Solve once using the measured tolerance, then attempt to certify total heat.
    ///
    /// The certificate's exact circuit treats stored conductances, motional voltage
    /// words computed by the evaluator, and supplied electrode potentials as exact
    /// binary rationals. Replay uses those words and the accepted cell potentials.
    /// The reported-error interval includes the difference between the exact replay
    /// and the binary64 heat returned by the measured solution.
    ///
    /// Certification requires every ideal-port current to be exactly zero. For
    /// prescribed inflow, use [`Self::solve_potential_with_port_heat_certificate`].
    /// A certificate refusal is available through [`HeatCheckedSolution::certificate`].
    ///
    /// # Errors
    ///
    /// Returns a [`SolveError`] when [`Self::solve_potential`] refuses the solve.
    pub fn solve_potential_with_heat_certificate(
        &self,
        input: PotentialInputs<'_>,
        options: SolveOptions,
    ) -> Result<HeatCheckedSolution<'_>, SolveError> {
        let solution = self.solve_potential(input, options)?;
        let certificate = match first_nonzero_port(input.boundary_inflow) {
            Some(cell) => Err(HeatCertificateError::NonzeroPort { cell }),
            None => self.certify_zero_port_heat(input, &solution),
        };
        Ok(HeatCheckedSolution {
            solution,
            certificate,
        })
    }

    /// Solve once, then attempt to certify total heating with ideal ports.
    ///
    ///
    /// This uses the exact replay model of [`Self::solve_potential_with_heat_certificate`]
    /// and treats the supplied port currents as exact binary rationals. Each floating
    /// component must have exactly zero total port inflow. Electrode-anchored components
    /// may exchange net current with the electrodes. Heat covers represented faces.
    /// The original measured solution remains available on certificate refusal, including
    /// when the exact load is incompatible but the measured solve accepted it.
    /// A zero replay gap certifies steady heat from replay alone. The resistance norm
    /// can still bound heat if port-flow tightening runs out of scratch space or
    /// exceeds the supported arithmetic range.
    /// Zero port loads use the zero-port certificate.
    ///
    /// # Errors
    ///
    /// Returns a [`SolveError`] when [`Self::solve_potential`] refuses the solve.
    pub fn solve_potential_with_port_heat_certificate(
        &self,
        input: PotentialInputs<'_>,
        options: SolveOptions,
    ) -> Result<HeatCheckedSolution<'_>, SolveError> {
        let solution = self.solve_potential(input, options)?;
        let certificate = match first_nonzero_port(input.boundary_inflow) {
            None => self.certify_zero_port_heat(input, &solution),
            Some(_) => match forest::PortForest::new(solution.currents(), input.boundary_inflow) {
                Ok(forest) => enclosure::enclose_with_ports(input, &solution, forest),
                Err(error) => Err(error),
            },
        };
        Ok(HeatCheckedSolution {
            solution,
            certificate,
        })
    }

    fn certify_zero_port_heat(
        &self,
        input: PotentialInputs<'_>,
        solution: &PotentialSolution<'_>,
    ) -> Result<HeatCertificate, HeatCertificateError> {
        let witness = forest::witness(solution.currents())?;
        enclosure::enclose(input, solution, witness)
    }
}

fn first_nonzero_port(ports: &[f64]) -> Option<usize> {
    let mut cell = 0;
    while cell < ports.len() {
        if ports[cell] != 0.0 {
            return Some(cell);
        }
        cell += 1;
    }
    None
}

mod branch_probe;
pub use branch_probe::{
    BranchHeatCutoff, BranchHeatDecision, BranchHeatProbeCertificate, BranchHeatProbeError,
    BranchHeatProbes, BranchHeatRun,
};

#[cfg(test)]
mod tests {
    use super::first_nonzero_port;

    #[test]
    fn first_nonzero_port_skips_signed_zeros_but_keeps_subnormals() {
        let tiny = f64::from_bits(1);
        assert_eq!(first_nonzero_port(&[]), None);
        assert_eq!(first_nonzero_port(&[0.0, -0.0]), None);
        assert_eq!(first_nonzero_port(&[-0.0, 0.0, tiny, -tiny]), Some(2));
        assert_eq!(first_nonzero_port(&[0.0, -tiny, tiny]), Some(1));
    }
}

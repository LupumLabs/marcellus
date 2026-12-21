use max::{CurrentState, FaceState, PotentialSolution};
use navier::cartesian::{Axis3, Grid3, Stokes3EnergyMeasurement, Stokes3Error};
use num_bigint::{BigInt, BigUint};

use crate::binary64::{nearest, units};
use crate::error::finite;
use crate::{ArithmeticStage, EnergyCheck, Error, StepBudget};

mod electromagnetic;

/// Binary64 energy and work measurements for an accepted step, all in joules.
/// Navier applies density, cell volume and any timestep factor to its exact
/// discrete Stokes sums before rounding each physical channel to nearest-even.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct EnergyLedger {
    /// Kinetic energy of the source velocity.
    pub kinetic_before: f64,
    /// Kinetic energy of the installed velocity.
    pub kinetic_after: f64,
    /// Nonnegative backward-Euler temporal loss.
    pub temporal_dissipation: f64,
    /// Nonnegative viscous loss integrated over the step, rounded once from
    /// the density-scaled native stencil sum.
    pub viscous_dissipation: f64,
    /// Total Ohmic energy allocated to cells, rounded once from the exact
    /// sum of the stored per-cell energy words. The heat-transfer check
    /// compares this value with [`Self::circuit_heat`].
    pub ohmic_heat: f64,
    /// Total circuit Ohmic energy, rounded once after integrating the stored face powers.
    pub circuit_heat: f64,
    /// Signed electromagnetic work on the fluid, rounded once after integrating the stored mechanical face powers.
    pub lorentz_work: f64,
    /// Signed Navier force work after transpose scatter and mass conversion.
    pub native_force_work: f64,
    /// Signed work of the potential against the remaining current residual,
    /// measured as the timestep times Max’s reported continuity-residual power.
    pub current_residual_work: f64,
    /// Signed pressure work paired with the binary64 divergence rows.
    pub pressure_work: f64,
    /// Signed work of the binary64 momentum residual rows against the installed velocity.
    pub momentum_residual_work: f64,
    /// Nearest-even signed residual of kinetic change plus temporal, viscous
    /// and allocated Ohmic losses. The comparison to the step limit uses the
    /// exact balance of the native velocity, coefficient and cell-heat words.
    pub balance: f64,
}

/// Close the candidate measured with its own Lorentz acceleration. For the
/// exact full-step balance B and a binary64 limit L, ceil(|B|) <= L iff
/// |B| <= L, including excesses whose nearest-even projection is exactly L.
pub(crate) fn account(
    grid: &Grid3,
    solution: &PotentialSolution<'_>,
    fluid: &Stokes3EnergyMeasurement,
    limit: f64,
    budget: &mut StepBudget,
) -> Result<(EnergyLedger, f64, Vec<f64>), Error> {
    let energy = |value| finite(value, ArithmeticStage::Energy);
    let timestep = fluid.timestep();
    let circuit =
        electromagnetic::CircuitWork::measure(solution.currents().faces(), timestep, budget)?;
    budget.check_cancellation()?;
    let circuit_heat = energy(circuit.ohmic)?;
    let lorentz_work = energy(circuit.mechanical)?;
    let native_force_work = energy(fluid.force_joules)?;
    circuit.check(limit)?;
    check(
        EnergyCheck::ForceTransfer,
        native_force_work - lorentz_work,
        limit,
    )?;

    let cell_heat = allocate_heat(grid, solution.currents(), timestep, budget)?;
    let balance = fluid.energy_balance(&cell_heat, &mut budget.fluid)?;
    budget.check_cancellation()?;
    let ohmic_heat = energy(balance.additional_joules)?;
    check(EnergyCheck::HeatTransfer, ohmic_heat - circuit_heat, limit)?;
    let current_residual_work = energy(timestep * solution.continuity_residual_power())?;
    if balance.magnitude_ceiling > limit {
        return Err(Error::Energy {
            check: EnergyCheck::Step,
            joules: balance.magnitude_ceiling.copysign(balance.joules),
            limit,
        });
    }
    let ledger = EnergyLedger {
        kinetic_before: energy(fluid.kinetic_before_joules())?,
        kinetic_after: energy(fluid.kinetic_after_joules())?,
        temporal_dissipation: energy(fluid.temporal_joules())?,
        viscous_dissipation: energy(balance.viscous_joules)?,
        ohmic_heat,
        circuit_heat,
        lorentz_work,
        native_force_work,
        current_residual_work,
        pressure_work: energy(fluid.pressure_joules)?,
        momentum_residual_work: energy(fluid.residual_joules)?,
        balance: balance.joules,
    };
    Ok((ledger, balance.magnitude_ceiling, cell_heat))
}

/// Round h/2 times the sum of all six incident face-power words once per cell.
fn allocate_heat(
    grid: &Grid3,
    currents: &CurrentState<'_>,
    timestep: f64,
    budget: &StepBudget,
) -> Result<Vec<f64>, Error> {
    // Navier debits each deposited cell while closing the balance. Check the
    // whole allowance before constructing deposits, without spending it here.
    let cells = u64::try_from(grid.cells()).map_err(|_| Stokes3Error::Work)?;
    budget.require_work(cells)?;
    let mut heat = Vec::new();
    heat.try_reserve_exact(grid.cells())
        .map_err(|_| Error::Allocation)?;
    for deposit in cell_deposits(grid, currents.faces(), timestep, budget) {
        heat.push(deposit?);
    }
    Ok(heat)
}

fn cell_deposits<'a>(
    grid: &'a Grid3,
    faces: &'a [FaceState],
    timestep: f64,
    budget: &'a StepBudget,
) -> impl ExactSizeIterator<Item = Result<f64, Error>> + 'a {
    let h = units(timestep);
    let one = BigUint::from(1_u8);
    (0..grid.cells()).map(move |cell| {
        budget.check_cancellation()?;
        let mut watts = BigInt::default();
        for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
            let offset = axis.index() * grid.cells();
            let tail = grid.neighbor(cell, axis, false).expect("admitted cell");
            for index in [offset + cell, offset + tail] {
                watts += units(faces[index].ohmic_heat());
            }
        }
        finite(nearest(watts * &h, &one, -2149), ArithmeticStage::Energy)
    })
}

fn check(check: EnergyCheck, joules: f64, limit: f64) -> Result<(), Error> {
    finite(joules, ArithmeticStage::Energy)?;
    if joules.abs() > limit {
        return Err(Error::Energy {
            check,
            joules,
            limit,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use crate::{
        Axis3, Grid3, GridLimits, PeriodicMhd3, SolveOptions, StepBudget, StepLimits, Stokes3Limits,
    };

    #[test]
    fn viscous_loss_retains_subnormal_native_work_in_the_step_receipt() {
        let grid = Grid3::new(
            [4; 3],
            [4.0; 3],
            GridLimits {
                cells: 64,
                faces: 192,
            },
        )
        .unwrap();
        let velocity = grid
            .faces()
            .map(|face| {
                if face.axis() == Axis3::X {
                    [1.0, -1.0, 1.0, -1.0][grid.coordinates(face.tail()).unwrap()[1]]
                } else {
                    0.0
                }
            })
            .collect();
        let density = 2.0_f64.powi(1017);
        let viscosity = 5.0 * 2.0_f64.powi(-484);
        let model = PeriodicMhd3::new(grid, density, viscosity, &[1.0; 192], [0.0; 3]).unwrap();
        let mut state = model.state(velocity, 0.0, 0.0).unwrap();
        let limits = StepLimits {
            fluid: Stokes3Limits {
                workspace_values: 100_000,
                momentum: 1e-12,
                divergence: 1e-12,
                velocity_imaginary: 1e-12,
                pressure_imaginary: 1e-12,
                work_balance: 1e-9,
            },
            electric: SolveOptions {
                tolerance_amperes: 1e-12,
                max_iterations: 200,
            },
            coupling_iterations: NonZeroU32::new(1).unwrap(),
            energy_joules: 1e-9,
        };
        let receipt = state
            .advance(2.0_f64.powi(-600), limits, &mut StepBudget::new(1_000_000))
            .unwrap();

        // The installed shear has 64 y-differences of magnitude 2 in unit cells.
        assert_eq!(receipt.energy.viscous_dissipation, 5.0 * 2.0_f64.powi(-59));
    }
    fn unit_circuit() -> (Grid3, max::Circuit) {
        use max::{Axis, Circuit, Face, Limits, Node};

        let grid = Grid3::new(
            [3; 3],
            [3.0; 3],
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        let faces = grid
            .faces()
            .map(|f| Face {
                tail: Node::Cell(f.tail()),
                head: Node::Cell(f.head()),
                axis: [Axis::X, Axis::Y, Axis::Z][f.axis().index()],
                distance: 1.0,
                area: 1.0,
                conductivity: 1.0,
            })
            .collect();
        let circuit = Circuit::new(
            vec![1.0; 27],
            0,
            faces,
            Limits {
                cells: 27,
                electrodes: 0,
                faces: 81,
            },
        )
        .unwrap();
        (grid, circuit)
    }

    fn unit_currents(circuit: &max::Circuit) -> max::CurrentState<'_> {
        circuit
            .evaluate(max::Inputs {
                cell_potential: &[0.0; 27],
                electrode_potential: &[],
                velocity: &[[1.0, 0.0, 0.0]; 81],
                magnetic_induction: &[[0.0, 1.0, 0.0]; 81],
            })
            .unwrap()
    }

    #[test]
    fn cancelled_heat_phase_precedes_insufficient_funds_and_cell_deposits() {
        use crate::{Error, Stokes3Cancellation, Stokes3Error};
        let (grid, circuit) = unit_circuit();
        let currents = unit_currents(&circuit);
        for credits in [0, 26, 27] {
            let token = Stokes3Cancellation::default();
            let budget = StepBudget::with_cancellation(credits, token.clone());
            let work = super::electromagnetic::CircuitWork::measure(currents.faces(), 1.0, &budget)
                .unwrap();
            assert_eq!(work.ohmic, 27.0);
            work.check(0.0).unwrap();
            token.cancel();
            assert!(matches!(
                super::allocate_heat(&grid, &currents, 1.0, &budget),
                Err(Error::Fluid(Stokes3Error::Cancelled))
            ));
            assert!(matches!(
                super::electromagnetic::CircuitWork::measure(currents.faces(), 1.0, &budget),
                Err(Error::Fluid(Stokes3Error::Cancelled))
            ));
            assert_eq!(budget.remaining(), credits);
        }
    }
    #[test]
    fn cancelled_circuit_scan_stops_between_two_loaded_faces() {
        use crate::{Error, Stokes3Cancellation, Stokes3Error};
        let (grid, circuit) = unit_circuit();
        let currents = unit_currents(&circuit);
        let loaded_faces = &currents.faces()[2 * grid.cells()..];
        assert_eq!(loaded_faces[0].ohmic_heat(), 1.0);
        let token = Stokes3Cancellation::default();
        let budget = StepBudget::with_cancellation(27, token.clone());
        let mut visited = 0;
        let faces = loaded_faces.iter().inspect(|_| {
            visited += 1;
            if visited == 2 {
                token.cancel();
            }
        });
        assert!(matches!(
            super::electromagnetic::CircuitWork::measure(faces, 1.0, &budget),
            Err(Error::Fluid(Stokes3Error::Cancelled))
        ));
        assert_eq!(visited, 2);
        assert_eq!(budget.remaining(), 27);
    }

    #[test]
    fn cancelled_heat_iteration_stops_after_a_real_deposit() {
        use crate::{Error, Stokes3Cancellation, Stokes3Error};
        let (grid, circuit) = unit_circuit();
        let currents = unit_currents(&circuit);
        let token = Stokes3Cancellation::default();
        let budget = StepBudget::with_cancellation(27, token.clone());
        let mut deposits = super::cell_deposits(&grid, currents.faces(), 1.0, &budget);
        assert_eq!(deposits.next().unwrap().unwrap(), 1.0);
        token.cancel();
        assert!(matches!(
            deposits.next(),
            Some(Err(Error::Fluid(Stokes3Error::Cancelled)))
        ));
        assert_eq!(deposits.len(), grid.cells() - 2);
        assert_eq!(budget.remaining(), 27);
    }
}

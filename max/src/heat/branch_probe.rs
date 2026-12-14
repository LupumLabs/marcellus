use std::fmt;

use crate::error::zeros;
use crate::{Circuit, Error, Field, PotentialInputs, SolveError, SolveOptions};

use super::{HeatCertificateError, WattInterval, enclosure};

mod cutoff;

/// Two conductance changes to a single face on one prescribed voltage drive.
#[derive(Clone, Copy, Debug)]
pub struct BranchHeatProbes<'a> {
    /// Marked face in the common immutable face order.
    pub face: usize,
    /// Circuit with the smaller increase in the marked conductance.
    pub weaker: &'a Circuit,
    /// Circuit with the larger increase in the marked conductance.
    pub stronger: &'a Circuit,
    /// Prescribed volts per electrode, borrowed by all three solves.
    pub electrode_potential: &'a [f64],
}

/// Which solve or circuit a probe diagnostic concerns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BranchHeatRun {
    /// Unedited circuit.
    Baseline,
    /// Circuit with the smaller conductance increase.
    Weaker,
    /// Circuit with the larger conductance increase.
    Stronger,
}

impl fmt::Display for BranchHeatRun {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Baseline => "baseline",
            Self::Weaker => "weaker probe",
            Self::Stronger => "stronger probe",
        })
    }
}

/// Comparison of the baseline marked heat with the requested watt limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BranchHeatDecision {
    /// The certified upper endpoint is at or below the limit.
    AtOrBelow,
    /// The certified lower endpoint is strictly above the limit.
    Above,
    /// The available bounds leave the comparison unresolved.
    Inconclusive,
}

/// A rational cutoff for normalized marked-face compliance, between zero and one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchHeatCutoff {
    numerator: u32,
    denominator: u32,
}

impl BranchHeatCutoff {
    /// Construct a cutoff in `[0, 1]` and store the fraction in lowest terms.
    pub const fn new(numerator: u32, denominator: u32) -> Option<Self> {
        if denominator == 0 || numerator > denominator {
            return None;
        }
        let (mut divisor, mut remainder) = (denominator, numerator);
        while remainder != 0 {
            (divisor, remainder) = (remainder, divisor % remainder);
        }
        Some(Self {
            numerator: numerator / divisor,
            denominator: denominator / divisor,
        })
    }
}

/// Baseline marked-face heat certified from three total-power enclosures.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BranchHeatProbeCertificate {
    marked_heat: WattInterval,
    decision: BranchHeatDecision,
}

impl BranchHeatProbeCertificate {
    /// Enclosure of the exact baseline marked-face Ohmic heat, in watts.
    pub const fn marked_heat(self) -> WattInterval {
        self.marked_heat
    }

    /// Classification at the requested limit. Certified equality is at or below.
    pub const fn decision(self) -> BranchHeatDecision {
        self.decision
    }
}

/// Refusal to bind, solve or infer heat from the conductance probes.
#[derive(Clone, Debug, PartialEq)]
pub enum BranchHeatProbeError {
    /// Marked face is outside the baseline circuit.
    MarkedFace {
        /// Supplied face index.
        face: usize,
    },
    /// The watt limit must be finite and nonnegative.
    Limit,
    /// Cell, electrode or face counts differ from the baseline.
    Shape {
        /// Probe whose circuit has the wrong shape.
        run: BranchHeatRun,
    },
    /// A cell volume differs from the baseline.
    Volume {
        /// Probe whose volume changed.
        run: BranchHeatRun,
        /// Cell in the common order.
        cell: usize,
    },
    /// Ordered endpoints, normal, area or distance differ from the baseline.
    FaceGeometry {
        /// Probe whose geometry changed.
        run: BranchHeatRun,
        /// Face in the common order.
        face: usize,
    },
    /// An unmarked face changed conductivity or stored conductance.
    UnmarkedChange {
        /// Probe with the extra edit.
        run: BranchHeatRun,
        /// Changed face in the common order.
        face: usize,
    },
    /// The actual stored marked conductances must strictly increase across the three runs.
    ConductanceOrder,
    /// Cutoff certification requires a positive drive level and every voltage at zero or that level.
    CutoffDrive,
    /// Scratch allocation failed.
    Allocation,
    /// One of the three potential solves refused.
    Solve {
        /// Refusing solve.
        run: BranchHeatRun,
        /// Original solver error.
        error: SolveError,
    },
    /// One of the three accepted solves could not certify total steady heat.
    Heat {
        /// Run with the failed certificate.
        run: BranchHeatRun,
        /// Original certificate error.
        error: HeatCertificateError,
    },
    /// The total enclosures contradict the physical order or its forced equality.
    InconsistentPower,
    /// The stronger and weaker totals cannot certify a positive difference or exact zero response.
    UnresolvedDifference,
    /// Interval arithmetic exceeded finite endpoint range or cutoff arithmetic exhausted its exact budget.
    ArithmeticRange,
}

impl fmt::Display for BranchHeatProbeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MarkedFace { face } => write!(f, "marked face {face} is out of range"),
            Self::Limit => f.write_str("marked heat limit must be finite and nonnegative"),
            Self::Shape { run } => write!(f, "{run} has a different circuit shape"),
            Self::Volume { run, cell } => write!(f, "{run} changes the volume at cell {cell}"),
            Self::FaceGeometry { run, face } => write!(f, "{run} changes geometry at face {face}"),
            Self::UnmarkedChange { run, face } => write!(f, "{run} changes unmarked face {face}"),
            Self::ConductanceOrder => {
                f.write_str("stored marked conductances must strictly increase")
            }
            Self::CutoffDrive => {
                f.write_str("cutoff requires a drive at zero or one positive level")
            }
            Self::Allocation => f.write_str("could not allocate branch heat scratch space"),
            Self::Solve { run, error } => write!(f, "{run}: {error}"),
            Self::Heat { run, error } => write!(f, "{run} heat certificate refused: {error}"),
            Self::InconsistentPower => {
                f.write_str("total heat bounds contradict the probe response")
            }
            Self::UnresolvedDifference => {
                f.write_str("total heat bounds leave the probe difference unresolved")
            }
            Self::ArithmeticRange => f.write_str("branch heat arithmetic out of range"),
        }
    }
}

impl std::error::Error for BranchHeatProbeError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Solve { error, .. } => Some(error),
            Self::Heat { error, .. } => Some(error),
            _ => None,
        }
    }
}

impl Circuit {
    /// Certify heat on the original marked face from two conductance probes.
    ///
    /// The three circuits must have the same ordered geometry, cell volumes,
    /// electrode count and unmarked materials. Only the marked conductivity can
    /// change. The actual stored conductances must increase from the baseline to
    /// the weaker and then the stronger probe. These exact stored words determine
    /// the two conductance increments.
    ///
    /// All three heat-certifying solves use the same prescribed voltages, zero
    /// motion and zero ideal current ports. Their steady heat encloses total
    /// electrode power on this passive drive. The marked heat certificate uses
    /// those enclosures and can refuse when the probe difference is unresolved.
    pub fn certify_marked_branch_heat(
        &self,
        probes: BranchHeatProbes<'_>,
        limit_watts: f64,
        options: SolveOptions,
    ) -> Result<BranchHeatProbeCertificate, BranchHeatProbeError> {
        validate_limit(limit_watts)?;
        let matched = MatchedProbes::bind(self, probes)?;
        let totals = matched.measure(options)?;
        let marked_heat = enclosure::branch_probe::infer(totals, matched.conductance)?;
        Ok(BranchHeatProbeCertificate {
            marked_heat,
            decision: compare_interval(marked_heat, limit_watts),
        })
    }

    /// Decide the marked heat limit with a division-free cutoff fallback.
    ///
    /// Uses the matched circuits and passive solves of
    /// [`Self::certify_marked_branch_heat`]. The shared voltages must all be zero
    /// or one positive level, with that level present. The same total heat
    /// enclosures serve the interval comparison and the cutoff check.
    ///
    /// If interval inference leaves the comparison open, a verified cutoff
    /// proves [`BranchHeatDecision::AtOrBelow`], including equality. Either
    /// completed comparison can reject the cutoff and return
    /// [`BranchHeatDecision::Inconclusive`]. Exhausting the exact arithmetic
    /// budget before reaching a cutoff verdict returns
    /// [`BranchHeatProbeError::ArithmeticRange`].
    pub fn decide_marked_branch_heat(
        &self,
        probes: BranchHeatProbes<'_>,
        limit_watts: f64,
        cutoff: BranchHeatCutoff,
        options: SolveOptions,
    ) -> Result<BranchHeatDecision, BranchHeatProbeError> {
        validate_limit(limit_watts)?;
        let matched = MatchedProbes::bind(self, probes)?;
        let voltage = matched.cutoff_voltage()?;
        let totals = matched.measure(options)?;
        match enclosure::branch_probe::infer(totals, matched.conductance) {
            Ok(marked_heat) => {
                let decision = compare_interval(marked_heat, limit_watts);
                if decision != BranchHeatDecision::Inconclusive {
                    return Ok(decision);
                }
            }
            Err(
                BranchHeatProbeError::UnresolvedDifference | BranchHeatProbeError::ArithmeticRange,
            ) => {}
            Err(error) => return Err(error),
        }

        let [base, weaker, stronger] = matched.conductance;
        let [_, first, second] = totals;
        let verified = cutoff::check_cutoff(cutoff::CutoffInput {
            base_conductance: base.to_bits(),
            weaker_conductance: weaker.to_bits(),
            stronger_conductance: stronger.to_bits(),
            weaker_lower: first.lower().to_bits(),
            stronger_upper: second.upper().to_bits(),
            voltage: voltage.to_bits(),
            limit: limit_watts.to_bits(),
            numerator: cutoff.numerator,
            denominator: cutoff.denominator,
        })
        .ok_or(BranchHeatProbeError::ArithmeticRange)?;
        Ok(if verified {
            BranchHeatDecision::AtOrBelow
        } else {
            BranchHeatDecision::Inconclusive
        })
    }
}

struct MatchedProbes<'a> {
    baseline: &'a Circuit,
    probes: BranchHeatProbes<'a>,
    conductance: [f64; 3],
}

impl<'a> MatchedProbes<'a> {
    fn bind(
        baseline: &'a Circuit,
        probes: BranchHeatProbes<'a>,
    ) -> Result<Self, BranchHeatProbeError> {
        let BranchHeatProbes {
            face,
            weaker,
            stronger,
            ..
        } = probes;
        let Some(&g0) = baseline.conductance.get(face) else {
            return Err(BranchHeatProbeError::MarkedFace { face });
        };
        check_probe(baseline, weaker, face, BranchHeatRun::Weaker)?;
        check_probe(baseline, stronger, face, BranchHeatRun::Stronger)?;
        let g1 = weaker.conductance[face];
        let g2 = stronger.conductance[face];
        if !(g0 < g1 && g1 < g2) {
            return Err(BranchHeatProbeError::ConductanceOrder);
        }
        Ok(Self {
            baseline,
            probes,
            conductance: [g0, g1, g2],
        })
    }

    fn cutoff_voltage(&self) -> Result<f64, BranchHeatProbeError> {
        let electrode_potential = self.probes.electrode_potential;
        let expected = self.baseline.electrode_count();
        if electrode_potential.len() != expected {
            return Err(BranchHeatProbeError::Solve {
                run: BranchHeatRun::Baseline,
                error: SolveError::Evaluation(Error::Shape {
                    field: Field::ElectrodePotential,
                    expected,
                    actual: electrode_potential.len(),
                }),
            });
        }
        let mut voltage = 0.0;
        for &level in electrode_potential {
            if level == 0.0 {
                continue;
            }
            if !level.is_finite() || level < 0.0 || (voltage != 0.0 && level != voltage) {
                return Err(BranchHeatProbeError::CutoffDrive);
            }
            voltage = level;
        }
        if voltage == 0.0 {
            return Err(BranchHeatProbeError::CutoffDrive);
        }
        Ok(voltage)
    }

    fn measure(&self, options: SolveOptions) -> Result<[WattInterval; 3], BranchHeatProbeError> {
        let motion = zeros(self.baseline.faces().len(), [0.0; 3])
            .map_err(|_| BranchHeatProbeError::Allocation)?;
        let ports = zeros(self.baseline.volumes().len(), 0.0)
            .map_err(|_| BranchHeatProbeError::Allocation)?;
        let drive = PotentialInputs {
            electrode_potential: self.probes.electrode_potential,
            velocity: &motion,
            magnetic_induction: &motion,
            boundary_inflow: &ports,
        };
        Ok([
            total(self.baseline, drive, options, BranchHeatRun::Baseline)?,
            total(self.probes.weaker, drive, options, BranchHeatRun::Weaker)?,
            total(
                self.probes.stronger,
                drive,
                options,
                BranchHeatRun::Stronger,
            )?,
        ])
    }
}

fn validate_limit(limit_watts: f64) -> Result<(), BranchHeatProbeError> {
    if !limit_watts.is_finite() || limit_watts < 0.0 {
        return Err(BranchHeatProbeError::Limit);
    }
    Ok(())
}

fn compare_interval(marked_heat: WattInterval, limit_watts: f64) -> BranchHeatDecision {
    if marked_heat.upper() <= limit_watts {
        BranchHeatDecision::AtOrBelow
    } else if limit_watts < marked_heat.lower() {
        BranchHeatDecision::Above
    } else {
        BranchHeatDecision::Inconclusive
    }
}

fn check_probe(
    base: &Circuit,
    probe: &Circuit,
    marked: usize,
    run: BranchHeatRun,
) -> Result<(), BranchHeatProbeError> {
    if base.volumes().len() != probe.volumes().len()
        || base.electrode_count() != probe.electrode_count()
        || base.faces().len() != probe.faces().len()
    {
        return Err(BranchHeatProbeError::Shape { run });
    }
    for (cell, (baseline, changed)) in base.volumes().iter().zip(probe.volumes()).enumerate() {
        if baseline != changed {
            return Err(BranchHeatProbeError::Volume { run, cell });
        }
    }
    for (face, (baseline, changed)) in base.faces().iter().zip(probe.faces()).enumerate() {
        if baseline.tail != changed.tail
            || baseline.head != changed.head
            || baseline.axis != changed.axis
            || baseline.area != changed.area
            || baseline.distance != changed.distance
        {
            return Err(BranchHeatProbeError::FaceGeometry { run, face });
        }
        if face != marked
            && (baseline.conductivity != changed.conductivity
                || base.conductance[face] != probe.conductance[face])
        {
            return Err(BranchHeatProbeError::UnmarkedChange { run, face });
        }
    }
    Ok(())
}

fn total(
    circuit: &Circuit,
    drive: PotentialInputs<'_>,
    options: SolveOptions,
    run: BranchHeatRun,
) -> Result<WattInterval, BranchHeatProbeError> {
    let checked = circuit
        .solve_potential_with_heat_certificate(drive, options)
        .map_err(|error| BranchHeatProbeError::Solve { run, error })?;
    let certificate = checked
        .certificate()
        .map_err(|error| BranchHeatProbeError::Heat { run, error })?;
    Ok(certificate.steady_heat())
}

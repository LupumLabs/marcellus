use std::fmt;

use crate::error::zeros;
use crate::sum::ExactSum;
use crate::{Circuit, CurrentState, Error, Face, Inputs, Node, Stage};

/// Static fields and ideal boundary-current ports for [`Circuit::solve_potential`].
///
/// All entries must be finite. A positive port current enters the cell. Ports
/// contribute electrical input `sum(phi_cell * boundary_inflow)`. Use electrode
/// faces to model a boundary segment's resistance, motion, force, and heat.
#[derive(Debug, Clone, Copy)]
pub struct PotentialInputs<'a> {
    /// One prescribed potential per electrode, in V, in electrode index order.
    pub electrode_potential: &'a [f64],
    /// Full collocated Cartesian velocity vectors, in m/s, in face order.
    pub velocity: &'a [[f64; 3]],
    /// Full imposed magnetic induction vectors, in T, in face order.
    pub magnetic_induction: &'a [[f64; 3]],
    /// External inflow per cell, in A, in cell order. Use zero where there is no port.
    pub boundary_inflow: &'a [f64],
}

impl PotentialInputs<'_> {
    fn with_potential<'a>(&'a self, cell_potential: &'a [f64]) -> Inputs<'a> {
        Inputs {
            cell_potential,
            electrode_potential: self.electrode_potential,
            velocity: self.velocity,
            magnetic_induction: self.magnetic_induction,
        }
    }
}

/// Bounded conjugate-gradient solve with a measured absolute current tolerance.
#[derive(Debug, Clone, Copy)]
pub struct SolveOptions {
    /// Maximum absolute `face_net_inflow + boundary_inflow` per cell, in A.
    /// Also bounds the absolute net boundary inflow of each floating component.
    /// The comparisons use exact sums of the computed binary64 contributions.
    /// Rounded diagnostics can equal the tolerance on refusal. The tolerance
    /// must be finite and nonnegative.
    pub tolerance_amperes: f64,
    /// Maximum iterations, including restarts after a measured residual check.
    /// Zero considers only the zero potential, with the same acceptance checks.
    pub max_iterations: usize,
}

/// Refusal without returning an unconverged potential or partial current state.
#[derive(Debug, Clone, PartialEq)]
pub enum SolveError {
    /// The existing current operator refused geometry, input or accounting.
    Evaluation(Error),
    /// Boundary-current array has the wrong number of cells.
    BoundaryShape {
        /// Required length.
        expected: usize,
        /// Supplied length.
        actual: usize,
    },
    /// Boundary-current input is not finite.
    BoundaryNonfinite {
        /// Cell index.
        cell: usize,
    },
    /// Solve tolerance is negative or nonfinite.
    Tolerance,
    /// A component without an electrode cannot absorb its net boundary current.
    IncompatibleBoundary {
        /// Lowest cell index of the floating component.
        component: usize,
        /// Signed sum of prescribed inflows in A, rounded to binary64.
        amperes: f64,
    },
    /// Solver arithmetic or a binary64 diagnostic became nonfinite.
    Arithmetic,
    /// Positive-definite iteration lost a representable positive scalar.
    /// This includes a failing gauge with a zero free search direction.
    /// Extreme scaling and underflow are refused, without a robustness claim.
    Breakdown,
    /// The search repeated a measured restart state.
    /// A nearby representable potential may still satisfy the solve conditions.
    Stagnation {
        /// Number of completed iterations.
        iterations: usize,
        /// Maximum measured absolute cell residual of the last iterate, in A.
        residual_amperes: f64,
    },
    /// Iteration budget exhausted before the full measured residual passed.
    Nonconvergence {
        /// Number of completed iterations.
        iterations: usize,
        /// Maximum measured absolute cell residual of the last iterate, in A.
        residual_amperes: f64,
    },
}
impl From<Error> for SolveError {
    fn from(value: Error) -> Self {
        Self::Evaluation(value)
    }
}
impl fmt::Display for SolveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "static potential solve refused: {self:?}")
    }
}
impl std::error::Error for SolveError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Evaluation(error) => Some(error),
            _ => None,
        }
    }
}

/// Accepted static potentials and their current, force, and power accounting.
///
/// The result owns its readouts and borrows the circuit. Every cell passed the
/// measured tolerance, including the gauge pins and any ideal-port inflows.
#[derive(Debug)]
pub struct PotentialSolution<'a> {
    potential: Vec<f64>,
    gauge_cells: Vec<usize>,
    residual: Vec<f64>,
    iterations: usize,
    accounting: TrialAccounting<'a>,
}

#[derive(Debug)]
struct TrialAccounting<'a> {
    currents: CurrentState<'a>,
    boundary_power: f64,
    electrode_power: f64,
    residual_power: f64,
    electrical_balance: f64,
}
impl PotentialSolution<'_> {
    /// Solved cell potentials, in V, in the immutable circuit order.
    pub fn cell_potential(&self) -> &[f64] {
        &self.potential
    }
    /// Currents from the returned potentials using [`Circuit::evaluate`]'s operator.
    /// Its charge rates include represented faces only, excluding ideal ports.
    pub fn currents(&self) -> &CurrentState<'_> {
        &self.accounting.currents
    }
    /// Lowest cell of each floating component, pinned to exactly zero volts.
    /// Components touching prescribed-potential electrodes have no gauge pin.
    pub fn gauge_cells(&self) -> &[usize] {
        &self.gauge_cells
    }
    /// Full measured `face_net_inflow + boundary_inflow`, in A, including pins.
    /// Rounds the exact sum of computed face currents and the ideal port.
    pub fn continuity_residual(&self) -> &[f64] {
        &self.residual
    }
    /// Maximum absolute value of the rounded [`Self::continuity_residual`], in A.
    pub fn max_residual_amperes(&self) -> f64 {
        max_abs(&self.residual)
    }
    /// Completed CG iterations, including residual-check restarts.
    pub fn iterations(&self) -> usize {
        self.iterations
    }
    /// Ideal current-port input in W, from the exact sum of binary64
    /// `phi_cell * boundary_inflow` products.
    pub fn boundary_current_power(&self) -> f64 {
        self.accounting.boundary_power
    }
    /// Prescribed-potential electrode input in W. The electrode voltage weights
    /// every binary64 word in the exact measured supply.
    pub fn electrode_power(&self) -> f64 {
        self.accounting.electrode_power
    }
    /// Interior residual work in W. The cell potential weights every binary64
    /// word in the exact measured residual.
    pub fn continuity_residual_power(&self) -> f64 {
        self.accounting.residual_power
    }
    /// Measured electrode plus port input minus residual work minus face
    /// electrical power, in W. Products are binary64. Each channel checks that
    /// its rounded partial sums are finite. The signed balance combines the
    /// unrounded channel totals before checking its own rounded result.
    pub fn electrical_balance_residual(&self) -> f64 {
        self.accounting.electrical_balance
    }
}

mod decision;
use decision::Excess;

#[derive(Default)]
struct ResidualMeasurement {
    max_amperes: f64,
    excess: Excess,
    has_free_residual: bool,
}

/// How the search goes on after a trial that was not accepted.
enum Next<'a> {
    /// Along the updated conjugate direction, with its new `rho`.
    Direction(f64),
    /// From the measured residual of this trial, which only a full measurement has.
    Restart(&'a ResidualMeasurement),
}

/// The faces of each cell in circuit order, laid out for repeated row access.
struct Rows {
    /// Cell `c` has the entries `start[c]..start[c + 1]`.
    start: Vec<usize>,
    face: Vec<usize>,
    /// The cell across the face, or [`Self::ELECTRODE`].
    across: Vec<usize>,
    conductance: Vec<f64>,
}

impl Rows {
    /// No cell has this index, since a `Vec` of potentials cannot be that long.
    const ELECTRODE: usize = usize::MAX;

    fn new(circuit: &Circuit) -> Result<Self, Error> {
        let mut start = zeros(circuit.volumes.len() + 1, 0)?;
        let cell_ends = |face: &Face| {
            decision::cell_ends(face.tail, face.head)
                .into_iter()
                .flatten()
        };
        for (cell, _) in circuit.faces().iter().flat_map(cell_ends) {
            start[cell] += 1;
        }
        let mut entries = 0;
        for end in &mut start {
            entries += *end;
            *end = entries;
        }
        let mut rows = Self {
            start,
            face: zeros(entries, 0)?,
            across: zeros(entries, Self::ELECTRODE)?,
            conductance: zeros(entries, 0.0)?,
        };
        // Backwards from the end of each row, which leaves its faces in circuit order.
        for (i, face) in circuit.faces().iter().enumerate().rev() {
            for (cell, other) in cell_ends(face) {
                rows.start[cell] -= 1;
                let at = rows.start[cell];
                rows.face[at] = i;
                rows.conductance[at] = circuit.conductance[i];
                if let Node::Cell(other) = other {
                    rows.across[at] = other;
                }
            }
        }
        Ok(rows)
    }

    fn faces(&self, cell: usize) -> &[usize] {
        &self.face[self.start[cell]..self.start[cell + 1]]
    }

    /// What lies across each face of a cell, [`Self::ELECTRODE`] or a cell, and the
    /// conductance to it.
    fn neighbours(&self, cell: usize) -> impl Iterator<Item = (usize, f64)> {
        let row = self.start[cell]..self.start[cell + 1];
        let across = self.across[row.clone()].iter().copied();
        across.zip(self.conductance[row].iter().copied())
    }

    /// The conductance Laplacian on free cells, and zero at gauges.
    ///
    /// A term that is not finite leaves its sum so, which is checked once per row.
    fn laplacian(
        &self,
        vector: &[f64],
        cell_gauges: &[usize],
        result: &mut [f64],
    ) -> Result<(), SolveError> {
        for (cell, out) in result.iter_mut().enumerate() {
            *out = 0.0;
            if cell_gauges[cell] == cell {
                continue;
            }
            let row = self.start[cell]..self.start[cell + 1];
            let across = &self.across[row.clone()];
            for (&g, &other) in self.conductance[row].iter().zip(across) {
                let there = vector.get(other).copied().unwrap_or(0.0);
                *out += g * (vector[cell] - there);
            }
            checked(*out)?;
        }
        Ok(())
    }
}

/// What turns a residual on free cells into a search direction.
struct Preconditioner<'a> {
    rows: &'a Rows,
    cell_gauges: &'a [usize],
    /// Of the Laplacian on free cells, positive there.
    diagonal: Vec<f64>,
    /// The pivots `P` of a modified incomplete Cholesky factor
    /// `(P + L) P^-1 (P + L)^T`, with `L` the Laplacian below its diagonal. The
    /// product is positive definite for any positive pivots.
    pivots: Option<Vec<f64>>,
}

impl Preconditioner<'_> {
    /// Iterations with the diagonal alone. It is exact on symmetric circuits that
    /// take a step or two, and a factor pays off only over many.
    const PATIENCE: usize = 32;
    /// The share of the neglected fill that a pivot makes up for. All of it would
    /// keep row sums, at the edge of a zero pivot.
    const FILL: f64 = 0.97;
    /// A pivot below this share of its diagonal is mostly cancellation.
    const LEAST: f64 = 1e-8;

    fn is_free(&self, cell: usize) -> bool {
        self.cell_gauges[cell] != cell
    }

    /// Goes over to the incomplete factor.
    fn factor(&mut self) -> Result<(), Error> {
        let n = self.diagonal.len();
        // For each cell, its conductance to free cells of higher index.
        let mut above = zeros(n, 0.0)?;
        // And that of the current cell to each of lower index, zero between cells.
        let mut below = zeros(n, 0.0)?;
        let mut pivots = zeros(n, 0.0)?;
        for cell in (0..n).filter(|&cell| self.is_free(cell)) {
            let whole = self.diagonal[cell];
            let mut left = whole;
            let neighbours = || {
                let cells = self.rows.neighbours(cell).filter(|&(other, _)| other < n);
                cells.filter(|&(other, _)| self.is_free(other))
            };
            for (other, g) in neighbours() {
                if other > cell {
                    above[cell] += g;
                } else {
                    below[other] += g;
                }
            }
            for (other, _) in neighbours().filter(|&(other, _)| other < cell) {
                // Faces side by side are one entry, which the first of them takes.
                let g = std::mem::take(&mut below[other]);
                let fill = Self::FILL * (above[other] - g);
                left -= g / pivots[other] * (g + fill);
            }
            // Nor is a pivot usable that is not finite.
            let usable = left > Self::LEAST * whole && left <= whole;
            pivots[cell] = if usable { left } else { whole };
        }
        self.pivots = Some(pivots);
        Ok(())
    }

    /// Fills `z` from a residual `r` that is zero at gauges, and returns their
    /// product.
    fn solve(&self, r: &[f64], z: &mut [f64]) -> Result<f64, SolveError> {
        let Some(pivots) = &self.pivots else {
            for (z, (r, diagonal)) in z.iter_mut().zip(r.iter().zip(&self.diagonal)) {
                *z = checked(r / diagonal)?;
            }
            return positive(dot(r, z)?);
        };
        z.fill(0.0);
        for cell in (0..z.len()).filter(|&cell| self.is_free(cell)) {
            let mut sum = r[cell];
            for (other, g) in self.rows.neighbours(cell) {
                if other < cell {
                    sum += g * z[other];
                }
            }
            z[cell] = checked(sum / pivots[cell])?;
        }
        for cell in (0..z.len()).rev().filter(|&cell| self.is_free(cell)) {
            let mut sum = 0.0;
            for (other, g) in self.rows.neighbours(cell) {
                if other > cell {
                    // Zero across electrodes.
                    sum += g * z.get(other).copied().unwrap_or(0.0);
                }
            }
            z[cell] = checked(z[cell] + sum / pivots[cell])?;
        }
        positive(dot(r, z)?)
    }
}

#[derive(Default)]
struct RestartCycle {
    checkpoint: Vec<f64>,
    accounting_failed: bool,
    span: usize,
    elapsed: usize,
}

impl RestartCycle {
    /// Starts over with the same memory.
    fn forget(&mut self) {
        self.span = 0;
        self.elapsed = 0;
    }

    // Brent's exponentially spaced checkpoint over measured restarts.
    fn repeats(&mut self, potential: &[f64], accounting_failed: bool) -> Result<bool, Error> {
        if self.span == 0 {
            if self.checkpoint.is_empty() {
                self.checkpoint = zeros(potential.len(), 0.0)?;
            }
            self.span = 2;
        } else {
            if self.accounting_failed == accounting_failed
                && self
                    .checkpoint
                    .iter()
                    .zip(potential)
                    .all(|(a, b)| a.to_bits() == b.to_bits())
            {
                return Ok(true);
            }
            self.elapsed += 1;
            if self.elapsed < self.span {
                return Ok(false);
            }
            self.elapsed = 0;
            self.span = self.span.saturating_mul(2);
        }
        self.checkpoint.copy_from_slice(potential);
        self.accounting_failed = accounting_failed;
        Ok(false)
    }
}

impl Circuit {
    /// Solve static discrete current continuity for this admitted face network.
    ///
    /// Uses preconditioned, matrix-free conjugate gradients on the
    /// symmetric conductance Laplacian: with its diagonal at first, and after 32
    /// iterations with a modified incomplete Cholesky factor. Electrode voltages
    /// provide Dirichlet anchors. Every floating connected component, including
    /// isolated cells, has its lowest-index cell pinned to zero. The reduced
    /// Laplacian and both preconditioners take in only free rows. The solver compares
    /// each floating component's exact completed net inflow with `tolerance_amperes`
    /// and returns [`SolveError::Arithmetic`] if that net rounds to infinity.
    /// Internal motional currents scatter conservatively.
    ///
    /// The solver decides on the initial potential and on every updated iterate.
    /// Trials use the binary64 current law of [`Circuit::evaluate`]. To accept
    /// one, the solver sums face inflows and the ideal port exactly at **every**
    /// cell, including gauge pins. Each completed sum must round finite and its
    /// exact magnitude must be within tolerance. While the largest recursive
    /// residual exceeds the tolerance, budget remains, and no accounting refusal is
    /// on record, the solver first sums only the cell with that residual. If the
    /// exact sum exceeds the tolerance too, the trial is refused: the other cells
    /// are not evaluated, nor are their overflows reported. Every other trial is
    /// measured in full. Optimistic recursive residuals
    /// can trigger a measured restart under the same budget. When only gauges
    /// fail, a floating component's predicted gauge uses its net inflow minus
    /// its recursive free-cell residual sum. A repeated restart state returns
    /// [`SolveError::Stagnation`] before budget exhaustion. Cycle detection
    /// retains one potential checkpoint, allocated only on the first restart.
    /// A within-tolerance trial must pass full accounting, including finite
    /// face subtotals, force, heat and power. After an accounting arithmetic
    /// refusal, a recursive or measured free-cell correction can use the
    /// remaining budget. If no trial succeeds, report the latest accounting error.
    /// Input and allocation errors stop the search immediately.
    /// The sum of face electrical power
    /// equals electrode plus ideal-port input minus
    /// `sum(phi_cell * continuity_residual)`, up to floating-point arithmetic.
    ///
    /// Each CG iteration applies the Laplacian and decides on the trial in
    /// O(cells + faces) work with reused scratch. Full accounting includes
    /// supply entries for isolated electrodes and uses
    /// O(cells + faces + electrodes) work and peak scratch.
    /// For a bound on total heat, see [`Self::solve_potential_with_heat_certificate`]
    /// or [`Self::solve_potential_with_port_heat_certificate`].
    ///
    /// # Errors
    ///
    /// Returns [`SolveError`] for invalid inputs, allocation failure,
    /// incompatible inflow, arithmetic failure, CG breakdown, stagnation,
    /// or an exhausted iteration budget.
    pub fn solve_potential(
        &self,
        input: PotentialInputs<'_>,
        options: SolveOptions,
    ) -> Result<PotentialSolution<'_>, SolveError> {
        let n = self.volumes.len();
        if !options.tolerance_amperes.is_finite() || options.tolerance_amperes < 0.0 {
            return Err(SolveError::Tolerance);
        }
        if input.boundary_inflow.len() != n {
            return Err(SolveError::BoundaryShape {
                expected: n,
                actual: input.boundary_inflow.len(),
            });
        }
        for (cell, q) in input.boundary_inflow.iter().enumerate() {
            if !q.is_finite() {
                return Err(SolveError::BoundaryNonfinite { cell });
            }
        }
        self.validate_fields(
            input.electrode_potential,
            input.velocity,
            input.magnetic_induction,
        )?;
        let mut parent = zeros(n, 0)?;
        for (i, p) in parent.iter_mut().enumerate() {
            *p = i;
        }
        for face in self.faces() {
            if let (Node::Cell(a), Node::Cell(b)) = (face.tail, face.head) {
                let a = root(&mut parent, a);
                let b = root(&mut parent, b);
                parent[a.max(b)] = a.min(b);
            }
        }
        for i in 0..n {
            parent[i] = root(&mut parent, i);
        }
        let mut anchored = zeros(n, false)?;
        for face in self.faces() {
            match (face.tail, face.head) {
                (Node::Cell(c), Node::Electrode(_)) | (Node::Electrode(_), Node::Cell(c)) => {
                    anchored[parent[c]] = true;
                }
                _ => {}
            }
        }
        let mut net = ExactSum::zeros(n)?;
        for (c, &q) in input.boundary_inflow.iter().enumerate() {
            let component = parent[c];
            if !anchored[component] {
                net[component]
                    .add_for_total(q, component)
                    .map_err(solver_sum_error)?;
            }
        }
        let mut gauge_cells = Vec::new();
        gauge_cells
            .try_reserve_exact(n)
            .map_err(|_| Error::Allocation)?;
        // Reuse the compressed parent map as cell-to-gauge indices.
        for (cell, gauge) in parent.iter_mut().enumerate() {
            if anchored[*gauge] {
                *gauge = n;
            } else if *gauge == cell {
                if net[cell].exceeds(options.tolerance_amperes) {
                    return Err(SolveError::IncompatibleBoundary {
                        component: cell,
                        amperes: net[cell].total().ok_or(SolveError::Arithmetic)?,
                    });
                }
                gauge_cells.push(cell);
            }
        }
        let mut accounting_error = None;
        self.iterate(
            input,
            options,
            &parent,
            gauge_cells,
            net,
            &mut accounting_error,
        )
        .map_err(|error| match error {
            SolveError::Evaluation(Error::Arithmetic { .. })
            | SolveError::Arithmetic
            | SolveError::Breakdown
            | SolveError::Nonconvergence { .. }
            | SolveError::Stagnation { .. } => accounting_error.unwrap_or(error),
            _ => error,
        })
    }

    fn iterate(
        &self,
        input: PotentialInputs<'_>,
        options: SolveOptions,
        cell_gauges: &[usize],
        gauge_cells: Vec<usize>,
        mut rate_sums: Vec<ExactSum>,
        accounting_error: &mut Option<SolveError>,
    ) -> Result<PotentialSolution<'_>, SolveError> {
        let n = self.volumes.len();
        let mut potential = zeros(n, 0.0)?;
        let mut residual = zeros(n, 0.0)?;
        let initial = self.measure(
            &potential,
            input,
            &mut rate_sums,
            &mut residual,
            cell_gauges,
            options.tolerance_amperes,
        )?;
        if let Some(accounting) =
            initial.account(self, &potential, &rate_sums, input, accounting_error)?
        {
            return Ok(PotentialSolution {
                potential,
                gauge_cells,
                residual,
                iterations: 0,
                accounting,
            });
        }
        // Before CG starts, only the measured free residual can provide a direction.
        if !initial.has_free_residual
            && let Some(error) = accounting_error.take()
        {
            return Err(error);
        }
        if options.max_iterations == 0 {
            return Err(SolveError::Nonconvergence {
                iterations: 0,
                residual_amperes: initial.max_amperes,
            });
        }
        let mut diagonal = zeros(n, 0.0)?;
        for (face, &g) in self.faces().iter().zip(&self.conductance) {
            for node in [face.tail, face.head] {
                if let Node::Cell(c) = node
                    && cell_gauges[c] != c
                {
                    diagonal[c] = checked(diagonal[c] + g)?;
                }
            }
        }
        for c in 0..n {
            if cell_gauges[c] == c {
                diagonal[c] = 1.0;
                residual[c] = 0.0;
            } else if diagonal[c] <= 0.0 {
                return Err(SolveError::Breakdown);
            }
        }
        let mut z = zeros(n, 0.0)?;
        let rows = Rows::new(self)?;
        let mut preconditioner = Preconditioner {
            rows: &rows,
            cell_gauges,
            diagonal,
            pivots: None,
        };
        let mut rho = preconditioner.solve(&residual, &mut z)?;
        let mut direction = zeros(n, 0.0)?;
        direction.copy_from_slice(&z);
        let mut product = zeros(n, 0.0)?;
        let mut measured = zeros(n, 0.0)?;
        let mut restart_cycle = RestartCycle::default();
        let mut previous_restart = None;
        let mut gauge_candidates = Vec::new();
        for iterations in 1..=options.max_iterations {
            rows.laplacian(&direction, cell_gauges, &mut product)?;
            let denominator = positive(dot(&direction, &product)?)?;
            let alpha = positive(checked(rho / denominator)?)?;
            let mut changed = false;
            // The cell with the largest residual that the recurrence predicts.
            let (mut worst, mut predicted) = (0, 0.0_f64);
            for (c, voltage) in potential.iter_mut().enumerate() {
                let trial = checked(*voltage + checked(alpha * direction[c])?)?;
                changed |= trial.to_bits() != voltage.to_bits();
                *voltage = trial;
                let next = (residual[c] - alpha * product[c]).abs();
                if next > predicted {
                    (worst, predicted) = (c, next);
                }
            }
            // One exact row above the tolerance refuses the trial, whatever the others
            // hold. The last trial is reported in full, and an accounting refusal may
            // restart from the full residual.
            let refused = decision::may_probe(
                iterations,
                options.max_iterations,
                accounting_error.is_some(),
                predicted > options.tolerance_amperes,
            ) && self.row_exceeds(
                rows.faces(worst),
                worst,
                &potential,
                input,
                options.tolerance_amperes,
            )?;
            let trial = if refused {
                None
            } else {
                #[cfg(test)]
                tests::observe_measurement();
                Some(self.measure(
                    &potential,
                    input,
                    &mut rate_sums,
                    &mut measured,
                    cell_gauges,
                    options.tolerance_amperes,
                )?)
            };
            if let Some(trial) = &trial {
                if let Some(accounting) =
                    trial.account(self, &potential, &rate_sums, input, accounting_error)?
                {
                    return Ok(PotentialSolution {
                        potential,
                        gauge_cells,
                        residual: measured,
                        iterations,
                        accounting,
                    });
                }
                if iterations == options.max_iterations {
                    return Err(SolveError::Nonconvergence {
                        iterations,
                        residual_amperes: trial.max_amperes,
                    });
                }
            }
            // Before the next direction, whichever way it is found.
            let upgrade = iterations == Preconditioner::PATIENCE;
            if upgrade {
                preconditioner.factor()?;
                // A potential seen before now leads elsewhere.
                restart_cycle.forget();
                previous_restart = None;
            }
            let update = (|| -> Result<_, SolveError> {
                let mut recursive_max = 0.0_f64;
                for c in 0..n {
                    residual[c] = checked(residual[c] - checked(alpha * product[c])?)?;
                    recursive_max = recursive_max.max(residual[c].abs());
                }
                let tolerance = options.tolerance_amperes;
                // One refused row is a free cell that both residuals hold above the
                // tolerance, so neither test below could ask for a restart.
                if let Some(trial) = &trial {
                    let optimistic_free = recursive_max <= tolerance
                        && (matches!(trial.excess, Excess::Free)
                            || (recursive_max == 0.0 && trial.has_free_residual));
                    if optimistic_free
                        || (matches!(trial.excess, Excess::PinsOnly)
                            && optimistic_gauge(
                                cell_gauges,
                                &gauge_cells,
                                input.boundary_inflow,
                                &residual,
                                &mut rate_sums,
                                &mut gauge_candidates,
                                tolerance,
                            )
                            .map_err(solver_sum_error)?)
                    {
                        return Ok(Next::Restart(trial));
                    }
                }
                let next = preconditioner.solve(&residual, &mut z)?;
                // Earlier directions are not conjugate to what the factor gives.
                let beta = if upgrade { 0.0 } else { checked(next / rho)? };
                for c in 0..n {
                    direction[c] = checked(z[c] + checked(beta * direction[c])?)?;
                }
                Ok(Next::Direction(next))
            })();
            let next = match (update, &trial) {
                // An unusable recurrence can still leave a measured correction.
                (Err(SolveError::Arithmetic | SolveError::Breakdown), Some(trial))
                    if accounting_error.is_some() && trial.has_free_residual =>
                {
                    Next::Restart(trial)
                }
                (result, _) => result?,
            };
            match next {
                Next::Direction(next) => {
                    rho = next;
                    previous_restart = None;
                }
                Next::Restart(trial) => {
                    // At a restart the potential determines the new CG direction.
                    // Only the presence of a retained accounting error affects later steps.
                    let accounting_failed = accounting_error.is_some();
                    if (!changed && previous_restart == Some(accounting_failed))
                        || restart_cycle.repeats(&potential, accounting_failed)?
                    {
                        return Err(SolveError::Stagnation {
                            iterations,
                            residual_amperes: trial.max_amperes,
                        });
                    }
                    #[cfg(test)]
                    tests::observe_restart(iterations, max_abs(&residual), trial.max_amperes);
                    std::mem::swap(&mut residual, &mut measured);
                    for &cell in &gauge_cells {
                        residual[cell] = 0.0;
                    }
                    rho = preconditioner.solve(&residual, &mut z)?;
                    direction.copy_from_slice(&z);
                    previous_restart = Some(accounting_failed);
                }
            }
        }
        unreachable!("nonzero iteration budget returns at its final measured check")
    }

    fn measure(
        &self,
        potential: &[f64],
        input: PotentialInputs<'_>,
        rate_sums: &mut [ExactSum],
        residual: &mut [f64],
        cell_gauges: &[usize],
        tolerance: f64,
    ) -> Result<ResidualMeasurement, SolveError> {
        self.accumulate_trial_face_inflows(input.with_potential(potential), rate_sums)?;
        let mut measurement = ResidualMeasurement::default();
        for (cell, ((sum, &port), rate)) in rate_sums
            .iter_mut()
            .zip(input.boundary_inflow)
            .zip(residual)
            .enumerate()
        {
            let pinned = cell_gauges[cell] == cell;
            sum.add_for_total(port, cell).map_err(solver_sum_error)?;
            let Some(total) = sum.total() else {
                // Undo the ideal port exactly to identify which total overflows.
                sum.add_for_total(-port, cell).map_err(solver_sum_error)?;
                return Err(if sum.total().is_none() {
                    Error::Arithmetic {
                        stage: Stage::Continuity,
                        index: cell,
                    }
                    .into()
                } else {
                    SolveError::Arithmetic
                });
            };
            measurement.excess = measurement.excess.include(pinned, sum.exceeds(tolerance));
            *rate = total;
            measurement.has_free_residual |= !pinned && *rate != 0.0;
            measurement.max_amperes = measurement.max_amperes.max(rate.abs());
        }
        Ok(measurement)
    }

    /// Whether the exact residual of `cell` alone is above the tolerance.
    ///
    /// `faces` are those of the cell. Their currents follow the law of
    /// [`Self::evaluate`], which the full measurement applies before it accepts
    /// anything. False if the row has no finite sum: the full measurement then says
    /// which part of it failed.
    fn row_exceeds(
        &self,
        faces: &[usize],
        cell: usize,
        potential: &[f64],
        input: PotentialInputs<'_>,
        tolerance: f64,
    ) -> Result<bool, Error> {
        let voltage = |node| match node {
            Node::Cell(c) => potential[c],
            Node::Electrode(e) => input.electrode_potential[e],
        };
        let mut sum = ExactSum::default();
        let inflows = faces.iter().map(|&i| {
            let face = &self.faces()[i];
            let (motion, _) =
                face.motional_voltage_and_cross(input.velocity[i], input.magnetic_induction[i]);
            let drop = voltage(face.tail) - voltage(face.head);
            let current = self.conductance[i] * (drop + motion);
            decision::inflow(face.head, cell, current)
        });
        for inflow in inflows.chain([input.boundary_inflow[cell]]) {
            match sum.add_for_total(inflow, cell) {
                Err(Error::Arithmetic { .. }) => return Ok(false),
                added => added?,
            }
        }
        Ok(sum.total().is_some() && sum.exceeds(tolerance))
    }
}

fn optimistic_gauge(
    cell_gauges: &[usize],
    gauges: &[usize],
    boundary_inflow: &[f64],
    recursive: &[f64],
    rate_sums: &mut [ExactSum],
    candidates: &mut Vec<bool>,
    tolerance: f64,
) -> Result<bool, Error> {
    if candidates.is_empty() {
        *candidates = zeros(cell_gauges.len(), false)?;
    }
    for &gauge in gauges {
        // A failing measured gauge implies a free correction because the measured
        // residuals sum to the admitted net inflow within that component.
        candidates[gauge] = rate_sums[gauge].exceeds(tolerance);
        rate_sums[gauge].clear();
    }
    for (cell, &gauge) in cell_gauges.iter().enumerate() {
        // Anchored cells use the out-of-range gauge index.
        if candidates.get(gauge) != Some(&true) {
            continue;
        }
        if recursive[cell].abs() > tolerance {
            candidates[gauge] = false;
            continue;
        }
        // The pinned entry of the recursive residual is zero.
        rate_sums[gauge].add_for_total(boundary_inflow[cell], gauge)?;
        rate_sums[gauge].add_for_total(-recursive[cell], gauge)?;
    }
    Ok(gauges
        .iter()
        .any(|&g| candidates[g] && !rate_sums[g].exceeds(tolerance)))
}

impl ResidualMeasurement {
    fn account<'a>(
        &self,
        circuit: &'a Circuit,
        potential: &[f64],
        rate_sums: &[ExactSum],
        input: PotentialInputs<'_>,
        accounting_error: &mut Option<SolveError>,
    ) -> Result<Option<TrialAccounting<'a>>, SolveError> {
        if !self.excess.within_tolerance() {
            return Ok(None);
        }
        match account_trial(circuit, potential, rate_sums, input) {
            Err(
                error @ (SolveError::Evaluation(Error::Arithmetic { .. }) | SolveError::Arithmetic),
            ) => {
                *accounting_error = Some(error);
                Ok(None)
            }
            result => result.map(Some),
        }
    }
}

fn account_trial<'a>(
    circuit: &'a Circuit,
    potential: &[f64],
    rate_sums: &[ExactSum],
    input: PotentialInputs<'_>,
) -> Result<TrialAccounting<'a>, SolveError> {
    let (currents, supply_sums, face_electrical_power) =
        circuit.evaluate_with_sums(input.with_potential(potential))?;
    let boundary_power = sum_power(
        potential
            .iter()
            .zip(input.boundary_inflow)
            .map(|(&phi, &q)| phi * q),
    )?;
    let electrode_power = weighted_power(input.electrode_potential, &supply_sums)?;
    let residual_power = weighted_power(potential, rate_sums)?;
    let electrical_balance = ExactSum::combine(&[
        (&electrode_power, false),
        (&boundary_power, false),
        (&residual_power, true),
        (&face_electrical_power, true),
    ])
    .map_err(solver_sum_error)?;
    Ok(TrialAccounting {
        currents,
        boundary_power: boundary_power.total().ok_or(SolveError::Arithmetic)?,
        electrode_power: electrode_power.total().ok_or(SolveError::Arithmetic)?,
        residual_power: residual_power.total().ok_or(SolveError::Arithmetic)?,
        electrical_balance,
    })
}

fn weighted_power(potential: &[f64], rate_sums: &[ExactSum]) -> Result<ExactSum, SolveError> {
    sum_power(
        potential
            .iter()
            .zip(rate_sums)
            .flat_map(|(&voltage, sum)| sum.words().map(move |word| voltage * word)),
    )
}

fn sum_power(terms: impl IntoIterator<Item = f64>) -> Result<ExactSum, SolveError> {
    let mut power = ExactSum::default();
    for (i, term) in terms.into_iter().enumerate() {
        power
            .add_at(term, Stage::PowerSum, i)
            .map_err(solver_sum_error)?;
    }
    Ok(power)
}

fn root(parent: &mut [usize], mut c: usize) -> usize {
    while parent[c] != c {
        parent[c] = parent[parent[c]];
        c = parent[c];
    }
    c
}
fn checked(x: f64) -> Result<f64, SolveError> {
    if x.is_finite() {
        Ok(x)
    } else {
        Err(SolveError::Arithmetic)
    }
}
fn solver_sum_error(error: Error) -> SolveError {
    match error {
        Error::Arithmetic { .. } => SolveError::Arithmetic,
        other => other.into(),
    }
}
fn positive(x: f64) -> Result<f64, SolveError> {
    if x > 0.0 {
        Ok(x)
    } else {
        Err(SolveError::Breakdown)
    }
}
fn dot(a: &[f64], b: &[f64]) -> Result<f64, SolveError> {
    let mut sum = 0.0;
    for (&a, &b) in a.iter().zip(b) {
        sum = checked(sum + checked(a * b)?)?;
    }
    Ok(sum)
}
fn max_abs(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |a, b| a.max(b.abs()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Axis, Face, Limits};
    use std::cell::{Cell, RefCell};

    // Test-only, per-thread observation: no solver state or API in normal builds.
    thread_local! {
        static RESTARTS: RefCell<Vec<(usize, f64, f64)>> = const { RefCell::new(Vec::new()) };
        static MEASUREMENTS: Cell<usize> = const { Cell::new(0) };
    }
    pub(super) fn observe_measurement() {
        MEASUREMENTS.set(MEASUREMENTS.get() + 1);
    }
    pub(super) fn observe_restart(iterations: usize, recursive: f64, measured: f64) {
        RESTARTS.with(|events| events.borrow_mut().push((iterations, recursive, measured)));
    }
    fn take_restarts() -> Vec<(usize, f64, f64)> {
        RESTARTS.with(|events| std::mem::take(&mut *events.borrow_mut()))
    }

    /// A square plate of `n * n` cells between two electrodes, with a hundredfold
    /// change of conductivity, a parallel path and motion across a field.
    fn plate(n: usize) -> Circuit {
        let at = |i: usize, j: usize| Node::Cell(i * n + j);
        let mut faces = Vec::new();
        let mut join = |tail, head, axis, conductivity| {
            faces.push(Face {
                tail,
                head,
                axis,
                distance: 1.0,
                area: 1.0,
                conductivity,
            });
        };
        for i in 0..n {
            for j in 0..n {
                let sigma = if (i / 2 + j / 2) % 3 == 0 { 100.0 } else { 1.0 };
                if i == 0 {
                    join(Node::Electrode(0), at(i, j), Axis::X, sigma);
                }
                let end = if i + 1 == n {
                    Node::Electrode(1)
                } else {
                    at(i + 1, j)
                };
                join(at(i, j), end, Axis::X, sigma);
                if j + 1 < n {
                    join(at(i, j), at(i, j + 1), Axis::Y, sigma);
                }
            }
        }
        join(at(0, 0), at(0, 1), Axis::Z, 3.0);
        let limits = Limits {
            cells: n * n,
            electrodes: 2,
            faces: faces.len(),
        };
        Circuit::new(vec![1.0; n * n], 2, faces, limits).unwrap()
    }

    #[test]
    fn one_row_decides_as_the_full_measurement_does() {
        let n = 5;
        let circuit = plate(n);
        let faces = circuit.faces().len();
        let port: Vec<_> = (0..n * n).map(|c| (c as f64 * 0.7).sin()).collect();
        let velocity: Vec<_> = (0..faces).map(|i| [0.1 * i as f64, 1.0, -0.3]).collect();
        let input = PotentialInputs {
            electrode_potential: &[1.0, -2.0],
            velocity: &velocity,
            magnetic_induction: &vec![[0.2, -0.5, 1.0]; faces],
            boundary_inflow: &port,
        };
        let potential: Vec<_> = (0..n * n).map(|c| (c as f64 * 1.3).cos() / 3.0).collect();
        let mut sums = ExactSum::zeros(n * n).unwrap();
        let mut residual = vec![0.0; n * n];
        let anchored = vec![n * n; n * n];
        circuit
            .measure(&potential, input, &mut sums, &mut residual, &anchored, 0.0)
            .unwrap();
        let rows = Rows::new(&circuit).unwrap();
        for (cell, sum) in sums.iter().enumerate() {
            // The rounded residual is the hardest tolerance: only the exact sum can tell.
            let rounded = residual[cell].abs();
            assert!(rounded > 0.0);
            for tolerance in [0.0, rounded.next_down(), rounded, rounded.next_up()] {
                let alone = circuit
                    .row_exceeds(rows.faces(cell), cell, &potential, input, tolerance)
                    .unwrap();
                assert_eq!(alone, sum.exceeds(tolerance), "{cell} {tolerance:e}");
            }
        }
    }

    #[test]
    fn a_pin_can_exceed_tolerance_by_one_subnormal_after_parallel_faces_cancel() {
        use Node::{Cell, Electrode};
        let large = 2.0_f64.powi(500);
        let tiny = f64::from_bits(1);
        let faces = [
            (Cell(0), Cell(1)),
            (Cell(0), Cell(2)),
            (Cell(1), Cell(0)),
            (Electrode(0), Cell(3)),
        ];
        let circuit = Circuit::new(
            vec![1.0; 4],
            1,
            faces
                .into_iter()
                .map(|(tail, head)| Face {
                    tail,
                    head,
                    axis: Axis::X,
                    distance: 1.0,
                    area: 1.0,
                    conductivity: 1.0,
                })
                .collect(),
            Limits {
                cells: 4,
                electrodes: 1,
                faces: 4,
            },
        )
        .unwrap();
        let rows = Rows::new(&circuit).unwrap();
        let input = PotentialInputs {
            electrode_potential: &[0.5],
            velocity: &[large, tiny, large, 0.0].map(|v| [0.0, v, 0.0]),
            magnetic_induction: &[[0.0, 0.0, 1.0]; 4],
            boundary_inflow: &[-1.0, 1.0, 0.0, 0.0],
        };
        let potential = [0.0; 4];
        let gauges = [0, 0, 0, 4];
        let check = |sums: &mut [ExactSum], tolerance, above: [bool; 4]| {
            let mut rounded = [0.0; 4];
            let measured = circuit
                .measure(&potential, input, sums, &mut rounded, &gauges, tolerance)
                .unwrap();
            assert_eq!(rounded, [-1.0, 1.0, tiny, 0.5]);
            assert_eq!(measured.excess.within_tolerance(), !above[0]);
            assert_eq!(matches!(measured.excess, Excess::Free), above[1]);
            for (cell, expected) in above.into_iter().enumerate() {
                let probed = circuit
                    .row_exceeds(rows.faces(cell), cell, &potential, input, tolerance)
                    .unwrap();
                assert_eq!(probed, expected);
                assert_eq!(probed, sums[cell].exceeds(tolerance));
            }
        };
        // At 1 A the excess is invisible after rounding.
        let mut sums = ExactSum::zeros(4).unwrap();
        let pins_only = [true, false, false, false];
        check(&mut sums, 1.0, pins_only);

        // Force three separate magnitudes into the first row. The next full
        // scan clears the wide buffer while the probe starts compact.
        let warm = PotentialInputs {
            velocity: &[large, 1.0, tiny, 0.0].map(|v| [0.0, v, 0.0]),
            ..input
        };
        circuit
            .measure(&potential, warm, &mut sums, &mut [0.0; 4], &gauges, 1.0)
            .unwrap();
        check(&mut sums, 1.0, pins_only);
        check(&mut sums, 1.0_f64.next_down(), [true, true, false, false]);
        check(&mut sums, 1.0_f64.next_up(), [false; 4]);
    }

    #[test]
    fn an_unroundable_probe_defers_the_error_to_the_full_measurement() {
        let circuit = Circuit::new(
            vec![1.0],
            2,
            (0..2)
                .map(|e| Face {
                    tail: Node::Electrode(e),
                    head: Node::Cell(0),
                    axis: Axis::X,
                    distance: 1.0,
                    area: 1.0,
                    conductivity: 1.0,
                })
                .collect(),
            Limits {
                cells: 1,
                electrodes: 2,
                faces: 2,
            },
        )
        .unwrap();
        let rows = Rows::new(&circuit).unwrap();
        let mut sums = ExactSum::zeros(1).unwrap();
        let mut check = |first, second, port, exceeds| {
            let input = PotentialInputs {
                electrode_potential: &[first, second],
                velocity: &[[0.0; 3]; 2],
                magnetic_induction: &[[0.0; 3]; 2],
                boundary_inflow: &[port],
            };
            let probe = circuit
                .row_exceeds(rows.faces(0), 0, &[0.0], input, f64::MAX)
                .unwrap();
            assert_eq!(probe, exceeds);
            let mut rounded = [0.0];
            let measured =
                circuit.measure(&[0.0], input, &mut sums, &mut rounded, &[1], f64::MAX)?;
            Ok((rounded[0], measured.excess.within_tolerance()))
        };

        // MAX plus half its spacing rounds to infinity, even though each
        // current is finite. Immediately below the tie, the exact excess matters.
        let half = 2_f64.powi(970);
        for sign in [-1.0, 1.0] {
            let max = sign * f64::MAX;
            let tie = sign * half;
            assert_eq!(
                check(max, sign * half.next_down(), 0.0, true),
                Ok((max, false))
            );
            assert_eq!(
                check(max, tie, 0.0, false),
                Err(SolveError::Evaluation(Error::Arithmetic {
                    stage: Stage::Continuity,
                    index: 0,
                }))
            );
            assert_eq!(check(max, 0.0, tie, false), Err(SolveError::Arithmetic));
            assert_eq!(check(max, tie, -tie, false), Ok((max, true)));
        }
    }

    #[test]
    fn a_long_solve_measures_every_cell_only_near_its_end() {
        let circuit = plate(24);
        let faces = circuit.faces().len();
        let input = PotentialInputs {
            electrode_potential: &[1.0, 0.0],
            velocity: &vec![[0.0, 1.0, 0.0]; faces],
            magnetic_induction: &vec![[0.0, 0.0, 0.1]; faces],
            boundary_inflow: &[0.0; 24 * 24],
        };
        let options = SolveOptions {
            tolerance_amperes: 1e-9,
            max_iterations: 10_000,
        };
        MEASUREMENTS.set(0);
        let solved = circuit.solve_potential(input, options).unwrap();
        assert!(solved.iterations() > 100, "{}", solved.iterations());
        assert!(MEASUREMENTS.get() <= 3, "{}", MEASUREMENTS.get());
        // What is returned was still measured in full.
        assert!(solved.max_residual_amperes() <= options.tolerance_amperes);
        solved.currents().check_steady(1e-9).unwrap();
    }

    /// With the diagonal alone. A gauge is a cell that `cell_gauges` maps to itself.
    fn preconditioner<'a>(
        circuit: &Circuit,
        rows: &'a Rows,
        cell_gauges: &'a [usize],
    ) -> Preconditioner<'a> {
        let mut diagonal = vec![0.0; cell_gauges.len()];
        for (cell, sum) in diagonal.iter_mut().enumerate() {
            let row = rows.faces(cell).iter();
            *sum = row.map(|&face| circuit.conductance[face]).sum();
        }
        Preconditioner {
            rows,
            cell_gauges,
            diagonal,
            pivots: None,
        }
    }

    #[test]
    fn the_factor_inverts_a_chain_whatever_its_conductances() {
        // Without loops there is no fill to neglect, and faces side by side are none.
        let conductances = [1.0, 1e-9, 1e7, 3.0, 1e-3];
        let link = |cell, conductivity| Face {
            tail: Node::Cell(cell),
            head: Node::Cell(cell + 1),
            axis: Axis::X,
            distance: 1.0,
            area: 1.0,
            conductivity,
        };
        let faces: Vec<_> = conductances
            .iter()
            .enumerate()
            .flat_map(|(cell, &g)| [link(cell, 0.25 * g), link(cell, 0.75 * g)])
            .collect();
        let limits = Limits {
            cells: 6,
            electrodes: 0,
            faces: 10,
        };
        let circuit = Circuit::new(vec![1.0; 6], 0, faces, limits).unwrap();
        let rows = Rows::new(&circuit).unwrap();
        let mut factor = preconditioner(&circuit, &rows, &[0; 6]);
        factor.factor().unwrap();
        let exact = [0.0, 1.0, -2.0, 0.5, 4.0, 3.0];
        let mut residual = [0.0; 6];
        rows.laplacian(&exact, &[0; 6], &mut residual).unwrap();
        let mut found = [f64::NAN; 6];
        let product = factor.solve(&residual, &mut found).unwrap();
        assert!(product > 0.0);
        // The weak link rounds away in the rows beside the strong one.
        let mut back = [0.0; 6];
        rows.laplacian(&found, &[0; 6], &mut back).unwrap();
        assert_eq!(found[0], 0.0);
        for (back, residual) in back.iter().zip(residual) {
            assert!((back - residual).abs() <= 1e-15 * 1e7, "{back} {residual}");
        }
    }

    #[test]
    fn the_factor_is_symmetric_and_positive_on_a_plate_with_loops_and_a_gauge() {
        let n = 4;
        let circuit = plate(n);
        let rows = Rows::new(&circuit).unwrap();
        // Cell 5 stands for a component of its own.
        let gauges: Vec<_> = (0..n * n).map(|c| if c == 5 { 5 } else { n * n }).collect();
        let mut factor = preconditioner(&circuit, &rows, &gauges);
        factor.factor().unwrap();
        let columns: Vec<Vec<f64>> = (0..n * n)
            .map(|cell| {
                let (mut unit, mut column) = (vec![0.0; n * n], vec![f64::NAN; n * n]);
                if cell != 5 {
                    unit[cell] = 1.0;
                    let product = factor.solve(&unit, &mut column).unwrap();
                    assert!(product > 0.0 && product == column[cell]);
                    assert_eq!(column[5], 0.0);
                }
                column
            })
            .collect();
        for i in (0..n * n).filter(|&i| i != 5) {
            for j in (0..i).filter(|&j| j != 5) {
                let (a, b) = (columns[i][j], columns[j][i]);
                assert!((a - b).abs() <= 1e-15 * columns[i][i], "{i} {j}");
            }
        }
    }

    #[test]
    fn restart_checkpoint_detects_a_longer_cycle_after_distinct_states() {
        let mut cycle = RestartCycle::default();
        assert!(!cycle.repeats(&[0.0], false).unwrap());
        assert!(!cycle.repeats(&[0.0], true).unwrap());
        for voltage in [-0.0, 1.0, 2.0, 3.0, 4.0].into_iter().cycle().take(9) {
            assert!(!cycle.repeats(&[voltage], false).unwrap());
        }
        assert!(cycle.repeats(&[4.0], false).unwrap());
        // What it forgets is no repeat, and it keeps the memory.
        let memory = cycle.checkpoint.as_ptr();
        cycle.forget();
        assert!(!cycle.repeats(&[4.0], false).unwrap());
        assert!(cycle.repeats(&[4.0], false).unwrap());
        assert_eq!(cycle.checkpoint.as_ptr(), memory);
    }

    #[test]
    fn gauge_prediction_tests_each_failing_component_separately() {
        let mut candidates = Vec::new();
        let mut measured = ExactSum::zeros(7).unwrap();
        // One failing gauge agrees with its lifted residual. An anchored row also exceeds tolerance.
        for (recursive, expected) in [
            ([0.0, -1.0, -1.0, 0.0, 0.0, 0.0, 2.0], true),
            ([0.0, -1.0, -1.0, 0.0, -2.0, 2.0, 2.0], false),
        ] {
            for (cell, (sum, rate)) in measured
                .iter_mut()
                .zip([2.0, -1.0, -1.0, 2.0, -1.0, -1.0, 0.0])
                .enumerate()
            {
                sum.clear();
                sum.add(rate, cell).unwrap();
            }
            let restart = optimistic_gauge(
                &[0, 0, 0, 3, 3, 3, 7],
                &[0, 3],
                &[0.0; 7],
                &recursive,
                &mut measured,
                &mut candidates,
                1.0,
            )
            .unwrap();
            assert_eq!(restart, expected);
        }
    }

    #[test]
    fn reduced_laplacian_omits_an_overflowing_gauge_row() {
        let faces = (1..3)
            .map(|cell| Face {
                tail: Node::Cell(cell),
                head: Node::Cell(0),
                axis: Axis::X,
                distance: 1.0,
                area: 1.0,
                conductivity: 1.0,
            })
            .collect();
        let circuit = Circuit::new(
            vec![1.0; 3],
            0,
            faces,
            Limits {
                cells: 3,
                electrodes: 0,
                faces: 2,
            },
        )
        .unwrap();
        let large = f64::MAX * 0.75;
        let mut product = [f64::NAN; 3];
        Rows::new(&circuit)
            .unwrap()
            .laplacian(&[0.0, large, large], &[0, 0, 0], &mut product)
            .unwrap();
        assert_eq!(product, [0.0, large, large]);
    }

    #[test]
    fn measured_residual_restart_consumes_the_original_iteration_budget() {
        take_restarts();
        let circuit = Circuit::new(
            vec![1.0; 3],
            0,
            vec![
                Face {
                    tail: Node::Cell(0),
                    head: Node::Cell(1),
                    axis: Axis::X,
                    distance: 1.0,
                    area: 1.0,
                    conductivity: 0.1,
                },
                Face {
                    tail: Node::Cell(1),
                    head: Node::Cell(2),
                    axis: Axis::X,
                    distance: 1.0,
                    area: 1.0,
                    conductivity: 0.3,
                },
            ],
            Limits {
                cells: 3,
                electrodes: 0,
                faces: 2,
            },
        )
        .unwrap();
        let input = PotentialInputs {
            electrode_potential: &[],
            velocity: &[[0.0; 3]; 2],
            magnetic_induction: &[[0.0; 3]; 2],
            boundary_inflow: &[1.3, 0.0, -1.3],
        };
        let tolerance = 5e-16;
        let refused = circuit.solve_potential(
            input,
            SolveOptions {
                tolerance_amperes: tolerance,
                max_iterations: 2,
            },
        );
        assert!(
            matches!(refused, Err(SolveError::Nonconvergence { iterations: 2, residual_amperes }) if residual_amperes > tolerance)
        );
        assert!(
            take_restarts().is_empty(),
            "exhausted budget must not enter another restart"
        );

        let solved = circuit
            .solve_potential(
                input,
                SolveOptions {
                    tolerance_amperes: tolerance,
                    max_iterations: 3,
                },
            )
            .unwrap();
        let events = take_restarts();
        assert_eq!(events.len(), 1);
        let (iteration, recursive, measured) = events[0];
        assert_eq!(iteration, 2);
        assert!(recursive <= tolerance && measured > tolerance);
        assert_eq!(
            solved.iterations(),
            3,
            "restart cannot reset the iteration counter"
        );
        assert!(solved.max_residual_amperes() <= tolerance);
        for face in solved.currents().faces() {
            assert!((face.current() - 1.3).abs() <= tolerance);
        }
        assert!(solved.electrical_balance_residual().abs() < 1e-14);
        println!(
            "natural restart: at_iteration={iteration} recursive_A={recursive:.17e} measured_A={measured:.17e} final_iterations={} final_residual_A={:.17e}; budget2=refused budget3=passed",
            solved.iterations(),
            solved.max_residual_amperes()
        );
    }
}

use num_rational::BigRational as Rat;

use super::{
    AmountBounds, Boundary, Budget, CheckError, Pair, Problem, Proposal, Role, Scalar,
    arithmetic::{Arithmetic, Bounds, integer},
};

#[cfg(test)]
mod tests;

/// Both histories passed the finite checks for this borrowed problem and horizon.
/// Continuum containment still requires the bounded-mild comparison contract.
///
/// Construction is restricted to successful evaluation.
/// ```compile_fail
/// use navier::barrier::{CheckedHistory, Pair, Problem};
/// fn unchecked<'a>(problem: &'a Problem, pair: &'a Pair) -> CheckedHistory<'a> {
///     CheckedHistory::new(problem, pair)
/// }
/// ```
/// The accepted coefficients remain borrowed while observations use them.
/// ```compile_fail
/// use navier::barrier::{evaluate, Budget, Pair, Problem, Proposal, Scalar};
/// fn replace(problem: &Problem, pair: &mut Pair, replacement: Proposal) {
///     let mut budget = Budget::new(4_000_000, 4096).unwrap();
///     let checked = evaluate(problem, pair, &mut budget).unwrap().checked_history().unwrap();
///     pair.upper_deficit = replacement;
///     let _ = checked.shell(Scalar::ZERO, Scalar::ONE, &mut budget);
/// }
/// ```
#[derive(Debug, Clone, Copy)]
pub struct CheckedHistory<'a> {
    problem: &'a Problem,
    proposals: &'a Pair,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum ObservationError {
    #[error("physical shell radii must satisfy 0 <= inner <= outer <= vessel radius")]
    Shell,
    #[error(transparent)]
    Check(#[from] CheckError),
    #[error("terminal observation bounds are inconsistent")]
    Inconsistent,
}

/// Liquid amount in a fixed physical shell, with zero concentration in solid.
/// Marginal intervals do not assert jointly attainable extrema across shells.
#[derive(Debug)]
pub struct ShellAmount<'a> {
    history: CheckedHistory<'a>,
    inner_radius: Scalar,
    outer_radius: Scalar,
    amount: AmountBounds,
    operations: u64,
}

impl<'a> ShellAmount<'a> {
    pub fn history(&self) -> CheckedHistory<'a> {
        self.history
    }
    pub fn inner_radius(&self) -> Scalar {
        self.inner_radius
    }
    pub fn outer_radius(&self) -> Scalar {
        self.outer_radius
    }
    pub fn amount(&self) -> &AmountBounds {
        &self.amount
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
}

/// Signed outward bath exchange since the retained initial preparation.
/// Negative values denote influx, matching the radial escaped-amount account.
#[derive(Debug)]
pub struct SignedExchange<'a> {
    history: CheckedHistory<'a>,
    lower: Rat,
    upper: Rat,
    operations: u64,
}

impl<'a> SignedExchange<'a> {
    pub fn history(&self) -> CheckedHistory<'a> {
        self.history
    }
    pub fn lower(&self) -> &Rat {
        &self.lower
    }
    pub fn upper(&self) -> &Rat {
        &self.upper
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
}

impl<'a> CheckedHistory<'a> {
    pub(super) fn new(problem: &'a Problem, proposals: &'a Pair) -> Self {
        Self { problem, proposals }
    }

    pub fn problem(&self) -> &'a Problem {
        self.problem
    }
    pub fn proposals(&self) -> &'a Pair {
        self.proposals
    }
    /// Exact elapsed physical time from the problem's initial preparation.
    pub fn horizon(&self) -> &Rat {
        &self.proposals.upper_deficit.horizon
    }

    /// Evaluates at the terminal horizon, retaining work spent on refusal.
    /// The query never consumes subdivision boxes or changes the history.
    pub fn shell(
        &self,
        inner_radius: Scalar,
        outer_radius: Scalar,
        budget: &mut Budget,
    ) -> Result<ShellAmount<'a>, ObservationError> {
        if inner_radius < Scalar::ZERO
            || outer_radius < inner_radius
            || outer_radius > self.problem.parameters().outer_radius
        {
            return Err(ObservationError::Shell);
        }
        let before = budget.remaining_operations();
        let mut a = Arithmetic(budget);
        let left = volume_coordinate(inner_radius, &mut a)?;
        let right = volume_coordinate(outer_radius, &mut a)?;
        let volume = a.sub(&right, &left)?;
        let zeros = self.zeros(&mut a)?;
        let at_left = self.graph_bounds(&left, &mut a)?;
        let at_right = self.graph_bounds(&right, &mut a)?;
        let least_liquid = liquid_volume(&left, &right, &zeros.hi, &mut a)?;
        let most_liquid = liquid_volume(&left, &right, &zeros.lo, &mut a)?;
        let lower = a.div(&least_liquid, &self.problem.eps)?;
        let lower = a.sub(&lower, &at_right.hi)?;
        let lower = a.add(&lower, &at_left.lo)?.max(integer(0));
        let upper = a.div(&most_liquid, &self.problem.eps)?;
        let upper = a.sub(&upper, &at_right.lo)?;
        let upper = a.add(&upper, &at_left.hi)?.min(volume);
        let amount =
            AmountBounds::admit(lower, upper).map_err(|_| ObservationError::Inconsistent)?;
        Ok(ShellAmount {
            history: *self,
            inner_radius,
            outer_radius,
            amount,
            operations: before - budget.remaining_operations(),
        })
    }

    /// Preserves the exchange sign; a closed wall intersects the result with zero.
    pub fn exchange(&self, budget: &mut Budget) -> Result<SignedExchange<'a>, ObservationError> {
        let before = budget.remaining_operations();
        let mut a = Arithmetic(budget);
        let graph = self.graph_bounds(&self.problem.x, &mut a)?;
        let Bounds {
            lo: lower,
            hi: upper,
        } = outward_exchange(
            self.problem.closed_value(Role::LowerDeficit),
            self.problem.closed_value(Role::UpperDeficit),
            &graph,
            &mut a,
        )?;
        let (lower, upper) = if self.problem.parameters().boundary == Boundary::Closed {
            (lower.max(integer(0)), upper.min(integer(0)))
        } else {
            (lower, upper)
        };
        if lower > upper {
            return Err(ObservationError::Inconsistent);
        }
        Ok(SignedExchange {
            history: *self,
            lower,
            upper,
            operations: before - budget.remaining_operations(),
        })
    }

    fn zeros(&self, a: &mut Arithmetic<'_>) -> Result<Bounds, ObservationError> {
        let lo = terminal_zero(&self.proposals.upper_deficit, a)?;
        let hi = terminal_zero(&self.proposals.lower_deficit, a)?;
        if lo > hi {
            return Err(ObservationError::Inconsistent);
        }
        Ok(Bounds { lo, hi })
    }

    fn graph_bounds(&self, x: &Rat, a: &mut Arithmetic<'_>) -> Result<Bounds, ObservationError> {
        let lo = terminal_graph(self.problem, &self.proposals.lower_deficit, x, a)?;
        let hi = terminal_graph(self.problem, &self.proposals.upper_deficit, x, a)?;
        if lo > hi {
            return Err(ObservationError::Inconsistent);
        }
        Ok(Bounds { lo, hi })
    }
}

fn outward_exchange(
    initial_lower: &Rat,
    initial_upper: &Rat,
    terminal: &Bounds,
    a: &mut Arithmetic<'_>,
) -> Result<Bounds, CheckError> {
    Ok(Bounds {
        lo: a.sub(&terminal.lo, initial_upper)?,
        hi: a.sub(&terminal.hi, initial_lower)?,
    })
}

fn volume_coordinate(radius: Scalar, a: &mut Arithmetic<'_>) -> Result<Rat, CheckError> {
    let cube = a.pow(&radius.exact(), 3)?;
    a.div(&cube, &integer(3))
}

fn terminal_zero(proposal: &Proposal, a: &mut Arithmetic<'_>) -> Result<Rat, CheckError> {
    volume_coordinate(
        proposal
            .slabs
            .last()
            .expect("admitted nonempty history")
            .end_radius,
        a,
    )
}

fn liquid_volume(
    left: &Rat,
    right: &Rat,
    zero: &Rat,
    a: &mut Arithmetic<'_>,
) -> Result<Rat, CheckError> {
    Ok(a.sub(right, left.max(zero))?.max(integer(0)))
}

fn terminal_graph(
    problem: &Problem,
    proposal: &Proposal,
    x: &Rat,
    a: &mut Arithmetic<'_>,
) -> Result<Rat, CheckError> {
    let zero = terminal_zero(proposal, a)?;
    if x <= &zero {
        return Ok(integer(0));
    }
    let length = a.sub(&problem.x, &zero)?;
    let distance = a.sub(x, &zero)?;
    let y = a.div(&distance, &length)?;
    let index = proposal.mesh.breaks[1..]
        .iter()
        .position(|right| y <= right.exact())
        .expect("physical query lies in the admitted mesh");
    let left = proposal.mesh.breaks[index].exact();
    let width = a.sub(&proposal.mesh.breaks[index + 1].exact(), &left)?;
    let distance = a.sub(&y, &left)?;
    let eta = a.div(&distance, &width)?;
    let graph = &proposal
        .slabs
        .last()
        .expect("admitted nonempty history")
        .patches[index];
    let mut value = integer(0);
    for j in (0..4).rev() {
        let mut coefficient = integer(0);
        for row in &graph.coefficients {
            coefficient = a.add(&coefficient, &row[j].exact())?;
        }
        value = a.mul(&value, &eta)?;
        value = a.add(&value, &coefficient)?;
    }
    Ok(value)
}

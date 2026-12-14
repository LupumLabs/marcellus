//! An owned host boundary around the existing borrowed preparation protocol.

use super::*;

/// One announced affine traction cell, starting at the producer's current time.
/// Loads are in Pa; duration is the original positive binary64 seconds word.
#[derive(Clone, Copy, Debug)]
pub struct StepRequest {
    pub duration: f64,
    pub start_load: Loads,
    pub end_load: Loads,
    pub method: Method,
}

/// An immutable copied readout. It grants no authority to restore or advance state.
/// Horizontal coordinates use metres, the third axis is up, and height is metres.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Snapshot {
    parameters: Parameters,
    order: VerticalOrder,
    values: Coefficients,
    time: f64,
    steps: u64,
}
impl Snapshot {
    pub const fn parameters(&self) -> Parameters {
        self.parameters
    }
    pub const fn order(&self) -> VerticalOrder {
        self.order
    }
    pub const fn values(&self) -> &Coefficients {
        &self.values
    }
    pub const fn time(&self) -> f64 {
        self.time
    }
    pub const fn steps(&self) -> u64 {
        self.steps
    }
    /// The cosine/sine coefficients of the three normalized real height phases.
    /// Multiply each by `sqrt(2)*cos/sin(k0*WAVES[m] dot position)`, once.
    pub const fn height_phases(&self) -> [Phase; MODES] {
        [
            self.values[0].height,
            self.values[1].height,
            self.values[2].height,
        ]
    }
}

#[derive(Debug)]
struct OwnedState {
    values: Coefficients,
    time: f64,
    steps: u64,
}

impl OwnedState {
    fn borrowed_state<'o>(&self, operator: &'o Operator) -> State<'o> {
        State {
            operator,
            values: self.values,
            time: self.time,
            steps: self.steps,
            // Persistent probe and detail-transfer history belongs to the
            // borrowed-state API. The facade issues endpoint snapshots.
            history: None,
        }
    }
}

/// One movable owner for an immutable operator and its committed numerical state.
///
/// This is suitable for a host resource without a self-reference or shared
/// operator ownership. Its private source words and step identity are rebound
/// only internally, under the same operator, for the existing preparation call.
#[derive(Debug)]
pub struct Producer {
    operator: Operator,
    state: OwnedState,
}
impl Producer {
    pub fn new(operator: Operator, values: Coefficients, time: f64) -> Result<Self, Error> {
        let source = operator.state(values, time)?;
        let state = OwnedState {
            values: source.values,
            time: source.time,
            steps: source.steps,
        };
        Ok(Self { operator, state })
    }
    pub fn rest(operator: Operator, time: f64) -> Result<Self, Error> {
        Self::new(operator, [ModeCoefficients::ZERO; MODES], time)
    }
    pub const fn operator(&self) -> &Operator {
        &self.operator
    }
    pub const fn values(&self) -> &Coefficients {
        &self.state.values
    }
    pub const fn time(&self) -> f64 {
        self.state.time
    }
    pub const fn steps(&self) -> u64 {
        self.state.steps
    }
    pub fn snapshot(&self) -> Snapshot {
        snapshot(&self.operator, &self.state)
    }
    /// Cell admission precedes preparation and spends no work, as with
    /// `Operator::traction_cell`. Preparation retains all original budget,
    /// numerical refusal, cancellation and step-overflow behavior.
    pub fn prepare(
        &mut self,
        request: StepRequest,
        limits: Limits,
        budget: &mut Budget,
    ) -> Result<PreparedStep<'_>, Error> {
        let cell = self.operator.traction_cell(
            self.state.time,
            request.duration,
            request.start_load,
            request.end_load,
        )?;
        let mut source = self.state.borrowed_state(&self.operator);
        let Prepared { receipt, .. } = source.prepare(&cell, request.method, limits, budget)?;
        Ok(PreparedStep {
            state: &mut self.state,
            receipt,
        })
    }
}

/// Exclusive installation authority over the producer's actual committed state.
/// The receipt borrows the same operator; source replacement is impossible.
///
/// ```compile_fail
/// use navier::free_surface::response::*;
/// fn conflict(producer: &mut Producer, request: StepRequest, budget: &mut Budget) {
///     let pending = producer.prepare(request, Limits::default(), budget).unwrap();
///     let _source = producer.snapshot();
///     pending.commit();
/// }
/// ```
#[derive(Debug)]
#[must_use = "commit installs this exact candidate; drop/cancel preserves source"]
pub struct PreparedStep<'p> {
    state: &'p mut OwnedState,
    receipt: Receipt<'p>,
}
impl PreparedStep<'_> {
    /// Existing original-word capture, diagnostics and temporal readouts remain
    /// available while the proposal is borrowed; the receipt cannot escape it.
    pub const fn receipt(&self) -> &Receipt<'_> {
        &self.receipt
    }
    pub fn cancel(self) {}
    /// Installs through the original commit operation, then publishes a copy.
    /// Cancellation after successful preparation does not revoke this authority.
    pub fn commit(self) -> Snapshot {
        let mut source = self.state.borrowed_state(self.receipt.operator);
        let receipt = Prepared {
            state: &mut source,
            receipt: self.receipt,
        }
        .commit();
        self.state.values = source.values;
        self.state.time = source.time;
        self.state.steps = source.steps;
        snapshot(receipt.operator, self.state)
    }
}

fn snapshot(operator: &Operator, state: &OwnedState) -> Snapshot {
    Snapshot {
        parameters: operator.parameters,
        order: operator.order,
        values: state.values,
        time: state.time,
        steps: state.steps,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_step_identity_refuses_without_resetting_or_installing() {
        let parameters = Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.7]).unwrap();
        let operator = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
        let mut producer = Producer::rest(operator, 0.0).unwrap();
        producer.state.steps = u64::MAX;
        let before = producer.snapshot();
        let mut budget = Budget::new(10);
        let request = StepRequest {
            duration: 1.0 / 32.0,
            start_load: [Traction::ZERO; MODES],
            end_load: [Traction::ZERO; MODES],
            method: Method::RadauIIA,
        };
        assert!(matches!(
            producer.prepare(request, Limits::default(), &mut budget),
            Err(Error::Time)
        ));
        assert_eq!(producer.snapshot(), before);
        assert_eq!(budget.remaining(), 9);
    }
}

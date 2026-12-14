//! Receipt-endpoint coefficient transfer. A copied old rate is a diagnostic,
//! never a claim about the target operator's next polynomial derivative.

use super::*;

mod words;
pub(super) use words::split_vertical_words;

// One exact physical cell payload. Transfers preserve it; commits replace it.
// Diagnostics do not authenticate physical history. Float fields are compared
// as original words, including signed zero, rather than by numerical equality.
#[derive(Clone, Copy, Debug)]
pub(super) struct CommitHistory {
    parameters: Parameters,
    order: VerticalOrder,
    source: Coefficients,
    stages: [Coefficients; 2],
    start: f64,
    duration: f64,
    stage_times: [f64; 2],
    method: Method,
    start_load: Loads,
    end_load: Loads,
    steps: u64,
    surviving: VerticalOrder,
}

impl CommitHistory {
    pub(super) fn new(receipt: &Receipt<'_>, steps: u64) -> Self {
        Self {
            parameters: receipt.operator.parameters,
            order: receipt.operator.order,
            source: receipt.source,
            stages: receipt.stages,
            start: receipt.start,
            duration: receipt.duration,
            stage_times: receipt.stage_times,
            method: receipt.method,
            start_load: receipt.start_load,
            end_load: receipt.end_load,
            steps,
            surviving: receipt.operator.order,
        }
    }

    fn matches(&self, receipt: &Receipt<'_>) -> bool {
        let same_method = matches!(
            (self.method, receipt.method),
            (Method::BackwardEuler, Method::BackwardEuler) | (Method::RadauIIA, Method::RadauIIA)
        );
        let left_parameters = self.parameters.bits;
        let right_parameters = receipt.operator.parameters.bits;
        let same_parameters = left_parameters[0] == right_parameters[0]
            && left_parameters[1] == right_parameters[1]
            && left_parameters[2] == right_parameters[2]
            && left_parameters[3] == right_parameters[3]
            && left_parameters[4] == right_parameters[4]
            && left_parameters[5] == right_parameters[5];
        same_parameters
            && self.order.poloidal == receipt.operator.order.poloidal
            && self.order.transverse == receipt.operator.order.transverse
            && same_method
            && self.start.to_bits() == receipt.start.to_bits()
            && self.duration.to_bits() == receipt.duration.to_bits()
            && self.stage_times[0].to_bits() == receipt.stage_times[0].to_bits()
            && self.stage_times[1].to_bits() == receipt.stage_times[1].to_bits()
            && same_values(&self.source, &receipt.source)
            && same_values(&self.stages[0], &receipt.stages[0])
            && same_values(&self.stages[1], &receipt.stages[1])
            && same_loads(&self.start_load, &receipt.start_load)
            && same_loads(&self.end_load, &receipt.end_load)
    }
}

/// A refusal returns the unchanged owned source; no target state was installed.
#[derive(Debug)]
pub struct TransferRefusal<'source> {
    error: Error,
    source: State<'source>,
}

impl<'source> TransferRefusal<'source> {
    pub const fn error(&self) -> &Error {
        &self.error
    }
    pub const fn source(&self) -> &State<'source> {
        &self.source
    }
    pub fn into_parts(self) -> (Error, State<'source>) {
        (self.error, self.source)
    }
}

/// Immutable handoff evidence, borrowing the complete original receipt history.
/// Native rate arrays are floating derivative outputs, not exact rate certificates.
#[derive(Debug)]
pub struct DetailTransfer<'receipt, 'origin, 'source, 'target> {
    pub(super) previous: &'receipt Receipt<'origin>,
    pub(super) source_operator: &'source Operator,
    pub(super) target: &'target Operator,
    pub(super) time: f64,
    steps: u64,
    source_surviving: VerticalOrder,
    target_surviving: VerticalOrder,
    pub(super) source_values: Coefficients,
    pub(super) retained: Coefficients,
    discarded: Coefficients,
    pub(super) old_rate: Coefficients,
    pub(super) retained_rate: Coefficients,
    discarded_rate: Coefficients,
}

/// Original source/stage/duration/load words remain available for exact rate
/// reconstruction. The endpoint masks below contain no rounded rate claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DetailTransferWords {
    pub previous: RowWords,
    pub target_order: [usize; 2],
    pub source_order: [usize; 2],
    pub source_surviving: [usize; 2],
    pub target_surviving: [usize; 2],
    pub endpoint_time: u64,
    pub steps: u64,
    pub retained_poloidal: [u64; MAX_VERTICAL],
    pub discarded_poloidal: [u64; MAX_VERTICAL],
    pub retained_transverse: [u64; MAX_VERTICAL],
    pub discarded_transverse: [u64; MAX_VERTICAL],
    pub retained_height: u64,
}

/// Three numerical observations at the handoff. `successor` may come from an
/// uncommitted preparation; matching lineage grants no commit or error authority.
#[derive(Clone, Copy, Debug)]
pub struct DetailObservation {
    /// The current source representation with its cumulative old-rate mask.
    /// After immediate chains this differs from the original receipt itself.
    pub source_old_rate: spatial::BulkReadout,
    pub mapped_old_rate: spatial::BulkReadout,
    pub successor_right: spatial::BulkReadout,
    pub previous_applied_traction: [f64; 3],
    pub successor_applied_traction: [f64; 3],
    /// Bitwise change between original previous-end and successor-start loads.
    pub load_words_changed: bool,
}

pub(super) fn same_loads(left: &Loads, right: &Loads) -> bool {
    let mut same = true;
    let mut m = 0;
    while m < MODES {
        let a = left[m];
        let b = right[m];
        let mut p = 0;
        while p < 2 {
            same = same && a.normal[p].to_bits() == b.normal[p].to_bits();
            let mut j = 0;
            while j < 2 {
                same = same && a.shear[j][p].to_bits() == b.shear[j][p].to_bits();
                j += 1;
            }
            p += 1;
        }
        m += 1;
    }
    same
}

fn same_values(left: &Coefficients, right: &Coefficients) -> bool {
    let mut same = true;
    let mut m = 0;
    while m < MODES {
        let a = left[m];
        let b = right[m];
        let mut p = 0;
        while p < 2 {
            same = same && a.height[p].to_bits() == b.height[p].to_bits();
            let mut i = 0;
            while i < MAX_VERTICAL {
                same = same
                    && a.poloidal[i][p].to_bits() == b.poloidal[i][p].to_bits()
                    && a.transverse[i][p].to_bits() == b.transverse[i][p].to_bits();
                i += 1;
            }
            p += 1;
        }
        m += 1;
    }
    same
}

fn split(
    values: &Coefficients,
    old: VerticalOrder,
    new: VerticalOrder,
) -> (Coefficients, Coefficients) {
    let mut retained = [ModeCoefficients::ZERO; MODES];
    let mut discarded = retained;
    for m in 0..MODES {
        retained[m].height = values[m].height;
        for p in 0..2 {
            let poloidal = split_vertical_words(
                values[m].poloidal.map(|phase| phase[p].to_bits()),
                old.poloidal,
                new.poloidal,
            )
            .expect("admitted poloidal counts fit the fixed word array");
            let transverse = split_vertical_words(
                values[m].transverse.map(|phase| phase[p].to_bits()),
                old.transverse,
                new.transverse,
            )
            .expect("admitted transverse counts fit the fixed word array");
            for i in 0..MAX_VERTICAL {
                retained[m].poloidal[i][p] = f64::from_bits(poloidal.retained[i]);
                discarded[m].poloidal[i][p] = f64::from_bits(poloidal.discarded[i]);
                retained[m].transverse[i][p] = f64::from_bits(transverse.retained[i]);
                discarded[m].transverse[i][p] = f64::from_bits(transverse.discarded[i]);
            }
        }
    }
    (retained, discarded)
}

impl<'source> State<'source> {
    /// Changes only the vertical representation of the last committed cell.
    /// The supplied receipt must match its retained physical words exactly.
    /// Each sector independently retains its prefix, discards its tail, or pads
    /// with +0. Height, original parameter words, time bits and steps survive.
    /// The next cell and its loads must be supplied explicitly to the target.
    #[allow(clippy::result_large_err)] // Fixed source storage survives refusal without a heap allocation.
    pub fn transfer<'receipt, 'origin, 'target>(
        self,
        target: &'target Operator,
        previous: &'receipt Receipt<'origin>,
    ) -> Result<
        (
            State<'target>,
            DetailTransfer<'receipt, 'origin, 'source, 'target>,
        ),
        TransferRefusal<'source>,
    > {
        let checked = || {
            let history = validate_detail_transfer(&self, target, previous)?;
            let original_rate = previous.derivative(1.0)?;
            Ok((
                split(&original_rate, previous.operator.order, history.surviving).0,
                *history,
            ))
        };
        let (old_rate, mut history) = match checked() {
            Ok(values) => values,
            Err(error) => {
                return Err(TransferRefusal {
                    error,
                    source: self,
                });
            }
        };
        let (retained, discarded) = split(&self.values, self.operator.order, target.order);
        let (retained_rate, discarded_rate) = split(&old_rate, self.operator.order, target.order);
        let source_surviving = history.surviving;
        history.surviving = surviving_order(source_surviving, target.order);
        let state = State {
            operator: target,
            values: retained,
            time: self.time,
            steps: self.steps,
            history: Some(history),
        };
        let transfer = DetailTransfer {
            previous,
            source_operator: self.operator,
            target,
            time: self.time,
            steps: self.steps,
            source_surviving,
            target_surviving: history.surviving,
            source_values: self.values,
            retained,
            discarded,
            old_rate,
            retained_rate,
            discarded_rate,
        };
        Ok((state, transfer))
    }
}

impl<'receipt, 'origin, 'source, 'target> DetailTransfer<'receipt, 'origin, 'source, 'target> {
    pub const fn previous(&self) -> &'receipt Receipt<'origin> {
        self.previous
    }
    pub const fn target(&self) -> &'target Operator {
        self.target
    }
    pub const fn source_operator(&self) -> &'source Operator {
        self.source_operator
    }
    pub const fn source_values(&self) -> &Coefficients {
        &self.source_values
    }
    pub const fn source_surviving(&self) -> VerticalOrder {
        self.source_surviving
    }
    pub const fn target_surviving(&self) -> VerticalOrder {
        self.target_surviving
    }
    pub const fn time(&self) -> f64 {
        self.time
    }
    pub const fn steps(&self) -> u64 {
        self.steps
    }
    pub const fn retained_values(&self) -> &Coefficients {
        &self.retained
    }
    pub const fn discarded_values(&self) -> &Coefficients {
        &self.discarded
    }
    pub const fn old_rate(&self) -> &Coefficients {
        &self.old_rate
    }
    pub const fn retained_old_rate(&self) -> &Coefficients {
        &self.retained_rate
    }
    pub const fn discarded_old_rate(&self) -> &Coefficients {
        &self.discarded_rate
    }

    pub(super) fn validate_successor(&self, successor: &Receipt<'target>) -> Result<(), Error> {
        if !std::ptr::eq(self.target, successor.operator)
            || self.time.to_bits() != successor.start.to_bits()
            || !same_values(&self.retained, &successor.source)
        {
            return Err(Error::DetailSuccessor);
        }
        Ok(())
    }

    /// Captures actual retained/tail endpoint words and the untouched old
    /// receipt. Exact old rates must be derived from its vertices and duration.
    #[allow(clippy::question_mark)] // Explicit matches avoid an unmodeled Option Try boundary in extraction.
    pub fn capture(&self, mode: usize, phase: usize) -> Option<DetailTransferWords> {
        let previous = match self.previous.capture(mode, phase, 0, Equation::Kinematic) {
            Some(words) => words,
            None => return None,
        };
        let endpoint = previous.temporal.stages - 1;
        let source_poloidal = match split_vertical_words(
            previous.stage_poloidal[endpoint],
            previous.order[0],
            self.source_surviving.poloidal,
        ) {
            Some(words) => words,
            None => return None,
        };
        let source_transverse = match split_vertical_words(
            previous.stage_transverse[endpoint],
            previous.order[1],
            self.source_surviving.transverse,
        ) {
            Some(words) => words,
            None => return None,
        };
        let poloidal = match split_vertical_words(
            source_poloidal.retained,
            self.source_operator.order.poloidal,
            self.target.order.poloidal,
        ) {
            Some(words) => words,
            None => return None,
        };
        let transverse = match split_vertical_words(
            source_transverse.retained,
            self.source_operator.order.transverse,
            self.target.order.transverse,
        ) {
            Some(words) => words,
            None => return None,
        };
        Some(DetailTransferWords {
            previous,
            target_order: [self.target.order.poloidal, self.target.order.transverse],
            source_order: [
                self.source_operator.order.poloidal,
                self.source_operator.order.transverse,
            ],
            source_surviving: [
                self.source_surviving.poloidal,
                self.source_surviving.transverse,
            ],
            target_surviving: [
                self.target_surviving.poloidal,
                self.target_surviving.transverse,
            ],
            endpoint_time: self.time.to_bits(),
            steps: self.steps,
            retained_poloidal: poloidal.retained,
            discarded_poloidal: poloidal.discarded,
            retained_transverse: transverse.retained,
            discarded_transverse: transverse.discarded,
            retained_height: previous.stage_height[endpoint],
        })
    }
}

// Keep the existing production source equations and spans unchanged.
impl CommitHistory {
    pub(super) fn probe_matches_receipt(&self, receipt: &Receipt<'_>) -> bool {
        self.matches(receipt)
    }

    pub(super) fn probe_same_history(&self, other: &Self) -> bool {
        self.parameters == other.parameters
            && self.order == other.order
            && self.method as u8 == other.method as u8
            && self.start.to_bits() == other.start.to_bits()
            && self.duration.to_bits() == other.duration.to_bits()
            && self.stage_times.map(f64::to_bits) == other.stage_times.map(f64::to_bits)
            && self.steps == other.steps
            && self.surviving == other.surviving
            && same_values(&self.source, &other.source)
            && same_values(&self.stages[0], &other.stages[0])
            && same_values(&self.stages[1], &other.stages[1])
            && same_loads(&self.start_load, &other.start_load)
            && same_loads(&self.end_load, &other.end_load)
    }

    pub(super) const fn probe_surviving(&self) -> VerticalOrder {
        self.surviving
    }

    pub(super) fn probe_transferred(&self, surviving: VerticalOrder) -> Self {
        let mut history = *self;
        history.surviving = surviving;
        history
    }
}

pub(super) fn surviving_order(source: VerticalOrder, target: VerticalOrder) -> VerticalOrder {
    let poloidal = if source.poloidal < target.poloidal {
        source.poloidal
    } else {
        target.poloidal
    };
    let transverse = if source.transverse < target.transverse {
        source.transverse
    } else {
        target.transverse
    };
    VerticalOrder {
        poloidal,
        transverse,
    }
}

impl CommitHistory {
    pub(super) const fn surviving(&self) -> VerticalOrder {
        self.surviving
    }
}

fn same_endpoint_sector(
    current: &[Phase; MAX_VERTICAL],
    previous: &[Phase; MAX_VERTICAL],
    phase: usize,
    kept: usize,
) -> bool {
    let mut same = true;
    let mut index = 0;
    while index < MAX_VERTICAL {
        let expected = if index < kept {
            previous[index][phase].to_bits()
        } else {
            0
        };
        same = same && current[index][phase].to_bits() == expected;
        index += 1;
    }
    same
}

fn same_endpoint(current: &Coefficients, previous: &Coefficients, kept: VerticalOrder) -> bool {
    let mut same = true;
    let mut mode = 0;
    while mode < MODES {
        let current = current[mode];
        let previous = previous[mode];
        let mut phase = 0;
        while phase < 2 {
            let same_poloidal =
                same_endpoint_sector(&current.poloidal, &previous.poloidal, phase, kept.poloidal);
            let same_transverse = same_endpoint_sector(
                &current.transverse,
                &previous.transverse,
                phase,
                kept.transverse,
            );
            same = same
                && current.height[phase].to_bits() == previous.height[phase].to_bits()
                && same_poloidal
                && same_transverse;
            phase += 1;
        }
        mode += 1;
    }
    same
}

fn same_parameters(left: Parameters, right: Parameters) -> bool {
    left.bits[0] == right.bits[0]
        && left.bits[1] == right.bits[1]
        && left.bits[2] == right.bits[2]
        && left.bits[3] == right.bits[3]
        && left.bits[4] == right.bits[4]
        && left.bits[5] == right.bits[5]
}

// Authentication ends at the current physical endpoint. Deriving old rates
// or starting another cell is independent of this authority check.
pub(super) fn validate_detail_transfer<'s>(
    source: &'s State<'_>,
    target: &Operator,
    previous: &Receipt<'_>,
) -> Result<&'s CommitHistory, Error> {
    if !same_parameters(source.operator.parameters, target.parameters) {
        return Err(Error::DetailParameters);
    }
    let history = match &source.history {
        Some(history) => history,
        None => return Err(Error::DetailHistory),
    };
    if !same_parameters(source.operator.parameters, previous.operator.parameters)
        || !history.matches(previous)
    {
        return Err(Error::DetailHistory);
    }
    let kept = surviving_order(previous.operator.order, history.surviving);
    if source.time.to_bits() != previous.stage_times[previous.method.stages() - 1].to_bits()
        || source.steps != history.steps
        || !same_endpoint(&source.values, previous.endpoint(), kept)
    {
        return Err(Error::DetailSource);
    }
    Ok(history)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::free_surface::phase::TurnCoordinate;

    fn operator(poloidal: usize, transverse: usize) -> Operator {
        Operator::new(
            Parameters::new([2.0, 3.0, 0.125, 1.25, 0.5, 0.5]).unwrap(),
            VerticalOrder::new(poloidal, transverse).unwrap(),
        )
        .unwrap()
    }

    // Private arbitrary-polynomial controls isolate the transfer from a solve.
    fn polynomial(op: &Operator, source: Coefficients, endpoint: Coefficients) -> Receipt<'_> {
        let mut state = op.rest(0.0).unwrap();
        let cell = op
            .traction_cell(0.0, 2.0, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
            .unwrap();
        let mut receipt = state
            .prepare(
                &cell,
                Method::BackwardEuler,
                Limits::default(),
                &mut Budget::new(10_000_000),
            )
            .unwrap()
            .commit();
        receipt.source = source;
        receipt.stages[0] = endpoint;
        receipt
    }

    fn controlled_state<'o>(op: &'o Operator, receipt: &Receipt<'_>, steps: u64) -> State<'o> {
        let mut state = op
            .state(*receipt.endpoint(), receipt.stage_times()[0])
            .unwrap();
        state.steps = steps;
        state.history = Some(CommitHistory::new(receipt, steps));
        state
    }

    #[test]
    fn payload_matching_detects_each_original_word_and_metadata_change() {
        let op = operator(4, 3);
        let previous = polynomial(
            &op,
            [ModeCoefficients::ZERO; MODES],
            [ModeCoefficients::ZERO; MODES],
        );
        let history = CommitHistory::new(&previous, 1);
        assert!(history.matches(&previous));
        let differs = |change: &dyn Fn(&mut CommitHistory)| {
            let mut changed = history;
            change(&mut changed);
            assert!(!changed.matches(&previous));
        };
        for index in 0..6 {
            differs(&|h| h.parameters.bits[index] ^= 1);
        }
        differs(&|h| h.order.poloidal += 1);
        differs(&|h| h.order.transverse += 1);
        differs(&|h| h.method = Method::RadauIIA);
        differs(&|h| h.start = -0.0); // Numerically equal, different original word.
        differs(&|h| h.duration = f64::from_bits(h.duration.to_bits() ^ 1));
        for stage in 0..2 {
            differs(&|h| h.stage_times[stage] = f64::from_bits(h.stage_times[stage].to_bits() ^ 1));
        }
        for m in 0..MODES {
            for p in 0..2 {
                differs(&|h| h.source[m].height[p] = -0.0);
                differs(&|h| h.start_load[m].normal[p] = -0.0);
                differs(&|h| h.end_load[m].normal[p] = -0.0);
                for axis in 0..2 {
                    differs(&|h| h.start_load[m].shear[axis][p] = -0.0);
                    differs(&|h| h.end_load[m].shear[axis][p] = -0.0);
                }
                for i in 0..MAX_VERTICAL {
                    differs(&|h| h.source[m].poloidal[i][p] = -0.0);
                    differs(&|h| h.source[m].transverse[i][p] = -0.0);
                    for stage in 0..2 {
                        differs(&|h| h.stages[stage][m].poloidal[i][p] = -0.0);
                        differs(&|h| h.stages[stage][m].transverse[i][p] = -0.0);
                    }
                }
                for stage in 0..2 {
                    differs(&|h| h.stages[stage][m].height[p] = -0.0);
                }
            }
        }
    }

    #[test]
    fn isolated_state_and_rate_tails_have_distinct_pressure_effects() {
        let old = operator(3, 2);
        let target = operator(2, 1);
        let point = [TurnCoordinate::from_word(0); 2];
        let mut tail = [ModeCoefficients::ZERO; MODES];
        tail[0].poloidal[2] = [1.0, -0.375];
        tail[0].transverse[1] = [0.25, -0.5];
        for rate_only in [false, true] {
            let endpoint = if rate_only {
                [ModeCoefficients::ZERO; MODES]
            } else {
                tail
            };
            let source = if rate_only { tail } else { endpoint };
            let previous = polynomial(&old, source, endpoint);
            let state = controlled_state(&old, &previous, 1);
            let (mut next, transfer) = state.transfer(&target, &previous).unwrap();
            let cell = target
                .traction_cell(2.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
                .unwrap();
            let successor = next
                .prepare(
                    &cell,
                    Method::BackwardEuler,
                    Limits::default(),
                    &mut Budget::new(10_000_000),
                )
                .unwrap()
                .commit();
            let depth = if rate_only { 0.25 } else { 1.0 };
            let observation = transfer.observe(&successor, point, depth).unwrap();
            let pressure = observation.source_old_rate.dynamic_pressure
                - observation.mapped_old_rate.dynamic_pressure;
            // beta2'''(1)=6; beta2'(1/4)=3/32, old rate=-beta2/2.
            let expected = 2.0_f64.sqrt() * if rate_only { 9.0 / 32.0 } else { 3.0 / 8.0 };
            assert!((pressure - expected).abs() < 2e-12);
            if rate_only {
                assert_eq!(
                    transfer.discarded_values(),
                    &[ModeCoefficients::ZERO; MODES]
                );
                assert_ne!(transfer.discarded_old_rate()[0].poloidal[2], [0.0; 2]);
            } else {
                assert_eq!(
                    transfer.discarded_old_rate(),
                    &[ModeCoefficients::ZERO; MODES]
                );
                for j in 0..3 {
                    assert!(
                        (observation.source_old_rate.spatial.velocity[j]
                            - observation.mapped_old_rate.spatial.velocity[j])
                            .abs()
                            < 2e-12
                    );
                }
                assert!(
                    (observation.source_old_rate.normal_traction
                        - observation.mapped_old_rate.normal_traction
                        + pressure)
                        .abs()
                        < 2e-12
                );
                assert_ne!(
                    observation
                        .source_old_rate
                        .spatial
                        .tangential_viscous_stress,
                    observation
                        .mapped_old_rate
                        .spatial
                        .tangential_viscous_stress
                );
            }
        }
    }

    #[test]
    fn signed_zero_words_mixed_sectors_and_derivative_refusal_preserve_source() {
        let old = operator(4, 2);
        let target = operator(2, 4);
        let mut values = [ModeCoefficients::ZERO; MODES];
        values[0].poloidal[0][0] = -0.0;
        values[0].poloidal[3][1] = -0.0;
        values[1].transverse[1] = [0.125, -0.0];
        values[2].height[1] = -0.0;
        let previous = polynomial(&old, values, values);
        let state = controlled_state(&old, &previous, 11);
        let (state, transfer) = state.transfer(&target, &previous).unwrap();
        assert_eq!(state.time().to_bits(), 2.0_f64.to_bits());
        assert_eq!(state.steps(), 11);
        assert_eq!(
            state.values()[0].poloidal[0][0].to_bits(),
            (-0.0_f64).to_bits()
        );
        assert_eq!(
            transfer.discarded_values()[0].poloidal[3][1].to_bits(),
            (-0.0_f64).to_bits()
        );
        assert_eq!(
            state.values()[1].transverse[1][1].to_bits(),
            (-0.0_f64).to_bits()
        );
        assert_eq!(state.values()[1].transverse[2][1].to_bits(), 0);
        for m in 0..MODES {
            for p in 0..2 {
                let words = transfer.capture(m, p).unwrap();
                for i in 0..MAX_VERTICAL {
                    assert_eq!(
                        words.retained_poloidal[i],
                        state.values()[m].poloidal[i][p].to_bits()
                    );
                    assert_eq!(
                        words.discarded_poloidal[i],
                        transfer.discarded_values()[m].poloidal[i][p].to_bits()
                    );
                    assert_eq!(
                        words.retained_transverse[i],
                        state.values()[m].transverse[i][p].to_bits()
                    );
                }
            }
        }
        assert!(transfer.capture(MODES, 0).is_none());
        assert!(transfer.capture(0, 2).is_none());
        let mut broken = polynomial(&old, values, values);
        broken.duration = f64::from_bits(1);
        let expected = broken.derivative(1.0).unwrap_err();
        let state = controlled_state(&old, &broken, 0);
        let refusal = state.transfer(&target, &broken).unwrap_err();
        assert_eq!(refusal.error(), &expected);
        assert!(same_values(refusal.source().values(), &values));
        assert_eq!(refusal.source().time(), 2.0);
        assert_eq!(refusal.source().steps(), 0);
    }
}

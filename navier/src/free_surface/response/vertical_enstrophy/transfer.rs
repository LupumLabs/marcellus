//! Exact change of vertical enstrophy at a prospective detail handoff.

use super::super::detail::{split_vertical_words, surviving_order, validate_detail_transfer};
use super::super::residual::arithmetic::Integer;
use super::super::{
    Budget, BudgetCoreFailure, Error, MAX_VERTICAL, MODES, ModeCoefficients, Operator, Phase,
    Receipt, State, VerticalOrder,
};
use super::kernel::endpoint;
use super::{VERTICAL_ENSTROPHY_LIMBS, VERTICAL_ENSTROPHY_WORK_BOUND, VerticalEnstrophyRatio};

/// Fixed work allowance for authentication, projection, and two endpoint forms.
/// One credit has the same meaning as for `Receipt::vertical_enstrophy`.
pub const VERTICAL_ENSTROPHY_TRANSFER_WORK_BOUND: u64 = 2 * VERTICAL_ENSTROPHY_WORK_BOUND;

#[derive(Clone, Debug, PartialEq)]
pub enum VerticalEnstrophyTransferRefusal {
    Detail(Error),
    ArithmeticCapacity,
    Budget,
    Cancelled,
}

type PhaseWords = [u64; MAX_VERTICAL];
type ModeWords = [PhaseWords; 2];
pub(in super::super) type TransverseWords = [ModeWords; MODES];

/// Current and candidate endpoint inputs. The two arrays are ordered by
/// catalogue mode, cosine/sine phase, and vertical index. Order and survivor
/// pairs give the poloidal and transverse counts, respectively.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerticalEnstrophyTransferWords {
    pub parameters: [u64; 6],
    pub endpoint_time: u64,
    pub steps: u64,
    pub source_order: [usize; 2],
    pub target_order: [usize; 2],
    pub source_surviving: [usize; 2],
    pub target_surviving: [usize; 2],
    pub source_transverse: [[[u64; MAX_VERTICAL]; 2]; MODES],
    pub target_transverse: [[[u64; MAX_VERTICAL]; 2]; MODES],
}

/// Signed target-minus-current vertical enstrophy in metres per second squared.
/// Zero has a nonnegative sign. All modes and the total share one exact scale.
#[derive(Clone, Copy, Debug)]
pub struct SignedVerticalEnstrophyRatio<'a> {
    negative: bool,
    magnitude: VerticalEnstrophyRatio<'a>,
}

impl<'a> SignedVerticalEnstrophyRatio<'a> {
    pub const fn is_negative(self) -> bool {
        self.negative
    }

    pub const fn magnitude(self) -> VerticalEnstrophyRatio<'a> {
        self.magnitude
    }
}

/// Exact change at one physical endpoint, borrowing the last committed receipt
/// and candidate target. The source state remains available for transfer.
#[derive(Debug)]
pub struct VerticalEnstrophyTransfer<'receipt, 'origin, 'target> {
    previous: &'receipt Receipt<'origin>,
    target: &'target Operator,
    words: VerticalEnstrophyTransferWords,
    components: endpoint::Components,
}

impl<'receipt, 'origin, 'target> VerticalEnstrophyTransfer<'receipt, 'origin, 'target> {
    pub const fn previous(&self) -> &'receipt Receipt<'origin> {
        self.previous
    }

    pub const fn target(&self) -> &'target Operator {
        self.target
    }

    pub const fn words(&self) -> &VerticalEnstrophyTransferWords {
        &self.words
    }

    /// Signed change for both real phases of the selected mode in `WAVES` order.
    pub fn mode(&self, mode: usize) -> Option<SignedVerticalEnstrophyRatio<'_>> {
        Some(self.ratio(self.components.modes.get(mode)?))
    }

    /// Sum of the signed changes over all three modes.
    pub const fn total(&self) -> SignedVerticalEnstrophyRatio<'_> {
        self.ratio(&self.components.total)
    }

    const fn ratio<'a>(
        &self,
        value: &'a Integer<VERTICAL_ENSTROPHY_LIMBS>,
    ) -> SignedVerticalEnstrophyRatio<'a> {
        SignedVerticalEnstrophyRatio {
            negative: value.negative,
            magnitude: VerticalEnstrophyRatio {
                numerator: &value.magnitude,
                binary_exponent: self.components.binary_exponent,
            },
        }
    }
}

fn phase_words(values: &[Phase; MAX_VERTICAL], phase: usize) -> PhaseWords {
    let mut words = [0; MAX_VERTICAL];
    let mut index = 0;
    while index < MAX_VERTICAL {
        words[index] = values[index][phase].to_bits();
        index += 1;
    }
    words
}

struct TransverseMode {
    source: ModeWords,
    target: ModeWords,
}

#[allow(clippy::question_mark)] // Keep the Option matches transparent in extraction.
fn capture_mode(values: &ModeCoefficients, source: usize, target: usize) -> Option<TransverseMode> {
    let cosine = phase_words(&values.transverse, 0);
    let sine = phase_words(&values.transverse, 1);
    let mapped_cosine = match split_vertical_words(cosine, source, target) {
        Some(words) => words.retained,
        None => return None,
    };
    let mapped_sine = match split_vertical_words(sine, source, target) {
        Some(words) => words.retained,
        None => return None,
    };
    Some(TransverseMode {
        source: [cosine, sine],
        target: [mapped_cosine, mapped_sine],
    })
}

#[allow(clippy::question_mark)] // Keep the Option matches transparent in extraction.
fn capture_words(
    source: &State<'_>,
    target: &Operator,
    source_surviving: VerticalOrder,
) -> Option<VerticalEnstrophyTransferWords> {
    let source_order = source.operator.order;
    let target_order = target.order;
    let old = source_order.transverse;
    let new = target_order.transverse;
    let first = match capture_mode(&source.values[0], old, new) {
        Some(words) => words,
        None => return None,
    };
    let second = match capture_mode(&source.values[1], old, new) {
        Some(words) => words,
        None => return None,
    };
    let third = match capture_mode(&source.values[2], old, new) {
        Some(words) => words,
        None => return None,
    };
    let target_surviving = surviving_order(source_surviving, target_order);
    Some(VerticalEnstrophyTransferWords {
        parameters: source.operator.parameters.bits,
        endpoint_time: source.time.to_bits(),
        steps: source.steps,
        source_order: [source_order.poloidal, old],
        target_order: [target_order.poloidal, new],
        source_surviving: [source_surviving.poloidal, source_surviving.transverse],
        target_surviving: [target_surviving.poloidal, target_surviving.transverse],
        source_transverse: [first.source, second.source, third.source],
        target_transverse: [first.target, second.target, third.target],
    })
}

fn charge(budget: &mut Budget, work: u64) -> Result<(), VerticalEnstrophyTransferRefusal> {
    match budget.charge_core(work) {
        Ok(()) => Ok(()),
        Err(BudgetCoreFailure::Work) => Err(VerticalEnstrophyTransferRefusal::Budget),
        Err(BudgetCoreFailure::Cancelled) => Err(VerticalEnstrophyTransferRefusal::Cancelled),
    }
}

impl State<'_> {
    /// Preview the exact change in half the full-area mean of depth-integrated
    /// squared vertical vorticity at the last committed endpoint.
    ///
    /// The current endpoint includes all preceding detail masks. The candidate
    /// is the state that the same prefix transfer would install for `target`.
    /// The change uses only those two representations of this endpoint.
    /// The fixed work debit precedes authentication and cancellation is checked
    /// again before returning the complete reading.
    pub fn preview_vertical_enstrophy_transfer<'receipt, 'origin, 'target>(
        &self,
        target: &'target Operator,
        previous: &'receipt Receipt<'origin>,
        budget: &mut Budget,
    ) -> Result<
        VerticalEnstrophyTransfer<'receipt, 'origin, 'target>,
        VerticalEnstrophyTransferRefusal,
    > {
        charge(budget, VERTICAL_ENSTROPHY_TRANSFER_WORK_BOUND)?;
        let history = validate_detail_transfer(self, target, previous)
            .map_err(VerticalEnstrophyTransferRefusal::Detail)?;
        let words = capture_words(self, target, history.surviving())
            .ok_or(VerticalEnstrophyTransferRefusal::Detail(Error::Order))?;
        let components = endpoint::evaluate(&words)
            .map_err(|_| VerticalEnstrophyTransferRefusal::ArithmeticCapacity)?;
        charge(budget, 0)?;
        Ok(VerticalEnstrophyTransfer {
            previous,
            target,
            words,
            components,
        })
    }
}

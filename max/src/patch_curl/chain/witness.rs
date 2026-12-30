use super::super::{Block, Rational, budget_word, decode_word, matrix};
use super::verdict::{self, AdjointFailure, PrimalFailure, TargetWords};
use super::{ChainPatch, Check, Error, Seam, Topology, Vector, check_shape};
use crate::replay::curl::{FrozenWorkCoordinates, RationalValue, SquaredCurlBudget};

pub(super) trait Reserve {
    // Success supplies an empty vector with at least the requested capacity.
    fn reserve<T>(&mut self, capacity: usize) -> Result<Vec<T>, ()>;
}

pub(super) struct Heap;

impl Reserve for Heap {
    fn reserve<T>(&mut self, capacity: usize) -> Result<Vec<T>, ()> {
        match matrix::reserve(capacity) {
            Ok(values) => Ok(values),
            Err(_) => Err(()),
        }
    }
}

// Keep the row borrow separate from the outer slice in the extracted loop.
pub(super) trait WordRow {
    fn words(&self) -> &[RationalValue];
}

impl WordRow for &[RationalValue] {
    fn words(&self) -> &[RationalValue] {
        self
    }
}

#[derive(Clone, Copy)]
enum Rows<'a> {
    Full(&'a [ChainPatch]),
    Reduced(&'a [Block]),
    Reactions(&'a [Seam]),
}

impl Rows<'_> {
    fn count(self) -> (usize, Vector) {
        match self {
            Self::Full(patches) => (patches.len(), Vector::Fields),
            Self::Reduced(blocks) => (blocks.len(), Vector::Fields),
            Self::Reactions(seams) => (seams.len(), Vector::Reactions),
        }
    }

    fn row(self, index: usize) -> (usize, Vector) {
        match self {
            Self::Full(patches) => (
                patches[index].patch.block.columns(),
                Vector::LocalField(index),
            ),
            Self::Reduced(blocks) => (blocks[index].columns(), Vector::ReducedField(index)),
            Self::Reactions(seams) => (seams[index].edges.len(), Vector::Reaction(index)),
        }
    }
}

fn allocate<A: Reserve, T>(storage: &mut A, capacity: usize) -> Result<Vec<T>, Error> {
    match storage.reserve(capacity) {
        Ok(values) => Ok(values),
        Err(()) => Err(Error::Allocation),
    }
}

fn decode<A: Reserve>(
    storage: &mut A,
    words: &[RationalValue],
    expected: usize,
    vector: Vector,
) -> Result<Vec<Rational>, Error> {
    check_shape(words.len(), expected, vector)?;
    let mut values = allocate(storage, expected)?;
    let mut index = 0;
    while index < words.len() {
        values.push(decode_word(words[index]));
        index += 1;
    }
    Ok(values)
}

fn decode_rows<A: Reserve, W: WordRow>(
    storage: &mut A,
    words: &[W],
    rows: Rows<'_>,
) -> Result<Vec<Vec<Rational>>, Error> {
    let (expected, vector) = rows.count();
    check_shape(words.len(), expected, vector)?;
    let mut values = allocate(storage, expected)?;
    let mut index = 0;
    while index < words.len() {
        let (width, vector) = rows.row(index);
        values.push(decode(storage, words[index].words(), width, vector)?);
        index += 1;
    }
    Ok(values)
}

fn fields<'a>(topology: &'a Topology, charts: &'a [Block]) -> Rows<'a> {
    if charts.is_empty() {
        Rows::Full(&topology.patches)
    } else {
        Rows::Reduced(charts)
    }
}

fn target(moments: FrozenWorkCoordinates<'_>) -> TargetWords<'_> {
    TargetWords {
        numerators: moments.numerators,
        denominator: u64::from(moments.denominator.get()),
    }
}

pub(super) fn primal<A: Reserve, W: WordRow>(
    storage: &mut A,
    topology: &Topology,
    charts: &[Block],
    moments: FrozenWorkCoordinates<'_>,
    budget: SquaredCurlBudget,
    words: &[W],
) -> Result<(), Error> {
    let values = decode_rows(storage, words, fields(topology, charts))?;
    match verdict::primal_failure(
        &values,
        topology,
        charts,
        target(moments),
        budget_word(budget),
    ) {
        None => Ok(()),
        Some(PrimalFailure::Arithmetic) => Err(Error::ArithmeticOutOfRange(Check::Primal)),
        Some(PrimalFailure::TraceMismatch(seam, edge)) => Err(Error::TraceMismatch { seam, edge }),
        Some(PrimalFailure::WorkMismatch(row)) => Err(Error::WorkMismatch { row }),
        Some(PrimalFailure::ExceedsBudget) => Err(Error::PrimalExceedsBudget),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn adjoint<A: Reserve, W: WordRow>(
    storage: &mut A,
    topology: &Topology,
    charts: &[Block],
    moments: FrozenWorkCoordinates<'_>,
    budget: SquaredCurlBudget,
    field: &[W],
    work_multipliers: &[RationalValue],
    reactions: &[W],
) -> Result<(), Error> {
    let values = decode_rows(storage, field, fields(topology, charts))?;
    let y = decode(
        storage,
        work_multipliers,
        moments.numerators.len(),
        Vector::WorkMultipliers,
    )?;
    let seams = Rows::Reactions(&topology.seams);
    let reactions = decode_rows(storage, reactions, seams)?;
    match verdict::adjoint_failure(
        &values,
        topology,
        charts,
        target(moments),
        &y,
        &reactions,
        budget_word(budget),
    ) {
        None => Ok(()),
        Some(AdjointFailure::Arithmetic) => Err(Error::ArithmeticOutOfRange(Check::Adjoint)),
        Some(AdjointFailure::PatchEquilibrium(patch, column)) => {
            Err(Error::PatchEquilibrium { patch, column })
        }
        Some(AdjointFailure::DoesNotExclude) => Err(Error::AdjointDoesNotExclude),
    }
}

#[cfg(test)]
mod tests {
    use std::num::{NonZeroU32, NonZeroU64};

    use super::super::super::{Matrix, Patch};
    use super::*;

    struct RecordingReserve {
        requests: Vec<usize>,
        fail_at: Option<usize>,
    }

    impl Reserve for RecordingReserve {
        fn reserve<T>(&mut self, capacity: usize) -> Result<Vec<T>, ()> {
            self.requests.push(capacity);
            if self.fail_at == Some(self.requests.len()) {
                return Err(());
            }
            Heap.reserve(capacity)
        }
    }

    #[test]
    fn primal_allocation_failure_precedes_later_field_shape() {
        let patches = [0..1, 1..3, 3..6]
            .into_iter()
            .map(|edges| {
                let width = edges.len();
                ChainPatch {
                    patch: Patch {
                        edges: edges.collect(),
                        block: Block {
                            work: Matrix::zero(1, width).unwrap(),
                            trace: Matrix::zero(0, width).unwrap(),
                            curl_gram: Matrix::zero(width, width).unwrap(),
                        },
                    },
                    trace_edges: vec![],
                }
            })
            .collect();
        let topology = Topology {
            patches,
            seams: vec![],
            lower_offsets: vec![0; 4],
            lower_seams: vec![],
            higher_offsets: vec![0; 4],
            higher_seams: vec![],
        };
        let moments = FrozenWorkCoordinates {
            numerators: &[0],
            denominator: NonZeroU32::MIN,
        };
        let budget = SquaredCurlBudget {
            numerator: 0,
            denominator: NonZeroU32::MIN,
        };
        let values = [RationalValue {
            numerator: 1,
            denominator: NonZeroU64::MIN,
        }; 2];
        let fields = [&values[..1], &values[..], &values[..1]];
        let mut storage = RecordingReserve {
            requests: vec![],
            fail_at: Some(2),
        };

        assert_eq!(
            primal(&mut storage, &topology, &[], moments, budget, &fields),
            Err(Error::Allocation)
        );
        assert_eq!(storage.requests, [3, 1]);

        storage.requests.clear();
        storage.fail_at = None;
        assert_eq!(
            primal(&mut storage, &topology, &[], moments, budget, &fields),
            Err(Error::Shape {
                vector: Vector::LocalField(2),
                expected: 3,
                actual: 1,
            })
        );
        assert_eq!(storage.requests, [3, 1, 2]);
    }
}

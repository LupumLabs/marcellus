//! Exact sign certificates for a bounded rational comparison.
//!
//! Each call computes an unsigned magnitude bound and canonical residues of
//! one positive scaling of `sum(terms) - candidate`. Only the modulus and
//! cofactor inverse are supplied by the caller. The checker verifies the
//! inverse schedule and strict signed coverage before interpreting residues.
//!
//! The unsigned bound uses a fixed 4096-bit register. Replay retains two
//! words per modulus and never constructs the signed discrepancy. The
//! coverage check uses the sum of the modulus floor logarithms first, then
//! can multiply moduli in the fixed register until it proves coverage.

mod kernel;
mod schedule;
mod source;

#[cfg(test)]
mod tests;

use core::num::NonZeroU64;

use crate::reference::Register;
use schedule::AdmittedSchedule;
use source::AdmittedSource;

/// Maximum number of rational occurrences, excluding the candidate.
pub const MAX_TERMS: usize = 4096;
/// Maximum number of moduli in a coprime schedule.
pub const MAX_MODULI: usize = 64;

type Magnitude = Register<MAX_MODULI>;

const TERM_WORDS: u64 = 2;
const MODULUS_WORDS: u64 = 2;
const REPLAY_WORDS: u64 = 2;

fn magnitude_word(value: u64) -> Magnitude {
    let mut words = [0; MAX_MODULI];
    words[0] = value;
    Register::from_limbs(words)
}

/// One rational occurrence with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Term {
    /// Signed numerator.
    pub numerator: i64,
    /// Strictly positive denominator.
    pub denominator: NonZeroU64,
}

/// Positive scale for the integer replay and its bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scale {
    /// The product of all denominators, including the candidate's.
    Product,
    /// A word divisible by every denominator, including the candidate's.
    Common(NonZeroU64),
}

/// One modulus and the modular inverse of the product of all other moduli.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Modulus {
    /// A modulus of at least two.
    pub modulus: u64,
    /// Canonical cofactor inverse in `0..modulus`.
    pub cofactor_inverse: u64,
}

/// Per-call limits, including admission and replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Logical 64-bit record words the checker may read.
    pub read_words: u64,
    /// Maximum number of directed fractional evaluations.
    pub rounds: u32,
}

/// Logical work charged by a successful call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Usage {
    /// Words read from rational and schedule inputs or retained replay rows.
    pub read_words: u64,
    /// Directed fractional evaluations that completed.
    pub rounds: u32,
}

/// Exact sign of the rational comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    /// The sum is strictly below the candidate.
    Negative,
    /// The sum equals the candidate.
    Zero,
    /// The sum is strictly above the candidate.
    Positive,
}

/// A successful comparison and its charged work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Certificate {
    sign: Sign,
    usage: Usage,
}

impl Certificate {
    /// Exact sign of the admitted comparison.
    pub fn sign(&self) -> Sign {
        self.sign
    }

    /// Work charged to this comparison.
    pub fn usage(&self) -> Usage {
        self.usage
    }
}

/// Why the checker could not certify a sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Refusal {
    /// The source exceeds the rational occurrence limit.
    #[error("too many rational occurrences")]
    TooManyTerms,
    /// The schedule is empty or exceeds the modulus limit.
    #[error("invalid number of replay moduli")]
    ScheduleSize,
    /// The supplied common scale is not divisible by a denominator.
    #[error("common scale is not divisible by the denominator at occurrence {index}")]
    IncompatibleScale {
        /// Occurrence index, with the candidate at `terms.len()`.
        index: usize,
    },
    /// The modulus is below two.
    #[error("invalid modulus at schedule index {index}")]
    InvalidModulus {
        /// Schedule index.
        index: usize,
    },
    /// The cofactor inverse is noncanonical or fails its identity.
    #[error("invalid cofactor inverse at schedule index {index}")]
    InvalidInverse {
        /// Schedule index.
        index: usize,
    },
    /// An unsigned intermediate in the source bound exceeds 4096 bits.
    #[error("source magnitude admission exceeds register capacity")]
    MagnitudeCapacity,
    /// The modulus product does not strictly exceed twice the admitted bound.
    #[error("modulus product has insufficient signed coverage")]
    InsufficientCoverage,
    /// The retained replay buffer could not be allocated.
    #[error("could not allocate the retained residue schedule")]
    Allocation,
    /// The next record read or round traversal would exceed the word limit.
    #[error("read limit {limit} reached after {used} words, need {needed} more")]
    ReadLimit {
        /// Configured cap.
        limit: u64,
        /// Words already charged.
        used: u64,
        /// Words required by the next read or traversal.
        needed: u64,
    },
    /// A nonzero comparison requires another fractional evaluation.
    #[error("round limit reached after {used} evaluations")]
    RoundLimit {
        /// Completed evaluations.
        used: u32,
    },
    /// The checked arithmetic or replay failed an internal invariant.
    #[error("residue replay invariant failed")]
    ReplayInvariant,
}

/// Outcome of [`certify_sign_with_usage`], retaining exact accumulated logical
/// work on both certified results and refusals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedSign {
    /// Certified sign or refusal reason.
    pub result: Result<Certificate, Refusal>,
    /// Exact logical work billed prior to success or refusal.
    pub usage: Usage,
}

/// Certifies the sign of `sum(terms) - candidate` through a coprime schedule,
/// returning both the verdict and the exact accumulated [`Usage`] even on refusal.
pub fn certify_sign_with_usage(
    terms: &[Term],
    candidate: Term,
    scale: Scale,
    schedule: &[Modulus],
    limits: Limits,
) -> CheckedSign {
    let mut budget = Budget {
        limits,
        usage: Usage {
            read_words: 0,
            rounds: 0,
        },
    };
    let result = (|| {
        if terms.len() > MAX_TERMS {
            return Err(Refusal::TooManyTerms);
        }
        if schedule.is_empty() || schedule.len() > MAX_MODULI {
            return Err(Refusal::ScheduleSize);
        }
        let source = AdmittedSource::new(terms, candidate, scale, &mut budget)?;
        let replay = AdmittedSchedule::new(schedule, &source, &mut budget)?;
        let sign = replay.sign(&mut budget)?;
        Ok(Certificate {
            sign,
            usage: budget.usage,
        })
    })();
    CheckedSign {
        result,
        usage: budget.usage,
    }
}

/// Certifies the sign of `sum(terms) - candidate` through a coprime schedule.
///
/// Each rational occurrence and full schedule record costs two read words.
/// A modulus-only lookup costs one. Each fractional round charges two words
/// per retained row before starting, then doubles the retained weighted
/// residues in place. Local arithmetic temporaries are outside this read
/// measure. A covered zero needs no fractional rounds.
///
/// # Errors
///
/// Returns a refusal for malformed inputs, insufficient coverage, or
/// exhausted capacity or work. Refusals carry no sign.
pub fn certify_sign(
    terms: &[Term],
    candidate: Term,
    scale: Scale,
    schedule: &[Modulus],
    limits: Limits,
) -> Result<Certificate, Refusal> {
    certify_sign_with_usage(terms, candidate, scale, schedule, limits).result
}

struct Budget {
    limits: Limits,
    usage: Usage,
}

impl Budget {
    fn read(&mut self, words: u64) -> Result<(), Refusal> {
        if words > self.limits.read_words - self.usage.read_words {
            return Err(Refusal::ReadLimit {
                limit: self.limits.read_words,
                used: self.usage.read_words,
                needed: words,
            });
        }
        self.usage.read_words += words;
        Ok(())
    }

    fn read_term(&mut self, term: &Term) -> Result<Term, Refusal> {
        self.read(TERM_WORDS)?;
        Ok(*term)
    }

    fn read_modulus_row(&mut self, row: &Modulus) -> Result<Modulus, Refusal> {
        self.read(MODULUS_WORDS)?;
        Ok(*row)
    }

    fn read_modulus(&mut self, row: &Modulus) -> Result<u64, Refusal> {
        self.read(1)?;
        Ok(row.modulus)
    }

    fn begin_round(&mut self, width: u64) -> Result<(), Refusal> {
        if self.usage.rounds == self.limits.rounds {
            return Err(Refusal::RoundLimit {
                used: self.usage.rounds,
            });
        }
        self.read(REPLAY_WORDS * width)?;
        self.usage.rounds += 1;
        Ok(())
    }
}

fn add_mod(modulus: u64, left: u64, right: u64) -> Result<u64, Refusal> {
    kernel::add_modulo(modulus, left, right).ok_or(Refusal::ReplayInvariant)
}

fn mul_mod(modulus: u64, left: u64, right: u64) -> Result<u64, Refusal> {
    kernel::multiply_modulo(modulus, left, right).ok_or(Refusal::ReplayInvariant)
}

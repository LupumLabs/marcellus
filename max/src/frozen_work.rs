use std::{fmt, num::NonZeroU32, ptr};

mod kernel;

const MAX_DIMENSION: usize = 64;

/// The signed cross Gram from the original source basis to the declared tests.
#[derive(Clone, Copy, Debug)]
pub struct FrozenWorkGram<'a> {
    /// Row-major integer entries in test-then-source order.
    pub numerators: &'a [i32],
    /// Common denominator of the entries.
    pub denominator: NonZeroU32,
}

/// Signed source coefficients or declared test moments over a common denominator.
#[derive(Clone, Copy, Debug)]
pub struct FrozenWorkCoordinates<'a> {
    /// Integer entries in the corresponding registered order.
    pub numerators: &'a [i64],
    /// Common denominator of the entries.
    pub denominator: NonZeroU32,
}

/// An exact linear combination of the declared test basis.
#[derive(Clone, Copy, Debug)]
pub struct FrozenWorkTest<'a> {
    /// Integer coefficients in the declared test order.
    pub numerators: &'a [i32],
    /// Common denominator of the coefficients.
    pub denominator: NonZeroU32,
}

/// The exact signed pairing of a declared test with the original source.
#[derive(Clone, Copy, Debug)]
pub struct FrozenWorkValue {
    numerator: i128,
    denominator: u64,
}

impl FrozenWorkValue {
    /// Return the signed numerator of the unreduced work.
    pub const fn numerator(&self) -> i128 {
        self.numerator
    }

    /// Return the positive denominator of the unreduced work.
    pub const fn denominator(&self) -> u64 {
        self.denominator
    }
}

/// Failure to register, bind, or evaluate frozen signed work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrozenWorkError {
    /// The source basis exceeds 64 coordinates.
    SourceLimit {
        /// Supplied number of coordinates.
        actual: usize,
    },
    /// The declared test basis exceeds 64 coordinates.
    TestLimit {
        /// Supplied number of tests.
        actual: usize,
    },
    /// The cross Gram has the wrong number of entries.
    GramShape {
        /// Expected number of entries.
        expected: usize,
        /// Supplied number of entries.
        actual: usize,
    },
    /// The receipt has the wrong number of moments.
    MomentShape {
        /// Expected number of moments.
        expected: usize,
        /// Supplied number of moments.
        actual: usize,
    },
    /// A proposed moment differs from the cross-Gram action on the source.
    MomentMismatch {
        /// Index of the first mismatching moment.
        row: usize,
    },
    /// The receipt is bound to a different source registration.
    ForeignReceipt,
    /// The query has the wrong number of test coefficients.
    TestShape {
        /// Expected number of coefficients.
        expected: usize,
        /// Supplied number of coefficients.
        actual: usize,
    },
}

impl fmt::Display for FrozenWorkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SourceLimit { actual } => write!(
                f,
                "frozen work supports at most {MAX_DIMENSION} source coordinates, received {actual}"
            ),
            Self::TestLimit { actual } => write!(
                f,
                "frozen work supports at most {MAX_DIMENSION} tests, received {actual}"
            ),
            Self::GramShape { expected, actual } => {
                write!(
                    f,
                    "expected {expected} cross-Gram entries, received {actual}"
                )
            }
            Self::MomentShape { expected, actual } => {
                write!(f, "expected {expected} frozen moments, received {actual}")
            }
            Self::MomentMismatch { row } => {
                write!(f, "frozen moment differs from original source at row {row}")
            }
            Self::ForeignReceipt => {
                f.write_str("receipt belongs to a different source registration")
            }
            Self::TestShape { expected, actual } => {
                write!(
                    f,
                    "expected {expected} test coefficients, received {actual}"
                )
            }
        }
    }
}

impl std::error::Error for FrozenWorkError {}

/// The registered original source and its fixed ordered test basis.
///
/// The caller supplies the physically assembled signed cross Gram. Its row
/// order fixes the tests and its column order fixes the source coordinates.
/// Each registration has its own identity for the lifetime of a receipt.
#[derive(Debug)]
pub struct FrozenWorkSource<'a> {
    tests: usize,
    gram: FrozenWorkGram<'a>,
    source: FrozenWorkCoordinates<'a>,
}

/// Verified moments borrowed together with their original source registration.
#[derive(Clone, Copy, Debug)]
pub struct FrozenWorkReceipt<'a> {
    origin: &'a FrozenWorkSource<'a>,
    moments: FrozenWorkCoordinates<'a>,
}

impl<'a> FrozenWorkReceipt<'a> {
    /// Return the registration whose original source and test frame bind the moments.
    pub const fn origin(&self) -> &'a FrozenWorkSource<'a> {
        self.origin
    }

    /// Borrow the exact signed moments in the fixed test order.
    pub const fn moments(&self) -> FrozenWorkCoordinates<'a> {
        self.moments
    }

    pub(crate) fn belongs_to(&self, source: &FrozenWorkSource<'_>) -> bool {
        ptr::eq(self.origin, source)
    }
}

impl<'a> FrozenWorkSource<'a> {
    /// Original source width and signed cross Gram used by the patch checks.
    pub(crate) const fn signed_gram(&self) -> (usize, FrozenWorkGram<'a>) {
        (self.source.numerators.len(), self.gram)
    }

    /// Register borrowed data with at most 64 source coordinates and 64 tests.
    ///
    /// The cross Gram contains exactly `tests * source.numerators.len()` entries.
    /// Empty bases are valid.
    pub fn new(
        tests: usize,
        gram: FrozenWorkGram<'a>,
        source: FrozenWorkCoordinates<'a>,
    ) -> Result<Self, FrozenWorkError> {
        let columns = source.numerators.len();
        if columns > MAX_DIMENSION {
            return Err(FrozenWorkError::SourceLimit { actual: columns });
        }
        if tests > MAX_DIMENSION {
            return Err(FrozenWorkError::TestLimit { actual: tests });
        }
        let expected = tests * columns;
        let actual = gram.numerators.len();
        if expected != actual {
            return Err(FrozenWorkError::GramShape { expected, actual });
        }
        Ok(Self {
            tests,
            gram,
            source,
        })
    }

    /// Check every proposed moment against the original cross-Gram action.
    pub fn check_receipt<'receipt>(
        &'receipt self,
        moments: FrozenWorkCoordinates<'receipt>,
    ) -> Result<FrozenWorkReceipt<'receipt>, FrozenWorkError> {
        let actual = moments.numerators.len();
        if actual != self.tests {
            return Err(FrozenWorkError::MomentShape {
                expected: self.tests,
                actual,
            });
        }
        if let Some(row) = kernel::first_mismatch(
            self.source.numerators.len(),
            self.gram.numerators,
            self.gram.denominator.get(),
            self.source.numerators,
            self.source.denominator.get(),
            moments.numerators,
            moments.denominator.get(),
        ) {
            return Err(FrozenWorkError::MomentMismatch { row });
        }
        Ok(FrozenWorkReceipt {
            origin: self,
            moments,
        })
    }

    /// Evaluate a signed test against a receipt from this registration.
    pub fn evaluate(
        &self,
        receipt: &FrozenWorkReceipt<'_>,
        test: FrozenWorkTest<'_>,
    ) -> Result<FrozenWorkValue, FrozenWorkError> {
        if !receipt.belongs_to(self) {
            return Err(FrozenWorkError::ForeignReceipt);
        }
        let actual = test.numerators.len();
        if actual != self.tests {
            return Err(FrozenWorkError::TestShape {
                expected: self.tests,
                actual,
            });
        }
        let (numerator, denominator) = kernel::evaluate(
            test.numerators,
            test.denominator.get(),
            receipt.moments.numerators,
            receipt.moments.denominator.get(),
        );
        Ok(FrozenWorkValue {
            numerator,
            denominator,
        })
    }
}

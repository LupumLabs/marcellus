use std::fmt;
use std::iter;

use serde::de::{Error as _, SeqAccess, Visitor};
use serde::ser::{SerializeSeq, SerializeStruct};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::MeasureId;
use crate::Currency;

/// A canonical product or quotient of expanded-name measures.
///
/// Numerator and denominator factors are sorted independently, so source order
/// does not affect equality. Multiplicity is preserved and no cancellation is
/// performed: a source unit such as `USD / USD` remains distinguishable from
/// `xbrli:pure`. Source lexical order belongs to raw filing provenance.
///
/// A unit always has at least one numerator factor. Each side is bounded to
/// [`UnitExpr::MAX_FACTORS_PER_SIDE`] measures.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnitExpr {
    numerator: NonEmptyMeasures,
    denominator: Vec<MeasureId>,
}

impl UnitExpr {
    /// Resource limit for either side of the unit expression.
    pub const MAX_FACTORS_PER_SIDE: usize = 32;

    /// Construct a simple unit from one measure.
    #[must_use]
    pub fn measure(measure: MeasureId) -> Self {
        Self {
            numerator: NonEmptyMeasures {
                first: measure,
                rest: Vec::new(),
            },
            denominator: Vec::new(),
        }
    }

    /// Construct a one-factor quotient.
    #[must_use]
    pub fn ratio(numerator: MeasureId, denominator: MeasureId) -> Self {
        Self {
            numerator: NonEmptyMeasures {
                first: numerator,
                rest: Vec::new(),
            },
            denominator: vec![denominator],
        }
    }

    /// Construct and canonicalize a general unit expression.
    ///
    /// # Errors
    /// Returns [`InvalidUnitExpr`] when the numerator is empty or either side
    /// exceeds [`UnitExpr::MAX_FACTORS_PER_SIDE`].
    pub fn try_from_factors(
        numerators: impl IntoIterator<Item = MeasureId>,
        denominators: impl IntoIterator<Item = MeasureId>,
    ) -> Result<Self, InvalidUnitExpr> {
        let mut numerators = collect_factors(numerators, UnitSide::Numerator)?;
        if numerators.is_empty() {
            return Err(InvalidUnitExpr::EmptyNumerator);
        }
        let mut denominator = collect_factors(denominators, UnitSide::Denominator)?;

        numerators.sort_unstable();
        denominator.sort_unstable();
        let mut numerators = numerators.into_iter();
        let first = numerators.next().ok_or(InvalidUnitExpr::EmptyNumerator)?;

        Ok(Self {
            numerator: NonEmptyMeasures {
                first,
                rest: numerators.collect(),
            },
            denominator,
        })
    }

    /// Monetary unit in `currency`.
    #[must_use]
    pub fn money(currency: Currency) -> Self {
        Self::measure(MeasureId::currency(currency))
    }

    /// Share-count unit.
    #[must_use]
    pub fn shares() -> Self {
        Self::measure(MeasureId::shares())
    }

    /// Pure-number unit.
    #[must_use]
    pub fn pure() -> Self {
        Self::measure(MeasureId::pure())
    }

    /// Monetary-per-share unit in `currency`.
    #[must_use]
    pub fn money_per_share(currency: Currency) -> Self {
        Self::ratio(MeasureId::currency(currency), MeasureId::shares())
    }

    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn numerators(&self) -> impl DoubleEndedIterator<Item = &MeasureId> {
        iter::once(&self.numerator.first).chain(self.numerator.rest.iter())
    }

    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn denominators(&self) -> impl DoubleEndedIterator<Item = &MeasureId> + ExactSizeIterator {
        self.denominator.iter()
    }

    /// Return the currency when this is a simple monetary unit.
    #[must_use]
    pub fn as_money(&self) -> Option<Currency> {
        (self.numerator.rest.is_empty() && self.denominator.is_empty())
            .then(|| self.numerator.first.as_currency())
            .flatten()
    }

    #[must_use]
    pub fn is_shares(&self) -> bool {
        self.is_simple_measure(MeasureId::is_shares)
    }

    #[must_use]
    pub fn is_pure(&self) -> bool {
        self.is_simple_measure(MeasureId::is_pure)
    }

    /// Return the currency when this is a one-factor monetary-per-share unit.
    #[must_use]
    pub fn as_money_per_share(&self) -> Option<Currency> {
        (self.numerator.rest.is_empty()
            && self.denominator.len() == 1
            && self.denominator[0].is_shares())
        .then(|| self.numerator.first.as_currency())
        .flatten()
    }

    fn is_simple_measure(&self, predicate: fn(&MeasureId) -> bool) -> bool {
        self.numerator.rest.is_empty()
            && self.denominator.is_empty()
            && predicate(&self.numerator.first)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct NonEmptyMeasures {
    first: MeasureId,
    rest: Vec<MeasureId>,
}

#[derive(Clone, Copy)]
enum UnitSide {
    Numerator,
    Denominator,
}

fn collect_factors(
    factors: impl IntoIterator<Item = MeasureId>,
    side: UnitSide,
) -> Result<Vec<MeasureId>, InvalidUnitExpr> {
    let factors = factors.into_iter();
    let capacity = factors.size_hint().0.min(UnitExpr::MAX_FACTORS_PER_SIDE);
    let mut collected = Vec::with_capacity(capacity);
    for factor in factors {
        if collected.len() == UnitExpr::MAX_FACTORS_PER_SIDE {
            return Err(match side {
                UnitSide::Numerator => InvalidUnitExpr::TooManyNumeratorFactors {
                    maximum: UnitExpr::MAX_FACTORS_PER_SIDE,
                },
                UnitSide::Denominator => InvalidUnitExpr::TooManyDenominatorFactors {
                    maximum: UnitExpr::MAX_FACTORS_PER_SIDE,
                },
            });
        }
        collected.push(factor);
    }
    Ok(collected)
}

/// Why a unit expression could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidUnitExpr {
    #[error("unit expression requires at least one numerator measure")]
    EmptyNumerator,
    #[error("unit expression exceeds its {maximum}-factor numerator capacity")]
    TooManyNumeratorFactors { maximum: usize },
    #[error("unit expression exceeds its {maximum}-factor denominator capacity")]
    TooManyDenominatorFactors { maximum: usize },
}

impl Serialize for UnitExpr {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut state = serializer.serialize_struct("UnitExpr", 2)?;
        state.serialize_field(
            "numerator",
            &MeasureFactors {
                first: Some(&self.numerator.first),
                rest: &self.numerator.rest,
            },
        )?;
        state.serialize_field(
            "denominator",
            &MeasureFactors {
                first: None,
                rest: &self.denominator,
            },
        )?;
        state.end()
    }
}

struct MeasureFactors<'a> {
    first: Option<&'a MeasureId>,
    rest: &'a [MeasureId],
}

impl Serialize for MeasureFactors<'_> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut sequence =
            serializer.serialize_seq(Some(self.rest.len() + usize::from(self.first.is_some())))?;
        if let Some(first) = self.first {
            sequence.serialize_element(first)?;
        }
        for measure in self.rest {
            sequence.serialize_element(measure)?;
        }
        sequence.end()
    }
}

impl<'de> Deserialize<'de> for UnitExpr {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = UnitExprRepr::deserialize(deserializer)?;
        Self::try_from_factors(repr.numerator.0, repr.denominator.0)
            .map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UnitExprRepr {
    numerator: BoundedMeasures,
    denominator: BoundedMeasures,
}

struct BoundedMeasures(Vec<MeasureId>);

impl<'de> Deserialize<'de> for BoundedMeasures {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedMeasuresVisitor)
    }
}

struct BoundedMeasuresVisitor;

impl<'de> Visitor<'de> for BoundedMeasuresVisitor {
    type Value = BoundedMeasures;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} unit measures",
            UnitExpr::MAX_FACTORS_PER_SIDE
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let maximum = UnitExpr::MAX_FACTORS_PER_SIDE;
        let capacity = sequence.size_hint().unwrap_or(0).min(maximum);
        let mut measures = Vec::with_capacity(capacity);
        while let Some(measure) = sequence.next_element()? {
            if measures.len() == maximum {
                return Err(A::Error::custom(format_args!(
                    "unit factor list exceeds {maximum} measures"
                )));
            }
            measures.push(measure);
        }
        Ok(BoundedMeasures(measures))
    }
}

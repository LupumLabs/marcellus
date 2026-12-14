use super::EndpointBound;
use crate::{
    binary64::{InvalidWord, Nonnegative},
    reference::Register,
};
use std::cmp::Ordering;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EndpointLimitError {
    Nonfinite,
    Negative,
}

/// An absolute L1 limit in the endpoint field's units, retaining its stored bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EndpointLimit {
    bits: u64,
    decoded: Nonnegative,
}

impl EndpointLimit {
    /// Both signed zeros denote zero; nonfinite refusal takes precedence over sign.
    pub fn from_bits(bits: u64) -> Result<Self, EndpointLimitError> {
        match Nonnegative::from_bits(bits) {
            Ok(decoded) => Ok(Self { bits, decoded }),
            Err(InvalidWord::Nonfinite) => Err(EndpointLimitError::Nonfinite),
            Err(InvalidWord::Negative) => Err(EndpointLimitError::Negative),
        }
    }

    pub fn to_bits(self) -> u64 {
        self.bits
    }

    fn threshold(self) -> Register<132> {
        let (significand, shift) = self.decoded.parts();
        let shift = shift + 3223;
        let first = shift / 64;
        let offset = shift % 64;
        let high = if offset == 0 {
            0
        } else {
            significand >> (64 - offset)
        };
        let mut threshold = Register { limbs: [0; 132] };
        threshold.limbs[first] = significand << offset;
        threshold.limbs[first + 1] = high;
        threshold
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EndpointConclusion {
    /// The certified upper bound is at most the supplied limit, including equality.
    WithinLimit,
    /// This upper bound cannot decide whether the actual error exceeds the limit.
    Inconclusive,
}

/// Owns one certificate and its comparison; it grants no installation authority.
#[derive(Debug)]
pub struct EndpointAssessment<'a, 'c> {
    bound: EndpointBound<'a, 'c>,
    limit: EndpointLimit,
    conclusion: EndpointConclusion,
}

impl<'a, 'c> EndpointAssessment<'a, 'c> {
    pub fn bound(&self) -> &EndpointBound<'a, 'c> {
        &self.bound
    }

    pub fn limit(&self) -> EndpointLimit {
        self.limit
    }

    pub fn conclusion(&self) -> EndpointConclusion {
        self.conclusion
    }
}

pub(super) fn assess<'a, 'c>(
    bound: EndpointBound<'a, 'c>,
    limit: EndpointLimit,
) -> EndpointAssessment<'a, 'c> {
    let conclusion = match bound.numerator.compare(&limit.threshold()) {
        Ordering::Less | Ordering::Equal => EndpointConclusion::WithinLimit,
        Ordering::Greater => EndpointConclusion::Inconclusive,
    };
    EndpointAssessment {
        bound,
        limit,
        conclusion,
    }
}

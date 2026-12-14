//! Exact lower-bound receipts for an affine change of fracture loads.

mod arithmetic;

use crate::collective_fracture::{self, ParentSpring, Rational, ReplayError, Trace, Vertex};
use arithmetic::{elastic_le_prefix, lower_le_secant, shift_matches, word_at_most, word_equal};

const ZERO: Rational = Rational {
    numerator: 0,
    denominator: 1,
};
const ONE: Rational = Rational {
    numerator: 1,
    denominator: 1,
};

/// A physical endpoint and its independent postorder lower-bound trace.
#[derive(Clone, Copy, Debug)]
pub struct Endpoint<'graph, 'trace> {
    /// Physical vertices in postorder.
    pub vertices: &'graph [Vertex],
    /// Lower-bound evidence for these vertices.
    pub trace: Trace<'trace>,
}

/// A displacement extending the change in anchors to every vertex.
#[derive(Clone, Copy, Debug)]
pub struct Lift<'field, 'witness> {
    /// One displacement per vertex, in physical postorder.
    pub displacement: &'field [Rational],
    /// One running intact-energy upper bound per vertex, in physical postorder.
    /// Each bound covers the previous bound plus the energy of the vertex's
    /// parent spring under the displacement. Roots contribute zero.
    pub intact_prefix: &'witness [Rational],
}

/// Why a load interval or a lower-bound query was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The start endpoint replay rejected its input.
    Start(ReplayError),
    /// The end endpoint replay rejected its input.
    End(ReplayError),
    /// A physical, displacement, or prefix table has the wrong length.
    Length,
    /// The endpoint spring registration or anchor presence differs at this vertex.
    Model(usize),
    /// This displacement word is invalid or fails to extend the anchor change.
    Lift(usize),
    /// This prefix word is invalid or too small for the intact contribution.
    IntactBound(usize),
    /// The target fails spring or anchor registration at this vertex.
    Target(usize),
    /// The load parameter is invalid or outside the closed unit interval.
    Parameter,
    /// The proposed lower bound has a zero denominator.
    LowerWord,
    /// The proposed bound exceeds the corrected secant at this load.
    LowerTooHigh,
    /// A checked arithmetic intermediate exceeded the signed 128-bit range.
    Arithmetic,
}

/// Accepted endpoint bounds and intact-energy cap for one affine load interval.
#[derive(Debug)]
pub struct Receipt<'a> {
    vertices: &'a [Vertex],
    displacement: &'a [Rational],
    left: Rational,
    right: Rational,
    upper: Rational,
}

#[derive(Clone, Copy)]
struct Registration<'base, 'observed, 'field> {
    base: &'base [Vertex],
    observed: &'observed [Vertex],
    displacement: &'field [Rational],
}

#[derive(Clone, Copy)]
struct Intact<'graph, 'field, 'witness> {
    vertices: &'graph [Vertex],
    displacement: &'field [Rational],
    prefix: &'witness [Rational],
}

fn require(test: Option<bool>, mismatch: Error) -> Result<(), Error> {
    match test {
        Some(true) => Ok(()),
        Some(false) => Err(mismatch),
        None => Err(Error::Arithmetic),
    }
}

fn same_spring(base: Option<ParentSpring>, observed: Option<ParentSpring>) -> bool {
    match (base, observed) {
        (None, None) => true,
        (Some(base), Some(observed)) => {
            base.vertex == observed.vertex
                && base.stiffness.denominator != 0
                && observed.stiffness.denominator != 0
                && base.charge.denominator != 0
                && observed.charge.denominator != 0
                && word_equal(base.stiffness, observed.stiffness)
                && word_equal(base.charge, observed.charge)
        }
        _ => false,
    }
}

fn check_registration_row(
    base: Vertex,
    observed: Vertex,
    parameter: Rational,
    delta: Rational,
    index: usize,
) -> Result<(), Error> {
    if !same_spring(base.parent, observed.parent) {
        return Err(Error::Model(index));
    }
    if delta.denominator == 0 {
        return Err(Error::Lift(index));
    }
    match (base.anchor, observed.anchor) {
        (None, None) => Ok(()),
        (Some(base), Some(observed)) => {
            if base.denominator == 0 || observed.denominator == 0 {
                return Err(Error::Model(index));
            }
            require(
                shift_matches(base, parameter, delta, observed),
                Error::Lift(index),
            )
        }
        _ => Err(Error::Model(index)),
    }
}

fn check_registration(tables: Registration<'_, '_, '_>, parameter: Rational) -> Result<(), Error> {
    if tables.observed.len() != tables.base.len() || tables.displacement.len() != tables.base.len()
    {
        return Err(Error::Length);
    }
    let mut index = 0;
    loop {
        if index >= tables.base.len() {
            break Ok(());
        }
        if let Err(error) = check_registration_row(
            tables.base[index],
            tables.observed[index],
            parameter,
            tables.displacement[index],
            index,
        ) {
            break Err(error);
        }
        index += 1;
    }
}

fn check_intact(tables: Intact<'_, '_, '_>) -> Result<Rational, Error> {
    if tables.prefix.len() != tables.vertices.len() {
        return Err(Error::Length);
    }
    let mut previous = ZERO;
    let mut index = 0;
    loop {
        if index >= tables.vertices.len() {
            break Ok(previous);
        }
        let next = tables.prefix[index];
        if next.denominator == 0 {
            break Err(Error::IntactBound(index));
        }
        let vertex = tables.vertices[index];
        let accepted = match vertex.parent {
            Some(spring) => elastic_le_prefix(
                spring.stiffness,
                tables.displacement[index],
                tables.displacement[spring.vertex],
                previous,
                next,
            ),
            None => Some(word_at_most(previous, next)),
        };
        if let Err(error) = require(accepted, Error::IntactBound(index)) {
            break Err(error);
        }
        previous = next;
        index += 1;
    }
}

/// Verify both endpoint traces and the lift for the closed load interval.
///
/// The endpoints must have the same current springs, stiffnesses, rupture
/// charges, and anchored vertices. The lift must equal the end displacement
/// minus the start displacement at every anchored vertex. Its intact prefix
/// starts at zero and sums upper bounds for `k * (h_child - h_parent)^2 / 2`.
/// The receipt borrows the start vertices and the displacement field.
///
/// # Errors
///
/// Reports a rejected endpoint trace, mismatched registration, or invalid lift,
/// intact prefix, or arithmetic intermediate.
#[allow(clippy::question_mark)] // Keep the extracted result branches explicit.
pub fn verify<'a>(
    start: Endpoint<'a, '_>,
    end: Endpoint<'_, '_>,
    lift: Lift<'a, '_>,
) -> Result<Receipt<'a>, Error> {
    let left = match collective_fracture::verify(start.vertices, &start.trace) {
        Ok(left) => left,
        Err(error) => return Err(Error::Start(error)),
    };
    let right = match collective_fracture::verify(end.vertices, &end.trace) {
        Ok(right) => right,
        Err(error) => return Err(Error::End(error)),
    };
    let registration = Registration {
        base: start.vertices,
        observed: end.vertices,
        displacement: lift.displacement,
    };
    if let Err(error) = check_registration(registration, ONE) {
        return Err(error);
    }
    let intact = Intact {
        vertices: start.vertices,
        displacement: lift.displacement,
        prefix: lift.intact_prefix,
    };
    let upper = match check_intact(intact) {
        Ok(upper) => upper,
        Err(error) => return Err(error),
    };
    Ok(Receipt {
        vertices: start.vertices,
        displacement: lift.displacement,
        left,
        right,
        upper,
    })
}

impl Receipt<'_> {
    /// Check a lower bound for an independent physical target at `parameter`.
    ///
    /// For `0 <= t <= 1`, target anchors are the start anchors plus `t` times
    /// the lift. An accepted word is bounded by
    /// `(1 - t) * left + t * right - t * (1 - t) * upper` and is returned as
    /// supplied. It bounds the target energy for every rupture mask and every
    /// real displacement satisfying the target anchors.
    ///
    /// # Errors
    ///
    /// Reports an invalid parameter or target, an invalid or excessive bound,
    /// or an out-of-range arithmetic intermediate.
    pub fn verify_at(
        &self,
        target: &[Vertex],
        parameter: Rational,
        lower: Rational,
    ) -> Result<Rational, Error> {
        if parameter.denominator == 0 || parameter.numerator < 0 || !word_at_most(parameter, ONE) {
            return Err(Error::Parameter);
        }
        if lower.denominator == 0 {
            return Err(Error::LowerWord);
        }
        let registration = Registration {
            base: self.vertices,
            observed: target,
            displacement: self.displacement,
        };
        match check_registration(registration, parameter) {
            Ok(()) => (),
            Err(Error::Model(index) | Error::Lift(index)) => return Err(Error::Target(index)),
            Err(error) => return Err(error),
        }
        match lower_le_secant(parameter, self.left, self.right, self.upper, lower) {
            Some(true) => Ok(lower),
            Some(false) => Err(Error::LowerTooHigh),
            None => Err(Error::Arithmetic),
        }
    }
}

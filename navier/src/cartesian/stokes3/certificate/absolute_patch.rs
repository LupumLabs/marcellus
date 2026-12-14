//! Finite absolute traction of one admitted terminal reference.

use super::arithmetic::CertificateRational;
use super::identity::{ProblemId, SupportId};
use super::reference::{ExactTerminalNode, ReferenceCurve};
use super::support;
use super::verdict::{admitted, half_diagonal_squared};
use super::{CertificateRefusal, RowBridge, SharpSurface3, TerminalProblem3, TruthEnclosure};
use crate::cartesian::RationalTurn3;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use std::cmp::Ordering;

mod endpoint;
mod pressure;
mod radix;
mod replay;

/// Maximum nonzero signed velocity support of an exact pressure preparation.
/// The checker visits at most its square in ordered pairs.
pub const ABSOLUTE_PATCH_SIGNED_MODES: usize = 128;

type Rational = CertificateRational;
type Mode = [i64; 3];

fn turn(turn: RationalTurn3) -> BigRational {
    BigRational::new(turn.numerator().into(), turn.denominator().into())
}

fn turns(turn: BigRational) -> BigRational {
    let mut residue = turn.numer() % turn.denom();
    if residue.sign() == Sign::Minus {
        residue += turn.denom();
    }
    BigRational::new(residue, turn.denom().clone())
}

fn wave(mode: Mode, inverse_lengths: &[Rational; 3]) -> Result<[Rational; 3], CertificateRefusal> {
    let [a, b, c] = mode.map(Rational::integer);
    Ok([
        a.multiply(&inverse_lengths[0])?,
        b.multiply(&inverse_lengths[1])?,
        c.multiply(&inverse_lengths[2])?,
    ])
}

struct VelocityMode {
    index: Mode,
    amplitude: [Rational; 3],
}

struct PressureMode {
    frequency: Mode,
    phase: BigRational,
    amplitude: Rational,
}

struct Frame {
    matrix: [[i64; 3]; 3],
    phases: [BigRational; 3],
    inverse_lengths: [Rational; 3],
}

impl Frame {
    fn frequency(&self, index: Mode) -> Mode {
        // Each component is a sum of three products of an i32 and at most 32.
        self.matrix
            .map(|row| row.into_iter().zip(index).map(|(a, b)| a * b).sum())
    }

    fn phase(&self, index: Mode) -> BigRational {
        turns(
            self.phases
                .iter()
                .zip(index)
                .map(|(phase, index)| phase * BigInt::from(index))
                .sum(),
        )
    }
}

/// An exact signed sparse reference, prepared once for any patch of its problem.
///
/// It retains the checked terminal sine amplitudes and reconstructs signed
/// convective pressure over all ordered pairs. The lattice translation is
/// carried as an exact phase. Prescribed mean-zero pressure retains its own
/// phases, including on frequencies shared with the convective pressure.
pub struct AbsolutePatchReference {
    problem: ProblemId,
    support: SupportId,
    terminal: ExactTerminalNode,
    frame: Frame,
    lengths: [Rational; 3],
    viscosity: Rational,
    velocity: Vec<VelocityMode>,
    pressure: Vec<PressureMode>,
}

impl AbsolutePatchReference {
    /// Uses the admitted curve's exact terminal data. Refuses a different
    /// problem, excess signed modes, or arithmetic that exceeds capacity.
    pub fn new(
        problem: &TerminalProblem3,
        curve: &ReferenceCurve,
    ) -> Result<Self, CertificateRefusal> {
        if curve.problem() != problem.id() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        let (matrix, _, support) = support::descriptor(problem, curve.support().order())?;
        let lengths = problem.lengths().map(Rational::exact);
        let frame = Frame {
            matrix,
            phases: problem.modes().map(|mode| turn(mode.sine().phase())),
            inverse_lengths: lengths.each_ref().map(|length| {
                length
                    .reciprocal()
                    .unwrap_or_else(|| unreachable!("admitted physical lengths are positive"))
            }),
        };
        let terminal = curve.exact_terminal().clone();
        let mut velocity = Vec::new();
        for (&index, amplitude) in curve.modes().iter().zip(terminal.rows()) {
            if amplitude.iter().all(Rational::is_zero) {
                continue;
            }
            if velocity.len() == ABSOLUTE_PATCH_SIGNED_MODES {
                return Err(CertificateRefusal::AbsolutePatchWork);
            }
            let index = index.map(i64::from);
            velocity.push(VelocityMode {
                index,
                amplitude: amplitude.each_ref().map(Rational::negate),
            });
            velocity.push(VelocityMode {
                index: index.map(|x| -x),
                amplitude,
            });
        }
        let mut pressure = pressure::convective(&frame, &velocity)?;
        pressure::add_prescribed(problem, &mut pressure)?;
        Ok(Self {
            problem: problem.id().clone(),
            support,
            terminal,
            frame,
            lengths,
            viscosity: Rational::exact(problem.viscosity()),
            velocity,
            pressure,
        })
    }

    /// Evaluates the independently supplied oriented patch on this reference.
    /// The requested half-diagonal is positive and in physical traction units.
    /// The fixed Q48 checker may return a complete wider enclosure. Arithmetic
    /// capacity failures refuse the query before producing a box.
    pub fn enclose(
        &self,
        surface: &SharpSurface3,
        requested_half_diagonal: &Rational,
    ) -> Result<AbsolutePatchEnclosure<'_>, CertificateRefusal> {
        if surface.problem() != &self.problem {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        admitted(requested_half_diagonal)?;
        if requested_half_diagonal.is_zero() || requested_half_diagonal.is_negative() {
            return Err(CertificateRefusal::NonPositivePatchWidth);
        }
        let bounds = endpoint::enclose(self, surface.patch())?;
        let squared = half_diagonal_squared(&bounds)?;
        let within_width =
            squared.compare(&requested_half_diagonal.square()?)? != Ordering::Greater;
        Ok(AbsolutePatchEnclosure {
            reference: self,
            surface: surface.clone(),
            bounds,
            squared,
            within_width,
        })
    }
}

/// Component box for the oriented, unaveraged, mean-zero-gauge reference traction.
pub struct AbsolutePatchEnclosure<'reference> {
    reference: &'reference AbsolutePatchReference,
    surface: SharpSurface3,
    bounds: [[Rational; 2]; 3],
    squared: Rational,
    within_width: bool,
}

impl AbsolutePatchEnclosure<'_> {
    pub fn surface(&self) -> &SharpSurface3 {
        &self.surface
    }

    pub fn bounds(&self) -> &[[Rational; 2]; 3] {
        &self.bounds
    }

    pub fn half_diagonal_squared(&self) -> &Rational {
        &self.squared
    }

    pub fn within_requested_width(&self) -> bool {
        self.within_width
    }

    /// Attaches the existing target-reference radius for this exact terminal
    /// reference and signed patch. The reference box contributes its own width.
    pub fn attach_rows(&self, bridge: &RowBridge) -> Result<TruthEnclosure, CertificateRefusal> {
        if bridge.problem() != &self.reference.problem {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        if bridge.surface() != &self.surface {
            return Err(CertificateRefusal::SurfaceMismatch);
        }
        if bridge.support() != &self.reference.support
            || bridge.exact_terminal() != &self.reference.terminal
        {
            return Err(CertificateRefusal::ReferenceMismatch);
        }
        TruthEnclosure::from_rows(bridge, self.bounds.clone())
    }
}

#[cfg(test)]
mod tests;

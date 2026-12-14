//! Complete ordered-pair pressure in the phase-free sine frame.

use super::{Frame, Mode, PressureMode, Rational, VelocityMode, turn, turns, wave};
use crate::cartesian::stokes3::certificate::{CertificateRefusal, TerminalProblem3};
use crate::cartesian::{ExactRational3, RationalTurn3};

fn dot(a: &[Rational; 3], b: &[Rational; 3]) -> Result<Rational, CertificateRefusal> {
    let mut sum = Rational::zero();
    for (a, b) in a.iter().zip(b) {
        sum = sum.add(&a.multiply(b)?)?;
    }
    Ok(sum)
}

pub(super) fn convective(
    frame: &Frame,
    velocity: &[VelocityMode],
) -> Result<Vec<PressureMode>, CertificateRefusal> {
    let mut pairs = Vec::with_capacity(velocity.len() * velocity.len());
    for (k, left) in velocity.iter().enumerate() {
        for (l, right) in velocity.iter().enumerate() {
            let output = std::array::from_fn(|a| left.index[a] + right.index[a]);
            if output != [0; 3] {
                pairs.push((output, k, l));
            }
        }
    }
    pairs.sort_unstable();

    let mut result = Vec::new();
    for group in pairs.chunk_by(|(a, ..), (b, ..)| a == b) {
        let index = group[0].0;
        let frequency = frame.frequency(index);
        let r = wave(frequency, &frame.inverse_lengths)?;
        let mut sum = Rational::zero();
        for &(_, k, l) in group {
            // Each velocity coefficient is i times its signed amplitude. Its
            // product contributes a minus, canceling the pressure multiplier's.
            let product =
                dot(&r, &velocity[k].amplitude)?.multiply(&dot(&r, &velocity[l].amplitude)?)?;
            sum = sum.add(&product)?;
        }
        if !sum.is_zero() {
            let inverse_norm_sq = dot(&r, &r)?
                .reciprocal()
                .ok_or(CertificateRefusal::ReferenceMismatch)?;
            result.push(PressureMode {
                frequency,
                phase: frame.phase(index),
                amplitude: sum.multiply(&inverse_norm_sq)?,
            });
        }
    }
    Ok(result)
}

fn cosine(
    output: &mut Vec<PressureMode>,
    frequency: Mode,
    shift: RationalTurn3,
    amplitude: ExactRational3,
) -> Result<(), CertificateRefusal> {
    let amplitude = Rational::exact(amplitude).half()?;
    if !amplitude.is_zero() {
        let phase = turn(shift);
        output.push(PressureMode {
            frequency,
            phase: phase.clone(),
            amplitude: amplitude.clone(),
        });
        output.push(PressureMode {
            frequency: frequency.map(|k| -k),
            phase: turns(-phase),
            amplitude,
        });
    }
    Ok(())
}

pub(super) fn add_prescribed(
    problem: &TerminalProblem3,
    output: &mut Vec<PressureMode>,
) -> Result<(), CertificateRefusal> {
    for mode in problem.modes() {
        cosine(
            output,
            mode.sine().frequency().map(i64::from),
            mode.sine().phase(),
            mode.pressure(),
        )?;
    }
    for (axis, mode) in problem.axis_pressure().iter().enumerate() {
        let frequency = std::array::from_fn(|a| i64::from(a == axis));
        cosine(output, frequency, mode.phase(), mode.amplitude())?;
    }
    Ok(())
}

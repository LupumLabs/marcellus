//! Complete endpoint expansion, with exact turns and coefficient words.

use super::super::observation::{fixed_q48, phase_of};
use super::super::pressure::{pinned_pi_lower, pinned_pi_upper};
use super::super::verdict::admitted;
use super::radix::{self, Coefficient};
use super::replay::{MAX_TERMS, ReplayGroup, ReplayTerm, replay};
use super::{AbsolutePatchReference, Mode, Rational, turn, turns, wave};
use crate::cartesian::stokes3::certificate::CertificateRefusal;
use crate::cartesian::{PatchOrientation3, PeriodicPatch3, RationalTurn3, TurnSpan3};
use num_bigint::BigInt;
use num_rational::BigRational;
use std::collections::BTreeMap;

const SCALE: u128 = 1 << 48;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Power {
    InverseSquare,
    Inverse,
    Unit,
    Linear,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Character {
    Cosine,
    Sine,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    power: Power,
    turns: BigRational,
    character: Character,
}

struct Segment {
    start: BigRational,
    end: BigRational,
    span: Rational,
}

struct Endpoint {
    phase: BigRational,
    weight: Rational,
}

impl Segment {
    fn new(start: RationalTurn3, span: TurnSpan3) -> Self {
        let start = turn(start);
        let width = BigRational::new(span.numerator().into(), span.denominator().into());
        let end = &start + width;
        Self {
            start,
            end,
            span: Rational::turn_span(span.numerator(), span.denominator()),
        }
    }

    fn endpoints(&self, frequency: i64) -> Result<[Option<Endpoint>; 2], CertificateRefusal> {
        if frequency == 0 {
            return Ok([
                Some(Endpoint {
                    phase: BigRational::default(),
                    weight: self.span.clone(),
                }),
                None,
            ]);
        }
        let inverse = Rational::integer(frequency)
            .reciprocal()
            .ok_or(CertificateRefusal::Capacity)?;
        let frequency = BigInt::from(frequency);
        Ok([
            Some(Endpoint {
                phase: &self.start * &frequency,
                weight: inverse.negate(),
            }),
            Some(Endpoint {
                phase: &self.end * frequency,
                weight: inverse,
            }),
        ])
    }
}

type Groups = BTreeMap<Key, Vec<Coefficient>>;

struct Patch {
    axis: usize,
    tangents: [usize; 2],
    plane: BigRational,
    segments: [Segment; 2],
    signed_area_scale: Rational,
}

impl Patch {
    fn new(
        reference: &AbsolutePatchReference,
        patch: PeriodicPatch3,
    ) -> Result<Self, CertificateRefusal> {
        let axis = patch.axis().index();
        let [a, b] = [(axis + 1) % 3, (axis + 2) % 3];
        let area = reference.lengths[a].multiply(&reference.lengths[b])?;
        let [first, second] = patch.starts();
        let [left, right] = patch.spans();
        Ok(Self {
            axis,
            tangents: [a, b],
            plane: turn(patch.plane()),
            segments: [Segment::new(first, left), Segment::new(second, right)],
            signed_area_scale: match patch.orientation() {
                PatchOrientation3::Positive => area,
                PatchOrientation3::Negative => area.negate(),
            },
        })
    }

    fn expand(
        &self,
        groups: &mut Groups,
        frequency: Mode,
        phase: &BigRational,
        amplitude: &Rational,
        viscous: bool,
    ) -> Result<(), CertificateRefusal> {
        if amplitude.is_zero() {
            return Ok(());
        }
        let [a, b] = self.tangents.map(|i| frequency[i]);
        let (power, character) = match (viscous, a == 0, b == 0) {
            (true, true, true) => (Power::Linear, Character::Cosine),
            (false, true, true) => (Power::Unit, Character::Cosine),
            (true, false, false) => (Power::Inverse, Character::Cosine),
            (false, false, false) => (Power::InverseSquare, Character::Cosine),
            (true, _, _) => (Power::Unit, Character::Sine),
            (false, _, _) => (Power::Inverse, Character::Sine),
        };
        let amplitude = if a != 0 && b != 0 {
            amplitude.negate()
        } else {
            amplitude.clone()
        };
        let amplitude = amplitude.multiply(&self.signed_area_scale)?;
        let plane_phase = &self.plane * BigInt::from(frequency[self.axis]) + phase;
        let first = self.segments[0].endpoints(a)?;
        let second = self.segments[1].endpoints(b)?;
        for first in first.iter().flatten() {
            for second in second.iter().flatten() {
                let key = Key {
                    power,
                    // At most eight input denominators, each a u32. Form the
                    // lifted geometry before reducing the completed phase.
                    turns: turns(&plane_phase + &first.phase + &second.phase),
                    character,
                };
                let coefficient = amplitude
                    .multiply(&first.weight)?
                    .multiply(&second.weight)?;
                groups
                    .entry(key)
                    .or_default()
                    .push(Coefficient::new(&coefficient)?);
            }
        }
        Ok(())
    }
}

fn powers() -> Result<[[Rational; 2]; 4], CertificateRefusal> {
    let two = Rational::integer(2);
    let linear = [
        pinned_pi_lower().multiply(&two)?,
        pinned_pi_upper().multiply(&two)?,
    ];
    let unit = [Rational::integer(1), Rational::integer(1)];
    let inverse = [&linear[1], &linear[0]].map(|tau| {
        tau.reciprocal()
            .unwrap_or_else(|| unreachable!("the tau bounds are positive"))
    });
    let inverse_square = [inverse[0].square()?, inverse[1].square()?];
    Ok([inverse_square, inverse, unit, linear])
}

fn interval(key: &Key, scales: &[[Rational; 2]; 4]) -> Result<[i128; 2], CertificateRefusal> {
    let phase_word = (key.turns.numer() << 64_usize) / key.turns.denom();
    let word = u64::try_from(phase_word).map_err(|_| CertificateRefusal::Capacity)?;
    let values = phase_of(word);
    let [lower, upper] = match key.character {
        Character::Cosine => values[0],
        Character::Sine => values[1],
    };
    let [small, large] = &scales[key.power as usize];
    let lower = Rational::new(lower, SCALE)?.multiply(if lower < 0 { large } else { small })?;
    let upper = Rational::new(upper, SCALE)?.multiply(if upper < 0 { small } else { large })?;
    Ok([fixed_q48(&lower)?[0], fixed_q48(&upper)?[1]])
}

fn component(
    groups: Groups,
    scales: &[[Rational; 2]; 4],
) -> Result<[Rational; 2], CertificateRefusal> {
    let count: usize = groups.values().map(Vec::len).sum();
    if count > MAX_TERMS {
        return Err(CertificateRefusal::Capacity);
    }
    let mut terms = Vec::with_capacity(groups.len());
    let mut intervals = Vec::with_capacity(groups.len());
    for (index, (key, coefficients)) in groups.into_iter().enumerate() {
        let sum = radix::merge(&coefficients)?;
        let [lower, upper] = if sum.is_zero() {
            [0, 0]
        } else {
            sum.product(interval(&key, scales)?)?
        };
        terms.push(ReplayTerm {
            key: index,
            coefficient: 1,
        });
        intervals.push(ReplayGroup {
            terms: 1,
            lower,
            upper,
        });
    }

    let (lower, upper) = replay(&terms, &intervals).ok_or(CertificateRefusal::Capacity)?;
    let bounds = [Rational::new(lower, SCALE)?, Rational::new(upper, SCALE)?];
    admitted(&bounds[0])?;
    admitted(&bounds[1])?;
    Ok(bounds)
}

pub(super) fn enclose(
    reference: &AbsolutePatchReference,
    patch: PeriodicPatch3,
) -> Result<[[Rational; 2]; 3], CertificateRefusal> {
    let patch = Patch::new(reference, patch)?;
    let mut groups = std::array::from_fn::<_, 3, _>(|_| Groups::new());
    for mode in &reference.velocity {
        let frequency = reference.frame.frequency(mode.index);
        let phase = reference.frame.phase(mode.index);
        let w = wave(frequency, &reference.frame.inverse_lengths)?;
        for (j, group) in groups.iter_mut().enumerate() {
            // A velocity coefficient has imaginary amplitude. Its derivative
            // supplies i, leaving a real coefficient before the tangent factors.
            let stress = w[patch.axis]
                .multiply(&mode.amplitude[j])?
                .add(&mode.amplitude[patch.axis].multiply(&w[j])?)?
                .multiply(&reference.viscosity)?
                .negate();
            patch.expand(group, frequency, &phase, &stress, true)?;
        }
    }
    for mode in &reference.pressure {
        patch.expand(
            &mut groups[patch.axis],
            mode.frequency,
            &mode.phase,
            &mode.amplitude.negate(),
            false,
        )?;
    }
    let scales = powers()?;
    let [x, y, z] = groups.map(|g| component(g, &scales));
    Ok([x?, y?, z?])
}

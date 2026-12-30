//! Round the translated point once. A rounded unit vector can move
//! an exact face hit into the other simplex or outside the box.

use super::magnitude::Magnitude;
use crate::geom::{GeometryError, vector::length};
use core::cmp::Ordering;
use hce::ExactSum64;

// Local coordinates drive sampling. Only global coordinates are emitted.
#[derive(Clone, Copy)]
pub(super) struct Sample {
    pub(super) cell: [u32; 3],
    pub(super) local: [f64; 3],
    pub(super) position: [f64; 3],
}

pub(super) struct Direction {
    negative: [bool; 3],
    velocity: [Magnitude; 3],
    metric: [Magnitude; 3],
    norm_squared: Magnitude,
    shortest: f64,
    estimate: [f64; 3],
}

impl Direction {
    pub(super) fn new(
        raw: [ExactSum64; 3],
        spacing: [f64; 3],
        covector: bool,
    ) -> Result<Option<Self>, GeometryError> {
        if raw.iter().all(ExactSum64::is_zero) {
            return Ok(None);
        }
        let shortest = spacing.into_iter().fold(f64::INFINITY, f64::min);
        let squares = spacing.map(|h| Magnitude::width(h).square());
        let mut velocity = [const { Magnitude::ZERO }; 3];
        let mut metric = [const { Magnitude::ZERO }; 3];
        let mut norm_squared = Magnitude::ZERO;
        let mut estimate = raw.map(|x| x.to_f64());
        for k in 0..3 {
            let mut v = Magnitude::coefficient(raw[k])?;
            if covector {
                // Raise the index and clear all three squared-width
                // denominators with a single positive common factor.
                v = v.times(&squares[(k + 1) % 3]).times(&squares[(k + 2) % 3]);
                estimate[k] /= spacing[k] * spacing[k];
            }
            metric[k] = v.times(&squares[k]);
            norm_squared.add(&v.times(&metric[k]));
            velocity[k] = v;
        }
        // A hint for the rounding search only. All decisions below use
        // the original, unrounded components in common integer units.
        let norm = length(core::array::from_fn(|k| {
            estimate[k] * (spacing[k] / shortest)
        }));
        Ok(Some(Self {
            negative: raw.map(|x| x.is_negative()),
            velocity,
            metric,
            norm_squared,
            shortest,
            estimate: estimate.map(|v| v / norm),
        }))
    }

    // The dot product in lattice coordinates uses the squared widths.
    fn positive(&self, component: impl Fn(usize) -> (bool, Magnitude)) -> bool {
        let mut sides = [const { Magnitude::ZERO }; 2];
        for k in 0..3 {
            let (negative, product) = component(k);
            sides[usize::from(self.negative[k] != negative)].add(&product);
        }
        sides[0].compare(&sides[1]).is_gt()
    }

    pub(super) fn advances(&self, other: &Self) -> bool {
        self.positive(|k| (other.negative[k], self.metric[k].times(&other.velocity[k])))
    }

    pub(super) fn advances_to(&self, from: [f64; 3], to: [f64; 3], step: f64) -> bool {
        self.positive(|k| {
            let dx = Magnitude::coordinate(to[k]).gap(&Magnitude::coordinate(from[k]));
            ((to[k] < from[k]) != (step < 0.), self.metric[k].times(&dx))
        })
    }

    pub(super) fn advance(
        &self,
        p: Sample,
        step: f64,
        midpoint: bool,
        extents: [u32; 3],
    ) -> Option<Sample> {
        // Work with doubled coordinates so even halfway comparisons
        // at the least positive binary64 value stay integral.
        let twice = if midpoint { step } else { 2. * step };
        let scale = Magnitude::coordinate(twice).times(&Magnitude::width(self.shortest));
        let mut out = p;
        for (k, extent) in extents.into_iter().enumerate() {
            if self.velocity[k].compare(&Magnitude::ZERO).is_eq() {
                continue;
            }
            let negative = self.negative[k] != (step < 0.);
            let offset = scale.times(&self.velocity[k]).square();
            let mut start = Magnitude::coordinate(2. * f64::from(p.cell[k]));
            start.add(&Magnitude::coordinate(2. * p.local[k]));
            let compare = |point: Magnitude| {
                match point.compare(&start) {
                    Ordering::Less if !negative => return Ordering::Greater,
                    Ordering::Greater if negative => return Ordering::Less,
                    _ => (),
                }
                let gap = point.gap(&start);
                let order = offset.compare(&gap.square().times(&self.norm_squared));
                if negative { order.reverse() } else { order }
            };
            // A step can cross at most one lattice plane per axis.
            // The higher cell owns a shared plane.
            let wall = p.cell[k] + u32::from(!negative);
            let side = compare(Magnitude::coordinate(2. * f64::from(wall)));
            if negative && side.is_lt() {
                out.cell[k] = p.cell[k].checked_sub(1)?;
            } else if !negative && !side.is_lt() {
                if wall < extent {
                    out.cell[k] = wall;
                } else if side.is_gt() {
                    return None;
                }
            }

            let round = |origin: u32, ceiling: u32| {
                let above = |bits: u64| {
                    let low = f64::from_bits(bits);
                    let mut mid = Magnitude::coordinate(2. * f64::from(origin));
                    mid.add(&Magnitude::coordinate(low));
                    mid.add(&Magnitude::coordinate(low.next_up()));
                    let order = compare(mid);
                    order.is_gt() || order.is_eq() && bits & 1 != 0
                };
                let initial = f64::from(p.cell[k]) - f64::from(origin) + p.local[k];
                let guess = initial + 0.5 * twice * self.estimate[k];
                nearest(guess, f64::from(ceiling), above)
            };
            // Round from the same exact arrival in each coordinate frame.
            // Subtracting the cell from a rounded global position can put
            // a midpoint on the wrong side of a shared simplex face.
            out.local[k] = round(out.cell[k], 1);
            out.position[k] = round(0, extent);
        }
        Some(out)
    }
}

// Nonnegative binary64 encodings are ordered. A badly cancelled guess
// costs at most 63 extra comparisons, independent of the exponent gap.
fn nearest(guess: f64, ceiling: f64, above: impl Fn(u64) -> bool) -> f64 {
    let at = guess.clamp(0., ceiling).abs().to_bits();
    let (mut low, mut high) = if above(at) {
        (at + 1, ceiling.to_bits())
    } else if at != 0 && !above(at - 1) {
        (0, at - 1)
    } else {
        return f64::from_bits(at);
    };
    while low < high {
        let mid = low + (high - low) / 2;
        if above(mid) {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    f64::from_bits(low)
}

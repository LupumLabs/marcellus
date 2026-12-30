//! Exact segment intersection with the null set of a parent RT0 field.
//!
//! A component either never vanishes, fixes its coordinate to one
//! plane, or vanishes in the whole cell. Intersect those three axial
//! constraints in the segment parameter, without dividing by a slope.

use super::{Sample, magnitude::Magnitude};
use crate::geom::{GeometryError, parent::affine};
use hce::ExactSum64;

// Opposite endpoint signs locate a zero at |a| / (|a| + |b|).
// Compare two such parameters by cancelling their common product.
struct Root {
    a: Magnitude,
    b: Magnitude,
}

impl Root {
    fn before(&self, other: &Self) -> bool {
        self.a
            .times(&other.b)
            .compare(&other.a.times(&self.b))
            .is_lt()
    }
}

#[derive(Default)]
struct Interval {
    lower: Option<Root>,
    upper: Option<Root>,
}

impl Interval {
    // Clip to the part of the segment where this affine function is nonnegative.
    fn clip(&mut self, [a, b]: [ExactSum64; 2]) -> Result<bool, GeometryError> {
        let (near, far) = match (a.is_negative(), b.is_negative()) {
            (true, true) => return Ok(false),
            (false, false) => return Ok(true),
            (true, false) => (&mut self.lower, &self.upper),
            (false, true) => (&mut self.upper, &self.lower),
        };
        let root = Root {
            a: Magnitude::coefficient(a)?,
            b: Magnitude::coefficient(b)?,
        };
        let before = |x: &Root, y: &Root| {
            if a.is_negative() {
                x.before(y)
            } else {
                y.before(x)
            }
        };
        if far.as_ref().is_some_and(|end| before(end, &root)) {
            return Ok(false);
        }
        if near.as_ref().is_none_or(|start| before(start, &root)) {
            *near = Some(root);
        }
        Ok(true)
    }
}

pub(super) fn intersects(
    faces: [[f64; 2]; 3],
    cell: [u32; 3],
    from: Sample,
    to: Sample,
) -> Result<bool, GeometryError> {
    // Most parents have at least one strictly signed component.
    if faces.iter().any(|[a, b]| a * b > 0.) {
        return Ok(false);
    }
    let mut interval = Interval::default();
    for (k, [lo, hi]) in faces.into_iter().enumerate() {
        let i = cell[k];
        let (a, b) = (from.cell[k], to.cell[k]);
        if !(a.min(b)..=a.max(b)).contains(&i) {
            return Ok(false);
        }
        // A nonconstant component has a unique root in this closed
        // cell. For an identically zero component retain both walls.
        let constraints = if lo == 0. && hi == 0. {
            [[0., 1.], [1., 0.]]
        } else {
            [[lo, hi], [-lo, -hi]]
        };
        for endpoints in constraints {
            let value = |s: Sample| {
                let offset = f64::from(s.cell[k]) - f64::from(i);
                affine(endpoints, offset, s.local[k])
            };
            if !interval.clip([value(from)?, value(to)?])? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

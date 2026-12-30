//! The discrete equations as plain index loops, straight from the formulas:
//! every neighbour is looked up, walls sit where they are, and no ghost exists.

use std::array::from_fn;

use navier_core::staggered::{Boundary, Cells, Ends, Faces, Layout, Velocity};

/// A sum with what is needed to bound its rounding: the sizes of its terms and
/// their number.
#[derive(Debug, Clone, Copy, Default)]
pub struct Sum {
    pub value: f64,
    size: f64,
    terms: usize,
}

impl Sum {
    pub fn add(&mut self, value: f64, size: f64) {
        self.absorb(Sum {
            value,
            size,
            terms: 1,
        });
    }

    pub fn absorb(&mut self, other: Sum) {
        self.value += other.value;
        self.size += other.size;
        self.terms += other.terms;
    }

    /// One term, however many went into the factors.
    pub fn by(self, other: Sum) -> Sum {
        Sum {
            value: self.value * other.value,
            size: self.size * other.size,
            terms: 1,
        }
    }

    pub fn times(self, factor: f64) -> Sum {
        Sum {
            value: self.value * factor,
            size: self.size * factor.abs(),
            ..self
        }
    }

    /// Whether `other` is the same sum up to rounding.
    ///
    /// No term here takes more than ten roundings to form, and each partial sum
    /// takes one more. Each is off by at most half an epsilon of `size`, in both
    /// evaluations.
    pub fn agrees(self, other: f64) -> bool {
        (self.value - other).abs() <= self.rounding()
    }

    pub fn rounding(self) -> f64 {
        (self.terms + 10) as f64 * f64::EPSILON * self.size
    }

    /// The same value, reached by way of terms that cancel.
    pub fn through(self, terms: Sum) -> Sum {
        Sum {
            value: self.value,
            size: self.size + terms.size,
            terms: self.terms + terms.terms,
        }
    }
}

/// Every index of the grid, last axis fastest.
pub fn indices<const D: usize>(layout: &Layout<D>) -> impl Iterator<Item = [usize; D]> + use<D> {
    let cells = layout.cells();
    (0..cells.iter().product()).map(move |mut rest: usize| {
        let mut index = [0; D];
        for b in (0..D).rev() {
            index[b] = rest % cells[b];
            rest /= cells[b];
        }
        index
    })
}

/// Every index where component `a` is not held by a wall.
pub fn moving<const D: usize>(
    layout: &Layout<D>,
    a: usize,
) -> impl Iterator<Item = [usize; D]> + use<D> {
    let walled = walled(layout, a);
    indices(layout).filter(move |index| !(walled && index[a] == 0))
}

/// Every face that moves, component by component, in the order of [`moving`].
pub fn places<const D: usize>(
    layout: &Layout<D>,
) -> impl Iterator<Item = (usize, [usize; D])> + use<D> {
    let layout = *layout;
    (0..D).flat_map(move |a| moving(&layout, a).map(move |index| (a, index)))
}

pub fn walled<const D: usize>(layout: &Layout<D>, axis: usize) -> bool {
    layout.ends()[axis] != Ends::Periodic
}

/// The next index along `axis`, or `None` where a wall stands in between.
pub fn step<const D: usize>(
    layout: &Layout<D>,
    mut index: [usize; D],
    axis: usize,
    up: bool,
) -> Option<[usize; D]> {
    let n = layout.cells()[axis];
    let wraps = !walled(layout, axis);
    index[axis] = match index[axis] {
        i if up && i + 1 < n => i + 1,
        i if !up && i > 0 => i - 1,
        // From one end to the other.
        i if wraps => n - 1 - i,
        _ => return None,
    };
    Some(index)
}

/// The flow through the lower or the upper face of a cell.
pub fn through<const D: usize>(faces: &Faces<D>, axis: usize, cell: [usize; D], up: bool) -> f64 {
    let face = if up {
        step(faces.layout(), cell, axis, true)
    } else {
        Some(cell)
    };
    face.map_or(0.0, |face| faces.get(axis, face).unwrap())
}

/// What a face of component `a` meets in direction `b`: another face, or a wall
/// with its velocity.
struct Beyond {
    velocity: f64,
    distance: f64,
    wall: bool,
}

fn beyond<const D: usize>(
    faces: &Faces<D>,
    a: usize,
    index: [usize; D],
    b: usize,
    up: bool,
) -> Beyond {
    let layout = faces.layout();
    let h = layout.spacing()[b];
    let wall = |velocity, distance| Beyond {
        velocity,
        distance,
        wall: true,
    };
    match (step(layout, index, b, up), layout.ends()[b].boundaries()) {
        (None, Some(_)) if a == b => wall(0.0, h),
        (Some(face), Some(_)) if a == b && face[b] == 0 => wall(0.0, h),
        (None, Some([lower, upper])) => match if up { upper } else { lower } {
            Boundary::NoSlip(w) => wall(w[a], 0.5 * h),
            Boundary::FreeSlip => wall(faces.get(a, index).unwrap(), 0.5 * h),
        },
        (None, None) => unreachable!("a periodic axis has no end"),
        (Some(face), _) => Beyond {
            velocity: faces.get(a, face).unwrap(),
            distance: h,
            wall: false,
        },
    }
}

/// The derivative of component `a` along its own axis, at the centre of a cell.
pub fn stretch<const D: usize>(faces: &Faces<D>, a: usize, cell: [usize; D]) -> Sum {
    let h = faces.layout().spacing()[a];
    let mut sum = Sum::default();
    for (up, sign) in [(true, 1.0), (false, -1.0)] {
        let u = through(faces, a, cell, up);
        sum.add(sign * u / h, u.abs() / h);
    }
    sum
}

pub fn divergence<const D: usize>(faces: &Faces<D>, cell: [usize; D]) -> Sum {
    let mut sum = Sum::default();
    for a in 0..D {
        sum.absorb(stretch(faces, a, cell));
    }
    sum
}

pub fn gradient<const D: usize>(pressure: &Cells<D>, a: usize, index: [usize; D]) -> Sum {
    let layout = pressure.layout();
    let h = layout.spacing()[a];
    let below = step(layout, index, a, false).expect("a face that moves");
    let [p, q] = [index, below].map(|cell| pressure.get(cell).unwrap());
    let mut sum = Sum::default();
    sum.add(p / h, p.abs() / h);
    sum.add(-q / h, q.abs() / h);
    sum
}

/// Minus the outflow of `carried`, borne by `carrier`, from the box around one
/// face. The two are the same field in the equations, and differ when the
/// carrier is frozen.
pub fn convection<const D: usize>(
    carrier: &Faces<D>,
    carried: &Faces<D>,
    a: usize,
    index: [usize; D],
) -> Sum {
    let layout = carrier.layout();
    let behind = step(layout, index, a, false).expect("a face that moves");
    let u = carried.get(a, index).unwrap();
    let mut sum = Sum::default();
    for (b, h) in layout.spacing().into_iter().enumerate() {
        for (up, sign) in [(true, -1.0), (false, 1.0)] {
            let next = beyond(carried, a, index, b, up).velocity;
            let [v, w] = [index, behind].map(|cell| through(carrier, b, cell, up));
            let flux = (v + w) / 2.0 * ((u + next) / 2.0);
            let size = (v.abs() + w.abs()) / 2.0 * ((u.abs() + next.abs()) / 2.0);
            sum.add(sign * flux / h, size / h);
        }
    }
    sum
}

pub fn viscosity<const D: usize>(faces: &Faces<D>, nu: f64, a: usize, index: [usize; D]) -> Sum {
    let u = faces.get(a, index).unwrap();
    let mut sum = Sum::default();
    for (b, h) in faces.layout().spacing().into_iter().enumerate() {
        for up in [true, false] {
            let next = beyond(faces, a, index, b, up);
            let rate = nu / next.distance / h;
            sum.add(
                (next.velocity - u) * rate,
                (next.velocity.abs() + u.abs()) * rate,
            );
        }
    }
    sum
}

/// What viscosity does to the whole fluid.
pub struct Friction<const D: usize> {
    pub dissipation: Sum,
    pub wall_power: Sum,
    /// The force of all walls on the fluid.
    pub force: [Sum; D],
}

pub fn friction<const D: usize>(faces: &Faces<D>, nu: f64) -> Friction<D> {
    let layout = faces.layout();
    let (mut dissipation, mut wall_power) = (Sum::default(), Sum::default());
    let mut force = [Sum::default(); D];
    for (a, force) in force.iter_mut().enumerate() {
        for index in moving(layout, a) {
            let u = faces.get(a, index).unwrap();
            for (b, h) in layout.spacing().into_iter().enumerate() {
                let area = layout.cell_volume() / h;
                for up in [true, false] {
                    let next = beyond(faces, a, index, b, up);
                    let shear = (next.velocity - u) / next.distance;
                    let size = (next.velocity.abs() + u.abs()) / next.distance;
                    // Two faces that move share their link, and both meet it here.
                    let share = if next.wall { 1.0 } else { 0.5 };
                    let volume = share * area * next.distance;
                    dissipation.add(nu * volume * shear * shear, nu * volume * size * size);
                    if next.wall {
                        let (pull, size) = (nu * area * shear, nu * area * size);
                        force.add(pull, size);
                        wall_power.add(next.velocity * pull, next.velocity.abs() * size);
                    }
                }
            }
        }
    }
    Friction {
        dissipation,
        wall_power,
        force,
    }
}

/// The derivative of component `a` along axis `b` on the edge of `cell` at the
/// given ends of the two axes. Zero if the face there lies in a wall.
pub fn slope<const D: usize>(
    faces: &Faces<D>,
    [a, b]: [usize; 2],
    cell: [usize; D],
    [up_a, up_b]: [bool; 2],
) -> Sum {
    let layout = faces.layout();
    let face = if up_a {
        step(layout, cell, a, true)
    } else {
        Some(cell)
    };
    let mut sum = Sum::default();
    if let Some(face) = face.filter(|face| !(walled(layout, a) && face[a] == 0)) {
        let (u, next) = (faces.get(a, face).unwrap(), beyond(faces, a, face, b, up_b));
        let rise = if up_b {
            next.velocity - u
        } else {
            u - next.velocity
        };
        let size = next.velocity.abs() + u.abs();
        sum.add(rise / next.distance, size / next.distance);
    }
    sum
}

/// The mean of `value` over the four edges around a cell, by their ends.
pub fn around(mut value: impl FnMut([bool; 2]) -> Sum) -> Sum {
    let mut sum = Sum::default();
    for ends in [[false, false], [false, true], [true, false], [true, true]] {
        sum.absorb(value(ends).times(0.25));
    }
    sum
}

/// The mean over a wall across `b` of the slope of component `a` towards it.
pub fn wall_shear<const D: usize>(faces: &Faces<D>, a: usize, b: usize, up: bool) -> Sum {
    let layout = faces.layout();
    let beside = if up { layout.cells()[b] - 1 } else { 0 };
    let area = layout.cells().iter().product::<usize>() / layout.cells()[b];
    let mut sum = Sum::default();
    for index in moving(layout, a).filter(|index| index[b] == beside) {
        let (u, next) = (faces.get(a, index).unwrap(), beyond(faces, a, index, b, up));
        let share = next.distance * area as f64;
        sum.add(
            (next.velocity - u) / share,
            (next.velocity.abs() + u.abs()) / share,
        );
    }
    sum
}

/// The sum of `V value` over the faces of component `a` that move.
pub fn total<const D: usize>(
    layout: &Layout<D>,
    a: usize,
    mut value: impl FnMut([usize; D]) -> Sum,
) -> Sum {
    let mut sum = Sum::default();
    for index in moving(layout, a) {
        sum.absorb(value(index).times(layout.cell_volume()));
    }
    sum
}

/// The sum of `V u value` over all faces that move.
pub fn work<const D: usize>(
    faces: &Faces<D>,
    mut value: impl FnMut(usize, [usize; D]) -> Sum,
) -> Sum {
    let mut sum = Sum::default();
    for a in 0..D {
        sum.absorb(total(faces.layout(), a, |index| {
            value(a, index).times(faces.get(a, index).unwrap())
        }));
    }
    sum
}

/// Fills the faces that move.
pub fn faces<const D: usize>(
    layout: &Layout<D>,
    mut value: impl FnMut(usize, [usize; D]) -> f64,
) -> Faces<D> {
    let mut places = places(layout);
    Faces::sample(layout, |_, _| {
        let (a, index) = places.next().unwrap();
        value(a, index)
    })
    .unwrap()
}

/// A rough velocity without divergence: the curl of a random potential that
/// vanishes on the walls, plus a random stream along each axis that has none.
pub fn solenoidal<const D: usize>(
    layout: &Layout<D>,
    noise: &mut impl FnMut() -> f64,
) -> Velocity<D> {
    let cells = layout.cells();
    // One potential for each pair of axes, on the corners that the pair spans.
    let mut potential = || indices(layout).map(|_| noise()).collect();
    let potentials: [[Vec<f64>; D]; D] = from_fn(|_| from_fn(|_| potential()));
    let stream: [f64; D] = from_fn(|a| if walled(layout, a) { 0.0 } else { noise() });
    let corner = |b: usize, c: usize, index: Option<[usize; D]>| -> f64 {
        let on_wall = |i: &[usize; D]| [b, c].iter().any(|&e| walled(layout, e) && i[e] == 0);
        let index = index.filter(|index| !on_wall(index));
        index.map_or(0.0, |index| {
            let at = index.iter().zip(cells).fold(0, |at, (i, n)| at * n + i);
            potentials[b.min(c)][b.max(c)][at]
        })
    };
    faces(layout, |a, index| {
        let mut u = stream[a];
        for c in (0..D).filter(|&c| c != a) {
            let rise = corner(a, c, step(layout, index, c, true)) - corner(a, c, Some(index));
            u += if a < c { rise } else { -rise } / layout.spacing()[c];
        }
        u
    })
    .close()
}

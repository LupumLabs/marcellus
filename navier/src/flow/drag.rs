//! What holds or carries the fluid at chosen places: solid bodies, porous layers
//! and strips that restore a stream.
//!
//! All of them are a [`Drag`], a force `rate (velocity - u)` per unit mass that
//! draws the fluid towards a velocity. A solid body is one towards rest, with a high
//! rate inside a shape and none outside. It never adds energy.
//!
//! ```
//! use navier::flow::{Domain, Flow, TimeStep, Viscosity, drag::fringe};
//!
//! // A cylinder one metre wide in a stream of 1 m/s, at a Reynolds number of 40.
//! // The box is periodic, so a strip at its end turns the wake into the stream.
//! let domain = Domain::periodic([16.0, 8.0])?;
//! let stream = |axis, _| [1.0, 0.0][axis];
//! let mut flow = Flow::new(domain, [128, 64], Viscosity::new(0.025)?, stream)?
//!     .with_body(32.0, |[x, y]| (x - 4.0).hypot(y - 4.0) - 0.5)?
//!     .with_drag(fringe(0, 13.0..16.0, 5.0), stream)?;
//! flow.advance_to(1.0, TimeStep::Cfl(0.7))?;
//!
//! let [drag, lift] = flow.drag_force(0).ok_or("no body")?;
//! // The stream pushes the cylinder along and, by symmetry, not to a side.
//! assert!(drag > 0.5 && lift.abs() < 1e-9);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use std::{array::from_fn, cmp::Reverse, collections::BinaryHeap, f64::consts::PI, ops::Range};

use navier_core::staggered::drag_force;
pub use navier_core::staggered::{Drag, DragError, DragFace};

use super::{
    Flow, FlowError, ONE_LAYOUT,
    step::{Bound, DragRates, Scaled, drag_pull},
};

/// The rate of a strip across `axis` that draws the fluid towards a stream: `rate`
/// in its middle, falling as `sin²` to zero at both ends of `range`.
///
/// What crosses the strip at a steady speed `u` leaves it with `exp(-rate w / (2 u))` of
/// its difference from the stream, for a strip of width `w`, as long as pressure does
/// little there. In a periodic box this stands in for an outlet and an inlet.
///
/// The rate is zero everywhere, which [`Flow::with_drag`] refuses, if the range lies
/// outside the domain or the domain has no such `axis`.
pub fn fringe<const D: usize>(
    axis: usize,
    range: Range<f64>,
    rate: f64,
) -> impl Fn(usize, [f64; D]) -> f64 {
    move |_, position| match position.get(axis) {
        Some(x) if range.contains(x) => {
            let phase = (x - range.start) / (range.end - range.start);
            rate * (PI * phase).sin().powi(2)
        }
        _ => 0.0,
    }
}

impl<const D: usize> Flow<D> {
    /// Adds a force on the fluid of `rate(axis, position) (velocity(axis, position) - u)`
    /// per unit mass, beside the drags added before.
    ///
    /// Refused if no face has a rate above zero, as for a body outside the domain, or if
    /// more have one than [`Flow::with_held_limit`] leaves. The rates count in
    /// [`Flow::step_limit`].
    pub fn with_drag(
        self,
        rate: impl FnMut(usize, [f64; D]) -> f64,
        velocity: impl FnMut(usize, [f64; D]) -> f64,
    ) -> Result<Self, FlowError> {
        let most = self.equations.most_held;
        let left = most.saturating_sub(self.held_face_count());
        let drag = Drag::sample_within(self.velocity.layout(), left, rate, velocity);
        let drag = drag.map_err(|error| match error {
            DragError::Full { .. } => FlowError::Held { most },
            error => error.into(),
        })?;
        self.with_drags([drag])
    }

    /// Total faces held by drags. An overlapping face counts once per drag.
    pub fn held_face_count(&self) -> usize {
        self.drags().iter().map(Drag::face_count).sum()
    }

    /// Limits how many faces all drags may hold together, bodies included, when another is
    /// added. That is refused at the first face too many, before it takes more memory.
    /// There is no limit at first, nor in a flow that was loaded.
    pub fn with_held_limit(mut self, most: usize) -> Self {
        self.equations.most_held = most;
        self
    }

    /// Adds a solid body at rest. `distance` is that to its surface in metres,
    /// negative inside. It must be finite everywhere, but its value matters only where the
    /// rate falls to zero: at the rates advised below, about a cell from the surface.
    ///
    /// The body stops the fluid inside at `rate`, in 1/s. Some still seeps in: by
    /// friction about `sqrt(nu / rate)` deep, and by pressure at a speed of its
    /// gradient over `rate`. The larger of `4 nu / h²` and `4 u / h` is a start. The
    /// drag comes out too high at first, and a higher rate brings it down for the price
    /// of shorter steps: for a cylinder at a Reynolds number of 100, eight cells
    /// across, four times the rate did as much as half the spacing.
    ///
    /// The rate falls to zero over one cell, the widest side if they differ, and half of
    /// it is reached `sqrt(nu / rate)` outside the surface, to make up for the friction.
    /// Without these two the drag is several times further off in creeping flow. Where
    /// the surface lies between the faces still matters: moving that cylinder within a
    /// cell changed its drag by 7 % at ten cells across and by 4 % at sixteen. Centre a
    /// symmetric body on a face or half way between two, or it feels a small mean lift.
    pub fn with_body(
        self,
        rate: f64,
        distance: impl Fn([f64; D]) -> f64,
    ) -> Result<Self, FlowError> {
        if !(rate.is_finite() && rate > 0.0) {
            return Err(FlowError::BodyRate(rate));
        }
        let seepage = self.viscosity().get().sqrt() / rate.sqrt();
        let ramp = self
            .velocity
            .layout()
            .spacing()
            .into_iter()
            .fold(0.0, f64::max);
        let mut unbounded = None;
        let inside = |_, position| {
            let distance = distance(position);
            if !distance.is_finite() {
                unbounded = Some(distance);
                return f64::NAN;
            }
            rate * (0.5 + (seepage - distance) / ramp).clamp(0.0, 1.0)
        };
        let flow = self.with_drag(inside, |_, _| 0.0);
        // The first such distance ended the sampling.
        unbounded.map_or(flow, |distance| Err(FlowError::Distance(distance)))
    }

    pub(super) fn with_drags(
        mut self,
        drags: impl IntoIterator<Item = Drag<D>, IntoIter: ExactSizeIterator>,
    ) -> Result<Self, FlowError> {
        let (drags, equations) = (drags.into_iter(), &mut *self.equations);
        equations.drags.try_reserve(drags.len())?;
        equations.drags.extend(drags);
        equations.drag_rate = highest_drag_rate(&equations.drags)?;
        if let Some(body) = &mut equations.body {
            body.update_drags(&equations.drags)?;
        }
        Ok(self)
    }

    /// Per drag and axis, the square root of the peak acceleration divided by spacing.
    pub(super) fn highest_drag_rates(&self) -> impl Iterator<Item = [Scaled; D]> {
        let velocity = &self.velocity;
        let spacing = velocity.layout().spacing().map(Scaled::from_f64);
        self.drags().iter().map(move |drag| {
            let raw = navier_core::staggered::highest_drag(velocity, drag).expect(ONE_LAYOUT);
            let ceilings = raw.map(Scaled::drag_ceiling);
            let mut peak = ceilings.map(|bound| bound.unwrap_or(Scaled::ZERO));
            if ceilings.iter().any(Option::is_none) {
                for face in drag.faces().filter(|face| ceilings[face.axis].is_none()) {
                    let a = face.axis;
                    let u = velocity.faces().get(a, face.index).expect(ONE_LAYOUT);
                    if u == face.velocity {
                        continue;
                    }
                    let applied = face.rate * (face.velocity - u);
                    peak[a] = drag_pull(
                        peak[a],
                        Scaled::from_f64(face.rate),
                        Scaled::from_abs_diff(face.velocity, u),
                        applied.is_finite().then(|| Scaled::from_f64(applied)),
                    );
                }
            }
            from_fn(|a| peak[a].div(spacing[a]).sqrt())
        })
    }

    /// Bodies and other drags, in the order added.
    pub fn drags(&self) -> &[Drag<D>] {
        &self.equations.drags
    }

    /// The force that the drag of this number in [`Flow::drags`] takes from the fluid at
    /// this instant, per unit density: in m⁴/s², or m³/s² in two dimensions.
    ///
    /// For a body at rest in a steady stream this is what friction and pressure do to its
    /// surface. The coefficient of drag is twice this over the squared speed and the area
    /// across the stream.
    ///
    /// The solver has fluid inside the body, too. So the force on the surface is this
    /// less that by [`Flow::with_force`] on as much fluid as the body displaces, and it
    /// differs from that while the fluid inside still speeds up or slows down. Still fluid
    /// under gravity takes no drag to hold, and this is zero, but it lifts the body.
    pub fn drag_force(&self, number: usize) -> Option<[f64; D]> {
        let drag = self.equations.drags.get(number)?;
        Some(drag_force(&self.velocity, drag).expect(ONE_LAYOUT))
    }
}

/// Merge ordered faces in O(N log K) time and O(K) space. The drag index
/// breaks ties so overlapping rates always add in insertion order.
fn highest_drag_rate<const D: usize>(drags: &[Drag<D>]) -> Result<Scaled, FlowError> {
    if let [only] = drags {
        return Ok(Scaled::from_f64(
            only.faces().map(|f| f.rate).fold(0.0, f64::max),
        ));
    }
    let mut iters = Vec::new();
    iters.try_reserve_exact(drags.len())?;
    let mut heads = BinaryHeap::new();
    heads.try_reserve_exact(drags.len())?;
    for (index, drag) in drags.iter().enumerate() {
        let mut iter = drag
            .faces()
            .map(move |f| Reverse(((f.axis, f.index), index, f.rate.to_bits())));
        heads.extend(iter.next());
        iters.push(iter);
    }
    let mut previous = None;
    let mut rates = DragRates::empty(Scaled::ZERO);
    while let Some(Reverse((face, index, rate))) = heads.pop() {
        let rate = Scaled::from_f64(f64::from_bits(rate));
        rates = rates.include(previous == Some(face), rate);
        previous = Some(face);
        heads.extend(iters[index].next());
    }
    Ok(rates.peak)
}

impl From<DragError> for FlowError {
    fn from(error: DragError) -> Self {
        match error {
            DragError::Memory(error) => Self::Memory(error),
            error => Self::Drag(error),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flow::{Domain, Viscosity};
    use proptest::prelude::*;

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]
        // Integer totals stay exactly representable. This checks the complete
        // heap merge independently of any latitude from directed rounding.
        #[test]
        fn sparse_drag_peak_matches_dense_face_totals(
            rows in prop::collection::vec(any::<[u16; 16]>(), 0..32),
        ) {
            let domain = Domain::periodic([4.0; 2]).unwrap();
            let flow = Flow::at_rest(domain, [4, 4], Viscosity::ZERO).unwrap();
            let mut totals = [0_u32; 16];
            let mut drags = Vec::new();
            for row in rows {
                let mut faces = Vec::new();
                for (i, value) in row.into_iter().enumerate() {
                    if value & 1 == 0 {
                        continue;
                    }
                    totals[i] += u32::from(value);
                    faces.push(DragFace {
                        axis: i / 8,
                        index: [(i % 8) / 4, i % 4],
                        rate: f64::from(value),
                        velocity: 0.0,
                    });
                }
                if !faces.is_empty() {
                    drags.push(Drag::from_faces(flow.velocity().layout(), faces).unwrap());
                }
            }
            let highest = f64::from(totals.into_iter().max().unwrap());
            let rate = highest_drag_rate(&drags).unwrap();
            prop_assert_eq!(
                rate.recip_to_f64(),
                Scaled::from_f64(highest).recip_to_f64(),
            );
        }
    }
}

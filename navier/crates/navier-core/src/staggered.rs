//! Fast `f64` kernels for incompressible flow on a uniform staggered grid, in
//! two or three dimensions, with periodic ends, moving no-slip walls, or free-slip walls.
//!
//! Component `a` of the velocity at index `i` sits on the lower face of cell
//! `i` along axis `a`. The last axis is contiguous in memory.
//!
//! [`Faces::close`] writes the ghosts that carry the ends of the domain and
//! returns a [`Velocity`]. Kernels that read neighbouring faces take a
//! `&Velocity`, so they never see stale ghosts. [`Cells`] have none.
//!
//! Density is one. For a discretely divergence-free velocity `u` driven by a
//! force `f`, convection and pressure do no work, so the discrete energy obeys
//! `dE/dt = work(f, u, 1) + wall_power - dissipation`, exactly in space and up to
//! rounding.
//!
//! No kernel rescales the velocity: rounding is the only error as long as no term,
//! product or partial sum over- or underflows. [`energy_rates`] and [`enstrophy`]
//! add up their rows with a wider exponent than that of `f64`, so there the
//! spacing, the viscosity and the walls take no partial sum of rows out of range.
//! The sum rounds as in `f64`, and is converted back at the end.
//!
//! A kernel writes a whole field, or a [`FacesPart`] or [`CellsPart`] of it, which can
//! go to a thread of its own. The other parts do not change a bit of what it writes.
//!
//! [Energy rates](energy_rates) use a fixed order for the rounded additions.
//! Workers can take separate first-axis layers. Each layer visits components
//! and rows in order, and the layer totals are added in order.
//! [Kinetic energy](kinetic_energy) sums finite squares exactly. Workers can
//! merge their [partial sums](velocity_squares_in) in any order before one
//! final conversion with the cell volume. [Drag work](drag_work) uses the
//! same rule for [partial power sums](drag_power_in), scaling by both
//! time and cell volume at the end.
//!
//! The caller that steps in time checks for nonfinite results. These kernels
//! issue no certificate. [`Projection2`](crate::Projection2) is the checked
//! operator.

mod drag;
mod energy;
mod fields;
mod gradients;
mod layout;
mod operators;
mod scalar;
mod stencil;
mod sum;
mod wide;

pub use drag::{
    Drag, DragError, DragFace, MergedDrags, add_drag, drag_force, drag_power_in, drag_rows_in,
    drag_work, drag_work_rows, highest_drag,
};
pub use energy::{
    EnergyRates, EnergyRatesSum, advective_rate, energy_rates, energy_rates_in, kinetic_energy,
    kinetic_energy_in, work, work_rows,
};
pub use fields::{
    Cells, CellsPart, CellsSlab, Faces, FacesPart, FacesSlab, LayoutMismatch, Velocity,
};
pub use gradients::{
    enstrophy, q_criterion, scaled_wall_shear_rate, vorticity, vorticity3, wall_shear_rate,
};
pub use layout::{Boundary, Ends, Layout, LayoutError, Wall};
pub use operators::{
    add_convection, add_viscosity, divergence, divergence_of_sum, subtract_gradient,
};
pub use scalar::{
    Scalar, ScalarError, Side, add_buoyancy, add_buoyancy_work_in, add_transport,
    sourced_transport, wall_flux, wall_gradient,
};
pub use sum::{
    CompactSum, ExactSum, FacePushTerms, FacesSum, WalledBounds, applied_push_peaks, push_exact,
    velocity_squares_in, walled_push_bounds,
};

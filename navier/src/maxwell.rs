//! Conservative low-induction currents with shared force and energy accounting.
//!
//! A [`Circuit`] evaluates the normal face current of the electroquasistatic law
//! `J = sigma (-grad(phi) + u cross B)` at low magnetic Reynolds number. The
//! caller supplies electric potentials, positive scalar face conductivities,
//! full face velocities, and imposed magnetic induction.
//!
//! # Constitutive law
//!
//! Orient each face from tail to head along a positive Cartesian normal `n`.
//! The sampling distance `d` is in metres, area `A` in m², conductivity `sigma`
//! in S/m, potential `phi` in volts, velocity `u` in m/s, and induction `B` in teslas.
//!
//! ```text
//! G   = sigma A / d                        conductance [S]
//! V   = phi_tail - phi_head + d (u × B)·n  driving voltage [V]
//! I   = G V                                signed current [A]
//! J_n = I / A                              normal current density [A/m²]
//! F   = I d (n × B)                        Lorentz force [N]
//! H   = I V = I²/G                         Ohmic heating [W]
//! P_e = I (phi_tail - phi_head)            electrical input [W]
//! P_m = u·F                                work rate on the fluid [W]
//! P_e - P_m = H                            face energy identity
//! ```
//!
//! Force and heating are directional contributions integrated over the face's
//! dual volume `A*d`. Combine them using the orthogonal grid's face quadrature.
//!
//! # Continuity and boundaries
//!
//! Omit insulating faces and include each periodic seam once.
//! Prescribed-potential electrodes use [`Node::Electrode`] and a separate potential
//! array. Each current contributes `-I` to the tail and `+I` to the head.
//! [`CurrentState::charge_rates`] gives net cell inflow in amperes, and
//! [`CurrentState::charge_density_rates`] divides it by cell volume to give
//! charge-density rate in C/(m³ s).
//! [`CurrentState::electrode_supply`] is positive for current into the mesh.
//!
//! [`CurrentState::check_steady`] checks each cell's absolute inflow against the
//! supplied tolerance. At exact discrete steady continuity, the summed electric
//! input equals net electrode power. In general, subtract the sum of cell
//! potentials times their charge rates from net electrode power to obtain
//! electrical input. With insulated or periodic boundaries and zero electrical
//! input, Lorentz work equals negative Ohmic heat.
//!
//! # Admission and precision
//!
//! Construction checks count limits, endpoint incidence, geometry, conductivity,
//! reciprocal cell volume, conductance and dual volume. Evaluation checks field
//! lengths and finiteness, uses fallible scratch allocation, and returns an
//! immutable result borrowing its circuit on success. The caller supplies one
//! entry per physical face, with valid embedding and quadrature.
//!
//! Arithmetic uses IEEE-754 `f64` and can lose precision through cancellation and
//! underflow. Continuity and power residuals are measured diagnostics.
//!
//! # Cartesian grids
//!
//! For `cartesian::Grid2`, use `grid.faces()` in its original order and map each
//! endpoint to [`Node::Cell`]. With physical depth `t`, x faces use `d=dx` and
//! `A=dy*t`. For y faces, use `d=dy` and `A=dx*t`. Cell volumes are
//! `grid.cell_area()*t`. Reconstruct all three velocity components at each face.
//! To transfer force back, use the weighted transpose of the velocity
//! interpolation so that the fluid work agrees with `u·F`. Transfer heat with
//! compatible dual-volume quadrature.
//!
//! The `simulation` feature enables this module. The `maxwell` feature alone
//! provides the same API with `core` and `alloc`.

#![deny(missing_docs)]

mod circuit;
mod error;
mod state;

pub use circuit::{Axis, Circuit, Face, Inputs, Limits, Node};
pub use error::{Error, Field, Stage};
pub use state::{CurrentState, FaceState, Power};

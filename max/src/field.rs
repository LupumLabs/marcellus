//! A fast `f64` solver for Maxwell's equations in time, in two or three
//! dimensions, on Yee's staggered grid with periodic axes, conducting walls or
//! openings.
//!
//! It measures and reports; it certifies nothing. Two properties hold by
//! construction and not to within an error of the scheme:
//!
//! - The net flux out of every cell is exactly zero at every step. The solver
//!   stores the flux through each face as a whole multiple of one power of two and
//!   changes it by rounded impulses, whose sums `f64` holds exactly.
//! - The energy of the scheme changes by the work of an [`Antenna`], the heat of
//!   currents in conductors or a [resistor](ResistivePort), what goes out through
//!   openings and rounding. With an [`RlPort`] the balance includes the energy of
//!   the lumped inductor. In exact arithmetic the energy bounds the fields because
//!   a time step has to stay below the stability limit.
//!
//! The electric field lives on the edges of the cells, in V/m, and the flux through
//! their faces, in Wb. Each cell has a [`Medium`] of its own. The scheme is of
//! second order in space and time, also at a flat interface along the faces of cells.
//! The order drops at one that cuts through cells, which becomes one of steps, and
//! near edges and corners of bodies, where the field itself can be singular. Rounding
//! to whole units of flux comes on top and does not shrink with the cells.
//!
//! In return for the first property a caller declares how large the magnetic
//! induction can get, which sets the unit of flux. Through the largest faces of a
//! grid a bound a thousand times too generous still leaves flux about eleven digits.
//! Through smaller faces the same induction is less flux and keeps fewer.
//!
//! ```
//! use std::f64::consts::PI;
//! use max::field::{Domain, Initial, Limits, Maxwell, Medium, Setup, TimeStep};
//!
//! // The lowest mode of a square cavity one metre wide, 1 V/m at its centre.
//! let mut cavity = Maxwell::tm(
//!     &Setup::new(
//!         Domain::cavity([1.0, 1.0]), [32, 32], TimeStep::Cfl(0.9), 1e-8, Limits::new(1024),
//!     )?,
//!     |_| Medium::VACUUM,
//!     Initial {
//!         electric: |_, [x, y]: [f64; 2]| (PI * x).sin() * (PI * y).sin(),
//!         potential: |_, _| 0.0,
//!     },
//! )?;
//! let energy = cavity.energy();
//! for _ in 0..1000 {
//!     cavity.step()?;
//! }
//! assert_eq!(cavity.max_net_flux(), 0.0);
//! assert!((cavity.energy() / energy - 1.0).abs() < 1e-12);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use std::{array::from_fn, collections::TryReserveError, fmt};

mod antenna;
mod balance;
mod courant;
mod domain;
mod grid;
#[cfg(feature = "field-io")]
pub mod io;
mod kernel;
mod lattice;
mod media;
mod step;
mod yee;

pub use antenna::Antenna;
pub use domain::{Domain, Ends, Medium, TimeStep};
pub use step::{EnergyLedger, ResistivePort, RlPort, StepError, StepReport};

use crate::Axis;
use grid::{Extent, Grid};
use kernel::Fields;
use media::{Cells, Varied};
use step::Scheme;

/// Resource limits applied before allocating the grid or sampling media.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    cells: usize,
}

impl Limits {
    /// Cap the total number of cells. Zero refuses every grid.
    pub const fn new(cells: usize) -> Self {
        Self { cells }
    }

    /// The most cells in all. A solver holds one `f64` per component, of which it
    /// carries six in three dimensions and three in two, for each cell of a grid with
    /// two more cells along every axis. Unless one insulator fills a box without
    /// openings it holds up to three more for each electric component and one for each
    /// magnetic one, and two for each edge in an opening. It keeps the medium of
    /// every cell if they differ, and holds them all while it is set up.
    pub const fn cells(&self) -> usize {
        self.cells
    }
}

/// A checked grid and the requested stepping parameters.
///
/// The material and field components determine the stability limit and flux
/// resolution. [`Maxwell`] checks those when it prepares the solver.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Setup<const D: usize> {
    grid: Grid,
    step: TimeStep,
    max_induction: f64,
    limits: Limits,
}

impl<const D: usize> Setup<D> {
    /// Check the box, cell counts, storage bounds and positive induction
    /// bound in teslas without allocating. See [`Self::max_induction`].
    pub fn new(
        domain: Domain<D>,
        cells: [usize; D],
        step: TimeStep,
        max_induction: f64,
        limits: Limits,
    ) -> Result<Self, FieldError> {
        let grid = Grid::new(&domain, cells, limits.cells())?;
        Ok(Self {
            grid,
            step,
            max_induction: Self::bound(max_induction)?,
            limits,
        })
    }

    fn bound(value: f64) -> Result<f64, FieldError> {
        if value.is_finite() && value > 0.0 {
            Ok(value)
        } else {
            Err(FieldError::MaxInduction)
        }
    }

    /// Reuse the grid with a different time step request.
    #[must_use = "with_step returns a new setup and leaves the original unchanged"]
    pub const fn with_step(self, step: TimeStep) -> Self {
        Self { step, ..self }
    }

    /// Reuse the grid with a different positive induction bound in T.
    pub fn with_max_induction(self, max_induction: f64) -> Result<Self, FieldError> {
        Ok(Self {
            max_induction: Self::bound(max_induction)?,
            ..self
        })
    }

    /// The original lengths in metres and the boundaries on each axis.
    pub fn domain(&self) -> Domain<D> {
        Domain::new(
            std::array::from_fn(|a| self.grid.lengths[a]),
            std::array::from_fn(|a| self.grid.ends[a]),
        )
    }

    /// Number of cells on each axis, excluding padding.
    pub fn cells(&self) -> [usize; D] {
        std::array::from_fn(|a| self.grid.cells[a])
    }

    /// Requested time step. [`Maxwell::dt`] gives the resolved duration.
    pub const fn step(&self) -> TimeStep {
        self.step
    }

    /// The largest component of the magnetic induction to expect, in T.
    ///
    /// The solver holds the induction half a step ahead of the electric field, and
    /// that is what the bound applies to. [`Maxwell::induction`] shows the mean of
    /// half a step before and after, which can be less. So a step can be refused, the
    /// first one too, while all that it shows is within the bound.
    ///
    /// Enforced where a step starts and not where it ends: a step may leave a larger
    /// one, and the next is then refused. With `F` the flux of this induction through
    /// the largest face that can carry any, a step leaves at most `15 F` in any face,
    /// and fluxes add exactly up to `16 F`. So the net flux out of every cell is zero
    /// even then.
    ///
    /// It also sets the unit in which flux is counted, at most `2^-48 F`. That is one
    /// unit for all faces, so the flux through a small one is resolved less well, and
    /// an impulse below half a unit is lost. So is the initial potential along an edge
    /// if that comes to less.
    ///
    /// And it sets the electric field from which a step may start: its impulse `h dt E`
    /// along an edge of length `h` is at most `F`. That is a limit of its own: a
    /// standing wave can be above it while its induction keeps to the bound. A larger
    /// bound raises both.
    pub const fn max_induction(&self) -> f64 {
        self.max_induction
    }

    /// The resource limits used to admit this grid.
    pub const fn limits(&self) -> Limits {
        self.limits
    }
}

/// The fields at time zero.
///
/// Both functions receive a Cartesian [`Axis`] and a position in metres.
/// They are sampled at edge centres except on conducting walls, where
/// their values count as zero.
#[derive(Debug, Clone, Copy)]
pub struct Initial<E, A> {
    /// In V/m. The divergence of its displacement is charge, which stays where it is
    /// in an insulator, but for rounding.
    pub electric: E,
    /// The vector potential in T m, whose curl is the magnetic induction. It makes
    /// the net flux out of every cell zero from the start. The mean induction through
    /// a periodic box is constant and has no such potential.
    pub potential: A,
}

/// Why a solver, antenna or winding could not be set up.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub enum FieldError {
    /// A length that is not finite or not above zero.
    Length {
        /// Of that length.
        axis: Axis,
    },
    /// An axis without cells.
    Cells {
        /// Of that count.
        axis: Axis,
    },
    /// More cells than the caller allows, or than memory can address.
    Capacity {
        /// The limit that the caller gave.
        limit: usize,
    },
    /// A permittivity, permeability or conductivity that no [`Medium`] has.
    Medium,
    /// A time step that is not above zero and below the stability limit.
    TimeStep {
        /// In seconds.
        dt: f64,
        /// In seconds.
        limit: f64,
    },
    /// The bound on the magnetic induction is not finite or not above zero.
    MaxInduction,
    /// The scales are so extreme that the solver's coefficients or energies would
    /// leave the range in which `f64` keeps all its digits.
    Range,
    /// An initial electric field that is not finite or that no step could start from.
    Electric {
        /// Of that component.
        axis: Axis,
    },
    /// A vector potential whose integral along an edge, or four times that, is not
    /// finite, or whose curl comes out with a component above the declared bound.
    Potential {
        /// Of that component of the potential or of its curl.
        axis: Axis,
    },
    /// A vector potential so much larger than its curl that the rounding of `f64` could
    /// change the curl by more than a millionth of the declared bound, or leave a net
    /// flux. Without the gradient of a scalar in it, such as a constant, it has the same
    /// curl. Rounding to whole units of flux comes on top and is not refused, see
    /// [`Setup::max_induction`].
    Gradient {
        /// Of that component of the curl.
        axis: Axis,
    },
    /// The density of a current in an antenna is not finite.
    Current {
        /// Of that component.
        axis: Axis,
    },
    /// A winding needs a finite, strictly positive resistance.
    Resistance,
    /// A lumped inductor needs finite, strictly positive inductance.
    Inductance,
    /// The initial current through a lumped inductor is not finite.
    InitialCurrent,
    /// The signed turns do not balance at a vertex, after opening weights.
    OpenWinding {
        /// Vertex indices, with a zero third index in a plane.
        vertex: [usize; 3],
        /// Outgoing minus incoming turns in quarters.
        quarters: i32,
    },
    /// Not enough memory for the fields or winding.
    Memory(TryReserveError),
}

impl fmt::Display for FieldError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Length { axis } => {
                write!(
                    f,
                    "the length of axis {} must be finite and above zero",
                    axis.index()
                )
            }
            Self::Cells { axis } => write!(f, "axis {} has no cells", axis.index()),
            Self::Capacity { limit } => write!(
                f,
                "the grid has more cells than the limit of {limit} or than memory can address"
            ),
            Self::Medium => {
                f.write_str("a permittivity, permeability or conductivity is out of range")
            }
            Self::TimeStep { dt, limit } => {
                write!(f, "a time step of {dt} s is not between zero and {limit} s")
            }
            Self::MaxInduction => {
                f.write_str("the bound on the induction must be finite and above zero")
            }
            Self::Range => f.write_str("the scales of the problem leave the range of f64"),
            Self::Electric { axis } => write!(
                f,
                "the initial electric field along axis {} is not finite or too large",
                axis.index()
            ),
            Self::Potential { axis } => write!(
                f,
                "the vector potential or its curl along axis {} is not finite or too large",
                axis.index()
            ),
            Self::Current { axis } => {
                write!(
                    f,
                    "the current of an antenna along axis {} is not finite",
                    axis.index()
                )
            }
            Self::Gradient { axis } => write!(
                f,
                "rounding could hide the curl of the vector potential along axis {}",
                axis.index()
            ),
            Self::Resistance => f.write_str("resistance must be finite and above zero"),
            Self::Inductance => f.write_str("inductance must be finite and above zero"),
            Self::InitialCurrent => f.write_str("initial inductor current must be finite"),
            Self::OpenWinding { vertex, quarters } => write!(
                f,
                "the winding has a net {quarters} outgoing quarter-turns at {vertex:?}"
            ),
            Self::Memory(_) => f.write_str("not enough memory for the fields"),
        }
    }
}

impl std::error::Error for FieldError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Memory(error) => Some(error),
            _ => None,
        }
    }
}

/// Electric and magnetic fields that step in time.
///
/// Two solvers equal in setup, in the medium of every cell and in initial fields step
/// to the same bits on the same machine, if they are driven alike. Steps do not
/// allocate.
pub struct Maxwell<const D: usize> {
    setup: Setup<D>,
    scheme: Scheme,
    cells: Cells,
    /// None if one insulator fills a box without openings.
    media: Option<Varied>,
    fields: Fields,
    /// Of the fields at the current time.
    energy: f64,
    /// Whether another step may start from the fields.
    ready: Result<(), StepError>,
    steps: u64,
}

impl Maxwell<3> {
    /// All six components in three dimensions.
    ///
    /// `media` gives the medium of each cell from the position of its centre.
    ///
    /// # Errors
    ///
    /// Any [`FieldError`].
    pub fn new(
        setup: &Setup<3>,
        media: impl FnMut([f64; 3]) -> Medium,
        initial: Initial<impl FnMut(Axis, [f64; 3]) -> f64, impl FnMut(Axis, [f64; 3]) -> f64>,
    ) -> Result<Self, FieldError> {
        Self::with_components(setup, [true; 3], media, initial)
    }
}

impl Maxwell<2> {
    /// The electric field along z and the magnetic field in the plane.
    ///
    /// `media` gives the medium of each cell from the position of its centre. The axis
    /// given to both functions of `initial` is always [`Axis::Z`].
    ///
    /// # Errors
    ///
    /// Any [`FieldError`].
    pub fn tm(
        setup: &Setup<2>,
        media: impl FnMut([f64; 2]) -> Medium,
        initial: Initial<impl FnMut(Axis, [f64; 2]) -> f64, impl FnMut(Axis, [f64; 2]) -> f64>,
    ) -> Result<Self, FieldError> {
        Self::with_components(setup, [false, false, true], media, initial)
    }

    /// The electric field in the plane and the magnetic field along z.
    ///
    /// `media` gives the medium of each cell from the position of its centre. The axis
    /// given to both functions of `initial` is [`Axis::X`] or [`Axis::Y`].
    ///
    /// # Errors
    ///
    /// Any [`FieldError`].
    pub fn te(
        setup: &Setup<2>,
        media: impl FnMut([f64; 2]) -> Medium,
        initial: Initial<impl FnMut(Axis, [f64; 2]) -> f64, impl FnMut(Axis, [f64; 2]) -> f64>,
    ) -> Result<Self, FieldError> {
        Self::with_components(setup, [true, true, false], media, initial)
    }
}

impl<const D: usize> Maxwell<D> {
    /// Carries the `electric` components and the flux that they drive.
    fn with_components(
        setup: &Setup<D>,
        electric: [bool; 3],
        media: impl FnMut([f64; D]) -> Medium,
        mut initial: Initial<impl FnMut(Axis, [f64; D]) -> f64, impl FnMut(Axis, [f64; D]) -> f64>,
    ) -> Result<Self, FieldError> {
        let grid = setup.grid;
        let cells = Cells::sample(&grid, media)?;
        let mut solver = Self::at_rest(setup, electric, cells)?;
        let (scheme, fields) = (&solver.scheme, &mut solver.fields);
        // The edges hold the potential until its curl is taken.
        fields.sample(&grid, &mut initial.potential, |axis, potential| {
            let impulse = scheme.quantum.round_any(potential * grid.spacing[axis]);
            // A curl adds up four of them.
            (4.0 * impulse)
                .is_finite()
                .then_some(impulse)
                .ok_or(FieldError::Potential {
                    axis: Axis::ALL[axis],
                })
        })?;
        fields.set_flux(&grid, scheme)?;
        fields.sample(&grid, &mut initial.electric, |axis, electric| {
            let admitted = electric.abs() <= scheme.max_electric[axis];
            admitted.then_some(electric).ok_or(FieldError::Electric {
                axis: Axis::ALL[axis],
            })
        })?;
        fields.induce(&grid, scheme, solver.media.as_ref(), -0.5 * scheme.dt);
        solver.pass();
        Ok(solver)
    }

    /// Without any field.
    fn at_rest(setup: &Setup<D>, electric: [bool; 3], cells: Cells) -> Result<Self, FieldError> {
        let grid = setup.grid;
        let flux = beside::<D>(electric);
        let scheme = Scheme::new(&grid, setup, flux, &cells)?;
        let media = cells.prepare(&grid, electric, flux, scheme.dt);
        Ok(Self {
            setup: *setup,
            scheme,
            cells,
            media: media.map_err(FieldError::Memory)?,
            fields: Fields::zeros(&grid, electric, flux).map_err(FieldError::Memory)?,
            energy: 0.0,
            ready: Ok(()),
            steps: 0,
        })
    }

    /// Takes the flux from half a step before the electric field to half a step after
    /// it, which gives the energy.
    fn pass(&mut self) {
        let (media, scheme) = (self.media.as_ref(), &self.scheme);
        let electric = self
            .fields
            .measure_electric(&self.setup.grid, scheme, media);
        let flux = self
            .fields
            .induce(&self.setup.grid, scheme, media, scheme.dt);
        (self.energy, self.ready) = scheme.judge(&electric, &flux);
    }

    /// A copy that steps on its own.
    ///
    /// # Errors
    ///
    /// If there is not enough memory for the fields.
    pub fn try_clone(&self) -> Result<Self, TryReserveError> {
        Ok(Self {
            cells: self.cells.try_clone()?,
            media: self.media.as_ref().map(Varied::try_clone).transpose()?,
            fields: self.fields.try_clone()?,
            ..*self
        })
    }

    /// Prepares a current for [`drive`](Self::drive).
    ///
    /// `density` gives it in A/m² for an amplitude of one, and takes an [`Axis`] and a
    /// position as the functions of [`Initial`] do. A thin wire is a current in one row
    /// of edges, whose density is the current over the area between their neighbours.
    /// One below `1e-307` A/m² counts as zero. Charge collects where a current ends.
    ///
    /// # Errors
    ///
    /// [`FieldError::Current`] or [`FieldError::Memory`].
    pub fn antenna(
        &self,
        density: impl FnMut(Axis, [f64; D]) -> f64,
    ) -> Result<Antenna<D>, FieldError> {
        Antenna::new(&self.setup.grid, self.fields.carried_electric(), density)
    }

    /// As given at construction.
    pub fn setup(&self) -> &Setup<D> {
        &self.setup
    }

    /// The length of every step, in seconds.
    pub fn dt(&self) -> f64 {
        self.scheme.dt
    }

    /// Steps committed so far.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// In seconds from the start.
    pub fn time(&self) -> f64 {
        self.steps as f64 * self.scheme.dt
    }

    /// The energy of the scheme in J, for a slab one metre deep in two dimensions.
    ///
    /// It is `ε |E|² / 2 + B₋ · B₊ / (2 μ)` times the volume of a cell, summed over the
    /// cells, with the magnetic inductions half a step before and after the current
    /// time. Every edge and face counts for one cell. The permittivity of an edge is
    /// the mean over the four cells around it, as is the conductivity that makes heat,
    /// and `1 / μ` of a face is the mean over its two cells. An opening has nothing
    /// outside, which counts as zero in these means. The sum differs from the energy of
    /// the fields by an error of second order in `dt`, and an [`EnergyLedger`] accounts
    /// for all of its change but rounding.
    ///
    /// Its magnetic part can be negative. In exact arithmetic the sum is not, as `dt`
    /// is below the stability limit. Near that limit the two parts of a field that
    /// alternates from cell to cell almost cancel, and rounding can leave less than
    /// zero.
    pub fn energy(&self) -> f64 {
        self.energy
    }

    /// The electric field in V/m along the edge that starts at the lower corner of a
    /// cell. Zero in conducting walls and for a component that the solver does not
    /// carry. Returns `None` outside the grid. Edges in an opening at the end
    /// of an axis have the index of the cell after the last.
    ///
    /// ```compile_fail,E0308
    /// fn read(solver: &max::field::Maxwell<2>) {
    ///     let _ = solver.electric(3, [0, 0]);
    /// }
    /// ```
    pub fn electric(&self, axis: Axis, cell: [usize; D]) -> Option<f64> {
        let entry = self.entry(axis, Grid::edges, cell)?;
        self.fields.electric(axis.index(), entry)
    }

    /// The magnetic induction in T through the face on the lower side of a cell, at
    /// the same time as the electric field. As for [`electric`](Self::electric).
    pub fn induction(&self, axis: Axis, cell: [usize; D]) -> Option<f64> {
        let entry = self.entry(axis, Grid::faces, cell)?;
        let flux = self
            .fields
            .centred_flux(&self.setup.grid, &self.scheme, axis.index(), entry)?;
        Some(flux / self.setup.grid.area(axis.index()))
    }

    /// The largest magnitude of the net flux out of a cell, in Wb. Always zero; this
    /// adds up the stored fluxes to show it.
    pub fn max_net_flux(&self) -> f64 {
        self.fields.max_net_flux(&self.setup.grid, &self.scheme)
    }

    /// The entry of an index, if there is one in the extent of a component.
    fn entry(
        &self,
        axis: Axis,
        extent: impl Fn(&Grid, usize) -> Extent,
        index: [usize; D],
    ) -> Option<usize> {
        let index = from_fn(|b| index.get(b).copied().unwrap_or(0));
        let reaches = extent(&self.setup.grid, axis.index()).reaches(index);
        reaches.then(|| self.setup.grid.entry(index))
    }
}

/// The components of the flux that a solver with these `electric` ones carries.
///
/// Where nothing varies along z the six components split into two sets of three that
/// never meet. Each has the fluxes across the axes without its electric fields.
fn beside<const D: usize>(electric: [bool; 3]) -> [bool; 3] {
    electric.map(|carried| D == 3 || !carried)
}

/// The parameters and the clock, without the fields.
impl<const D: usize> fmt::Debug for Maxwell<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Maxwell")
            .field("setup", &self.setup)
            .field("dt", &self.scheme.dt)
            .field("steps", &self.steps)
            .field("energy", &self.energy)
            .finish_non_exhaustive()
    }
}

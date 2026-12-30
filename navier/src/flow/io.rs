//! Files of a [`Flow`]: snapshots for ParaView and exact checkpoints.
//!
//! A [`Series`] writes one `.vti` file per snapshot and a `.pvd` file that lists
//! them with their times. Open the latter in ParaView.
//!
//! [`Flow::save`] and [`Flow::load`] keep everything the next step depends on, so
//! a loaded flow steps to the same bits as the one that was saved. That holds for
//! the same build on the same kind of processor. Elsewhere the last bits of a step
//! may differ, because `rustfft` picks its instructions at run time; the loaded
//! state itself is the same everywhere.
//!
//! [`Flow::run_until`] adjusts its last step to land on its end, so stopping there
//! changes the steps of a run. To resume with the bits of a run that never
//! stopped, save between calls of [`Flow::step`] or in the `observe` of
//! [`Flow::run_until`].
//!
//! Every file is written under a temporary name in the target directory, synced,
//! and renamed over its target. If that fails, the old file is as it was. The new
//! file has default permissions, and a link at the path is replaced, not followed.
//! Only the empty list of a new [`Series`] is made in place, where nothing was.
//! A process that is killed, or that may not remove files, can leave its temporary
//! file, `~nav*.tmp`, which may be deleted once nothing writes to the directory.
//! Names that begin with `~nav` are kept for these files, and writing to one is
//! refused.
//!
//! ```
//! use navier::flow::{Domain, Flow, TimeStep, Viscosity, WallSpeed};
//! use navier::flow::io::{Limits, Series};
//!
//! # let name = |n| format!("navier-io-{}-{n}", std::process::id());
//! # let mut paths = (0..100).map(|n| std::env::temp_dir().join(name(n)));
//! # let directory = paths.find(|path| std::fs::create_dir(path).is_ok()).ok_or("no directory")?;
//! let domain = Domain::cavity([1.0, 1.0], WallSpeed::new(1.0)?)?;
//! let mut flow = Flow::at_rest(domain, [16, 16], Viscosity::new(0.01)?)?;
//! let size = TimeStep::Cfl(0.7);
//!
//! let mut series = Series::create(&directory, "cavity")?;
//! for tenth in 1..=3 {
//!     flow.advance_to(0.1 * f64::from(tenth), size)?;
//!     series.append(&flow, &[("pressure", &flow.pressure()?)])?;
//! }
//!
//! let checkpoint = directory.join("cavity.flow");
//! flow.save(&checkpoint)?;
//! let limits = Limits::for_flow(&flow, 1e-9)?;
//! let mut resumed = Flow::<2>::load(&checkpoint, limits)?;
//! // The same step from the same state gives the same report, energies included.
//! assert_eq!(resumed.step(size)?, flow.step(size)?);
//! # std::fs::remove_dir_all(&directory)?;
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # The checkpoint format
//!
//! Version 1 is a row of 8-byte little-endian words, integers and `f64` bits alike:
//!
//! - the bytes `89 4E 41 56 49 45 52 0A`, the version and the dimension `D`;
//! - `D` cell counts and `D` lengths;
//! - for each axis a tag followed by lower and upper velocities of `D` words each.
//!   `Ends::Periodic` uses 0 and `Ends::Walls` uses 1. `Ends::Mixed` uses 2
//!   for two no-slip walls, plus 1 for a free-slip lower wall and 2 for a
//!   free-slip upper wall. Unused velocities on periodic axes and free-slip
//!   walls must be positive zero;
//! - the viscosity, `D` components of the force, the time, the step number, and
//!   the largest magnitude of the potential whose gradient the last projection
//!   removed, which bounds the divergence left;
//! - the number of held faces, those of every drag added up;
//! - a field mask. Add 1 for the scalar, 2 for the body force and 4 for the scalar
//!   source. A source requires a scalar. No other bits are valid;
//! - the scalar diffusivity and the `D` components of buoyancy, then for each axis
//!   its lower and its upper side, two words each: 1 and
//!   the value if held, 2 and positive zero if insulated, 3 and the signed inward
//!   flux if prescribed. All zero without a scalar, and the sides of a periodic axis too;
//! - a CRC-64/XZ of all words so far;
//! - for each held face the number of its drag, from zero, its place among the faces
//!   below, from zero, its rate and its velocity, by rising number and place;
//! - the faces of each component in turn, last axis fastest, with those in the
//!   lower walls, which are zero, and without those in the upper walls;
//! - the scalar in each cell, last axis fastest, if there is one;
//! - the source, if present, in the same order as the scalar. A field of zeros
//!   still has its bit set and its samples stored;
//! - the body force, if present, in the same order as the velocity, with positive
//!   zero on every fixed wall-normal face;
//! - a CRC-64/XZ of all words but the first checksum. That one would hide the
//!   header: a CRC that runs on over its own value forgets what came before.

mod atomic;
mod checkpoint;
mod crc;
mod framing;
mod series;
mod vti;

pub use checkpoint::{Limits, LoadError};
pub use series::{Series, SeriesError};

#[cfg(doc)]
use super::Flow;

/// What a file is read or written through, in bytes. On a busy disk, files of
/// 50 MB took about twice as long through `1 << 16`.
const BUFFER: usize = 1 << 20;

/// Every index of a grid with these counts, the first axis fastest.
fn indices<const D: usize>(shape: [usize; D]) -> impl Iterator<Item = [usize; D]> {
    (0..shape.iter().product()).map(move |mut at: usize| shape.map(|n| (at % n, at /= n).0))
}

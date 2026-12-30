//! Files of a [`Maxwell`] solver: snapshots for ParaView and exact checkpoints.
//!
//! A [`Series`] writes one `.vti` file per snapshot and a `.pvd` file that lists them
//! with their times. Open the latter in ParaView.
//!
//! [`Maxwell::save`] and [`Maxwell::load`] keep everything that the next step depends
//! on, so a loaded solver steps to the same bits as the one that was saved.
//!
//! Every file is written under a temporary name in the target directory, synced, and
//! renamed over its target. If that fails, the old file is as it was. The new file has
//! default permissions, and a link at the path is replaced, not followed. Only the
//! empty list of a new [`Series`] is made in place, where nothing was. A process that is
//! killed, or that may not remove files, can leave its temporary file,
//! `~max*.tmp`, which may be deleted once nothing writes to the directory. Names that
//! begin with `~max` are kept for these files, and writing to one is refused.
//!
//! ```
//! use max::field::{Domain, Initial, Limits, Maxwell, Medium, Setup, TimeStep};
//! use max::field::io::Series;
//!
//! # let name = |n| format!("max-io-{}-{n}", std::process::id());
//! # let mut paths = (0..100).map(|n| std::env::temp_dir().join(name(n)));
//! # let directory = paths.find(|path| std::fs::create_dir(path).is_ok()).ok_or("no directory")?;
//! let setup = Setup::new(
//!     Domain::cavity([1.0, 1.0]), [16, 16], TimeStep::Cfl(0.9), 1e-8, Limits::new(1000),
//! )?;
//! let bump = Initial {
//!     electric: |_, [x, y]: [f64; 2]| x * (1.0 - x) * y * (1.0 - y),
//!     potential: |_, _| 0.0,
//! };
//! let mut solver = Maxwell::tm(&setup, |_| Medium::VACUUM, bump)?;
//!
//! let mut series = Series::create(&directory, "cavity")?;
//! series.append(&solver)?;
//! for _ in 0..10 {
//!     solver.step()?;
//! }
//! series.append(&solver)?;
//!
//! let checkpoint = directory.join("cavity.field");
//! solver.save(&checkpoint)?;
//! let mut resumed = Maxwell::<2>::load(&checkpoint, Limits::new(1000))?;
//! // The same step from the same state gives the same report, energies included.
//! assert_eq!(resumed.step()?, solver.step()?);
//! # std::fs::remove_dir_all(&directory)?;
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # The checkpoint format
//!
//! A row of 8-byte little-endian words, integers and `f64` bits alike:
//!
//! - the bytes `89 4D 41 58 57 45 4C 0A`, the number 1 for this format, and the
//!   dimension `D`;
//! - the electric components that the solver carries, the sum of 1 for x, 2 for y and
//!   4 for z: 4 or 3 in two dimensions, 7 in three;
//! - `D` cell counts, `D` lengths, and the ends of each axis: 0 if periodic, 1 if
//!   conducting, 2 if open;
//! - 0 for [`TimeStep::Fixed`] or 1 for [`TimeStep::Cfl`], and its number;
//! - the bound on the induction, the number of steps so far, and the number of media
//!   that follow, 1 or that of the cells;
//! - a checksum;
//! - for one medium, or that of each cell in turn, the permittivity, the permeability
//!   and the conductivity, which is 0 or at least `1e-307`;
//! - a checksum;
//! - each component of the electric field in V/m at the time of the last step, then
//!   each of the flux in Wb half a step later, without what lies in conducting walls,
//!   and with both ends of an open axis;
//! - a checksum.
//!
//! The last axis is the fastest. Each checksum is the CRC-64/XZ of all words before it
//! but other checksums. Those would hide what is before them: a CRC that runs on over
//! its own value forgets what came first.

mod atomic;
mod buffer;
mod checkpoint;
mod crc;
mod series;
mod vti;

pub use checkpoint::LoadError;
pub use series::{Series, SeriesError};

#[cfg(doc)]
use super::{Maxwell, TimeStep};

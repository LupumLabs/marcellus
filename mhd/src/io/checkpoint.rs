//! Model-bound trajectory checkpoints. Version 1 uses little-endian
//! integers and raw IEEE binary64 words, including signed zeros.
//!
//! A frame starts with `MHDSTATE`, a u32 version, a u32 solver tag, a u64
//! site count, the 32-byte compiled model fingerprint, the time in seconds
//! and a u64 installed step count. The payload is followed by SHA-256 of
//! the header and payload and immediate EOF. This detects accidental damage.
//! It does not establish the producer's identity or trajectory history.
//!
//! Tag 1 stores the three native velocity blocks followed by kinematic
//! pressure, one word per cell per block. Tag 2 stores Hall-CT face flux
//! in x-fastest site order with an xyz triple per site. Tag 3 stores coupled
//! velocity triples, flux triples, then cell pressure in the same site order.
//! All readers recompute divergence and return fresh states. Hall branch
//! certification requires a new step. An origin-anchored integer midpoint
//! chain cannot resume at a nonzero step because the run identity changes.
//! The caller supplies the original model, numerical limits and subsequent
//! forcing. Reproduce a run with the same solver build and floating-point
//! environment. Work budgets and cached electric loads are external to the frame.
//!
//! ```
//! use mhd::{
//!     case::{Case, grid},
//!     io::checkpoint::{Frame, Limits, read_periodic},
//! };
//!
//! let case = Case::uniform(grid([3; 3], [3.0; 3])?, 2.0, 0.125, 1.0, [0.0, 1.0, 0.0])?;
//! let mut state = case.uniform_state([1.0, 0.0, 0.0], 0.0)?;
//! state.advance(0.01, case.limits(), &mut case.budget()?)?;
//! let mut data = Vec::new();
//! Frame::periodic(&state).write_to(&mut data)?;
//! let limits = Limits::new(27, 1024);
//! let mut resumed = read_periodic(&data[..], case.model(), limits, 1e-10)?;
//! let next = resumed.advance(0.01, case.limits(), &mut case.budget()?)?;
//! assert_eq!(next.step(), 2);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use std::{
    io::{self, Read, Write},
    path::Path,
    sync::Arc,
};

use super::IoError;
use crate::{
    Error, MhdState, OwnedMhdState, PeriodicMhd3,
    binary64::{ExactWordSum, units},
    hall_ct::{
        HallCtError, HallCtModel, HallCtState,
        coupled::{CoupledContinuation, CoupledHallError, CoupledHallModel, CoupledHallState},
    },
    sha256::Sha256,
};

mod framing;
#[cfg(test)]
mod tests;

const MAGIC: &[u8; 8] = b"MHDSTATE";
const VERSION: u32 = 1;
const HEADER: usize = 72;
const BLOCK: usize = 1024;

/// Independent admission ceilings for an untrusted checkpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Limits {
    /// Maximum grid sites.
    pub sites: usize,
    /// Maximum total encoded length including header and checksum.
    pub bytes: u64,
}

impl Limits {
    /// Cap grid sites and encoded bytes independently. Zero refuses all frames.
    pub const fn new(sites: usize, bytes: u64) -> Self {
        Self { sites, bytes }
    }
}

/// Absolute ceilings for a coupled state. Each must be finite and nonnegative.
#[derive(Clone, Copy, Debug, PartialEq)]
#[non_exhaustive]
pub struct CoupledBounds {
    /// Maximum absolute net volume flow per cell, in m³/s.
    pub velocity_divergence: f64,
    /// Maximum absolute net magnetic flux per cell, in Wb.
    pub magnetic_divergence: f64,
    /// Maximum absolute mean of the published cell pressures, in Pa.
    pub mean_pressure: f64,
}

impl CoupledBounds {
    /// Set ceilings for net flow (m³/s), net flux (Wb) and mean pressure (Pa).
    pub fn new(
        velocity_divergence: f64,
        magnetic_divergence: f64,
        mean_pressure: f64,
    ) -> Result<Self, LoadError> {
        let bounds = Self {
            velocity_divergence,
            magnetic_divergence,
            mean_pressure,
        };
        bounds.validate()?;
        Ok(bounds)
    }

    fn validate(self) -> Result<(), LoadError> {
        for limit in [
            self.velocity_divergence,
            self.magnetic_divergence,
            self.mean_pressure,
        ] {
            if !framing::within(0, limit.to_bits()) {
                return Err(LoadError::Limit);
            }
        }
        Ok(())
    }
}

/// A failed load never publishes a partial state.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum LoadError {
    /// Read failure, including premature EOF.
    #[error("checkpoint read failed: {0}")]
    Read(#[from] io::Error),
    /// Missing checkpoint signature.
    #[error("invalid checkpoint signature")]
    Magic,
    /// Unsupported encoding version.
    #[error("unsupported checkpoint version {0}")]
    Version(u32),
    /// A different solver or unknown payload.
    #[error("unexpected checkpoint solver tag {0}")]
    Solver(u32),
    /// Count or fingerprint differs from the supplied compiled model.
    #[error("checkpoint does not match the model")]
    Model,
    /// The expected or declared frame exceeds the requested limits.
    #[error("checkpoint exceeds admission limits")]
    Capacity,
    /// Failed to reserve field storage.
    #[error("checkpoint field allocation failed")]
    Allocation,
    /// Nonfinite clock or field value.
    #[error("nonfinite checkpoint word at byte {0}")]
    NonFinite(u64),
    /// Invalid periodic pressure reference.
    #[error("kinematic pressure must be zero at cell zero")]
    Gauge,
    /// Absolute mean of the stored pressures exceeds the requested gauge tolerance.
    #[error("checkpoint mean pressure exceeds its absolute limit")]
    MeanPressure,
    /// A numerical ceiling is negative or nonfinite.
    #[error("expected finite nonnegative checkpoint limits")]
    Limit,
    /// Checksum does not match header and payload.
    #[error("checkpoint checksum mismatch")]
    Checksum,
    /// Bytes after the checksum.
    #[error("trailing checkpoint data")]
    Trailing,
    /// Native Stokes-MHD admission failed.
    #[error(transparent)]
    Periodic(#[from] Error),
    /// Native Hall-CT admission failed.
    #[error(transparent)]
    Hall(#[from] HallCtError),
    /// Native coupled Hall admission failed.
    #[error(transparent)]
    Coupled(#[from] CoupledHallError),
}

#[derive(Clone, Copy, Debug)]
#[repr(u32)]
enum Solver {
    Periodic = 1,
    Hall = 2,
    Coupled = 3,
}

impl Solver {
    const fn stride(self) -> u64 {
        match self {
            Self::Periodic => 32,
            Self::Hall => 24,
            Self::Coupled => 56,
        }
    }
}

/// A borrowed state view. Capturing or streaming it makes no field copies.
#[derive(Debug)]
pub struct Frame<'a> {
    solver: Solver,
    sites: usize,
    model: [u8; 32],
    time: f64,
    step: u64,
    fields: [&'a [f64]; 3],
}

impl<'a> Frame<'a> {
    /// Capture the current periodic trajectory.
    pub fn periodic(state: &'a MhdState<'_>) -> Self {
        Self {
            solver: Solver::Periodic,
            sites: state.model().grid().cells(),
            model: state.model().fingerprint(),
            time: state.time(),
            step: state.step(),
            fields: [state.velocity(), state.pressure(), &[]],
        }
    }

    /// The owned and borrowed trajectories share one on-disk representation.
    pub fn owned(state: &'a OwnedMhdState) -> Self {
        Self {
            solver: Solver::Periodic,
            sites: state.model().grid().cells(),
            model: state.model().fingerprint(),
            time: state.time(),
            step: state.step(),
            fields: [state.velocity(), state.pressure(), &[]],
        }
    }

    /// Capture the installed Hall-CT flux without step provenance.
    pub fn hall(state: &'a HallCtState) -> Self {
        Self {
            solver: Solver::Hall,
            sites: state.model().site_count(),
            model: state.model().fingerprint(),
            time: state.time(),
            step: state.step(),
            fields: [state.flux().as_flattened(), &[], &[]],
        }
    }

    /// Capture the coupled velocity, flux and rounded cell pressure.
    pub fn coupled(state: &'a CoupledHallState) -> Self {
        Self {
            solver: Solver::Coupled,
            sites: state.model().site_count(),
            model: state.model().fingerprint(),
            time: state.time(),
            step: state.step(),
            fields: [
                state.velocity().as_flattened(),
                state.flux().as_flattened(),
                state.pressure(),
            ],
        }
    }

    /// Write and flush one frame. An error may leave any prefix in the sink.
    pub fn write_to(&self, mut out: impl Write) -> io::Result<()> {
        let mut header = [0u8; HEADER];
        header[..8].copy_from_slice(MAGIC);
        header[8..12].copy_from_slice(&VERSION.to_le_bytes());
        header[12..16].copy_from_slice(&(self.solver as u32).to_le_bytes());
        header[16..24].copy_from_slice(&(self.sites as u64).to_le_bytes());
        header[24..56].copy_from_slice(&self.model);
        header[56..64].copy_from_slice(&self.time.to_le_bytes());
        header[64..].copy_from_slice(&self.step.to_le_bytes());
        let mut checksum = Sha256::new();
        out.write_all(&header)?;
        checksum.update(&header);
        let mut block = [0u8; BLOCK * 8];
        for field in self.fields {
            for values in field.chunks(BLOCK) {
                let bytes = &mut block[..8 * values.len()];
                for (slot, x) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(values) {
                    *slot = x.to_le_bytes();
                }
                out.write_all(bytes)?;
                checksum.update(bytes);
            }
        }
        out.write_all(&checksum.finalize())?;
        out.flush()
    }

    /// Stream the frame using the [atomic publication rules](crate::io).
    pub fn save(&self, path: &Path) -> Result<(), IoError> {
        super::publish(
            path,
            |file| self.write_to(file),
            |src, dst| std::fs::rename(src, dst),
        )
    }
}

struct Input<R> {
    source: R,
    checksum: Sha256,
    offset: u64,
    time: f64,
    step: u64,
}

impl<R: Read> Input<R> {
    fn open(
        mut source: R,
        solver: Solver,
        sites: usize,
        model: [u8; 32],
        limits: Limits,
    ) -> Result<Self, LoadError> {
        // The caller's compiled model fixes the frame size before the first read.
        if !framing::fits(
            sites as u64,
            solver.stride(),
            limits.sites as u64,
            limits.bytes,
        ) {
            return Err(LoadError::Capacity);
        }
        let mut header = [0u8; HEADER];
        source.read_exact(&mut header)?;
        if &header[..8] != MAGIC {
            return Err(LoadError::Magic);
        }
        let version = u32::from_le_bytes(header[8..12].try_into().unwrap());
        if version != VERSION {
            return Err(LoadError::Version(version));
        }
        let tag = u32::from_le_bytes(header[12..16].try_into().unwrap());
        if tag != solver as u32 {
            return Err(LoadError::Solver(tag));
        }
        let count = u64::from_le_bytes(header[16..24].try_into().unwrap());
        if !framing::fits(count, solver.stride(), limits.sites as u64, limits.bytes) {
            return Err(LoadError::Capacity);
        }
        if count != sites as u64 || header[24..56] != model {
            return Err(LoadError::Model);
        }
        let time = u64::from_le_bytes(header[56..64].try_into().unwrap());
        if !framing::finite(time) {
            return Err(LoadError::NonFinite(56));
        }
        let mut checksum = Sha256::new();
        checksum.update(&header);
        Ok(Self {
            source,
            checksum,
            offset: HEADER as u64,
            time: f64::from_bits(time),
            step: u64::from_le_bytes(header[64..].try_into().unwrap()),
        })
    }

    fn field<const N: usize>(&mut self, count: usize) -> Result<Vec<[f64; N]>, LoadError> {
        let mut field = Vec::new();
        field
            .try_reserve_exact(count)
            .map_err(|_| LoadError::Allocation)?;
        field.resize(count, [0.0; N]);
        let mut block = [0u8; BLOCK * 8];
        for values in field.as_flattened_mut().chunks_mut(BLOCK) {
            let bytes = &mut block[..8 * values.len()];
            self.source.read_exact(bytes)?;
            self.checksum.update(bytes);
            for (x, slot) in values.iter_mut().zip(bytes.as_chunks::<8>().0) {
                let raw = u64::from_le_bytes(*slot);
                if !framing::finite(raw) {
                    return Err(LoadError::NonFinite(self.offset));
                }
                *x = f64::from_bits(raw);
                self.offset += 8;
            }
        }
        Ok(field)
    }

    fn finish(mut self) -> Result<(f64, u64), LoadError> {
        let mut trailer = [0; 32];
        self.source.read_exact(&mut trailer)?;
        if self.checksum.finalize() != trailer {
            return Err(LoadError::Checksum);
        }
        let mut extra = [0];
        loop {
            match self.source.read(&mut extra) {
                Ok(0) => return Ok((self.time, self.step)),
                Ok(_) => return Err(LoadError::Trailing),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e.into()),
            }
        }
    }
}

/// Restore a periodic state from one complete frame, with divergence in 1/s.
pub fn read_periodic(
    source: impl Read,
    model: &PeriodicMhd3,
    limits: Limits,
    divergence: f64,
) -> Result<MhdState<'_>, LoadError> {
    if !framing::within(0, divergence.to_bits()) {
        return Err(LoadError::Limit);
    }
    let grid = model.grid();
    let mut input = Input::open(
        source,
        Solver::Periodic,
        grid.cells(),
        model.fingerprint(),
        limits,
    )?;
    let velocity = input.field::<1>(grid.face_count())?.into_flattened();
    let pressure = input.field::<1>(grid.cells())?.into_flattened();
    if !framing::gauge(pressure[0].to_bits()) {
        return Err(LoadError::Gauge);
    }
    let (time, step) = input.finish()?;
    Ok(model.admit_at(velocity, pressure, time, step, divergence)?)
}

/// Load the same representation into a state sharing the supplied model.
///
/// Native Stokes admission exposes borrowed fields. Copying them into owned
/// storage temporarily holds two field sets (64 bytes per cell in total).
/// Use [`read_periodic`] to keep the validated buffers in the native state.
pub fn read_owned(
    source: impl Read,
    model: Arc<PeriodicMhd3>,
    limits: Limits,
    divergence: f64,
) -> Result<OwnedMhdState, LoadError> {
    let state = read_periodic(source, &model, limits, divergence)?;
    Ok(OwnedMhdState::from_admitted(&model, state)?)
}

/// Restore the Hall-CT endpoint with a magnetic flux divergence limit in Wb.
/// The new trajectory has no previous endpoint or cached midpoint.
pub fn read_hall(
    source: impl Read,
    model: Arc<HallCtModel>,
    limits: Limits,
    divergence: f64,
) -> Result<HallCtState, LoadError> {
    if !framing::within(0, divergence.to_bits()) {
        return Err(LoadError::Limit);
    }
    let sites = model.site_count();
    let mut input = Input::open(source, Solver::Hall, sites, model.fingerprint(), limits)?;
    let flux = input.field::<3>(sites)?;
    let (time, step) = input.finish()?;
    Ok(HallCtState::admit_at(model, flux, time, step, divergence)?)
}

/// Restore one coupled endpoint. The solver rounds each cell after enforcing
/// its gauge. Check the exact mean of those words without shifting the field.
pub fn read_coupled(
    source: impl Read,
    model: Arc<CoupledHallModel>,
    limits: Limits,
    bounds: CoupledBounds,
) -> Result<CoupledHallState, LoadError> {
    bounds.validate()?;
    let sites = model.site_count();
    let mut input = Input::open(source, Solver::Coupled, sites, model.fingerprint(), limits)?;
    let velocity = input.field::<3>(sites)?;
    let flux = input.field::<3>(sites)?;
    let pressure = input.field::<1>(sites)?.into_flattened();
    let (time, step) = input.finish()?;

    let mut sum = ExactWordSum::new();
    for &p in &pressure {
        sum.add(p);
    }
    if sum.into_bigint().magnitude() > &(units(bounds.mean_pressure).magnitude() * sites) {
        return Err(LoadError::MeanPressure);
    }
    Ok(CoupledHallState::admit_at(
        model,
        velocity,
        flux,
        time,
        bounds.velocity_divergence,
        bounds.magnetic_divergence,
        Some(CoupledContinuation { step, pressure }),
    )?)
}

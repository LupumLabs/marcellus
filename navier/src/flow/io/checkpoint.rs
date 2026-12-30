//! Version 1 of the format that the docs of [`super`] describe.

use std::{
    fs::File,
    io::{self, BufReader, ErrorKind, Read, Seek, Write},
    path::Path,
};

use navier_core::staggered::{Scalar, divergence, kinetic_energy};

use super::{
    BUFFER, atomic,
    crc::Crc64,
    framing::{self, BODY, Frame, MAGIC, PrefixError, Refused, SCALAR, SOURCE, VERSION},
    indices,
};
use crate::flow::{
    Boundary, Cells, Checked, Domain, Ends, Equations, Faces, Flow, FlowError, Layout, ONE_LAYOUT,
    Side, Velocity, Viscosity, Wall, Workspace,
    body_force::BodyForce,
    drag::{Drag, DragFace},
    largest,
    scalar::Carried,
};

#[cfg(test)]
mod tests;

/// How many units of rounding the divergence of a loaded velocity may reach.
///
/// The worst found are gradients of the longest wave along a periodic axis, 25 units
/// if it has 786,433 cells, a prime. The rest is margin.
const ROUNDINGS: f64 = 256.0;

/// What a caller takes from a file, which declares all of these itself.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Limits {
    /// The most cells. They set the memory that a flow needs without its drags.
    pub cells: usize,
    /// The most faces that all drags together hold, which set the memory for those.
    /// Zero accepts only a flow without any.
    pub held: usize,
    /// The most divergence of the velocity, in 1/s. [`Flow::max_divergence`] gives
    /// that of a flow at hand: some rounding errors of its speed over the spacing,
    /// or of the gradient that its last projection removed, if that was faster.
    ///
    /// A finite limit rejects any nonfinite cell divergence. With
    /// `f64::INFINITY` the file is trusted to declare that gradient.
    pub divergence: f64,
}

impl Limits {
    /// Take both storage caps from a trusted flow. The caller still sets the
    /// divergence limit in 1/s. Matching counts do not imply matching grids.
    pub fn for_flow<const D: usize>(flow: &Flow<D>, divergence: f64) -> Result<Self, LoadError> {
        Self {
            cells: flow.cell_count(),
            held: flow.held_face_count(),
            divergence,
        }
        .checked()
    }

    fn checked(self) -> Result<Self, LoadError> {
        if self.divergence.is_nan() || self.divergence < 0.0 {
            Err(LoadError::Limit(self.divergence))
        } else {
            Ok(self)
        }
    }
}

/// Why a checkpoint was refused.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum LoadError {
    #[error("the most divergence to accept must be zero or more, not {0}")]
    Limit(f64),
    #[error("cannot read the checkpoint")]
    Read(#[source] io::Error),
    #[error("the checkpoint ends too early")]
    Truncated,
    #[error("this is not a checkpoint of a flow")]
    Magic,
    #[error("the checkpoint has format version {0}; this build reads version {VERSION}")]
    Version(u64),
    #[error("the checkpoint holds a flow in {found} dimensions, not {expected}")]
    Dimension { expected: usize, found: u64 },
    #[error("the header does not match its checksum")]
    HeaderChecksum,
    /// Counts that overflow stop at `u128::MAX`.
    #[error("the checkpoint declares {cells} cells, more than {max_cells}")]
    Cells { cells: u128, max_cells: usize },
    #[error("the drags of the checkpoint hold {held} faces, more than {max_held}")]
    Held { held: u64, max_held: usize },
    #[error("the checkpoint has {found} bytes where its header needs {expected}")]
    Length { expected: u128, found: u64 },
    #[error("invalid wall kind or unused velocity on axis {axis}")]
    Ends { axis: usize },
    #[error("invalid checkpoint field flags {0:#x}")]
    Fields(u64),
    #[error("the header has words for a scalar that none has")]
    Scalar,
    #[error("invalid scalar side on axis {axis}")]
    Side { axis: usize },
    #[error("no flow has the time {time} s after {steps} steps")]
    Clock { time: f64, steps: u64 },
    #[error("the removed potential must be finite and not negative, not {0}")]
    Potential(f64),
    #[error("cannot rebuild the flow")]
    Flow(#[from] FlowError),
    #[error("a face of drag {found} comes where one of drag {expected} must")]
    Drag { expected: u64, found: u64 },
    #[error("the fields do not match their checksum")]
    Checksum,
    #[error("the velocity along axis {axis} is not finite at some face")]
    Nonfinite { axis: usize },
    #[error("fluid passes through a wall of axis {axis}")]
    Leak { axis: usize },
    #[error("a fixed wall-normal face of the body force on axis {axis} is not positive zero")]
    BodyWall { axis: usize },
    /// The bound is [`Limits::divergence`], or what rounding can leave if that is
    /// less. The latter grows with the potential that the file declares.
    #[error("a divergence of {largest:e} per second exceeds {bound:e}")]
    Divergence { largest: f64, bound: f64 },
}

impl From<io::Error> for LoadError {
    fn from(error: io::Error) -> Self {
        if error.kind() == ErrorKind::UnexpectedEof {
            Self::Truncated
        } else {
            Self::Read(error)
        }
    }
}

impl<const D: usize> Flow<D> {
    /// Writes the parameters and the state, exactly, to a file that
    /// [`Flow::load`] reads. Replaces the file at `path` as a whole or not at all.
    ///
    /// Saves the sampled body force and scalar source, including zero fields.
    /// Changing either after restart still requires a call to its setter.
    pub fn save(&self, path: impl AsRef<Path>) -> io::Result<()> {
        atomic::replace(path.as_ref(), |out| write(self, out))
    }

    /// Restores a flow that [`Flow::save`] wrote, to the bit.
    ///
    /// Refuses a file with more cells, or more faces in its drags, than the `limits` allow,
    /// or with another length than its header needs, before it reserves memory for any field. The
    /// checksums find damage. Against a faulty writer, every rule of [`Flow::new`]
    /// applies again, and the divergence must be within what rounding leaves
    /// after a projection. That depends on the potential which the projection
    /// removed, and the file declares it. So against a file that lies, only
    /// [`Limits::divergence`] holds. The velocity is never projected anew.
    pub fn load(path: impl AsRef<Path>, limits: Limits) -> Result<Self, LoadError> {
        Self::load_from(&mut File::open(path)?, limits)
    }

    /// As [`Flow::load`], from an open file that is read from its start. After
    /// [`LoadError::Dimension`] the same file can be tried in the other dimension, while
    /// at its path another may have taken its place.
    pub fn load_from(file: &mut File, limits: Limits) -> Result<Self, LoadError> {
        file.rewind()?;
        let length = file.metadata()?.len();
        read(BufReader::with_capacity(BUFFER, file), length, limits)
    }
}

fn write<const D: usize>(flow: &Flow<D>, out: impl Write) -> io::Result<()> {
    let mut out = Writer {
        out,
        crc: Crc64::EMPTY,
    };
    out.integers([MAGIC, VERSION, D as u64])?;
    out.integers(flow.velocity.layout().cells().map(|n| n as u64))?;
    out.numbers(flow.domain.lengths())?;
    for ends in flow.domain.ends() {
        let (kind, lower, upper) = match ends {
            Ends::Periodic => (0, [0.0; D], [0.0; D]),
            Ends::Walls { lower, upper } => (1, lower, upper),
            Ends::Mixed { lower, upper } => {
                let encode = |wall| match wall {
                    Boundary::NoSlip(velocity) => (0, velocity),
                    Boundary::FreeSlip => (1, [0.0; D]),
                };
                let (lo, lower) = encode(lower);
                let (hi, upper) = encode(upper);
                (2 + lo + 2 * hi, lower, upper)
            }
        };
        out.integers([kind])?;
        out.numbers(lower)?;
        out.numbers(upper)?;
    }
    out.numbers([flow.viscosity().get()])?;
    out.numbers(flow.force())?;
    out.numbers([flow.time])?;
    out.integers([flow.steps])?;
    out.numbers([flow.potential])?;
    out.integers([flow.held_face_count() as u64])?;
    let carried = flow.carried.as_ref();
    let mut fields = if carried.is_some() { SCALAR } else { 0 };
    if flow.body_force().is_some() {
        fields |= BODY;
    }
    if flow.scalar_source().is_some() {
        fields |= SOURCE;
    }
    out.integers([fields])?;
    out.numbers([flow.diffusivity().unwrap_or(0.0)])?;
    out.numbers(flow.buoyancy().unwrap_or([0.0; D]))?;
    for axis in 0..D {
        for wall in [Wall::Lower, Wall::Upper] {
            let side = carried.and_then(|carried| carried.side(axis, wall));
            let (kind, value) = match side {
                None => (0, 0.0),
                Some(Side::Held(value)) => (1, value),
                Some(Side::Insulated) => (2, 0.0),
                Some(Side::Flux(flux)) => (3, flux),
            };
            out.integers([kind])?;
            out.numbers([value])?;
        }
    }
    out.seal()?;
    let shape = flow.velocity.layout().cells();
    for (number, drag) in flow.drags().iter().enumerate() {
        for face in drag.faces() {
            out.integers([number, place(shape, face.axis, face.index)].map(|n| n as u64))?;
            out.numbers([face.rate, face.velocity])?;
        }
    }
    out.faces(flow.velocity.faces())?;
    if let Some(cells) = flow.scalar() {
        out.cells(cells)?;
    }
    if let Some(source) = flow.scalar_source() {
        out.cells(source)?;
    }
    if let Some(body) = flow.body_force() {
        out.faces(body)?;
    }
    out.seal()
}

/// Reads a checkpoint from a `source` of `length` bytes.
fn read<const D: usize>(
    source: impl Read,
    length: u64,
    limits: Limits,
) -> Result<Flow<D>, LoadError> {
    let limits = limits.checked()?;
    let mut source = Reader {
        source,
        crc: Crc64::EMPTY,
    };
    let header = Header::read(&mut source)?;
    let (cells, held) = header.admit(length, limits)?;
    let domain = header.domain()?;
    let layout = domain.layout(cells)?;
    let viscosity = Viscosity::new(header.viscosity)?;
    // Validate remaining header-only parameters before allocating any grid buffers.
    header.check_parameters()?;

    let (mut work, poisson) = Workspace::new(&layout)?;
    let held = source.held(held)?;
    let faces = source.faces(&layout)?;
    let scalar = match header.scalar {
        Some(scalar) => {
            let cells = source.cells(&layout)?;
            let rates = scalar.source.then(|| source.cells(&layout)).transpose()?;
            Some((scalar, cells, rates))
        }
        None => None,
    };
    let body = header.body.then(|| source.faces(&layout)).transpose()?;
    if !source.sealed()? {
        return Err(LoadError::Checksum);
    }
    let velocity = closed(faces)?;
    let drags = drags(&layout, held)?;
    let energy = kinetic_energy(&velocity);
    if !energy.is_finite() {
        return Err(FlowError::Energy.into());
    }
    divergence(&velocity, &mut *work.pressure).expect(ONE_LAYOUT);
    let largest = largest(&work.pressure);
    let bound = rounding(&velocity, header.potential).min(limits.divergence);
    if largest > bound {
        return Err(LoadError::Divergence { largest, bound });
    }
    let flow = Flow {
        domain,
        equations: Checked::new(Equations {
            viscosity,
            force: [0.0; D],
            drive: [0.0; D],
            body: None,
            drags: Vec::new(),
            most_held: usize::MAX,
            drag_rate: super::super::step::Scaled::ZERO,
            poisson,
        }),
        velocity: Checked::new(velocity),
        carried: None,
        energy,
        potential: header.potential,
        time: header.time,
        steps: header.steps,
        work,
    };
    let mut flow = flow.with_force(header.force)?.with_drags(drags)?;
    if let Some(field) = body {
        if let Some(axis) = (0..D).find(|&axis| leaks(&field, axis)) {
            return Err(LoadError::BodyWall { axis });
        }
        flow.equations.body = Some(BodyForce::restore(field, flow.drags())?);
    }
    if let Some((header, cells, rates)) = scalar {
        let mut carried = header.carried(cells)?;
        if let Some(rates) = rates {
            carried.restore_source(rates)?;
        }
        flow = flow
            .with_carried(Some(carried))
            .with_buoyancy(header.buoyancy)?;
    }
    Ok(flow)
}

/// What a header declares. Only the clock and the potential are checked.
struct Header<const D: usize> {
    cells: [u64; D],
    lengths: [f64; D],
    /// The kind, then the velocities of the lower and the upper wall.
    ends: [([u64; 1], [[f64; D]; 2]); D],
    viscosity: f64,
    force: [f64; D],
    time: f64,
    steps: u64,
    potential: f64,
    /// The faces of all drags.
    held: u64,
    body: bool,
    scalar: Option<ScalarHeader<D>>,
}

/// What a header declares of a scalar.
#[derive(Clone, Copy)]
struct ScalarHeader<const D: usize> {
    source: bool,
    diffusivity: f64,
    buoyancy: [f64; D],
    /// `None` on a periodic axis.
    sides: [Option<[Side; 2]>; D],
}

impl<const D: usize> Header<D> {
    fn read(source: &mut Reader<impl Read>) -> Result<Self, LoadError> {
        let [magic, version, dimension] = source.integers()?;
        framing::prefix(magic, version, dimension, D as u64).map_err(|why| match why {
            PrefixError::Magic => LoadError::Magic,
            PrefixError::Version => LoadError::Version(version),
            PrefixError::Dimension => LoadError::Dimension {
                expected: D,
                found: dimension,
            },
        })?;
        let cells = source.integers()?;
        let lengths = source.numbers()?;
        let mut ends = [([0], [[0.0; D]; 2]); D];
        for (kind, walls) in &mut ends {
            *kind = source.integers()?;
            *walls = [source.numbers()?, source.numbers()?];
        }
        let [viscosity] = source.numbers()?;
        let force = source.numbers()?;
        let [time] = source.numbers()?;
        let [steps] = source.integers()?;
        let [potential] = source.numbers()?;
        let [held] = source.integers()?;
        let [fields] = source.integers()?;
        let [diffusivity] = source.numbers()?;
        let buoyancy = source.numbers()?;
        let mut sides = [[[0; 2]; 2]; D];
        for side in sides.as_flattened_mut() {
            *side = source.integers()?;
        }
        if !source.sealed()? {
            return Err(LoadError::HeaderChecksum);
        }
        // By sign, since no flow has a negative zero here.
        let valid = |value: f64| value.is_finite() && value.is_sign_positive();
        // The clock starts at zero and every step moves it to a larger `f64`. So
        // there are no more steps than values up to `time`, and their number
        // never overflows.
        if !valid(time) || (time == 0.0) != (steps == 0) || steps > time.to_bits() {
            return Err(LoadError::Clock { time, steps });
        }
        if !valid(potential) {
            return Err(LoadError::Potential(potential));
        }
        let source = fields & SOURCE != 0;
        let has_scalar = fields & SCALAR != 0;
        if !framing::valid_fields(fields) {
            return Err(LoadError::Fields(fields));
        }
        let scalar = if has_scalar {
            let walled = ends.map(|(kind, _)| kind != [0]);
            Some(ScalarHeader {
                source,
                diffusivity,
                buoyancy,
                sides: read_sides(sides, walled)?,
            })
        } else {
            let mut numbers = buoyancy.iter().chain([&diffusivity]);
            let empty = numbers.all(|number: &f64| number.to_bits() == 0);
            if !empty || sides.as_flattened().iter().any(|side| *side != [0; 2]) {
                return Err(LoadError::Scalar);
            }
            None
        };
        Ok(Self {
            cells,
            lengths,
            ends,
            viscosity,
            force,
            time,
            steps,
            potential,
            held,
            body: fields & BODY != 0,
            scalar,
        })
    }

    /// Check both resource caps and the complete file length before narrowing counts.
    fn admit(&self, length: u64, limits: Limits) -> Result<([usize; D], usize), LoadError> {
        const { assert!(D == 2 || D == 3) }
        let z = self.cells.get(2).copied().unwrap_or(1);
        let count = framing::count(self.cells[0], self.cells[1], z);
        let frame = Frame {
            dimension: D as u8,
            held: self.held,
            body: self.body,
            scalar: self.scalar.is_some(),
            source: self.scalar.is_some_and(|s| s.source),
        };
        frame
            .admit(count, limits.cells as u64, limits.held as u64, length)
            .map_err(|why| match why {
                Refused::Cells(cells) => LoadError::Cells {
                    cells,
                    max_cells: limits.cells,
                },
                Refused::Held => LoadError::Held {
                    held: self.held,
                    max_held: limits.held,
                },
                Refused::Length(expected) => LoadError::Length {
                    expected,
                    found: length,
                },
            })?;
        // A zero extent can hide an oversized neighbour. Layout refuses the grid.
        let shape = self.cells.map(|n| usize::try_from(n).unwrap_or(usize::MAX));
        Ok((shape, self.held as usize))
    }

    fn domain(&self) -> Result<Domain<D>, LoadError> {
        let mut ends = [Ends::Periodic; D];
        for (axis, &(kind, walls)) in self.ends.iter().enumerate() {
            let [lower, upper] = walls;
            let empty = |v: [f64; D]| v.iter().all(|x| x.to_bits() == 0);
            let wall = |slip, velocity| match slip {
                false => Ok(Boundary::NoSlip(velocity)),
                true if empty(velocity) => Ok(Boundary::FreeSlip),
                true => Err(LoadError::Ends { axis }),
            };
            ends[axis] = match kind {
                [0] if empty(lower) && empty(upper) => Ends::Periodic,
                [1] => Ends::Walls { lower, upper },
                [tag @ 2..=5] => Ends::Mixed {
                    lower: wall((tag - 2) & 1 != 0, lower)?,
                    upper: wall((tag - 2) & 2 != 0, upper)?,
                },
                _ => return Err(LoadError::Ends { axis }),
            };
        }
        Ok(Domain::new(self.lengths, ends)?)
    }

    /// Validates force and scalar header parameters before any grid-sized buffers are
    /// reserved or body bytes are read.
    fn check_parameters(&self) -> Result<(), FlowError> {
        if let Some(axis) = self.force.iter().position(|f| !f.is_finite()) {
            let value = self.force[axis];
            return Err(FlowError::Force { axis, value });
        }
        if let Some(scalar) = self.scalar {
            if !(scalar.diffusivity.is_finite() && scalar.diffusivity >= 0.0) {
                return Err(FlowError::Diffusivity(scalar.diffusivity));
            }
            for (axis, both) in scalar.sides.into_iter().enumerate() {
                let Some(both) = both else {
                    continue;
                };
                for side in both {
                    side.validate(axis)?;
                }
            }
            if let Some(axis) = scalar.buoyancy.iter().position(|b| !b.is_finite()) {
                let value = scalar.buoyancy[axis];
                return Err(FlowError::Buoyancy { axis, value });
            }
        }
        Ok(())
    }
}

impl<const D: usize> ScalarHeader<D> {
    fn carried(&self, cells: Cells<D>) -> Result<Carried<D>, FlowError> {
        let walled = Scalar::zeros(cells.layout(), |axis, wall| {
            let [lower, upper] = self.sides[axis].expect("read for every wall");
            match wall {
                Wall::Lower => lower,
                Wall::Upper => upper,
            }
        })?;
        Carried::new(self.diffusivity, walled, cells)
    }
}

/// The two sides of each axis. One that is not `walled` has none.
fn read_sides<const D: usize>(
    words: [[[u64; 2]; 2]; D],
    walled: [bool; D],
) -> Result<[Option<[Side; 2]>; D], LoadError> {
    let mut sides = [None; D];
    for (axis, both) in words.into_iter().enumerate() {
        let read = |[kind, value]: [u64; 2]| match (kind, value) {
            (1, value) => Some(Side::Held(f64::from_bits(value))),
            (2, 0) => Some(Side::Insulated),
            (3, value) => Some(Side::Flux(f64::from_bits(value))),
            _ => None,
        };
        sides[axis] = match both.map(read) {
            [Some(lower), Some(upper)] if walled[axis] => Some([lower, upper]),
            _ if !walled[axis] && both == [[0; 2]; 2] => None,
            _ => return Err(LoadError::Side { axis }),
        };
    }
    Ok(sides)
}

/// Where the file has the value of a face, counted from the first.
fn place<const D: usize>(shape: [usize; D], axis: usize, index: [usize; D]) -> usize {
    let first = index.iter().zip(shape);
    first.fold(axis, |at, (i, n)| at * n + i)
}

/// The face at a `place`. Beyond the last face the axis is too large.
fn face_at<const D: usize>(shape: [usize; D], place: u64) -> (usize, [usize; D]) {
    let mut at = usize::try_from(place).unwrap_or(usize::MAX);
    let mut index = [0; D];
    for (i, n) in index.iter_mut().zip(shape).rev() {
        (*i, at) = (at % n, at / n);
    }
    (at, index)
}

/// Rebuilds the drags from the faces that the file has for them, which end here: they take
/// more memory than the drags do.
fn drags<const D: usize>(
    layout: &Layout<D>,
    held: Vec<[u64; 4]>,
) -> Result<Vec<Drag<D>>, LoadError> {
    let mut drags = Vec::new();
    for faces in held.chunk_by(|face, next| face[0] == next[0]) {
        let (expected, found) = (drags.len() as u64, faces[0][0]);
        if found != expected {
            return Err(LoadError::Drag { expected, found });
        }
        let faces = faces.iter().map(|&[_, place, rate, velocity]| {
            let (axis, index) = face_at(layout.cells(), place);
            let [rate, velocity] = [rate, velocity].map(f64::from_bits);
            DragFace {
                axis,
                index,
                rate,
                velocity,
            }
        });
        let drag = Drag::from_faces(layout, faces).map_err(FlowError::from)?;
        drags.try_reserve(1).map_err(FlowError::from)?;
        drags.push(drag);
    }
    Ok(drags)
}

/// The most divergence, in 1/s, that rounding can leave when a projection takes
/// the gradient of `potential` from a velocity and ends at this one.
fn rounding<const D: usize>(velocity: &Velocity<D>, potential: f64) -> f64 {
    let layout = velocity.layout();
    // Before anything is divided by the spacing: a rate can overflow where its
    // rounding does not.
    let rounding = |x: f64| ROUNDINGS * f64::EPSILON * x;
    // Underflow costs a subnormal, `EPSILON * MIN_POSITIVE`, for every wave.
    let waves: usize = layout.cells().iter().product();
    let lost = waves as f64 * f64::MIN_POSITIVE;
    // The speed of a wall does not count, as no projection reads it.
    let mut fastest = [0.0_f64; D];
    for (axis, row) in velocity.faces().rows() {
        fastest[axis] = row.iter().fold(fastest[axis], |most, u| most.max(u.abs()));
    }
    let crossing = fastest.iter().zip(layout.spacing());
    let crossing: f64 = crossing.map(|(&u, h)| rounding(u) / h).sum();
    crossing + layout.viscous_rate(rounding(potential + lost)) + rounding(lost)
}

/// Whether a face in the lower wall of `axis` holds anything but zero, to the
/// bit: closing the faces would change it.
fn leaks<const D: usize>(faces: &Faces<D>, axis: usize) -> bool {
    let layout = faces.layout();
    let mut wall = layout.cells();
    wall[axis] = 1;
    let mut in_wall = indices(wall).map(|index| faces.get(axis, index));
    layout.ends()[axis] != Ends::Periodic && in_wall.any(|u| u.map(f64::to_bits) != Some(0))
}

/// Writes words and keeps their checksum.
struct Writer<W> {
    out: W,
    crc: Crc64,
}

impl<W: Write> Writer<W> {
    fn integers<const N: usize>(&mut self, words: [u64; N]) -> io::Result<()> {
        for word in words {
            let bytes = word.to_le_bytes();
            self.crc.add(&bytes);
            self.out.write_all(&bytes)?;
        }
        Ok(())
    }

    fn numbers<const N: usize>(&mut self, numbers: [f64; N]) -> io::Result<()> {
        self.integers(numbers.map(f64::to_bits))
    }

    fn faces<const D: usize>(&mut self, faces: &Faces<D>) -> io::Result<()> {
        for (_, row) in faces.rows() {
            for &value in row {
                self.numbers([value])?;
            }
        }
        Ok(())
    }

    fn cells<const D: usize>(&mut self, cells: &Cells<D>) -> io::Result<()> {
        for &value in cells.values() {
            self.numbers([value])?;
        }
        Ok(())
    }

    /// Writes the checksum of the words so far. It is not one of them.
    fn seal(&mut self) -> io::Result<()> {
        self.out.write_all(&self.crc.sum().to_le_bytes())
    }
}

/// Reads what a [`Writer`] wrote.
struct Reader<R> {
    source: R,
    crc: Crc64,
}

impl<R: Read> Reader<R> {
    fn word(&mut self) -> io::Result<[u8; 8]> {
        let mut bytes = [0; 8];
        self.source.read_exact(&mut bytes)?;
        Ok(bytes)
    }

    fn integers<const N: usize>(&mut self) -> io::Result<[u64; N]> {
        let mut words = [0; N];
        for word in &mut words {
            let bytes = self.word()?;
            self.crc.add(&bytes);
            *word = u64::from_le_bytes(bytes);
        }
        Ok(words)
    }

    fn numbers<const N: usize>(&mut self) -> io::Result<[f64; N]> {
        Ok(self.integers()?.map(f64::from_bits))
    }

    /// Whether the checksum that comes next is that of the words so far.
    fn sealed(&mut self) -> io::Result<bool> {
        let word = u64::from_le_bytes(self.word()?);
        Ok(self.crc.accepts(word))
    }

    /// Reads `held` faces of drags as they are.
    fn held(&mut self, held: usize) -> Result<Vec<[u64; 4]>, LoadError> {
        let mut faces = Vec::new();
        faces.try_reserve_exact(held).map_err(FlowError::from)?;
        for _ in 0..held {
            faces.push(self.integers()?);
        }
        Ok(faces)
    }

    /// Reads the values of all faces as they are.
    fn faces<const D: usize>(&mut self, layout: &Layout<D>) -> Result<Faces<D>, LoadError> {
        let mut faces = Faces::zeros(layout).map_err(FlowError::from)?;
        for (_, row) in faces.rows_mut() {
            for value in row {
                [*value] = self.numbers()?;
            }
        }
        Ok(faces)
    }

    /// Reads one value per cell as it is.
    fn cells<const D: usize>(&mut self, layout: &Layout<D>) -> Result<Cells<D>, LoadError> {
        let mut cells = Cells::zeros(layout).map_err(FlowError::from)?;
        for value in cells.values_mut() {
            [*value] = self.numbers()?;
        }
        Ok(cells)
    }
}

/// The velocity that `faces` hold, if closing them changes none.
fn closed<const D: usize>(faces: Faces<D>) -> Result<Velocity<D>, LoadError> {
    let infinite = |&(_, row): &(usize, &[f64])| row.iter().any(|u| !u.is_finite());
    if let Some((axis, _)) = faces.rows().find(infinite) {
        return Err(LoadError::Nonfinite { axis });
    }
    if let Some(axis) = (0..D).find(|&axis| leaks(&faces, axis)) {
        return Err(LoadError::Leak { axis });
    }
    Ok(faces.close())
}

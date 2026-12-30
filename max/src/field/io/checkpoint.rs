//! The format that the docs of [`super`] describe.

use std::{
    error::Error,
    fmt,
    fs::File,
    io::{self, ErrorKind, Read, Write},
    path::Path,
};

use super::{atomic, buffer::Ahead, crc::Crc64};
use crate::Axis;
use crate::field::{
    Domain, Ends, FieldError, Limits, Maxwell, Medium, Setup, TimeStep, beside,
    grid::AXES,
    media::Cells,
    step::{MOST_GROWTH, MOST_STEPS},
};

mod frame;
mod word;
use frame::StepWord;

#[cfg(test)]
mod tests;

/// A byte beyond ASCII and a line end, which a transfer as text would change.
const MAGIC: u64 = u64::from_le_bytes(*b"\x89MAXWEL\n");
const FORMAT: u64 = 1;

/// Why a checkpoint was refused.
#[derive(Debug)]
#[non_exhaustive]
pub enum LoadError {
    /// The file cannot be opened or read.
    Read(io::Error),
    /// The file ends too early.
    Truncated,
    /// The file is not a checkpoint of a solver.
    Magic,
    /// The checkpoint has another format.
    Format(u64),
    /// The checkpoint holds a solver in another number of dimensions.
    Dimension {
        /// Of the solver asked for.
        expected: usize,
        /// As the file declares it.
        found: u64,
    },
    /// A part of the file does not match its checksum.
    Checksum,
    /// No solver in this many dimensions carries just these electric components.
    Components(u64),
    /// The ends of an axis are neither periodic nor conducting nor open.
    Ends {
        /// Of those ends.
        axis: Axis,
    },
    /// The time step is neither fixed nor a fraction of the limit.
    TimeStep(u64),
    /// No run takes this many steps.
    Steps(u64),
    /// The number of media is neither one nor that of the cells.
    Media(u64),
    /// The file has another length than its header needs.
    Length {
        /// In bytes.
        expected: u128,
        /// In bytes.
        found: u64,
    },
    /// The setup or a medium is refused as it would be at construction, or the solver
    /// has more cells than the caller allows.
    Field(FieldError),
    /// An electric field that is not finite, or larger than a step leaves, or at time
    /// zero larger than a constructor takes.
    Electric {
        /// Of that component.
        axis: Axis,
    },
    /// A flux that is not a whole number of quanta, or larger than a step leaves, or that
    /// was above the declared bound before the last step, or at time zero if there was none.
    Flux {
        /// Across which it goes.
        axis: Axis,
    },
    /// The fluxes out of a cell do not add up to zero.
    NetFlux {
        /// The largest magnitude in Wb.
        largest: f64,
    },
    /// A flux goes through a whole section of the domain with no opening beside it. No
    /// vector potential has such a flux.
    TotalFlux {
        /// Across which it goes.
        axis: Axis,
    },
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read(_) => f.write_str("cannot read the checkpoint"),
            Self::Truncated => f.write_str("the checkpoint ends too early"),
            Self::Magic => f.write_str("this is not a checkpoint of a field solver"),
            Self::Format(found) => {
                write!(f, "the checkpoint has format {found} and not {FORMAT}")
            }
            Self::Dimension { expected, found } => write!(
                f,
                "the checkpoint holds a solver in {found} dimensions and not {expected}"
            ),
            Self::Checksum => f.write_str("the checkpoint does not match its checksum"),
            Self::Components(found) => {
                write!(f, "no solver carries the electric components {found:#b}")
            }
            Self::Ends { axis } => {
                write!(f, "the ends of axis {} are of no known kind", axis.index())
            }
            Self::TimeStep(kind) => write!(f, "{kind} is no kind of time step"),
            Self::Steps(steps) => write!(f, "no run takes {steps} steps"),
            Self::Media(count) => write!(f, "{count} media are neither one nor one per cell"),
            Self::Length { expected, found } => write!(
                f,
                "the checkpoint has {found} bytes where its header needs {expected}"
            ),
            Self::Field(_) => f.write_str("cannot set up the solver of the checkpoint"),
            Self::Electric { axis } => write!(
                f,
                "the electric field along axis {} is not finite or too large",
                axis.index()
            ),
            Self::Flux { axis } => write!(
                f,
                "a flux across axis {} is not a whole number of quanta or too large",
                axis.index()
            ),
            Self::NetFlux { largest } => {
                write!(f, "a net flux of {largest} Wb leaves a cell")
            }
            Self::TotalFlux { axis } => write!(
                f,
                "the total flux across axis {} is not zero, though no opening lies beside it",
                axis.index()
            ),
        }
    }
}

impl Error for LoadError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Read(error) => Some(error),
            Self::Field(error) => Some(error),
            _ => None,
        }
    }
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

impl From<FieldError> for LoadError {
    fn from(error: FieldError) -> Self {
        Self::Field(error)
    }
}

impl<const D: usize> Maxwell<D> {
    /// Writes the setup, the media and the fields, exactly, to a file that
    /// [`load`](Self::load) reads. Replaces the file at `path` as a whole or not at
    /// all.
    ///
    /// # Errors
    ///
    /// If the file cannot be written.
    pub fn save(&self, path: impl AsRef<Path>) -> io::Result<()> {
        atomic::replace(path.as_ref(), |out| write(self, out))
    }

    /// Restores a solver that [`save`](Self::save) wrote, to the bit, but with these
    /// `limits`.
    ///
    /// Refuses a file with more cells than they allow, or with another length than its
    /// header needs, before it reserves memory. The checksums find damage. Against a
    /// faulty writer every rule of the constructors for a setup and its media applies
    /// again. The fields must keep to the bounds that a step keeps, from an induction
    /// within the declared bound. The flux must be that of a vector potential: none out of
    /// a cell, and none through a whole section that has no opening beside it.
    ///
    /// # Errors
    ///
    /// Any [`LoadError`].
    pub fn load(path: impl AsRef<Path>, limits: Limits) -> Result<Self, LoadError> {
        let file = File::open(path)?;
        let length = file.metadata()?.len();
        read(Ahead::new(file), length, limits)
    }
}

fn write<const D: usize>(solver: &Maxwell<D>, out: impl Write) -> io::Result<()> {
    let mut out = Writer {
        out,
        crc: Crc64::EMPTY,
    };
    let setup = solver.setup();
    let domain = setup.domain();
    let components = frame::components(solver.fields.carried_electric());
    out.integers([MAGIC, FORMAT, D as u64, components])?;
    out.integers(setup.cells().map(|n| n as u64))?;
    out.numbers(domain.lengths)?;
    out.integers(domain.ends.map(frame::ends_word))?;
    let (kind, bits) = frame::step_words(match setup.step() {
        TimeStep::Fixed(dt) => StepWord::Fixed(dt.to_bits()),
        TimeStep::Cfl(fraction) => StepWord::Cfl(fraction.to_bits()),
    });
    out.integers([kind, bits, setup.max_induction().to_bits()])?;
    let media = solver.cells.as_slice();
    out.integers([solver.steps, media.len() as u64])?;
    out.seal()?;
    for medium in media {
        out.numbers([
            medium.permittivity(),
            medium.permeability(),
            medium.conductivity(),
        ])?;
    }
    out.seal()?;
    let (edges, faces) = (
        solver.fields.edges(&solver.setup.grid),
        solver.fields.faces(&solver.setup.grid),
    );
    for (_, row) in edges.chain(faces) {
        for &value in row {
            out.numbers([value])?;
        }
    }
    out.seal()
}

/// Reads a checkpoint from a `source` of `length` bytes.
fn read<const D: usize>(
    source: impl Read,
    length: u64,
    limits: Limits,
) -> Result<Maxwell<D>, LoadError> {
    let mut source = Reader {
        source,
        crc: Crc64::EMPTY,
    };
    let header = Header::<D>::read(&mut source, limits)?;
    let Header {
        setup,
        electric,
        steps,
        media,
    } = header;
    let grid = setup.grid;
    let media = frame::media_count(media, grid.all().count()).ok_or(LoadError::Media(media))?;
    let magnetic = beside::<D>(electric);
    let edges = AXES.map(|a| {
        if electric[a] {
            grid.edges(a).count()
        } else {
            0
        }
    });
    let faces = AXES.map(|a| {
        if magnetic[a] {
            grid.faces(a).count()
        } else {
            0
        }
    });
    if let Some(expected) = frame::length_mismatch(D, media, edges, faces, length) {
        return Err(LoadError::Length {
            expected,
            found: length,
        });
    }

    let cells = source.media(media)?;
    let mut solver = Maxwell::at_rest(&setup, electric, cells)?;
    solver.fields.fill(&grid, |row| source.row(row))?;
    source.check()?;
    solver.steps = steps;
    restart(&mut solver)?;
    Ok(solver)
}

/// Admits the fields of a file and computes what a solver derives from its fields.
fn restart<const D: usize>(solver: &mut Maxwell<D>) -> Result<(), LoadError> {
    let (grid, scheme) = (&solver.setup.grid, &solver.scheme);
    for (axis, row) in solver.fields.edges(grid) {
        // Up to four times the most from which a step starts impulses round correctly.
        let growth = if solver.steps == 0 { 1.0 } else { MOST_GROWTH };
        let most = growth * scheme.max_electric[axis];
        if !row.iter().all(|value| value.abs() <= most) {
            return Err(LoadError::Electric {
                axis: Axis::ALL[axis],
            });
        }
    }
    let admitted = |flux: f64| {
        // No sum of quanta is a negative zero.
        let whole = scheme.quantum.divides(flux) && (flux != 0.0 || flux.is_sign_positive());
        whole && flux.abs() <= scheme.left_flux
    };
    for (axis, row) in solver.fields.faces(grid) {
        if !row.iter().all(|&flux| admitted(flux)) {
            return Err(LoadError::Flux {
                axis: Axis::ALL[axis],
            });
        }
    }
    let largest = solver.max_net_flux();
    if largest != 0.0 {
        return Err(LoadError::NetFlux { largest });
    }
    let totals = solver.fields.total_flux(grid, scheme);
    if let Some(axis) = AXES
        .into_iter()
        .find(|&a| grid.closes_flux(a) && totals[a] != 0)
    {
        return Err(LoadError::TotalFlux {
            axis: Axis::ALL[axis],
        });
    }
    // Back to what the last step started from, or to time zero as a constructor left it,
    // and forward again. The impulses are the same, and sums within the exact range undo
    // each other. One that is not exact lies far above the bound.
    let mut induce = |span| {
        let media = solver.media.as_ref();
        solver.fields.induce(grid, scheme, media, span)
    };
    let mut before = induce(-scheme.dt);
    let half_step = 0.5 * scheme.dt;
    if solver.steps == 0 {
        before = induce(half_step);
    }
    for axis in AXES {
        if scheme.excess(axis, before[axis].largest).is_some() {
            return Err(LoadError::Flux {
                axis: Axis::ALL[axis],
            });
        }
    }
    if solver.steps == 0 {
        induce(-half_step);
    }
    solver.pass();
    Ok(())
}

/// What a header declares, with everything read that has only a few valid values.
struct Header<const D: usize> {
    setup: Setup<D>,
    electric: [bool; 3],
    steps: u64,
    media: u64,
}

impl<const D: usize> Header<D> {
    fn read(source: &mut Reader<impl Read>, limits: Limits) -> Result<Self, LoadError> {
        // What the file is comes before whether it is whole.
        let [magic] = source.integers()?;
        if magic != MAGIC {
            return Err(LoadError::Magic);
        }
        let [format] = source.integers()?;
        if format != FORMAT {
            return Err(LoadError::Format(format));
        }
        let [dimension] = source.integers()?;
        if dimension != D as u64 {
            let (expected, found) = (D, dimension);
            return Err(LoadError::Dimension { expected, found });
        }
        let [components] = source.integers()?;
        let cells = source.integers::<D>()?;
        let lengths = source.numbers()?;
        let kinds = source.integers::<D>()?;
        let [kind, bits] = source.integers()?;
        let [max_induction] = source.numbers()?;
        let [steps, media] = source.integers()?;
        source.check()?;

        let electric = frame::electric(D, components).ok_or(LoadError::Components(components))?;
        let mut ends = [Ends::Periodic; D];
        for (axis, kind) in kinds.into_iter().enumerate() {
            ends[axis] = frame::ends(kind).ok_or(LoadError::Ends {
                axis: Axis::ALL[axis],
            })?;
        }
        let step = match frame::step(kind, bits).ok_or(LoadError::TimeStep(kind))? {
            StepWord::Fixed(dt) => TimeStep::Fixed(f64::from_bits(dt)),
            StepWord::Cfl(fraction) => TimeStep::Cfl(f64::from_bits(fraction)),
        };
        if steps > MOST_STEPS {
            return Err(LoadError::Steps(steps));
        }
        Ok(Self {
            setup: Setup::new(
                Domain::new(lengths, ends),
                // A count beyond `usize` stays more than any grid has.
                cells.map(|n| usize::try_from(n).unwrap_or(usize::MAX)),
                step,
                max_induction,
                limits,
            )?,
            electric,
            steps,
            media,
        })
    }
}

/// Writes words and keeps their checksum.
struct Writer<W> {
    out: W,
    crc: Crc64,
}

impl<W: Write> Writer<W> {
    fn integers<const N: usize>(&mut self, words: [u64; N]) -> io::Result<()> {
        for word in words {
            let bytes = word::encode(&mut self.crc, word);
            self.out.write_all(&bytes)?;
        }
        Ok(())
    }

    fn numbers<const N: usize>(&mut self, numbers: [f64; N]) -> io::Result<()> {
        self.integers(numbers.map(f64::to_bits))
    }

    /// Writes the checksum of the words so far. It is not one of them.
    fn seal(&mut self) -> io::Result<()> {
        self.out.write_all(&word::seal(self.crc))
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
            *word = word::decode(&mut self.crc, bytes);
        }
        Ok(words)
    }

    fn numbers<const N: usize>(&mut self) -> io::Result<[f64; N]> {
        Ok(self.integers()?.map(f64::from_bits))
    }

    fn row(&mut self, row: &mut [f64]) -> io::Result<()> {
        for value in row {
            [*value] = self.numbers()?;
        }
        Ok(())
    }

    /// Reads a checksum, which must be that of the words so far.
    fn check(&mut self) -> Result<(), LoadError> {
        if word::accepts(self.crc, self.word()?) {
            Ok(())
        } else {
            Err(LoadError::Checksum)
        }
    }

    /// Reads so many media, at least one, and their checksum.
    fn media(&mut self, count: usize) -> Result<Cells, LoadError> {
        let mut media = Vec::new();
        let reserved = media.try_reserve_exact(count);
        reserved.map_err(FieldError::Memory)?;
        // Damage is told from a faulty writer once the checksum is known.
        let mut valid = Ok(());
        for _ in 0..count {
            let [permittivity, permeability, conductivity] = self.numbers()?;
            let medium = Medium::new(permittivity, permeability)
                .and_then(|medium| medium.with_conductivity(conductivity));
            match medium {
                // No medium has one that would count as another.
                Ok(medium) if medium.conductivity().to_bits() != conductivity.to_bits() => {
                    valid = Err(FieldError::Medium);
                }
                Ok(medium) => media.push(medium),
                Err(error) => valid = Err(error),
            }
        }
        self.check()?;
        valid?;
        Ok(Cells::each(media))
    }
}

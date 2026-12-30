//! Dense cubical cochains in x-, y-, z-block order.

use super::{Axis, CellTet, GeometryError, Lattice, WhitneyOne, WhitneyTwo};
use core::convert::Infallible;
use hce::{ExactSum64, Verdict, WorkMeter, WorkUsage};

/// One line integral per positive coordinate edge, including boundary edges.
pub struct EdgeField<'a>(Blocks<'a>);

/// One flux per positive coordinate face normal, including boundary faces.
pub struct FaceField<'a>(Blocks<'a>);

/// A borrowed cochain with exactly zero net outward flux in every cube.
/// The proof covers only the supplied values, including any quantization.
pub struct ClosedFaces<'a> {
    field: FaceField<'a>,
}

#[derive(Clone, Copy)]
enum Site {
    Edge,
    Face,
}

struct Blocks<'a> {
    grid: Lattice,
    spacing: [f64; 3],
    blocks: [Block<'a>; 3],
}

struct Block<'a> {
    extents: [u32; 3],
    samples: &'a [f32],
}

impl Block<'_> {
    fn value(&self, [x, y, z]: [u32; 3]) -> f64 {
        let [nx, ny, _] = self.extents;
        self.samples[(x + nx * (y + ny * z)) as usize].into()
    }
}

const AXES: [Axis; 3] = [Axis::X, Axis::Y, Axis::Z];

impl<'a> Blocks<'a> {
    fn new(
        grid: Lattice,
        spacing: [f32; 3],
        mut samples: &'a [f32],
        site: Site,
        meter: &mut WorkMeter,
    ) -> Result<Self, GeometryError> {
        for axis in AXES {
            let step = spacing[axis.index()];
            if !step.is_finite() || step <= 0.0 {
                return Err(GeometryError::Spacing(axis));
            }
        }
        let extents = AXES.map(|axis| {
            AXES.map(|i| {
                let endpoint = match site {
                    Site::Face => i == axis,
                    Site::Edge => i != axis,
                };
                grid.extents()[i.index()] + u32::from(endpoint)
            })
        });
        // Each separate block has at most as many entries as grid corners.
        let lengths = extents.map(|shape| shape.into_iter().product::<u32>() as usize);
        let expected = lengths.iter().sum();
        if samples.len() != expected {
            return Err(GeometryError::SampleCount {
                expected,
                actual: samples.len(),
            });
        }
        meter.charge(WorkUsage {
            read_words: (expected as u64).div_ceil(2),
            rounds: 1,
            actions: 0,
        })?;
        if let Some(at) = samples.iter().position(|v| !v.is_finite()) {
            return Err(GeometryError::NonFinite { at });
        }
        let blocks = core::array::from_fn(|i| {
            let (values, rest) = samples.split_at(lengths[i]);
            samples = rest;
            Block {
                extents: extents[i],
                samples: values,
            }
        });
        Ok(Self {
            grid,
            spacing: spacing.map(f64::from),
            blocks,
        })
    }

    fn check(&self, cell: [u32; 3]) -> Result<(), GeometryError> {
        if cell
            .into_iter()
            .zip(self.grid.extents())
            .any(|(p, n)| p >= n)
        {
            return Err(GeometryError::Cell(cell));
        }
        Ok(())
    }
}

impl<'a> EdgeField<'a> {
    pub(super) fn domain(&self) -> (Lattice, [f64; 3]) {
        (self.0.grid, self.0.spacing)
    }

    /// Borrows all three edge blocks. X edges have shape `(nx, ny+1, nz+1)`,
    /// with cyclic analogues for y and z. Each block is x-fastest.
    /// Validation reserves one round and one read word per pair of
    /// samples, rounded up. A non-finite sample consumes that reservation.
    ///
    /// # Errors
    ///
    /// Rejects invalid spacing, sample counts, work reservations and non-finite data.
    pub fn new(
        grid: Lattice,
        spacing: [f32; 3],
        samples: &'a [f32],
        meter: &mut WorkMeter,
    ) -> Result<Self, GeometryError> {
        Blocks::new(grid, spacing, samples, Site::Edge, meter).map(Self)
    }

    /// Lifts the twelve original line integrals to six simplex edges.
    /// Costs twelve read words, one round and six actions.
    ///
    /// # Errors
    ///
    /// Rejects an invalid cell or insufficient lift budget.
    pub fn lift(
        &self,
        cell: [u32; 3],
        tet: CellTet,
        meter: &mut WorkMeter,
    ) -> Result<WhitneyOne, GeometryError> {
        self.0.check(cell)?;
        meter.charge(WorkUsage {
            read_words: 12,
            rounds: 1,
            actions: 6,
        })?;
        let integrals = AXES.map(|axis| {
            let [s, t] = axis.tangents();
            core::array::from_fn(|corner| {
                let mut p = cell;
                p[s.index()] += (corner & 1) as u32;
                p[t.index()] += (corner >> 1) as u32;
                self.0.blocks[axis.index()].value(p)
            })
        });
        WhitneyOne::lift(tet, self.0.spacing, integrals)
    }
}

impl<'a> FaceField<'a> {
    pub(super) fn domain(&self) -> (Lattice, [f64; 3]) {
        (self.0.grid, self.0.spacing)
    }

    /// Borrows all three flux blocks. X faces have shape `(nx+1, ny, nz)`,
    /// with cyclic analogues for y and z. Each block is x-fastest.
    /// Validation reserves one round and one read word per pair of
    /// samples, rounded up. A non-finite sample consumes that reservation.
    ///
    /// # Errors
    ///
    /// Rejects invalid spacing, sample counts, work reservations and non-finite data.
    pub fn new(
        grid: Lattice,
        spacing: [f32; 3],
        samples: &'a [f32],
        meter: &mut WorkMeter,
    ) -> Result<Self, GeometryError> {
        Blocks::new(grid, spacing, samples, Site::Face, meter).map(Self)
    }

    /// Lifts six coordinate fluxes to four outward simplex fluxes.
    /// Costs six read words, one round and four actions.
    ///
    /// # Errors
    ///
    /// Rejects an invalid cell or insufficient lift budget.
    pub fn lift(
        &self,
        cell: [u32; 3],
        tet: CellTet,
        meter: &mut WorkMeter,
    ) -> Result<WhitneyTwo, GeometryError> {
        self.0.check(cell)?;
        meter.charge(WorkUsage {
            read_words: 6,
            rounds: 1,
            actions: 4,
        })?;
        WhitneyTwo::lift(tet, self.0.spacing, self.fluxes(cell))
    }

    pub(super) fn fluxes(&self, cell: [u32; 3]) -> [[f64; 2]; 3] {
        AXES.map(|axis| {
            let mut high = cell;
            high[axis.index()] += 1;
            let block = &self.0.blocks[axis.index()];
            [block.value(cell), block.value(high)]
        })
    }

    /// Verifies the exact coboundary on the full grid in x-fastest order.
    /// A refutation identifies the first open cell. A refusal proves nothing.
    /// Reserves six reads, one round and six actions per cell.
    pub fn verify_closure(
        self,
        meter: &mut WorkMeter,
    ) -> Verdict<ClosedFaces<'a>, [u32; 3], Infallible, GeometryError> {
        match self.first_open(meter) {
            Ok(None) => Verdict::Certified(ClosedFaces { field: self }),
            Ok(Some(cell)) => Verdict::Refuted(cell),
            Err(error) => Verdict::Refused(error),
        }
    }

    fn first_open(&self, meter: &mut WorkMeter) -> Result<Option<[u32; 3]>, GeometryError> {
        let (grid, _) = self.domain();
        let cells = u64::from(grid.cells());
        meter.charge(WorkUsage {
            read_words: 6 * cells,
            rounds: cells,
            actions: 6 * cells,
        })?;
        let [nx, ny, nz] = grid.extents();
        for z in 0..nz {
            for y in 0..ny {
                for x in 0..nx {
                    let cell = [x, y, z];
                    let mut balance = ExactSum64::ZERO;
                    for [lo, hi] in self.fluxes(cell) {
                        balance.add(hi)?;
                        balance.sub(lo)?;
                    }
                    if !balance.is_zero() {
                        return Ok(Some(cell));
                    }
                }
            }
        }
        Ok(None)
    }
}

impl<'a> ClosedFaces<'a> {
    /// The cochain whose six signed face values were checked per cell.
    pub fn field(&self) -> &FaceField<'a> {
        &self.field
    }

    /// Evaluates the constant Whitney field on one tetrahedron.
    /// Costs six reads, one round and three actions.
    ///
    /// # Errors
    ///
    /// Refuses an out-of-grid cell or insufficient work.
    pub fn vector(
        &self,
        cell: [u32; 3],
        tet: CellTet,
        meter: &mut WorkMeter,
    ) -> Result<[f64; 3], GeometryError> {
        let out = self.reference(cell, tet, meter)?;
        let (_, spacing) = self.field.domain();
        Ok(AXES.map(|axis| {
            let [s, t] = axis.tangents().map(Axis::index);
            out[axis.index()].to_f64() / (3. * spacing[s] * spacing[t])
        }))
    }

    pub(super) fn sample(
        &self,
        cell: [u32; 3],
        meter: &mut WorkMeter,
    ) -> Result<[[f64; 2]; 3], GeometryError> {
        self.field.0.check(cell)?;
        meter.charge(WorkUsage {
            read_words: 6,
            rounds: 1,
            actions: 3,
        })?;
        Ok(self.field.fluxes(cell))
    }

    // All components share denominator three, including the two traces.
    pub(super) fn reference(
        &self,
        cell: [u32; 3],
        tet: CellTet,
        meter: &mut WorkMeter,
    ) -> Result<[ExactSum64; 3], GeometryError> {
        let values = self.sample(cell, meter)?;
        let [a, b, c] = tet.axes().map(Axis::index);
        // At the first and last axes the simplex touches a coordinate
        // face. The middle component follows from the diagonal face flux.
        let mut middle = ExactSum64::ZERO;
        middle.add_slice(&[
            values[b][0],
            values[b][0],
            values[b][1],
            values[c][0],
            -values[c][1],
        ])?;
        let mut out = [ExactSum64::ZERO; 3];
        out[a].add_product(3., values[a][1])?;
        out[b] = middle;
        out[c].add_product(3., values[c][0])?;
        Ok(out)
    }
}

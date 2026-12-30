use super::{Axis, GeometryError, MAX_TETRAHEDRA, MAX_VERTICES, cube};
use affectio::Computation;
use alloc::vec::Vec;
use hce::{WorkMeter, WorkUsage};

/// Nonempty cell extents with bounded derived vertex and simplex counts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Lattice {
    extents: [u32; 3],
}

/// A vertex plane in a specific grid. The outermost plane is included.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Plane {
    grid: Lattice,
    axis: Axis,
    index: u32,
}

impl Lattice {
    /// Validates logical extents before computing any linear index.
    ///
    /// # Errors
    ///
    /// Rejects empty axes and excessive vertex or tetrahedron counts.
    pub fn new(extents: [u32; 3]) -> Result<Self, GeometryError> {
        let mut vertices = 1;
        for axis in [Axis::X, Axis::Y, Axis::Z] {
            let n = extents[axis.index()];
            if n == 0 {
                return Err(GeometryError::Empty(axis));
            }
            vertices = n
                .checked_add(1)
                .and_then(|width| width.checked_mul(vertices))
                .filter(|&value| value <= MAX_VERTICES)
                .ok_or(GeometryError::Vertices)?;
        }
        let grid = Self { extents };
        // Every such product fits because the corner product did.
        if grid.cells() > MAX_TETRAHEDRA / 6 {
            return Err(GeometryError::Tetrahedra);
        }
        Ok(grid)
    }

    /// Logical cell counts along x, y and z.
    pub const fn extents(self) -> [u32; 3] {
        self.extents
    }

    /// Total cell count before decomposition.
    pub fn cells(self) -> u32 {
        self.extents.iter().product()
    }

    /// Total number of distinct grid vertices.
    pub fn vertices(self) -> u32 {
        self.extents.map(|n| n + 1).iter().product()
    }

    /// Linear vertex index, or `None` outside the closed vertex box.
    pub fn vertex(self, position: [u32; 3]) -> Option<u32> {
        position
            .iter()
            .zip(self.extents)
            .all(|(&p, n)| p <= n)
            .then(|| self.index(position))
    }

    /// Inverts [`Self::vertex`] on the checked grid.
    pub fn position(self, index: u32) -> Option<[u32; 3]> {
        let [x, y, _] = self.extents.map(|n| n + 1);
        (index < self.vertices()).then(|| [index % x, (index / x) % y, index / (x * y)])
    }

    fn index(self, [x, y, z]: [u32; 3]) -> u32 {
        let [nx, ny, _] = self.extents;
        x + (nx + 1) * (y + (ny + 1) * z)
    }

    /// A plane of vertices with cyclic tangent coordinates.
    ///
    /// # Errors
    ///
    /// Returns [`GeometryError::Plane`] for an out-of-bounds index.
    pub fn plane(self, axis: Axis, index: u32) -> Result<Plane, GeometryError> {
        if index > self.extents[axis.index()] {
            return Err(GeometryError::Plane { axis, index });
        }
        Ok(Plane {
            grid: self,
            axis,
            index,
        })
    }

    /// Plans a positive, x-fastest volume mesh. Run with one round per
    /// input cell and one action per output tetrahedron.
    /// A failed allocation consumes the reservation.
    pub fn tetrahedra(
        self,
    ) -> Computation<'static, (), WorkMeter, Result<Vec<[u32; 4]>, GeometryError>> {
        Computation::defer(move |(), meter| {
            let mut mesh = reserve(meter, self.cells(), 6)?;
            let offsets = cube().map(|tet| tet.vertices().map(|v| self.index(v.map(u32::from))));
            let [nx, ny, nz] = self.extents;
            for z in 0..nz {
                for y in 0..ny {
                    for x in 0..nx {
                        let base = self.index([x, y, z]);
                        mesh.extend(offsets.map(|tet| tet.map(|i| base + i)));
                    }
                }
            }
            Ok(mesh)
        })
    }
}

impl Plane {
    /// Cell counts along the two tangent directions.
    pub fn extents(self) -> [u32; 2] {
        self.axis.tangents().map(|a| self.grid.extents[a.index()])
    }

    /// Maps a plane vertex to a volume index without copying any field.
    pub fn vertex(self, [s, t]: [u32; 2]) -> Option<u32> {
        self.grid.vertex(self.coordinates(s, t))
    }

    fn coordinates(self, s: u32, t: u32) -> [u32; 3] {
        let [a, b] = self.axis.tangents();
        let mut p = [0; 3];
        p[self.axis.index()] = self.index;
        p[a.index()] = s;
        p[b.index()] = t;
        p
    }

    /// Plans triangles with positive normal. Each square costs one round
    /// and two actions. The index buffer refers to the original lattice.
    /// A failed allocation consumes the reservation.
    pub fn triangles(
        self,
    ) -> Computation<'static, (), WorkMeter, Result<Vec<[u32; 3]>, GeometryError>> {
        Computation::defer(move |(), meter| {
            let [ns, nt] = self.extents();
            let mut mesh = reserve(meter, ns * nt, 2)?;
            let offsets = self.axis.boundary(true).map(|face| {
                face.map(|mut v| {
                    // The plane's origin already supplies the fixed coordinate.
                    v[self.axis.index()] = false;
                    self.grid.index(v.map(u32::from))
                })
            });
            for t in 0..nt {
                for s in 0..ns {
                    let base = self.grid.index(self.coordinates(s, t));
                    mesh.extend(offsets.map(|triangle| triangle.map(|i| base + i)));
                }
            }
            Ok(mesh)
        })
    }
}

fn reserve<const N: usize>(
    meter: &mut WorkMeter,
    cells: u32,
    per_cell: u32,
) -> Result<Vec<[u32; N]>, GeometryError> {
    let count = cells * per_cell;
    meter.charge(WorkUsage {
        read_words: 0,
        rounds: cells.into(),
        actions: count.into(),
    })?;
    let mut output = Vec::new();
    output
        .try_reserve_exact(count as usize)
        .map_err(|_| GeometryError::Allocation)?;
    Ok(output)
}

use super::Axis;
use affectus::{Coordinate, CubeMap, CubeSimplex, SimplexMap};

/// A maximal monotone chain and its orientation relative to Cartesian axes.
/// The orientation stays outside the nerve so every reindexing is monotone.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CellTet {
    chain: CubeSimplex<4, 3>,
    odd: bool,
}

impl CellTet {
    /// The monotone chain, in order of decreasing local coordinate.
    pub fn axes(self) -> [Axis; 3] {
        let vertices = self.chain.vertices();
        core::array::from_fn(|i| {
            [Axis::X, Axis::Y, Axis::Z]
                .into_iter()
                .find(|axis| vertices[i][axis.index()] != vertices[i + 1][axis.index()])
                .expect("a maximal chain raises one axis per edge")
        })
    }

    /// Whether a point in local cube coordinates lies in this closed simplex.
    pub fn contains(self, local: [f64; 3]) -> bool {
        let [a, b, c] = self.axes().map(|axis| local[axis.index()]);
        1. >= a && a >= b && b >= c && c >= 0.
    }

    /// Corners in positive order, with the long diagonal first to last.
    pub fn vertices(self) -> [[bool; 3]; 4] {
        let mut vertices = *self.chain.vertices();
        if self.odd {
            vertices.swap(1, 2);
        }
        vertices
    }

    /// Outward triangles, each opposite the corresponding positive vertex.
    pub fn boundary(self) -> [[[bool; 3]; 3]; 4] {
        let mut faces = core::array::from_fn(|omitted| {
            let map = SimplexMap::coface(omitted).expect("one of four vertices");
            let mut face = *self.chain.reindex(map).vertices();
            if self.odd ^ (omitted % 2 == 1) {
                face.swap(1, 2);
            }
            face
        });
        if self.odd {
            faces.swap(1, 2);
        }
        faces
    }
}

/// Six maximal chains of the Boolean cube, one per axis permutation.
pub fn cube() -> [CellTet; 6] {
    use Axis::{X, Y, Z};
    [
        [X, Y, Z],
        [X, Z, Y],
        [Y, Z, X],
        [Y, X, Z],
        [Z, X, Y],
        [Z, Y, X],
    ]
    .map(|[a, b, c]| {
        let mut first = [false; 3];
        first[a.index()] = true;
        let mut second = first;
        second[b.index()] = true;
        let chain = CubeSimplex::new([[false; 3], first, second, [true; 3]])
            .expect("each step raises one axis");
        CellTet {
            chain,
            odd: a.tangents() != [b, c],
        }
    })
}

fn square_chains() -> [CubeSimplex<3, 2>; 2] {
    [[true, false], [false, true]].map(|middle| {
        CubeSimplex::new([[false; 2], middle, [true; 2]]).expect("each step raises one axis")
    })
}

/// The two counterclockwise triangles of a unit square.
pub fn square() -> [[[bool; 2]; 3]; 2] {
    let mut triangles = square_chains().map(|chain| *chain.vertices());
    triangles[1].swap(1, 2);
    triangles
}

impl Axis {
    /// Embeds a square at either endpoint, preserving cyclic tangent order.
    pub fn face(self, upper: bool) -> CubeMap<2, 3> {
        let [s, t] = self.tangents();
        let mut coordinates = [Coordinate::Endpoint(upper); 3];
        coordinates[s.index()] = Coordinate::Axis(0);
        coordinates[t.index()] = Coordinate::Axis(1);
        CubeMap::new(coordinates).expect("the two tangent axes are distinct")
    }

    /// Outward-oriented triangulation of a lower or upper unit cube face.
    pub fn boundary(self, upper: bool) -> [[[bool; 3]; 3]; 2] {
        let face = self.face(upper);
        let mut triangles = square_chains().map(|chain| *chain.map_cube(face).vertices());
        triangles[usize::from(upper)].swap(1, 2);
        triangles
    }
}

/// A nondegenerate tetrahedron in integer ticks.
#[derive(Debug)]
pub(super) struct Geometry {
    vertices: [[i16; 3]; 4],
    signed_volume6: i64,
}

impl Geometry {
    pub(super) fn new(vertices: [[i16; 3]; 4]) -> Option<Self> {
        let signed_volume6 = oriented_six_volume(vertices);
        if signed_volume6 == 0 {
            return None;
        }
        Some(Self {
            vertices,
            signed_volume6,
        })
    }

    pub(super) fn volume6(&self) -> i64 {
        if self.signed_volume6 < 0 {
            -self.signed_volume6
        } else {
            self.signed_volume6
        }
    }

    /// The integrals of `1`, `x`, `y`, and `z` in tick coordinates, scaled by 24.
    pub(super) fn moments24(&self) -> [i128; 4] {
        let [[ax, ay, az], [bx, by, bz], [cx, cy, cz], [dx, dy, dz]] = self.vertices;
        let volume6 = self.volume6() as i128;
        // The mean of each affine coordinate is its mean over the four vertices.
        [
            4 * volume6,
            volume6 * (ax as i128 + bx as i128 + cx as i128 + dx as i128),
            volume6 * (ay as i128 + by as i128 + cy as i128 + dy as i128),
            volume6 * (az as i128 + bz as i128 + cz as i128 + dz as i128),
        ]
    }

    /// Test containment in the closed tetrahedron.
    pub(super) fn contains(&self, other: &Self) -> bool {
        (0..4).all(|opposite| {
            other
                .vertices
                .iter()
                .all(|&vertex| self.facet_orientation(opposite, vertex) >= 0)
        })
    }

    /// Certify disjoint interiors by finding a separating facet of either tetrahedron.
    pub(super) fn separates(&self, other: &Self) -> bool {
        self.has_separating_facet(other) || other.has_separating_facet(self)
    }

    fn has_separating_facet(&self, other: &Self) -> bool {
        (0..4).any(|opposite| {
            other
                .vertices
                .iter()
                .all(|&vertex| self.facet_orientation(opposite, vertex) <= 0)
        })
    }

    fn facet_orientation(&self, opposite: usize, vertex: [i16; 3]) -> i64 {
        // The replacement determinant vanishes on the facet and has the parent
        // orientation at the opposite vertex. Normalize its interior sign.
        let mut vertices = self.vertices;
        vertices[opposite] = vertex;
        let orientation = oriented_six_volume(vertices);
        if self.signed_volume6 < 0 {
            -orientation
        } else {
            orientation
        }
    }
}

/// Compute six times the signed volume in integer ticks.
pub(crate) fn oriented_six_volume(vertices: [[i16; 3]; 4]) -> i64 {
    let [[ax, ay, az], [bx, by, bz], [cx, cy, cz], [dx, dy, dz]] = vertices;
    let ux = bx as i64 - ax as i64;
    let uy = by as i64 - ay as i64;
    let uz = bz as i64 - az as i64;
    let vx = cx as i64 - ax as i64;
    let vy = cy as i64 - ay as i64;
    let vz = cz as i64 - az as i64;
    let wx = dx as i64 - ax as i64;
    let wy = dy as i64 - ay as i64;
    let wz = dz as i64 - az as i64;
    // Each difference is smaller than 2^16 in magnitude. The expansion has
    // six triple products, so every intermediate is smaller than 2^51.
    ux * (vy * wz - vz * wy) - uy * (vx * wz - vz * wx) + uz * (vx * wy - vy * wx)
}

/// Pair overlap moments with the constant and Cartesian coefficients of one component.
///
/// The moments are a sum over at most 128 tetrahedra in `i16` ticks, so each
/// magnitude is below 2^75. The four products and their sum fit in `i128`.
pub(super) fn pair_component(moments: [i128; 4], coefficients: [i32; 4]) -> i128 {
    let [m0, mx, my, mz] = moments;
    let [constant, x, y, z] = coefficients;
    m0 * constant as i128 + mx * x as i128 + my * y as i128 + mz * z as i128
}

/// Apply one current component to moments with the same bound as [`pair_component`].
pub(super) fn scale_moments(moments: [i128; 4], current: i32) -> [i128; 4] {
    let [m0, mx, my, mz] = moments;
    let current = current as i128;
    [m0 * current, mx * current, my * current, mz * current]
}

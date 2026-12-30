//! Integrate tensor-product forms on simplex subfaces before interpolation.
//!
//! In the reference cube an edge component is bilinear in its two tangent
//! coordinates. A face component is linear in its own normal coordinate.
//! Both integrals on Kuhn edges and faces have denominator dividing six.

use super::{Axis, COCHAIN_SCALE, CellTet, GeometryError, vector::ratio};
use hce::ExactSum64;

const AXES: [Axis; 3] = [Axis::X, Axis::Y, Axis::Z];

/// An exact simplicial integral in units of one sixth. The common denominator
/// permits exact oriented sums, including contributions on body diagonals.
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct Integral(ExactSum64);

impl Integral {
    /// The exact numerator, six times the integral.
    pub fn sixfold(&self) -> &ExactSum64 {
        &self.0
    }

    /// Rounds the accumulated numerator once before dividing by six.
    pub fn value(&self) -> f64 {
        self.0.to_f64() / 6.0
    }
}

/// The six oriented edge degrees of freedom of a Whitney 1-form.
pub struct WhitneyOne {
    tet: CellTet,
    edges: [Integral; 6],
    spacing: [f64; 3],
}

impl WhitneyOne {
    /// Endpoints in the positive vertex order of [`CellTet::vertices`].
    pub const EDGES: [[usize; 2]; 6] = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];

    pub(super) fn lift(
        tet: CellTet,
        spacing: [f64; 3],
        data: [[f64; 4]; 3],
    ) -> Result<Self, GeometryError> {
        let vertices = tet.vertices();
        let mut edges = [Integral(ExactSum64::ZERO); 6];
        for ([i, j], edge) in Self::EDGES.into_iter().zip(&mut edges) {
            let (a, b) = (vertices[i], vertices[j]);
            for axis in AXES {
                let k = axis.index();
                let direction = i32::from(b[k]) - i32::from(a[k]);
                if direction == 0 {
                    continue;
                }
                let [s, t] = axis.tangents().map(Axis::index);
                for (corner, sample) in data[k].iter().enumerate() {
                    let u = corner & 1 != 0;
                    let v = corner & 2 != 0;
                    let [u0, u1] = [a[s], b[s]].map(|x| i32::from(x == u));
                    let [v0, v1] = [a[t], b[t]].map(|x| i32::from(x == v));
                    // Six times the integral of two linear basis functions.
                    let weight = 2 * u0 * v0 + u0 * v1 + u1 * v0 + 2 * u1 * v1;
                    edge.0.add_product(f64::from(direction * weight), *sample)?;
                }
            }
        }
        Ok(Self {
            tet,
            edges,
            spacing,
        })
    }

    /// Oriented circulations in [`Self::EDGES`] order.
    pub const fn circulations(&self) -> &[Integral; 6] {
        &self.edges
    }

    /// Evaluates the physical vector at local unit-cell coordinates.
    ///
    /// # Errors
    ///
    /// Rejects points outside this closed simplex.
    pub fn at(&self, point: [f64; 3]) -> Result<[f64; 3], GeometryError> {
        let field = self.numerator(point)?;
        let mut vector = [0.; 3];
        for (k, v) in vector.iter_mut().enumerate() {
            *v = ratio(field[k], 6. * self.spacing[k] * COCHAIN_SCALE)?;
        }
        Ok(vector)
    }

    // Evaluate each coordinate contribution separately. Rounding a
    // barycentric difference before cancellation can move a field null.
    pub(super) fn numerator(&self, [x, y, z]: [f64; 3]) -> Result<[ExactSum64; 3], GeometryError> {
        if !self.tet.contains([x, y, z]) {
            return Err(GeometryError::Outside);
        }
        let gradients = self.tet.boundary().map(|face| normal(face).map(|v| -v));
        let basis: [[i32; 4]; 4] = core::array::from_fn(|i| {
            let [a, b, c] = gradients[i];
            [i32::from(i == 0), a, b, c]
        });
        let mut field = [ExactSum64::ZERO; 3];
        for ([i, j], edge) in Self::EDGES.into_iter().zip(&self.edges) {
            // The sixfold integral spans bits −149 through 132 at most.
            // Six successive 53-bit words exhaust it exactly.
            let mut rest = *edge.sixfold();
            for _ in 0..6 {
                if rest.is_zero() {
                    break;
                }
                let word = rest.to_f64();
                rest.sub(word)?;
                for (k, value) in field.iter_mut().enumerate() {
                    // lambda_i grad(lambda_j) - lambda_j grad(lambda_i)
                    for (m, coord) in [1., x, y, z].into_iter().enumerate() {
                        let weight = basis[i][m] * gradients[j][k] - basis[j][m] * gradients[i][k];
                        if weight != 0 {
                            value.add_product(coord, f64::from(weight) * word * COCHAIN_SCALE)?;
                        }
                    }
                }
            }
            debug_assert!(rest.is_zero());
        }
        Ok(field)
    }
}

/// Outward fluxes of a Whitney 2-form and its exact integrated divergence.
/// Closed input gives a constant field on each tetrahedron.
pub struct WhitneyTwo {
    tet: CellTet,
    faces: [Integral; 4],
    balance: Integral,
    endpoints: [[f64; 2]; 3],
}

impl WhitneyTwo {
    pub(super) fn lift(
        tet: CellTet,
        spacing: [f64; 3],
        data: [[f64; 2]; 3],
    ) -> Result<Self, GeometryError> {
        let mut faces = [Integral(ExactSum64::ZERO); 4];
        let mut balance = Integral(ExactSum64::ZERO);
        let mut endpoints = [[ExactSum64::ZERO; 2]; 3];
        for ((triangle, opposite), flux) in tet
            .boundary()
            .into_iter()
            .zip(tet.vertices())
            .zip(&mut faces)
        {
            for (k, n) in normal(triangle).into_iter().enumerate() {
                // Oriented area n/2 times the value at the centroid.
                let m: i32 = triangle.iter().map(|v| i32::from(v[k])).sum();
                flux.0.add_product(f64::from(n * (3 - m)), data[k][0])?;
                flux.0.add_product(f64::from(n * m), data[k][1])?;
            }
            balance.0.add_exact(&flux.0)?;
            // Accumulate both ends of 2(x - opposite) separately.
            // Recovering either from the rounded slope can erase it.
            for (high, [low, upper]) in opposite.into_iter().zip(&mut endpoints) {
                if high {
                    low.sub_exact(&flux.0)?;
                } else {
                    upper.add_exact(&flux.0)?;
                }
            }
        }
        Ok(Self {
            tet,
            faces,
            balance,
            endpoints: AXES.map(|axis| {
                let [a, b] = axis.tangents().map(Axis::index);
                let scale = 3. * spacing[a] * spacing[b];
                endpoints[axis.index()].map(|v| v.to_f64() / scale)
            }),
        })
    }

    /// Oriented fluxes in [`CellTet::boundary`] order.
    pub const fn fluxes(&self) -> &[Integral; 4] {
        &self.faces
    }

    /// Net outward flux, exactly one sixth of the parent cell's balance.
    pub const fn net_flux(&self) -> &Integral {
        &self.balance
    }

    /// Evaluates the physical vector at local unit-cell coordinates.
    /// Equal endpoint values give a constant field, including at the boundary.
    ///
    /// # Errors
    ///
    /// Rejects points outside this closed simplex.
    pub fn at(&self, point: [f64; 3]) -> Result<[f64; 3], GeometryError> {
        if !self.tet.contains(point) {
            return Err(GeometryError::Outside);
        }
        let mut field = [0.; 3];
        for (k, [low, high]) in self.endpoints.into_iter().enumerate() {
            field[k] = if low == high {
                low
            } else {
                let mut sum = ExactSum64::from_f64(low)?;
                sum.add_product(point[k], high)?;
                sum.sub_product(point[k], low)?;
                sum.to_f64()
            };
        }
        Ok(field)
    }
}

// Twice the oriented area in the unit cell.
fn normal([a, b, c]: [[bool; 3]; 3]) -> [i32; 3] {
    let [u, v] =
        [b, c].map(|p| core::array::from_fn::<_, 3, _>(|i| i32::from(p[i]) - i32::from(a[i])));
    AXES.map(|axis| {
        let [i, j] = axis.tangents().map(Axis::index);
        u[i] * v[j] - u[j] * v[i]
    })
}

//! Recover a periodic curl consistent with centered magnetic observations.
//!
//! On an even periodic line, averaging two faces loses the alternating mode.
//! Fix each line first, then use precisely those modes to enforce closure.
//! The remaining invisible solenoidal modes cannot be inferred from VTI.

mod pins;
mod recover;
pub use pins::{MAX_PIN_BYTES, PacketPins};
pub use recover::{PinnedPacket, RecoveredPacket};

use super::{Frame, ReconstructionError, field, flux, matches_mean, storage, ticks};
use alloc::vec::Vec;
use hce::{ExactSum64, WorkMeter};

const NX: usize = 32;
const NY: usize = 16;
const NZ: usize = 16;
const N: usize = NX * NY * NZ;
const SHAPE: [usize; 3] = [NX, NY, NZ];
const STRIDES: [usize; 3] = [1, NX, NX * NY];

type Vector = [f64; 3];
type Failure = ReconstructionError;

/// A closed display field for one arm of the periodic whistler packet.
pub struct Packet {
    faces: Vec<f32>,
}

impl Packet {
    /// Checks a periodic potential against every cell before quantizing it.
    /// Overlapping alternating modes are resolved in x, y, z order.
    /// Components must lie in [−2, 2] T. The mean tolerance of 2e-12 T
    /// applies before rounding the potential to multiples of 2⁻²³ Wb.
    /// Reserves 3 reads and 32 actions per cell in 32 rounds.
    ///
    /// # Errors
    ///
    /// Requires a 32 by 16 by 16 unit grid. Refuses inconsistent averages,
    /// insufficient work and out-of-range magnetic fields.
    pub fn reconstruct(frame: &Frame, meter: &mut WorkMeter) -> Result<Self, ReconstructionError> {
        let b = field(frame, [32, 16, 16], meter, 32)?;
        let potential = Potential::from_cells(b)?;
        Ok(Self {
            faces: potential.display()?,
        })
    }

    /// Oriented fluxes in [`crate::geom::FaceField`] block order.
    pub fn face_fluxes(&self) -> &[f32] {
        &self.faces
    }
}

fn next(i: usize, axis: usize) -> usize {
    let stride = STRIDES[axis];
    let n = SHAPE[axis];
    if (i / stride) % n == n - 1 {
        i - (n - 1) * stride
    } else {
        i + stride
    }
}

fn lines(axis: usize) -> impl Iterator<Item = core::iter::StepBy<core::ops::Range<usize>>> {
    let stride = STRIDES[axis];
    let span = SHAPE[axis] * stride;
    (0..N / SHAPE[axis]).map(move |row| {
        let first = (row / stride) * span + row % stride;
        (first..first + span).step_by(stride)
    })
}

fn mean(values: impl ExactSizeIterator<Item = f64>) -> Result<f64, Failure> {
    let count = values.len();
    let mut total = ExactSum64::ZERO;
    for value in values {
        total.add(value).map_err(|_| Failure::Range)?;
    }
    Ok(total.to_f64() / count as f64)
}

fn sign(k: usize) -> f64 {
    if k.is_multiple_of(2) { 1. } else { -1. }
}

fn invert(b: &[Vector]) -> Result<Vec<Vector>, Failure> {
    let mut faces = storage(N)?;
    faces.resize(N, [0.; 3]);
    for d in 0..3 {
        for line in lines(d) {
            // f[i+1] = 2 B[i] - f[i]. The alternating projection removes
            // any dependence on the starting value.
            let mut seed = 0.;
            for i in line.clone() {
                faces[i][d] = seed;
                seed = 2. * b[i][d] - seed;
            }
            let mode = mean(line.clone().enumerate().map(|(k, i)| sign(k) * faces[i][d]))?;
            for (k, i) in line.enumerate() {
                faces[i][d] -= sign(k) * mode;
            }
        }
    }
    // A forward difference multiplies an alternating sequence by -2.
    // The three projections commute. A residual outside their span will
    // fail the final re-averaging check.
    let mut residual = storage(N)?;
    for d in 0..3 {
        residual.clear();
        for i in 0..N {
            let divergence: f64 = (0..3).map(|k| faces[next(i, k)][k] - faces[i][k]).sum();
            residual.push(divergence);
        }
        for line in lines(d) {
            let mode = mean(line.clone().enumerate().map(|(k, i)| sign(k) * residual[i]))?;
            for (k, i) in line.enumerate() {
                faces[i][d] += sign(k) * (0.5 * mode);
            }
        }
    }
    Ok(faces)
}

// Curl alone has zero period flux. Keep the constant harmonic field separate.
struct Potential {
    guide: Vector,
    edges: Vec<Vector>,
}

impl Potential {
    fn from_cells(b: &[Vector]) -> Result<Self, Failure> {
        let faces = invert(b)?;
        let potential = Self::periodic(&faces)?;
        potential.verify(b)?;
        Ok(potential)
    }

    fn periodic(f: &[Vector]) -> Result<Self, Failure> {
        // At x = 0 fix the normal component itself. The transverse means
        // make each edge integral periodic along x.
        let mut base = storage(NY * NZ)?;
        for line in f.as_chunks::<NX>().0 {
            base.push([
                line[0][0],
                mean(line.iter().map(|v| v[1]))?,
                mean(line.iter().map(|v| v[2]))?,
            ]);
        }
        let mut guide = [0.; 3];
        for (d, component) in guide.iter_mut().enumerate() {
            *component = mean(base.iter().map(|v| v[d]))?;
        }
        let mut edges = storage(N)?;
        let mut origin_x = 0.;
        let mut origin_y = 0.;
        for (z, plane) in base.as_chunks::<NY>().0.iter().enumerate() {
            let normal = mean(plane.iter().map(|v| v[0]))?;
            let mut ax = origin_x;
            let mut origin_z = 0.;
            for (y, row) in plane.iter().enumerate() {
                let mut ay = origin_y;
                let mut az = origin_z;
                let first = NX * (y + NY * z);
                for v in &f[first..first + NX] {
                    edges.push([ax, ay, az]);
                    ay += v[2] - row[2];
                    az -= v[1] - row[1];
                }
                ax -= row[2] - guide[2];
                origin_z += row[0] - normal;
            }
            origin_x += plane[0][1] - guide[1];
            origin_y -= normal - guide[0];
        }
        Ok(Self { guide, edges })
    }

    fn stencil(&self, i: usize, d: usize) -> [f64; 5] {
        let (s, t) = ((d + 1) % 3, (d + 2) % 3);
        [
            self.guide[d],
            self.edges[next(i, s)][t],
            self.edges[i][t],
            self.edges[next(i, t)][s],
            self.edges[i][s],
        ]
    }

    fn terms(&self, i: usize, d: usize) -> [f64; 5] {
        let [g, a, b, c, e] = self.stencil(i, d);
        [g, a, -b, -c, e]
    }

    fn verify(&self, b: &[Vector]) -> Result<(), Failure> {
        for (i, measured) in b.iter().enumerate() {
            for (d, &value) in measured.iter().enumerate() {
                let sides = [self.terms(i, d), self.terms(next(i, d), d)];
                if !matches_mean(value, sides.as_flattened())? {
                    return Err(Failure::Inconsistent(i));
                }
            }
        }
        Ok(())
    }

    fn display(&self) -> Result<Vec<f32>, Failure> {
        let mut faces = storage(3 * N + NY * NZ + NX * NZ + NX * NY)?;
        for d in 0..3 {
            let mut shape = SHAPE;
            shape[d] += 1;
            for z in 0..shape[2] {
                for y in 0..shape[1] {
                    for x in 0..shape[0] {
                        let i = x % NX + NX * (y % NY + NY * (z % NZ));
                        let [g, a, b, c, e] = self.stencil(i, d).map(ticks);
                        faces.push(flux(g + (a - b) - (c - e))?);
                    }
                }
            }
        }
        Ok(faces)
    }
}

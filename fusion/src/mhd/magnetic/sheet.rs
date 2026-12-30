use super::{Frame, ReconstructionError, field, flux, matches_mean, storage, ticks};
use alloc::vec::Vec;
use hce::{ExactSum64, WorkMeter};

const SIDE: usize = 64;
const CELLS: usize = SIDE * SIDE;
const FACES: usize = SIDE * (SIDE + 1);

/// The periodic Hall reconnection sheet with both invisible potential modes removed.
pub struct Sheet {
    potential: Vec<f64>,
    faces: Vec<f32>,
}

impl Sheet {
    /// Recovers the zero-mean and checkerboard-free potential and verifies
    /// both face averages in every cell, including the wrap-around seams.
    /// Components must lie in [−2, 2] T. The mean tolerance of 2e-12 T
    /// applies before rounding the potential to multiples of 2⁻²³ Wb.
    /// Reserves 3 reads and 10 actions per cell in 10 rounds.
    ///
    /// # Errors
    ///
    /// Requires the 64 by 64 by 1 magnetic recording on unit cubes. Refuses
    /// inconsistent averages, insufficient work and unrepresentable fluxes.
    pub fn reconstruct(frame: &Frame, meter: &mut WorkMeter) -> Result<Self, ReconstructionError> {
        let b = field(frame, [64, 64, 1], meter, 10)?;
        let potential = invert(b)?;
        let faces = staggered(&potential, b)?;
        Ok(Self { potential, faces })
    }

    /// Axial potential in Wb at 64 by 64 periodic vertices, x fastest.
    pub fn potential(&self) -> &[f64] {
        &self.potential
    }

    /// Potential difference in Wb along the even-length lower sheet cut.
    /// Both undetermined modes cancel between these two vertices.
    pub fn x_to_o_flux(&self) -> f64 {
        self.potential[at(32, 16)] - self.potential[at(0, 16)]
    }

    /// Oriented fluxes in [`crate::geom::FaceField`] block order.
    pub fn face_fluxes(&self) -> &[f32] {
        &self.faces
    }

    /// Signed increments of the quantized potential on the periodic sheet.
    /// Positive x edges (64 × 65) precede positive y edges (65 × 64).
    /// The clockwise rotation (dy, -dx) gives the in-plane flux.
    pub fn planar_increments(&self) -> impl ExactSizeIterator<Item = f32> + '_ {
        (0..2 * FACES).map(|i| {
            if i < FACES {
                -self.faces[FACES + i]
            } else {
                self.faces[i - FACES]
            }
        })
    }

    /// Recorded axial field in T, rounded once to binary32.
    pub fn axial_field(&self) -> &[f32] {
        &self.faces[2 * FACES..2 * FACES + CELLS]
    }
}

fn at(x: usize, y: usize) -> usize {
    x % SIDE + SIDE * (y % SIDE)
}

fn invert(b: &[[f64; 3]]) -> Result<Vec<f64>, ReconstructionError> {
    let mut a = storage(CELLS)?;
    a.resize(CELLS, 0.);
    // Bx - By and Bx + By are the potential rises along the two
    // diagonals. A zigzag visits each parity of the first row separately.
    for x in 0..SIDE - 2 {
        a[x + 2] = a[x] + (b[x][0] - b[x][1]) - (b[x + 1][0] + b[x + 1][1]);
    }
    for y in 0..SIDE - 1 {
        for x in 0..SIDE {
            let i = at(x, y);
            a[at(x + 1, y + 1)] = a[i] + (b[i][0] - b[i][1]);
        }
    }
    let parity = |i: usize| (i + i / SIDE) % 2;
    let mut sums = [ExactSum64::ZERO; 2];
    for (i, &value) in a.iter().enumerate() {
        sums[parity(i)]
            .add(value)
            .map_err(|_| ReconstructionError::Range)?;
    }
    let mean = sums.map(|v| v.to_f64() / (CELLS / 2) as f64);
    for (i, value) in a.iter_mut().enumerate() {
        *value -= mean[parity(i)];
    }
    for y in 0..SIDE {
        for x in 0..SIDE {
            let i = at(x, y);
            let lo = a[i];
            let right = a[at(x + 1, y)];
            let up = a[at(x, y + 1)];
            let hi = a[at(x + 1, y + 1)];
            if !matches_mean(b[i][0], &[up, -lo, hi, -right])?
                || !matches_mean(b[i][1], &[lo, -right, up, -hi])?
            {
                return Err(ReconstructionError::Inconsistent(i));
            }
        }
    }
    Ok(a)
}

fn staggered(a: &[f64], b: &[[f64; 3]]) -> Result<Vec<f32>, ReconstructionError> {
    let mut faces = storage(2 * FACES + 2 * CELLS)?;
    for y in 0..SIDE {
        for x in 0..=SIDE {
            faces.push(flux(ticks(a[at(x, y + 1)]) - ticks(a[at(x, y)]))?);
        }
    }
    for y in 0..=SIDE {
        for x in 0..SIDE {
            faces.push(flux(ticks(a[at(x, y)]) - ticks(a[at(x + 1, y)]))?);
        }
    }
    for &[_, _, bz] in b {
        let value = bz as f32;
        if value == 0. && bz != 0. {
            return Err(ReconstructionError::Range);
        }
        faces.push(value);
    }
    faces.extend_from_within(2 * FACES..);
    Ok(faces)
}

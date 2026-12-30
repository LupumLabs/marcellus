//! Restore the invisible alternating modes of a packet from three lines.

use super::pins::{COUNT, PacketPins, address};
use super::{Failure, N, NX, NY, NZ, Packet, Potential, Vector, next, sign, storage};
use crate::mhd::{Observation, ReconstructionError};
use alloc::vec::Vec;
use hce::{ExactSum64, WorkMeter, WorkUsage};

/// Lower-face fluxes in Wb for numerical comparison with native CT frames.
/// These binary64 faces retain the recorded modes. Rounding may leave
/// a small net flux. Use [`Self::display`] for an exactly closed display field.
pub struct RecoveredPacket {
    faces: Vec<Vector>,
    error: f64,
}

impl RecoveredPacket {
    /// All three lower faces of each periodic cell, in x-fastest order.
    pub fn lower_faces(&self) -> &[[f64; 3]] {
        &self.faces
    }

    /// Outward absolute error bound per face in Wb.
    ///
    /// Assumes nearest binary64 cell averages, a valid reported divergence
    /// ceiling and matching native line samples. This is a numerical bound
    /// on stored faces, with no restart or solver certification authority.
    pub const fn max_error(&self) -> f64 {
        self.error
    }
}

/// Exactly closed binary32 display of a packet with known line samples.
/// The bound includes the final projection and display quantization.
pub struct PinnedPacket {
    packet: Packet,
    displacement: f64,
    error: f64,
}

impl PinnedPacket {
    /// Oriented fluxes in [`crate::geom::FaceField`] block order.
    pub fn face_fluxes(&self) -> &[f32] {
        self.packet.face_fluxes()
    }

    /// Outward bound in Wb on the change from the recovered lower
    /// faces to the closed display, including display quantization.
    pub const fn display_displacement(&self) -> f64 {
        self.displacement
    }

    /// Conditional absolute face error in Wb, with the same assumptions as
    /// [`RecoveredPacket::max_error`]. This does not bound path positions.
    pub const fn max_error(&self) -> f64 {
        self.error
    }
}

impl RecoveredPacket {
    /// Projects the corrected faces onto a periodic integer curl. Measures
    /// the largest displacement on any face before extending the bound.
    /// Reserves 16 rounds, six reads and 16 actions per cell.
    ///
    /// # Errors
    ///
    /// Refuses insufficient work, allocation failure or unrepresentable flux.
    pub fn display(&self, meter: &mut WorkMeter) -> Result<PinnedPacket, ReconstructionError> {
        meter
            .charge(WorkUsage {
                read_words: (6 * N) as u64,
                rounds: 16,
                actions: (16 * N) as u64,
            })
            .map_err(Failure::Budget)?;
        let potential = Potential::periodic(&self.faces)?;
        let packet = Packet {
            faces: potential.display()?,
        };
        let mut delta = ExactSum64::ZERO;
        // Seam replicas have exactly the lower face's bit pattern.
        let mut start = 0;
        for d in 0..3 {
            let nx = NX + usize::from(d == 0);
            let ny = NY + usize::from(d == 1);
            for (i, original) in self.faces.iter().enumerate() {
                let index = i % NX + nx * (i / NX % NY + ny * (i / (NX * NY)));
                let mut change = ExactSum64::ZERO;
                change
                    .add_slice(&[f64::from(packet.faces[start + index]), -original[d]])
                    .map_err(|_| Failure::Range)?;
                delta = delta.max(abs(change)?);
            }
            start += nx * ny * (NZ + usize::from(d == 2));
        }
        let displacement = delta.to_f64_bounds().1;
        delta.add(self.error).map_err(|_| Failure::Range)?;
        Ok(PinnedPacket {
            packet,
            displacement,
            error: delta.to_f64_bounds().1,
        })
    }
}

impl PacketPins {
    /// Sums the stored potential terms and all three alternating corrections
    /// exactly before rounding each face once.
    /// The caller is responsible for authenticating the samples as part of
    /// the same recording as the observation. Reserves 34 rounds, six
    /// reads and 38 actions per cell plus one read and action per pin.
    ///
    /// # Errors
    ///
    /// Refuses sheets, inconsistent or excessive fields and insufficient work.
    pub fn recover(
        &self,
        obs: &Observation<'_>,
        meter: &mut WorkMeter,
    ) -> Result<RecoveredPacket, ReconstructionError> {
        let samples = self.get(obs.run(), obs.step()).ok_or(Failure::Grid)?;
        let b = obs.magnetic();
        meter
            .charge(WorkUsage {
                read_words: (COUNT + 6 * N) as u64,
                rounds: 34,
                actions: (COUNT + 38 * N) as u64,
            })
            .map_err(Failure::Budget)?;
        let potential = Potential::from_cells(b)?;
        let faces = correct(&potential, samples)?;
        let error = bound(&faces, b, obs.report().max_div_b)?;
        Ok(RecoveredPacket { faces, error })
    }
}

fn correct(potential: &Potential, samples: &[f64; COUNT]) -> Result<Vec<Vector>, Failure> {
    // The sampled curl can lose small terms against the guide. Preserve
    // its signed stencil through cancellation with the destination curl.
    let differences: [_; COUNT] = core::array::from_fn(|column| {
        let (d, i) = address(column);
        let [g, a, b, c, e] = potential.terms(i, d);
        [samples[column], -g, -a, -b, -c, -e]
    });
    let mut output = storage(N)?;
    for z in 0..NZ {
        for y in 0..NY {
            for x in 0..NX {
                let i = x + NX * (y + NY * z);
                let mut exact = [ExactSum64::ZERO; 3];
                for (d, total) in exact.iter_mut().enumerate() {
                    total
                        .add_slice(&potential.terms(i, d))
                        .map_err(|_| Failure::Range)?;
                }
                // A mode alternates along both affected normals. Its
                // opposite signs preserve divergence as well as cell means.
                let mut transfer =
                    |from: usize, to: usize, scale: f64, column: usize| -> Result<(), Failure> {
                        for value in differences[column] {
                            exact[from].sub(scale * value).map_err(|_| Failure::Range)?;
                            exact[to].add(scale * value).map_err(|_| Failure::Range)?;
                        }
                        Ok(())
                    };
                transfer(0, 1, sign(x + y), z)?;
                transfer(0, 2, sign(x + z), NZ + y)?;
                if x != 0 {
                    // Subtract the shared y-normal origin already set by
                    // the first transfer. The x tail starts at x = 1.
                    transfer(2, 1, sign(y + z), NZ + NY + x - 1)?;
                    transfer(1, 2, sign(x + y + z), 0)?;
                }
                let face = exact.map(|v| v.to_f64());
                if face.iter().any(|v| v.abs() > 2.) {
                    return Err(Failure::Range);
                }
                output.push(face);
            }
        }
    }
    Ok(output)
}

// With the sample lines fixed, the maximum face residual is bounded by
// (6 + 2x + 3y + 2z) times the pair residual plus twice the net residual.
// Here a pair residual is twice the mean error. In the packet_error
// inequality the y component dominates, with x, z and y contributing
// 2, 2 and 3 such residuals per step. Measure after rounding the faces.
fn bound(faces: &[Vector], cells: &[Vector], ceiling: f64) -> Result<f64, Failure> {
    let mut pair = ExactSum64::ZERO;
    let mut net = ExactSum64::ZERO;
    for (i, measured) in cells.iter().enumerate() {
        let mut outflow = ExactSum64::ZERO;
        for (d, &v) in measured.iter().enumerate() {
            let lo = faces[i][d];
            let hi = faces[next(i, d)][d];
            outflow.add_slice(&[hi, -lo]).map_err(|_| Failure::Range)?;
            let mut residual = ExactSum64::ZERO;
            residual
                .add_slice(&[lo, hi, -v, -v])
                .map_err(|_| Failure::Range)?;
            let mut residual = abs(residual)?;
            residual
                .add(v.abs().next_up() - v.abs())
                .map_err(|_| Failure::Range)?;
            pair = pair.max(residual);
        }
        net = net.max(abs(outflow)?);
    }
    net.add(ceiling).map_err(|_| Failure::Range)?;
    let mut limit = net;
    limit.add_exact(&net).map_err(|_| Failure::Range)?;
    const FACTOR: usize = 6 + 2 * (NX - 1) + 3 * (NY - 1) + 2 * (NZ - 1);
    limit
        .add_product(FACTOR as f64, pair.to_f64_bounds().1)
        .map_err(|_| Failure::Range)?;
    Ok(limit.to_f64_bounds().1)
}

fn abs(mut x: ExactSum64) -> Result<ExactSum64, Failure> {
    if x.is_negative() {
        x.negate().map_err(|_| Failure::Range)?;
    }
    Ok(x)
}

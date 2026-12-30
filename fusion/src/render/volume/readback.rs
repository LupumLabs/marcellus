//! Verify the complete storage binding before releasing a single pixel.

use super::{Integration, SHAPE, VolumeDraw, VolumeError};
use core::fmt;

/// Device-reported and host-detected failures of one optical ray.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum WalkError {
    /// The shared visit and trial cap was exhausted.
    Work,
    /// A minimum-width interval still missed the adaptive target.
    Refinement,
    /// Traversal did not advance to the expected next cell.
    Traversal,
    /// Covered distance does not match the clipped chord.
    Coverage,
    /// Missing, displaced or malformed completion record.
    Record,
    /// Counts are inconsistent with the admitted work.
    Counts,
    /// Invalid numeric response.
    Radiance,
}

impl fmt::Display for WalkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Work => "work cap exhausted",
            Self::Refinement => "refinement limit reached",
            Self::Traversal => "unresolved crossing",
            Self::Coverage => "incomplete ray coverage",
            Self::Record => "invalid completion record",
            Self::Counts => "inconsistent work counts",
            Self::Radiance => "invalid optical response",
        })
    }
}
impl core::error::Error for WalkError {}

/// A linear-light response before background, bloom and encoding.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct OpticalPixel {
    /// Integrated red, green and blue emission.
    pub emission: [f32; 3],
    /// Scalar optical depth. Background attenuation multiplies this by
    /// 0.93, 1.04 and 1.23 respectively before negative exponentiation.
    pub depth: f32,
    /// Covered physical path in unit spacings.
    pub distance: f32,
    /// Estimated source variation accumulated over accepted intervals.
    pub estimate: f32,
    /// Total brick and cell visits.
    pub visits: u32,
    /// All quadrature trials, including refinements.
    pub trials: u32,
    /// Accepted source samples.
    pub accepted: u32,
    /// Simplex chords outside skipped bricks.
    pub chords: u32,
    /// Visits to empty bricks.
    pub skips: u32,
}

/// An immutable, validated output binding. No device resource is retained.
pub struct VolumeImage<'a> {
    extent: [u32; 2],
    records: &'a [[u8; 48]],
}

impl VolumeImage<'_> {
    /// Physical pixel dimensions of the admitted view.
    pub const fn extent(&self) -> [u32; 2] {
        self.extent
    }
    /// Decode the checked records in row-major order.
    pub fn pixels(&self) -> impl ExactSizeIterator<Item = OpticalPixel> + '_ {
        self.records.iter().map(|row| parse(row).0)
    }
}

impl VolumeDraw<'_> {
    /// Consume the reservation after a single dispatch. The host must
    /// supply fresh output from that submission. Completion checks detect
    /// missing writes and structural failures, not the origin of the data.
    ///
    /// # Errors
    ///
    /// Refuses wrong-sized, incomplete or inconsistent output, even
    /// when only the last ray failed. Retry with a new draw plan.
    pub fn finish<'r>(self, bytes: &'r [u8]) -> Result<VolumeImage<'r>, VolumeError> {
        if bytes.len() != self.output_bytes() {
            return Err(VolumeError::Size);
        }
        let (records, _) = bytes.as_chunks::<48>();
        for (index, (record, ray)) in records.iter().zip(&self.view.rays).enumerate() {
            self.validate(index, record, ray)
                .map_err(|reason| VolumeError::Pixel { index, reason })?;
        }
        Ok(VolumeImage {
            extent: self.view.extent,
            records,
        })
    }

    fn validate(&self, index: usize, record: &[u8; 48], ray: &[f32; 8]) -> Result<(), WalkError> {
        let (p, status, skips) = parse(record);
        match status {
            1. => return Err(WalkError::Work),
            2. => return Err(WalkError::Refinement),
            3. => return Err(WalkError::Traversal),
            4. => return Err(WalkError::Coverage),
            5. => return Err(WalkError::Radiance),
            _ if status != -((index + 1) as f32) => return Err(WalkError::Record),
            _ => {}
        }
        if ray[3] == 0. {
            return if record[..44].iter().all(|&v| v == 0) {
                Ok(())
            } else {
                Err(WalkError::Record)
            };
        }
        let cap = u32::from(self.style.max_work);
        let (cells, bricks) = crossing_limits(ray);
        if !(1..=cells).contains(&p.visits)
            || p.visits > cap
            || p.trials > cap - p.visits
            || p.accepted > p.trials
            || p.skips > p.visits.min(bricks)
            || p.skips as f32 != skips
            || (!self.style.skip_empty && p.skips != 0)
        {
            return Err(WalkError::Counts);
        }
        let visited = p.visits - p.skips;
        // Each luminous chord has a full binary tree of trials. Every
        // split adds one rejected trial and one additional leaf.
        if !(visited..=4 * visited).contains(&p.chords)
            || (p.trials > 0 && p.trials >= 2 * p.accepted)
            || 2 * p.accepted - p.trials > p.chords
            || (matches!(self.style.integration, Integration::Fixed) && p.accepted != p.trials)
        {
            return Err(WalkError::Counts);
        }
        // The admitted direction is unit to within eight binary32 epsilons.
        let expected = ray[3];
        let longest = ray[4].abs().max(ray[5].abs()).max(ray[6].abs());
        if expected * longest > (p.visits + 3 * p.skips) as f32 + 1e-4 {
            return Err(WalkError::Counts);
        }
        if !p.distance.is_normal() || (p.distance - expected).abs() > 3e-5 * expected {
            return Err(WalkError::Coverage);
        }
        if !(0.0..=10. * p.distance).contains(&p.depth)
            || p.depth.is_subnormal()
            || (p.accepted == 0) != (p.depth == 0.)
            || (p.accepted == 0 && (p.emission != [0.; 3] || p.estimate != 0.))
        {
            return Err(WalkError::Radiance);
        }
        // Each color integrates against its own attenuation. Allow for
        // binary32 exponentials, interval arithmetic and up to 512 sums.
        const ROUNDING: f64 = 1.0002;
        let depth = f64::from(p.depth);
        let absorption = [0.93, 1.04, 1.23].map(|b| absorbed_ceiling(b * depth));
        // A device may flush a subnormal channel to zero.
        let floor = 0.01 * p.depth.min(1.);
        let lower = if floor.is_normal() { floor } else { 0. };
        for ((channel, alpha), source) in
            p.emission.into_iter().zip(absorption).zip([1., 0.94, 0.81])
        {
            if !(f64::from(lower)..=ROUNDING * source * alpha).contains(&f64::from(channel)) {
                return Err(WalkError::Radiance);
            }
        }
        // For depth u each band's weight density is at most
        // 1.23 exp(-0.93 u). Accepted intervals partition the ray and
        // their length fractions sum to at most one.
        let influence = (absorption[0] * (1.23 / 0.93)).min(f64::from(p.accepted));
        let allowance = match self.style.integration {
            Integration::Fixed => influence,
            Integration::Adaptive { target } => {
                influence.min(f64::from(target) * (0.8 * influence + 0.2))
            }
        };
        if !(0.0..=ROUNDING * allowance).contains(&f64::from(p.estimate)) {
            return Err(WalkError::Radiance);
        }
        Ok(())
    }
}

// A plane can advance the walk at most once. Count reachable interior
// planes on each axis, allowing for rounding of the GPU hit quotient.
fn crossing_limits(ray: &[f32; 8]) -> (u32, u32) {
    let mut cells = 1;
    let mut bricks = 1;
    for (axis, samples) in SHAPE.into_iter().enumerate() {
        let d = f64::from(ray[4 + axis]);
        if d == 0. {
            continue;
        }
        let x = f64::from(ray[axis]);
        // Reflect around the padded brick grid, keeping its planes at
        // multiples of four. The far box wall never enters another cell.
        let (start, last_plane) = if d > 0. {
            (x, samples - 2)
        } else {
            (f64::from(samples) - x, samples - 1)
        };
        let reach = d.abs() * f64::from(ray[3]) * (1. + 4. * f64::from(f32::EPSILON));
        let first = start as u32;
        let last = ((start + reach) as u32).min(last_plane).max(first);
        cells += last - first;
        bricks += last / 4 - first / 4;
    }
    (cells, bricks)
}

// On [0, 1] the seventh-order alternating sum bounds 1 - exp(-x)
// from above. Doubling preserves order without subtracting near-equals.
fn absorbed_ceiling(depth: f64) -> f64 {
    if depth >= 16. {
        return 1.;
    }
    let x = depth / 16.;
    let mut alpha = 1.;
    for i in (2..=7).rev() {
        alpha = 1. - x * alpha / f64::from(i);
    }
    alpha *= x;
    for _ in 0..4 {
        alpha *= 2. - alpha;
    }
    alpha
}

fn parse(record: &[u8; 48]) -> (OpticalPixel, f32, f32) {
    let (words, _) = record.as_chunks::<4>();
    let u = |i: usize| u32::from_le_bytes(words[i]);
    let f = |i| f32::from_bits(u(i));
    let pixel = OpticalPixel {
        emission: [f(0), f(1), f(2)],
        depth: f(3),
        visits: u(4),
        trials: u(5),
        accepted: u(6),
        chords: u(7),
        distance: f(8),
        estimate: f(9),
        skips: f(10) as u32,
    };
    (pixel, f(11), f(10))
}

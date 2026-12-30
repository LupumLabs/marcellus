//! Complex discrete Fourier transform on the periodic grid. It uses no platform math library or
//! CPU-specific kernel, so its results do not depend on the target.

use std::array;

use num_complex::Complex64;

use super::{HallCtBudget, HallCtError, try_vec_filled};
use crate::portable::sin_cos_turns;

/// Largest prime handled by a direct butterfly. A longer prime uses a chirp convolution.
const MAX_RADIX: usize = 13;

/// Unnormalized transform along all three axes of a field of flux-like rows.
#[derive(Clone, Debug)]
pub(crate) struct Fourier3 {
    extents: [usize; 3],
    /// Tables of each axis. A transform builds the missing ones.
    axes: [Option<Line>; 3],
    line: Vec<Complex64>,
    scratch: Vec<Complex64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Direction {
    /// Kernel `exp(-2 pi i j k / n)`.
    Forward,
    /// Kernel `exp(2 pi i j k / n)`.
    Inverse,
}

impl Fourier3 {
    /// A transform with all tables built, so that later calls do not allocate.
    pub(crate) fn new(extents: [usize; 3]) -> Result<Self, HallCtError> {
        let mut fourier = Self::on_demand(extents);
        for axis in 0..3 {
            fourier.build(axis)?;
        }
        Ok(fourier)
    }

    /// A transform that builds the tables of an axis only after the budget has covered its first
    /// pass. This suits a single metered call.
    pub(crate) const fn on_demand(extents: [usize; 3]) -> Self {
        Self {
            extents,
            axes: [None, None, None],
            line: Vec::new(),
            scratch: Vec::new(),
        }
    }

    fn build(&mut self, axis: usize) -> Result<(), HallCtError> {
        let line = Line::new(self.extents[axis])?;
        for (buffer, len) in [
            (&mut self.line, line.len),
            (&mut self.scratch, line.scratch_len()),
        ] {
            if buffer.len() < len {
                *buffer = try_vec_filled(len, Complex64::ZERO)?;
            }
        }
        self.axes[axis] = Some(line);
        Ok(())
    }

    /// Transform the `active` components of `field`, stored with x fastest. Charges one pass over
    /// the sites per radix-two level, rounded up, for each axis and active component.
    pub(crate) fn transform(
        &mut self,
        direction: Direction,
        field: &mut [[Complex64; 3]],
        active: [bool; 3],
        mut budget: Option<&mut HallCtBudget>,
    ) -> Result<(), HallCtError> {
        let sites = field.len() as u64;
        let mut stride = 1;
        for axis in 0..3 {
            let n = self.extents[axis];
            if n == 1 {
                continue;
            }
            let cost = sites
                .checked_mul(u64::from((n - 1).ilog2() + 1))
                .ok_or(HallCtError::SiteCountOverflow)?;
            for a in (0..3).filter(|&a| active[a]) {
                if let Some(budget) = budget.as_deref_mut() {
                    budget.charge(cost)?;
                }
                if self.axes[axis].is_none() {
                    self.build(axis)?;
                }
                let kernel = self.axes[axis].as_ref().expect("built above");
                let line = &mut self.line[..n];
                for (i, slab) in field.chunks_exact_mut(n * stride).enumerate() {
                    if i != 0
                        && i.is_multiple_of(256)
                        && let Some(budget) = budget.as_deref()
                    {
                        budget.check_cancellation()?;
                    }
                    for offset in 0..stride {
                        for (j, x) in line.iter_mut().enumerate() {
                            *x = slab[offset + j * stride][a];
                        }
                        kernel.run(direction, line, &mut self.scratch);
                        for (j, &x) in line.iter().enumerate() {
                            slab[offset + j * stride][a] = x;
                        }
                    }
                }
            }
            stride *= n;
        }
        Ok(())
    }
}

/// One-dimensional transform of a fixed length.
#[derive(Clone, Debug)]
struct Line {
    len: usize,
    kernel: Kernel,
}

#[derive(Clone, Debug)]
enum Kernel {
    Butterflies(Butterflies),
    Chirp(Chirp),
}

impl Line {
    fn new(len: usize) -> Result<Self, HallCtError> {
        let kernel = match Butterflies::new(len)? {
            Some(kernel) => Kernel::Butterflies(kernel),
            None => Kernel::Chirp(Chirp::new(len)?),
        };
        Ok(Self { len, kernel })
    }

    fn scratch_len(&self) -> usize {
        match &self.kernel {
            Kernel::Butterflies(_) => self.len,
            Kernel::Chirp(chirp) => 2 * chirp.filter.len(),
        }
    }

    fn run(&self, direction: Direction, line: &mut [Complex64], scratch: &mut [Complex64]) {
        // The inverse is the forward transform between two conjugations.
        let conjugate = |line: &mut [Complex64]| {
            if direction == Direction::Inverse {
                line.iter_mut().for_each(|x| x.im = -x.im);
            }
        };
        conjugate(line);
        match &self.kernel {
            Kernel::Butterflies(kernel) => kernel.forward(line, &mut scratch[..self.len]),
            Kernel::Chirp(kernel) => kernel.forward(line, scratch),
        }
        conjugate(line);
    }
}

/// Mixed-radix Stockham transform for a length whose prime factors are at most [`MAX_RADIX`].
#[derive(Clone, Debug)]
struct Butterflies {
    radices: Vec<usize>,
    /// `exp(-2 pi i k / n)`.
    roots: Vec<Complex64>,
}

impl Butterflies {
    fn new(len: usize) -> Result<Option<Self>, HallCtError> {
        let mut rest = len;
        let mut radices = Vec::new();
        for radix in [4, 2, 3, 5, 7, 11, MAX_RADIX] {
            while rest.is_multiple_of(radix) {
                radices
                    .try_reserve(1)
                    .map_err(|_| HallCtError::Allocation)?;
                radices.push(radix);
                rest /= radix;
            }
        }
        if rest != 1 {
            return Ok(None);
        }
        let mut roots = try_vec_filled(len, Complex64::ZERO)?;
        for (k, root) in roots.iter_mut().enumerate() {
            let (sin, cos) = sin_cos_turns(k as f64 / len as f64);
            *root = Complex64::new(cos, -sin);
        }
        Ok(Some(Self { radices, roots }))
    }

    fn forward(&self, line: &mut [Complex64], work: &mut [Complex64]) {
        let (mut from, mut to) = (line, work);
        let mut stride = 1;
        for &radix in &self.radices {
            match radix {
                2 => self.pass::<2>(stride, from, to),
                3 => self.pass::<3>(stride, from, to),
                4 => self.pass::<4>(stride, from, to),
                5 => self.pass::<5>(stride, from, to),
                7 => self.pass::<7>(stride, from, to),
                11 => self.pass::<11>(stride, from, to),
                MAX_RADIX => self.pass::<MAX_RADIX>(stride, from, to),
                _ => unreachable!("radices come from the list in `new`"),
            }
            stride *= radix;
            std::mem::swap(&mut from, &mut to);
        }
        if !self.radices.len().is_multiple_of(2) {
            // The last pass wrote to the scratch half, which is now `from`.
            to.copy_from_slice(from);
        }
    }

    /// One decimation-in-frequency pass. `stride` is the product of the earlier radices.
    fn pass<const P: usize>(&self, stride: usize, from: &[Complex64], to: &mut [Complex64]) {
        let step = self.roots.len() / (stride * P);
        for q in 0..step {
            for t in 0..stride {
                let y = self.butterfly::<P>(array::from_fn(|j| from[t + stride * (q + step * j)]));
                to[t + stride * P * q] = y[0];
                for r in 1..P {
                    let twiddled = if q == 0 {
                        y[r]
                    } else {
                        y[r] * self.roots[q * r * stride]
                    };
                    to[t + stride * (P * q + r)] = twiddled;
                }
            }
        }
    }

    fn butterfly<const P: usize>(&self, x: [Complex64; P]) -> [Complex64; P] {
        let mut y = x;
        match P {
            2 => (y[0], y[1]) = (x[0] + x[1], x[0] - x[1]),
            4 => {
                let (a, b) = (x[0] + x[2], x[0] - x[2]);
                let (c, d) = (x[1] + x[3], x[1] - x[3]);
                let d = Complex64::new(d.im, -d.re);
                (y[0], y[1], y[2], y[3]) = (a + c, b + d, a - c, b - d);
            }
            _ => {
                let unit = self.roots.len() / P;
                for (r, y) in y.iter_mut().enumerate() {
                    *y = (1..P).fold(x[0], |sum, j| sum + x[j] * self.roots[unit * (j * r % P)]);
                }
            }
        }
        y
    }
}

/// Bluestein transform for any length, as a cyclic convolution of power-of-two length.
#[derive(Clone, Debug)]
struct Chirp {
    /// `exp(-pi i k^2 / n)`.
    chirp: Vec<Complex64>,
    /// Transform of the conjugate chirp, divided by its own length.
    filter: Vec<Complex64>,
    convolution: Butterflies,
}

impl Chirp {
    fn new(len: usize) -> Result<Self, HallCtError> {
        let size = len
            .checked_mul(2)
            .and_then(usize::checked_next_power_of_two)
            .filter(|n| n.checked_mul(2).is_some())
            .ok_or(HallCtError::SiteCountOverflow)?;
        let mut chirp = try_vec_filled(len, Complex64::ZERO)?;
        for (k, x) in chirp.iter_mut().enumerate() {
            // Reduce k^2 modulo 2n first, so the angle stays accurate.
            let square = (k as u128).pow(2) % (2 * len as u128);
            let (sin, cos) = sin_cos_turns(square as f64 / (2.0 * len as f64));
            *x = Complex64::new(cos, -sin);
        }
        let convolution = Butterflies::new(size)?.expect("a power of two has small factors");
        let mut filter = try_vec_filled(size, Complex64::ZERO)?;
        for (k, x) in chirp.iter().enumerate() {
            filter[k] = x.conj() / size as f64;
            filter[(size - k) % size] = filter[k];
        }
        convolution.forward(&mut filter, &mut try_vec_filled(size, Complex64::ZERO)?);
        Ok(Self {
            chirp,
            filter,
            convolution,
        })
    }

    fn forward(&self, line: &mut [Complex64], scratch: &mut [Complex64]) {
        let (padded, work) = scratch[..2 * self.filter.len()].split_at_mut(self.filter.len());
        padded.fill(Complex64::ZERO);
        for ((p, &x), c) in padded.iter_mut().zip(&*line).zip(&self.chirp) {
            *p = x * c;
        }
        self.convolution.forward(padded, work);
        // Conjugating the product makes the next forward transform an inverse one.
        for (p, f) in padded.iter_mut().zip(&self.filter) {
            *p = (*p * f).conj();
        }
        self.convolution.forward(padded, work);
        for ((x, p), c) in line.iter_mut().zip(&*padded).zip(&self.chirp) {
            *x = p.conj() * c;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hall_ct::CancelToken;

    fn sample(n: usize) -> Vec<Complex64> {
        (0..n)
            .map(|i| {
                let bits = (i as u32).wrapping_mul(2_654_435_761).rotate_left(9);
                let (hi, lo) = (f64::from(bits >> 16), f64::from(bits & 0xffff));
                Complex64::new(hi / 32768.0 - 1.0, lo / 32768.0 - 1.0)
            })
            .collect()
    }

    fn direct(x: &[Complex64], sign: f64) -> Vec<Complex64> {
        let n = x.len();
        (0..n)
            .map(|k| {
                x.iter().enumerate().fold(Complex64::ZERO, |sum, (j, &x)| {
                    let (sin, cos) = sin_cos_turns((j * k % n) as f64 / n as f64);
                    sum + x * Complex64::new(cos, sign * sin)
                })
            })
            .collect()
    }

    #[test]
    fn every_length_matches_the_definition() {
        for n in (1..=130).chain([169, 211, 256, 257, 360, 509, 1024]) {
            let line = Line::new(n).unwrap();
            let mut scratch = vec![Complex64::new(f64::NAN, f64::NAN); line.scratch_len()];
            let input = sample(n);
            let size = input.iter().map(|x| x.norm_sqr()).sum::<f64>().sqrt();
            for (direction, sign) in [(Direction::Forward, -1.0), (Direction::Inverse, 1.0)] {
                let mut x = input.clone();
                line.run(direction, &mut x, &mut scratch);
                for (k, (x, y)) in x.iter().zip(direct(&input, sign)).enumerate() {
                    let error = (x - y).norm_sqr().sqrt();
                    assert!(
                        error <= 1e-14 * (n as f64).sqrt() * size.max(1.0),
                        "{n} {k} {error}"
                    );
                }
            }
        }
    }

    // Covers the chirp convolution, which the grids of the seeded episodes never reach.
    #[test]
    fn reference_bits() {
        let mut hash = crate::sha256::Sha256::new();
        for extents in [[17, 1, 1], [3, 23, 2], [211, 1, 1], [4, 6, 10], [1, 13, 77]] {
            let flat = sample(3 * extents.iter().product::<usize>());
            let mut field: Vec<[Complex64; 3]> = flat.as_chunks().0.to_vec();
            let mut fourier = Fourier3::new(extents).unwrap();
            for direction in [Direction::Forward, Direction::Inverse] {
                fourier
                    .transform(direction, &mut field, [true; 3], None)
                    .unwrap();
                for x in field.iter().flatten().flat_map(|x| [x.re, x.im]) {
                    hash.update(&x.to_bits().to_le_bytes());
                }
            }
        }
        let digest: String = hash.finalize()[..8]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(digest, "d923d168a260966d");
    }

    #[test]
    fn refused_transform_builds_no_tables() {
        let mut field = vec![[Complex64::ONE; 3]; 211];
        let token = CancelToken::new();
        token.cancel();
        for mut budget in [
            HallCtBudget::new(100),
            HallCtBudget::with_cancellation(u64::MAX, token),
        ] {
            let mut fourier = Fourier3::on_demand([211, 1, 1]);
            fourier
                .transform(Direction::Forward, &mut field, [true; 3], Some(&mut budget))
                .unwrap_err();
            assert_eq!(budget.spent(), 0);
            assert!(fourier.axes.iter().all(Option::is_none));
        }
        assert!(field.iter().flatten().all(|&x| x == Complex64::ONE));
    }

    #[test]
    fn tables_built_on_demand_give_the_same_bits() {
        let extents = [5, 17, 4];
        let flat = sample(3 * extents.iter().product::<usize>());
        let [eager, lazy] = [
            Fourier3::new(extents).unwrap(),
            Fourier3::on_demand(extents),
        ]
        .map(|mut fourier| {
            let mut field: Vec<[Complex64; 3]> = flat.as_chunks().0.to_vec();
            let mut budget = HallCtBudget::new(1 << 20);
            fourier
                .transform(
                    Direction::Forward,
                    &mut field,
                    [true, false, true],
                    Some(&mut budget),
                )
                .unwrap();
            (field, budget.spent())
        });
        assert_eq!(eager, lazy);
    }

    #[test]
    fn grid_round_trip_leaves_inactive_components_alone() {
        let extents = [3, 17, 4];
        let sites = extents.iter().product::<usize>();
        let flat = sample(3 * sites);
        let field: Vec<[Complex64; 3]> = flat.as_chunks().0.to_vec();
        let mut fourier = Fourier3::new(extents).unwrap();
        let mut x = field.clone();
        let active = [true, false, true];
        fourier
            .transform(Direction::Forward, &mut x, active, None)
            .unwrap();
        assert_ne!(x[1][0], field[1][0]);
        fourier
            .transform(Direction::Inverse, &mut x, active, None)
            .unwrap();
        for (x, y) in x.iter().zip(&field) {
            assert_eq!(x[1], y[1]);
            for a in [0, 2] {
                assert!((x[a] / sites as f64 - y[a]).norm_sqr() < 1e-28);
            }
        }
    }

    #[test]
    fn transform_bills_radix_two_levels_for_active_components() {
        let mut budget = HallCtBudget::new(1_000);
        let mut field = vec![[Complex64::ONE; 3]; 6 * 4];
        Fourier3::new([6, 1, 4])
            .unwrap()
            .transform(
                Direction::Forward,
                &mut field,
                [true, true, false],
                Some(&mut budget),
            )
            .unwrap();
        // Three levels for length 6 and two for length 4, over 24 sites and two components.
        assert_eq!(budget.spent(), 24 * 2 * (3 + 2));
    }
}

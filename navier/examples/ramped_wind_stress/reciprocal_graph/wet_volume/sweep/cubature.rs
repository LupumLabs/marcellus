//! Uniform period cubature of finite two-dimensional Laurent polynomials.

use super::{I, Rounded, Spectrum, Wave, invalid};
use num_rational::BigRational as Q;
use std::io;

const MAX_GRID: [usize; 2] = [128, 256];

pub(super) struct Grid {
    counts: [usize; 2],
    roots: Vec<[Rounded; 2]>,
}

// Each axis count divides the root table length. Positions are in table units.
#[derive(Clone, Copy)]
pub(super) struct Node<'a> {
    roots: &'a [[Rounded; 2]],
    x: i32,
    y: i32,
}

impl Node<'_> {
    fn phase(self, [kx, ky]: Wave) -> [Rounded; 2] {
        let index = (self.x * kx + self.y * ky).rem_euclid(self.roots.len() as i32);
        self.roots[index as usize]
    }
}

impl Grid {
    pub(super) fn new(harmonic: [usize; 2]) -> io::Result<Self> {
        if harmonic
            .into_iter()
            .zip(MAX_GRID)
            .any(|(bound, max)| bound >= max)
        {
            return Err(invalid(
                "swept Fourier support exceeds the cubature grid bound",
            ));
        }
        // The uniform mean of a Fourier character is zero on this grid unless
        // both indices are multiples of the corresponding axis counts. Since
        // each count exceeds its harmonic bound, only DC passes the cubature.
        let counts = harmonic.map(|bound| (bound + 1).next_power_of_two());
        let roots = roots_of_unity(counts[0].max(counts[1]))?;
        Ok(Self { counts, roots })
    }

    pub(super) fn counts(&self) -> [usize; 2] {
        self.counts
    }

    pub(super) fn mean(&self, mut evaluate: impl FnMut(Node<'_>) -> [Rounded; 2]) -> [Rounded; 2] {
        let [nx, ny] = self.counts;
        let [step_x, step_y] = self.counts.map(|n| self.roots.len() / n);
        let mut totals = [Rounded::ZERO; 2];
        for x in 0..nx {
            let mut row = [Rounded::ZERO; 2];
            for y in 0..ny {
                let node = Node {
                    roots: &self.roots,
                    x: (x * step_x) as i32,
                    y: (y * step_y) as i32,
                };
                for (sum, value) in row.iter_mut().zip(evaluate(node)) {
                    *sum = sum.add(value);
                }
            }
            for (total, sum) in totals.iter_mut().zip(row) {
                *total = total.add(sum);
            }
        }
        // Both counts are powers of two, so the reciprocal is an exact word.
        let reciprocal = Rounded::rational(&Q::new(1.into(), (nx * ny).into()))
            .expect("bounded dyadic cubature weight");
        totals.map(|total| total.multiply(reciprocal))
    }
}

fn roots_of_unity(n: usize) -> io::Result<Vec<[Rounded; 2]>> {
    let one = Rounded::ONE;
    let zero = Rounded::ZERO;
    if n == 1 {
        return Ok(vec![[one, zero]]);
    }
    if n == 2 {
        return Ok(vec![[one, zero], [one.negate(), zero]]);
    }

    // Start at pi/2 and halve the angle until reaching 2*pi/n. All roots
    // and complex products here use the existing directed fixed-point grid.
    let unit = I::integer(1);
    let half = I::exact(&Q::new(1.into(), 2.into()));
    let (mut cosine, mut sine) = (I::default(), unit.clone());
    for _ in 2..n.trailing_zeros() {
        cosine = unit.add(&cosine).multiply(&half).sqrt_nonnegative();
        sine = sine.divide_positive(&cosine.add(&cosine));
    }
    let quarter = n / 4;
    let mut roots = vec![[zero; 2]; n];
    let (mut real, mut imaginary) = (unit, I::default());
    for index in 0..quarter {
        let c = Rounded::from_fixed(&real)?;
        let s = Rounded::from_fixed(&imaginary)?;
        roots[index] = [c, s];
        roots[index + quarter] = [s.negate(), c];
        roots[index + 2 * quarter] = [c.negate(), s.negate()];
        roots[index + 3 * quarter] = [s, c.negate()];

        let next_real = real.multiply(&cosine).subtract(&imaginary.multiply(&sine));
        imaginary = real.multiply(&sine).add(&imaginary.multiply(&cosine));
        real = next_real;
    }
    Ok(roots)
}

pub(super) struct RealSeries {
    dc: Rounded,
    harmonics: Vec<(Wave, [Rounded; 2])>,
}

impl RealSeries {
    pub(super) fn new(field: &Spectrum, root_two: &I) -> io::Result<Self> {
        let [[dc, _], [dc_split, _]] = field.coefficient([0, 0]);
        let dc = Rounded::from_fixed(&I::embed(&[dc, dc_split], root_two))?;
        let mut harmonics = Vec::new();
        let two = I::integer(2);
        for wave in field.waves().filter(|&wave| wave > [0, 0]) {
            let [[a, c], [b, d]] = field.coefficient(wave);
            // Conjugate pairs contribute 2 Re(z exp(i theta)). Keep both
            // normalized phases, including the minus sign on Im(z).
            let real = Rounded::from_fixed(&I::embed(&[a, b], root_two).multiply(&two))?;
            let imaginary = Rounded::from_fixed(&I::embed(&[c, d], root_two).multiply(&two))?;
            harmonics.push((wave, [real, imaginary.negate()]));
        }
        Ok(Self { dc, harmonics })
    }

    pub(super) fn sample(&self, node: Node<'_>) -> Rounded {
        self.harmonics.iter().fold(self.dc, |sum, &(wave, [a, b])| {
            let [cosine, sine] = node.phase(wave);
            sum.add(a.multiply(cosine)).add(b.multiply(sine))
        })
    }
}

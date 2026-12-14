//! Floating-point Fourier moments of the depth primitives for candidate generation.

use crate::{
    moving_graph_kinematics::spectrum::Wave,
    reciprocal_graph::{invalid, wet_volume::successor::expansion::ORDER},
};
use rustfft::{Fft, FftPlanner, num_complex::Complex64};
use std::{array::from_fn, f64::consts::FRAC_1_SQRT_2, io, sync::Arc};

pub(super) type PhaseMoments = [[Vec<f64>; 2]; 2];

pub(super) struct Grid {
    shape: [usize; 2],
    required: Wave,
    forward: [Arc<dyn Fft<f64>>; 2],
    inverse: [Arc<dyn Fft<f64>>; 2],
    coefficients: Vec<Vec<f64>>,
}

pub(super) struct Primitives {
    required: Wave,
    corrections: Vec<Vec<Complex64>>,
}

impl Grid {
    pub(super) fn new(velocity: &[Wave], height: &[Wave], degree: usize) -> Self {
        let limits = |waves: &[Wave]| -> Wave {
            from_fn(|axis| waves.iter().map(|k| k[axis].abs()).max().unwrap_or(0))
        };
        let v = limits(velocity);
        let h = limits(height);
        // Two trial phases for M and K, one test and one trial for B,
        // and three trial phases for G. Only these Fourier words are read.
        let required = from_fn(|axis| (3 * v[axis]).max(v[axis] + h[axis]));
        let order = ORDER.min(degree + 1);
        // No retained wave aliases a harmonic of any displacement power.
        let shape = from_fn(|axis| {
            (order * h[axis] as usize + required[axis] as usize + 1).next_power_of_two()
        });
        let mut planner = FftPlanner::new();
        let forward = shape.map(|n| planner.plan_fft_forward(n));
        let inverse = shape.map(|n| planner.plan_fft_inverse(n));
        // The flat part of each primitive is accounted for analytically.
        let coefficients = (1..=degree + 1)
            .map(|exponent| {
                let mut binomial = 1;
                (1..=order.min(exponent))
                    .map(|n| {
                        binomial = binomial * (exponent - n + 1) / n;
                        binomial as f64 / exponent as f64
                    })
                    .collect()
            })
            .collect();
        Self {
            shape,
            required,
            forward,
            inverse,
            coefficients,
        }
    }

    fn index(&self, wave: Wave) -> usize {
        let [x, y] = from_fn(|axis| wave[axis].rem_euclid(self.shape[axis] as i32) as usize);
        x * self.shape[1] + y
    }

    pub(super) fn primitives(
        &self,
        waves: &[Wave],
        heights: &[f64],
        depth: f64,
    ) -> io::Result<Primitives> {
        let [nx, ny] = self.shape;
        let nodes = nx * ny;
        let mut data = vec![Complex64::default(); nodes];
        let scratch_len = self
            .forward
            .iter()
            .chain(&self.inverse)
            .map(|plan| plan.get_inplace_scratch_len())
            .max()
            .unwrap();
        let mut scratch = vec![Complex64::default(); scratch_len];
        let mut column = vec![Complex64::default(); nx];
        for (&wave, &[cosine, sine]) in waves.iter().zip(heights.as_chunks::<2>().0) {
            let coefficient = Complex64::new(cosine, -sine) * (FRAC_1_SQRT_2 / depth);
            data[self.index(wave)] = coefficient;
            data[self.index(wave.map(|k| -k))] = coefficient.conj();
        }
        transform(
            &mut data,
            &self.inverse,
            &mut scratch,
            &mut column,
            self.shape,
        );
        let height: Vec<_> = data.iter().map(|z| z.re).collect();
        if !height.iter().all(|z| z.abs() < 0.5) {
            return Err(invalid(
                "moving wet candidate exceeds the admitted depth expansion",
            ));
        }

        let [rx, ry] = self.required;
        let retained: Vec<_> = (-rx..=rx)
            .flat_map(|x| (-ry..=ry).map(move |y| self.index([x, y])))
            .collect();
        let mut corrections =
            vec![vec![Complex64::default(); self.coefficients.len()]; retained.len()];
        let mut power = vec![1.0; nodes];
        for n in 0..self.coefficients.last().unwrap().len() {
            for ((z, p), &h) in data.iter_mut().zip(&mut power).zip(&height) {
                *p *= h;
                *z = Complex64::new(*p, 0.0);
            }
            transform(
                &mut data,
                &self.forward,
                &mut scratch,
                &mut column,
                self.shape,
            );
            let normalize = 1.0 / nodes as f64;
            for (&index, out) in retained.iter().zip(&mut corrections) {
                let value = normalize * data[index];
                for (out, coefficients) in out.iter_mut().zip(&self.coefficients).skip(n) {
                    *out += value * coefficients[n];
                }
            }
        }
        Ok(Primitives {
            required: self.required,
            corrections,
        })
    }
}

fn transform(
    values: &mut [Complex64],
    plans: &[Arc<dyn Fft<f64>>; 2],
    scratch: &mut [Complex64],
    column: &mut [Complex64],
    [nx, ny]: [usize; 2],
) {
    plans[1].process_with_scratch(values, scratch);
    for y in 0..ny {
        for (x, row) in values.chunks_exact(ny).enumerate() {
            column[x] = row[y];
        }
        plans[0].process_with_scratch(column, scratch);
        for (x, row) in values.chunks_exact_mut(ny).enumerate() {
            row[y] = column[x];
        }
    }
    debug_assert_eq!(nx, column.len());
}

impl Primitives {
    fn correction(&self, [x, y]: Wave) -> &[Complex64] {
        let [rx, ry] = self.required;
        debug_assert!(x.abs() <= rx && y.abs() <= ry);
        &self.corrections[((x + rx) * (2 * ry + 1) + y + ry) as usize]
    }

    pub(super) fn coefficient(&self, wave: Wave, degree: usize) -> Complex64 {
        let mut value = self.correction(wave)[degree];
        if wave == [0, 0] {
            value.re += 1.0 / (degree + 1) as f64;
        }
        value
    }

    pub(super) fn phase_pair(
        &self,
        left: Wave,
        right: Wave,
        len: usize,
        flat: bool,
    ) -> PhaseMoments {
        let sum = self.correction(from_fn(|axis| left[axis] + right[axis]));
        let difference = self.correction(from_fn(|axis| left[axis] - right[axis]));
        let mut moments = from_fn(|_| from_fn(|_| Vec::with_capacity(len)));
        for (n, (&sum, &difference)) in sum.iter().zip(difference).take(len).enumerate() {
            let dc = if flat && left == right {
                1.0 / (n + 1) as f64
            } else {
                0.0
            };
            // The mean of sin(k·x) times a primitive is minus the imaginary
            // part of its Fourier coefficient. Each real phase has unit L2 norm.
            moments[0][0].push(difference.re + sum.re + dc);
            moments[0][1].push(difference.im - sum.im);
            moments[1][0].push(-difference.im - sum.im);
            moments[1][1].push(difference.re - sum.re + dc);
        }
        moments
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn depth_moments_project_normalized_sine_and_cosine() {
        let seed = [1, 2];
        let grid = Grid::new(&[seed], &[seed], 2);
        let primitives = grid.primitives(&[seed], &[0.125, -0.0625], 1.0).unwrap();
        let [cos, sin] = [0.125, -0.0625];
        let fundamental = primitives.coefficient(seed, 0);
        assert!((fundamental.re - FRAC_1_SQRT_2 * cos).abs() < 1e-16);
        assert!((fundamental.im + FRAC_1_SQRT_2 * sin).abs() < 1e-16);
        let mean = primitives.coefficient([0, 0], 1);
        assert!((mean.re - (1.0 + cos * cos + sin * sin) / 2.0).abs() < 1e-16);
        let pair = primitives.phase_pair(seed, seed, 2, true);
        assert!((pair[0][1][1] - cos * sin / 2.0).abs() < 1e-16);
        assert_eq!(pair[0][1], pair[1][0]);
    }
}

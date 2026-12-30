use navier_core::staggered::{Faces, divergence, subtract_gradient};
use proptest::prelude::*;

use super::*;

/// Several roundings add up along each line. The fixed grids below reach 2.6, and
/// random ones 3.1.
const ROUNDINGS: f64 = 8.0;

/// A deterministic stream of values in `[-1, 1)`.
fn noise(seed: u64) -> impl FnMut() -> f64 {
    let mut state = seed;
    move || {
        // SplitMix64.
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) >> 11) as f64 / (1_u64 << 52) as f64 - 1.0
    }
}

fn largest(values: &[f64]) -> f64 {
    values.iter().fold(0.0, |most, v| most.max(v.abs()))
}

/// Compensated, since the rounding of a plain sum would exceed what is measured.
fn mean(values: &[f64]) -> f64 {
    let (mut sum, mut lost) = (0.0_f64, 0.0);
    for &value in values {
        let next = sum + value;
        lost += if sum.abs() > value.abs() {
            (sum - next) + value
        } else {
            (value - next) + sum
        };
        sum = next;
    }
    (sum + lost) / values.len() as f64
}

fn layout<const D: usize>(cells: [usize; D], lengths: [f64; D], walls: [bool; D]) -> Layout<D> {
    let still = Ends::Walls {
        lower: [0.0; D],
        upper: [0.0; D],
    };
    Layout::new(
        cells,
        lengths,
        walls.map(|w| if w { still } else { Ends::Periodic }),
    )
    .unwrap()
}

/// Those of a solution for noise.
fn defects<const D: usize>(layout: &Layout<D>, seed: u64) -> [f64; 2] {
    let mut cells = Cells::zeros(layout).unwrap();
    cells.values_mut().fill_with(noise(seed));
    defects_for(cells)
}

/// Solves for `cells`, applies the kernels to the solution, and returns the worst
/// residual and the mean, both in units of a rounding error in the solution.
fn defects_for<const D: usize>(mut cells: Cells<D>) -> [f64; 2] {
    let layout = &cells.layout().clone();
    let level = mean(cells.values());
    let wanted: Vec<_> = cells.values().iter().map(|r| r - level).collect();

    let plan = Poisson::new(layout).unwrap();
    plan.solve(|_| {}, &mut cells, &mut plan.scratch(1).unwrap());
    let largest_p = largest(cells.values());
    let level = mean(cells.values());

    let mut gradient = Faces::zeros(layout).unwrap();
    subtract_gradient(&cells, &mut gradient).unwrap();
    let mut applied = Cells::zeros(layout).unwrap();
    divergence(&gradient.close(), &mut applied).unwrap();
    // `f64::max` below would ignore a NaN.
    assert!(applied.values().iter().all(|a| a.is_finite()));
    let residual = applied
        .values()
        .iter()
        .zip(&wanted)
        .map(|(a, r)| (a + r).abs());
    // The stencil multiplies a rounding error in `p` by up to `4 sum 1 / h²`.
    let rounding = f64::EPSILON * layout.viscous_rate(1.0) * largest_p;
    [
        residual.fold(0.0, f64::max) / rounding,
        level.abs() / (f64::EPSILON * largest_p),
    ]
}

#[test]
fn solution_satisfies_the_stencil_for_every_mix_of_ends() {
    let mut worst = [0.0_f64; 2];
    let mut check = |defects: [f64; 2]| {
        worst = std::array::from_fn(|i| worst[i].max(defects[i]));
    };
    for ends in 0..8 {
        let walls = [ends & 1 != 0, ends & 2 != 0, ends & 4 != 0];
        for cells in [[3, 3], [4, 3], [3, 8], [5, 7], [13, 6], [64, 33], [6, 97]] {
            check(defects(&layout(cells, [1.0, 1.7], [walls[0], walls[1]]), 1));
        }
        for cells in [[3, 3, 3], [4, 3, 5], [7, 11, 4], [16, 5, 9], [5, 8, 33]] {
            check(defects(&layout(cells, [2.0, 1.0, 1.3], walls), 2));
        }
    }
    assert!(worst[0] < ROUNDINGS && worst[1] < ROUNDINGS, "{worst:?}");
}

proptest! {
    #[test]
    fn solution_satisfies_the_stencil_on_random_grids(
        cells in [3_usize..24, 3_usize..24, 3_usize..12],
        lengths in [0.1_f64..10.0, 0.1_f64..10.0, 0.1_f64..10.0],
        walls: [bool; 3],
        seed: u64,
    ) {
        let [residual, mean] = defects(&layout(cells, lengths, walls), seed);
        prop_assert!(residual < ROUNDINGS && mean < ROUNDINGS, "{residual} {mean}");
    }
}

/// The potential is the same all along the axis with the large prime. Rader's
/// algorithm would gather over a thousand roundings of it in one cell; the worst
/// found here is 6.1.
#[test]
fn a_count_with_a_large_prime_factor_rounds_no_more() {
    for n in [7680, 7681, 15362] {
        for walls in [false, true] {
            let layout = layout([n, 3], [n as f64, 3.0], [walls; 2]);
            let mut cells = Cells::zeros(&layout).unwrap();
            for row in cells.values_mut().as_chunks_mut().0 {
                *row = [1.0, 0.3, -0.7];
            }
            let mut gradient = Faces::zeros(&layout).unwrap();
            subtract_gradient(&cells, &mut gradient).unwrap();
            divergence(&gradient.close(), &mut cells).unwrap();
            let [residual, _] = defects_for(cells);
            assert!(residual < 4.0 * ROUNDINGS, "{n} {walls}: {residual}");
        }
    }
}

/// The transforms against their defining sums, for two unrelated lines in one
/// pair. A value that leaked from one line into the other would show.
#[test]
fn each_line_of_a_pair_gets_its_own_transform() {
    let mut next = noise(7);
    for n in [3, 4, 5, 6, 7, 8, 11, 16, 24, 30] {
        for walls in [false, true] {
            let axis = Axis::new(&mut FftPlanner::new(), n, 0.5, walls);
            let mut fft = vec![Complex64::default(); axis.fft.get_inplace_scratch_len()];
            let samples: Vec<_> = (0..n).map(|_| Complex64::new(next(), next())).collect();
            let mut line = vec![Complex64::default(); n];
            let at = |j: usize| axis.order().map_or(j, |order| order[j]);
            for (j, &z) in samples.iter().enumerate() {
                line[at(j)] = z;
            }
            axis.analyse(&mut line, &mut fft);
            // The sums below have n terms, each off by its angle, which is under
            // 2 pi and rounded twice. The transforms themselves round less.
            let rounding = 8.0 * n as f64 * f64::EPSILON;
            for (k, z) in line.iter().enumerate() {
                let sum: Complex64 = (0..n)
                    .map(|j| {
                        let angle =
                            |turns: usize, of: usize| 2.0 * PI * (turns % of) as f64 / of as f64;
                        samples[j]
                            * if walls {
                                angle(k * (2 * j + 1), 4 * n).cos()
                            } else {
                                let (sin, cos) = angle(k * j, n).sin_cos();
                                sin + cos
                            }
                    })
                    .sum();
                let error = (z.re - sum.re).abs().max((z.im - sum.im).abs());
                assert!(error < rounding, "n {n} walls {walls} k {k}: {error:e}");
            }
            axis.synthesise(&mut line, &mut fft);
            for (j, &z) in samples.iter().enumerate() {
                let error = (line[at(j)] / n as f64 - z).norm();
                assert!(error < rounding, "n {n} walls {walls}: {error:e}");
            }
        }
    }
}

#[test]
fn spacing_whose_eigenvalues_leave_the_normal_range_is_refused() {
    // 1 / h² is normal in both, as the layout demands.
    let overflows = layout([3; 2], [4.5e-154; 2], [false; 2]);
    let loses_digits = layout([16; 2], [9.6e154; 2], [true; 2]);
    for refused in [overflows, loses_digits] {
        assert_eq!(Poisson::new(&refused).err(), Some(FlowError::Spacing));
    }
    assert!(Poisson::new(&layout([16; 2], [1.0; 2], [true; 2])).is_ok());
}

/// The lines along the second axis are long, and a thread has only those of a few layers.
#[test]
fn many_threads_take_no_more_memory_for_long_lines_than_one() {
    let plan = Poisson::new(&layout([32, 4096], [1.0; 2], [false; 2])).unwrap();
    for threads in [1, 4, 16] {
        let hands = plan.scratch(threads).unwrap().hands;
        let lines: usize = hands.iter().map(|hand| hand.lines.len()).sum();
        assert!(lines <= 16 * 4096, "{lines} for {threads} threads");
    }
}

/// The transform along a prime count needs several times its length, but only one thread
/// at a time finds work there.
#[test]
fn many_threads_on_a_long_axis_take_memory_for_one() {
    let plan = Poisson::new(&layout([1009, 4], [1.0; 2], [false; 2])).unwrap();
    let sizes = |threads| {
        let hands = plan.scratch(threads).unwrap().hands;
        hands.iter().map(|hand| hand.fft.len()).collect::<Vec<_>>()
    };
    let one = sizes(1)[0];
    let many = sizes(505);
    assert!(one > 1009 && many.len() == 505 && many[0] == one);
    assert!(many[1..].iter().sum::<usize>() < 1009 * 8);
}

#[test]
fn synthesis_doubles_each_nonconstant_cosine_before_the_grid_normalization() {
    // The k = 2 cosine is [1/2, -1, 1/2]. Its unweighted coefficient
    // for this line is 3. Synthesis restores three times the samples.
    let samples = [1.0, -2.0, 1.0];
    let axis = Axis::new(&mut FftPlanner::new(), 3, 1.0, true);
    let mut fft = vec![Complex64::default(); axis.fft.get_inplace_scratch_len()];
    let order = axis.order().unwrap();
    let mut line = [Complex64::default(); 3];
    for (j, x) in samples.into_iter().enumerate() {
        line[order[j]].re = x;
    }
    axis.analyse(&mut line, &mut fft);
    assert!((line[2] - 3.0).norm() <= 8.0 * f64::EPSILON);
    line.fill(Complex64::default());
    line[2].re = 3.0;
    axis.synthesise(&mut line, &mut fft);
    for (j, x) in samples.into_iter().enumerate() {
        assert!((line[order[j]] - 3.0 * x).norm() <= 16.0 * f64::EPSILON);
    }

    // The mixed grid has raw coefficient 9 and eigenvalue 3. The
    // two-wall tensor has the same coefficient and twice the eigenvalue.
    for walls in [[true, false], [false, true], [true, true]] {
        let grid = layout([3; 2], [3.0; 2], walls);
        let plan = Poisson::new(&grid).unwrap();
        let factor = |axis: usize, j| if walls[axis] { samples[j] } else { 1.0 };
        let mut cells = Cells::zeros(&grid).unwrap();
        let rhs = std::array::from_fn::<_, 9, _>(|i| factor(0, i / 3) * factor(1, i % 3));
        cells.values_mut().copy_from_slice(&rhs);
        plan.solve(|_| {}, &mut cells, &mut plan.scratch(1).unwrap());
        let eigen = if walls == [true; 2] { 6.0 } else { 3.0 };
        for (&p, value) in cells.values().iter().zip(rhs) {
            assert!(
                (p + value / eigen).abs() <= 8.0 * f64::EPSILON,
                "{walls:?} {p}"
            );
        }
    }
}

#[test]
fn tiny_pressure_modes_survive_normalization_and_the_real_origin_is_discarded() {
    let h = 2.0_f64.powi(400);
    let plan = Poisson::new(&layout([4; 2], [4.0 * h; 2], [false; 2])).unwrap();
    let unit = f64::from_bits(1);
    let mut line = [Complex64::new(unit, -unit); 4];
    line[0].re = f64::MAX;
    plan.divide(0, &mut line);
    assert_eq!(line[0].re.to_bits(), 0);
    assert!(line[0].im.is_normal() && line[0].im > 0.0);
    assert_eq!(line[0].im, -line[1].re);
    // At the Nyquist frequency the denominator is exactly 4 / h².
    assert_eq!(line[2].re, -2.0_f64.powi(-280));
    assert!(line[2].im.is_normal() && line[2].im > 0.0);
}

#[test]
fn adding_a_constant_changes_no_pressure_mode_on_an_exact_transform() {
    let layout = layout([4; 2], [1.0; 2], [false; 2]);
    let plan = Poisson::new(&layout).unwrap();
    let solve = |constant| {
        let mut cells = Cells::zeros(&layout).unwrap();
        for (i, rhs) in cells.values_mut().iter_mut().enumerate() {
            *rhs = constant + if i % 2 == 0 { 1.0 } else { -1.0 };
        }
        plan.solve(|_| {}, &mut cells, &mut plan.scratch(1).unwrap());
        cells
    };
    let pressure = solve(0.0);
    assert_eq!(pressure.values(), solve(64.0).values());
    assert_eq!(mean(pressure.values()), 0.0);
    assert_eq!(largest(pressure.values()), 1.0 / 64.0);
}

proptest! {
    #[test]
    fn tiny_pairs_meet_the_relative_error_bound_across_the_scaling_cutoff(
        n in 3_usize..33, m in 3_usize..31,
        walls in any::<[bool; 2]>(),
        bits in prop_oneof![
            1_u64..(1 << 52),
            (1_u64 << 52)..(66 << 52),
            (65_u64 << 52) - 1..=(65_u64 << 52) + 1,
        ],
    ) {
        use num_rational::BigRational;

        // A wide grid puts even the least subnormal input in the normal
        // output range. Compare the supplied words as rationals, independent
        // of which operation is rounded first.
        let h = 2.0_f64.powi(400);
        let grid = layout([n, m], [n as f64 * h, m as f64 * h], walls);
        let plan = Poisson::new(&grid).unwrap();
        let x = f64::from_bits(bits);
        let mut pair = vec![Complex64::new(x, -x); n];
        plan.divide(0, &mut pair);
        let word = |x| BigRational::from_float(x).unwrap();
        let tolerance = BigRational::new(3.into(), (1_u64 << 53).into());
        for (j, rhs, value) in [(0, x, pair[1].re), (1, -x, pair[1].im)] {
            let eigen = plan.axes[0].eigenvalues[1] + plan.axes[1].eigenvalues[j];
            let exact = word(rhs) * word(-1.0 / (n * m) as f64) / word(eigen);
            prop_assert!(value.is_normal());
            let relative = word(value) / exact - word(1.0);
            prop_assert!(-&tolerance <= relative && relative <= tolerance);
        }
    }

    #[test]
    fn every_live_pair_uses_its_own_eigenvalue(
        n in 3_usize..33, m in 3_usize..31,
        walls in any::<[bool; 2]>(), x in 1.0_f64..1e50, y in -1e50_f64..-1.0,
    ) {
        let plan = Poisson::new(&layout([n, m], [1.5, 3.25], walls)).unwrap();
        let scale = -1.0 / (n * m) as f64;
        for line in (0..m).step_by(2) {
            let partner = if line + 1 < m { y } else { 0.0 };
            let mut pair = vec![Complex64::new(x, partner); n];
            plan.divide(line, &mut pair);
            for (k, z) in pair.iter().enumerate() {
                for (j, rhs, value) in [(line, x, z.re), (line + 1, partner, z.im)] {
                    if j == m || (j == 0 && k == 0) {
                        prop_assert_eq!(value, 0.0);
                    } else {
                        let eigen = plan.axes[0].eigenvalues[k] + plan.axes[1].eigenvalues[j];
                        prop_assert!(eigen.is_normal() && eigen > 0.0);
                        prop_assert_eq!(value, rhs * scale / eigen);
                    }
                }
            }
        }
        for (axis, end) in plan.axes.iter().zip(walls) {
            prop_assert_eq!(axis.eigenvalues[0], 0.0);
            for k in 1..axis.len() {
                if end || k <= axis.len() / 2 {
                    prop_assert!(axis.eigenvalues[k] > axis.eigenvalues[k - 1]);
                } else {
                    prop_assert_eq!(axis.eigenvalues[k], axis.eigenvalues[axis.len() - k]);
                }
            }
        }
    }
}

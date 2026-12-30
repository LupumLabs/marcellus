use std::{
    collections::TryReserveError,
    f64::consts::{FRAC_1_SQRT_2, PI, SQRT_2},
    sync::{Arc, RwLock},
};

use navier_core::staggered::{Cells, CellsPart, CellsSlab, Ends, Layout};
use rustfft::{Fft, FftPlanner, algorithm::BluesteinsAlgorithm, num_complex::Complex64};

use super::{
    FlowError,
    threads::{share, thickness},
};

mod mode;

#[cfg(test)]
mod tests;

/// Pairs of lines gathered, transformed and put back together.
const PAIRS: usize = 16;

/// Solves `div grad p = r` directly, with no flow through walls.
///
/// Each axis has a real basis that makes its second difference diagonal: the
/// discrete Hartley transform if periodic, DCT-II between walls. Both take real
/// lines to real lines and are linear over the complex numbers, so two real
/// lines travel as the real and imaginary parts of one complex line. Position
/// alone decides which lines share a pair, so the order in which pairs are
/// solved cannot change a bit of the result.
#[derive(Clone)]
pub(super) struct Poisson<const D: usize> {
    axes: [Axis; D],
    /// The eigenvalue that the other axes add to each line of axis 0.
    across: Vec<f64>,
    /// Negative reciprocal of the transform size, shared by serial and pooled solves.
    scale: f64,
}

/// What a solve overwrites. It carries nothing from one solve to the next.
#[derive(Clone)]
pub(super) struct Scratch {
    /// One buffer per batch of pairs of lines along axis 0, reused across thread changes.
    pub(super) turned: Vec<Vec<Complex64>>,
    /// One for each thread that solves, and at least one.
    pub(super) hands: Vec<Hand>,
}

/// What one thread overwrites.
#[derive(Clone)]
pub(super) struct Hand {
    lines: Vec<Complex64>,
    fft: Vec<Complex64>,
}

#[derive(Clone)]
struct Axis {
    fft: Arc<dyn Fft<f64>>,
    basis: Basis,
    /// Those of minus the second difference, in the order of the basis.
    eigenvalues: Vec<f64>,
}

#[derive(Clone)]
enum Basis {
    Hartley,
    Cosine {
        /// Where sample `j` of a line enters the Fourier transform.
        order: Vec<usize>,
        /// `exp(-i pi k / 2n)` for `0 < k < n / 2`.
        twiddles: Vec<Complex64>,
    },
}

impl<const D: usize> Poisson<D> {
    /// [`FlowError::Spacing`] if an eigenvalue would overflow or lose digits to
    /// underflow, or if the smallest is below rounding in the largest: the
    /// potential of the longest wave would then round to as much divergence as it
    /// removes. Allocates nothing, so a grid can be refused before its fields exist.
    pub(super) fn check(layout: &Layout<D>) -> Result<(), FlowError> {
        let (mut smallest, mut largest) = (f64::INFINITY, 0.0);
        for (a, ends) in layout.ends().iter().enumerate() {
            let (n, h) = (layout.cells()[a], layout.spacing()[a]);
            let walls = *ends != Ends::Periodic;
            let shortest = if walls { n - 1 } else { n / 2 };
            smallest = eigenvalue(n, h, walls, 1).min(smallest);
            largest += eigenvalue(n, h, walls, shortest);
        }
        let resolved = smallest >= f64::EPSILON * largest;
        if smallest.is_normal() && largest.is_finite() && resolved {
            Ok(())
        } else {
            Err(FlowError::Spacing)
        }
    }

    /// Fails as [`Poisson::check`] does, or for want of memory.
    pub(super) fn new(layout: &Layout<D>) -> Result<Self, FlowError> {
        Self::check(layout)?;
        let mut planner = FftPlanner::new();
        let axes: [Axis; D] = std::array::from_fn(|a| {
            let walls = layout.ends()[a] != Ends::Periodic;
            Axis::new(&mut planner, layout.cells()[a], layout.spacing()[a], walls)
        });
        let mut across = vec![0.0];
        for axis in &axes[1..] {
            let mut sums = Vec::new();
            sums.try_reserve_exact(across.len() * axis.len())?;
            let add = |sum| axis.eigenvalues.iter().map(move |e| sum + e);
            sums.extend(across.into_iter().flat_map(add));
            across = sums;
        }
        let scale = mode::scale((axes[0].len() * across.len()) as f64);
        Ok(Self {
            axes,
            across,
            scale,
        })
    }

    /// Share only the immutable FFTs. Replanning could allocate infallibly.
    pub(super) fn try_fork(&self) -> Result<Self, TryReserveError> {
        fn copy<T: Copy>(values: &[T]) -> Result<Vec<T>, TryReserveError> {
            let mut out = Vec::new();
            out.try_reserve_exact(values.len())?;
            out.extend_from_slice(values);
            Ok(out)
        }

        let mut axes = [const { None }; D];
        for (slot, axis) in axes.iter_mut().zip(&self.axes) {
            let basis = match &axis.basis {
                Basis::Hartley => Basis::Hartley,
                Basis::Cosine { order, twiddles } => Basis::Cosine {
                    order: copy(order)?,
                    twiddles: copy(twiddles)?,
                },
            };
            *slot = Some(Axis {
                fft: Arc::clone(&axis.fft),
                basis,
                eigenvalues: copy(&axis.eigenvalues)?,
            });
        }
        Ok(Self {
            axes: axes.map(|axis| axis.expect("each axis has a plan")),
            across: copy(&self.across)?,
            scale: self.scale,
        })
    }

    /// The most threads that can transform lines of axis 0 at a time.
    pub(super) fn batches(&self) -> usize {
        self.stride(0).div_ceil(2 * PAIRS)
    }

    /// The per-thread work buffers for solves on that many `threads`.
    pub(super) fn hands(&self, threads: usize) -> Result<Vec<Hand>, TryReserveError> {
        let lines = self.axes.iter().enumerate().skip(1).map(|(a, axis)| {
            // Lines of the last axis come from one plane at a time, or from the few layers of
            // a part of it if there is only one.
            let beside = match self.stride(a) {
                1 if D == 2 => thickness(self.axes[0].len(), threads),
                1 => self.axes[D - 2].len(),
                stride => stride,
            };
            beside.div_ceil(2).min(PAIRS) * axis.len()
        });
        let lines = lines.max().unwrap_or(0);
        let mut ffts = self
            .axes
            .iter()
            .map(|axis| axis.fft.get_inplace_scratch_len());
        let first = ffts.next().unwrap_or(0);
        let others = ffts.max().unwrap_or(0);
        let mut hands = Vec::new();
        hands.try_reserve_exact(threads)?;
        for hand in 0..threads {
            // A long axis 0 needs a lot, and the more threads the longer it is.
            let fft = if hand < self.batches() {
                first.max(others)
            } else {
                others
            };
            hands.push(Hand {
                lines: zeros(lines)?,
                fft: zeros(fft)?,
            });
        }
        Ok(hands)
    }

    /// For solves on that many `threads`.
    pub(super) fn scratch(&self, threads: usize) -> Result<Scratch, TryReserveError> {
        let total_pairs = self.stride(0).div_ceil(2);
        let n = self.axes[0].len();
        let num_batches = self.batches();
        let mut turned = Vec::new();
        turned.try_reserve_exact(num_batches)?;
        let mut remaining = total_pairs;
        for _ in 0..num_batches {
            let count = remaining.min(PAIRS);
            remaining -= count;
            turned.push(zeros(count * n)?);
        }
        Ok(Scratch {
            turned,
            hands: self.hands(threads)?,
        })
    }

    /// Overwrites `cells` with the solution of zero mean for the right-hand side that
    /// `source` writes to each part. The mean of the right-hand side, which no solution
    /// can match, is dropped.
    ///
    /// `cells` and `scratch` must come from the layout of this plan.
    pub(super) fn solve(
        &self,
        source: impl Fn(&mut CellsPart<'_, D>) + Sync,
        cells: &mut Cells<D>,
        scratch: &mut Scratch,
    ) {
        let (first, rest) = self.axes.split_first().expect("a layout has 2 or 3 axes");
        self.analyse_planes(source, cells, scratch);
        // Dividing here visits the lines of axis 0 once, not twice.
        self.gather_first(cells, scratch, |line, lines, fft| {
            first.analyse(lines, fft);
            for (pair, line) in lines.chunks_exact_mut(first.len()).zip((line..).step_by(2)) {
                self.divide(line, pair);
            }
            first.synthesise(lines, fft);
        });
        self.scatter_first(cells, scratch, |hand, plane| {
            for (a, axis) in rest.iter().enumerate() {
                let orders = [None, axis.order()];
                axis.sweep(self.stride(a + 1), plane, hand, orders, |lines, fft| {
                    axis.synthesise(lines, fft);
                });
            }
        });
    }

    /// Replaces samples by coefficients along every axis, all of them periodic. The
    /// squares of the coefficients sum to those of the samples times their number.
    ///
    /// `cells` and `scratch` must come from the layout of this plan.
    pub(super) fn analyse(&self, cells: &mut Cells<D>, scratch: &mut Scratch) {
        debug_assert!(self.axes.iter().all(|axis| axis.order().is_none()));
        self.analyse_planes(|_| {}, cells, scratch);
        self.gather_first(cells, scratch, |_, lines, fft| {
            self.axes[0].analyse(lines, fft)
        });
        self.scatter_first(cells, scratch, |_, _| {});
    }

    /// The samples that `source` writes, to coefficients along every axis but the first.
    fn analyse_planes(
        &self,
        source: impl Fn(&mut CellsPart<'_, D>) + Sync,
        cells: &mut Cells<D>,
        scratch: &mut Scratch,
    ) {
        let thickness = thickness(self.axes[0].len(), scratch.hands.len());
        let parts = cells.parts_mut(thickness);
        share(&mut scratch.hands, parts, |hand, mut part| {
            source(&mut part);
            // One plane at a time stays in cache while both of its axes are done.
            for plane in part.values_mut().chunks_mut(self.plane()) {
                for (a, axis) in self.axes[1..].iter().enumerate().rev() {
                    let orders = [axis.order(), None];
                    axis.sweep(self.stride(a + 1), plane, hand, orders, |lines, fft| {
                        axis.analyse(lines, fft);
                    });
                }
            }
        });
    }

    /// Analyses every plane in `part` after `source` fills it.
    pub(super) fn analyse_part(
        &self,
        source: impl FnOnce(&mut CellsPart<'_, D>),
        part: &mut CellsPart<'_, D>,
        hand: &mut Hand,
    ) {
        source(part);
        // One plane at a time stays in cache while both of its axes are done.
        for plane in part.values_mut().chunks_mut(self.plane()) {
            for (a, axis) in self.axes[1..].iter().enumerate().rev() {
                let orders = [axis.order(), None];
                axis.sweep(self.stride(a + 1), plane, hand, orders, |lines, fft| {
                    axis.analyse(lines, fft);
                });
            }
        }
    }

    /// Gathers one `batch` of axis-0 lines from `slabs`, divides by eigenvalues, and
    /// synthesises along axis 0 into `lines`.
    pub(super) fn gather_batch_slabs(
        &self,
        slabs: &[RwLock<CellsSlab<D>>],
        batch: usize,
        lines: &mut [Complex64],
        hand: &mut Hand,
    ) {
        let first = &self.axes[0];
        let (n, stride, order) = (first.len(), self.stride(0), first.order());
        let from = 2 * PAIRS * batch;
        let width = (stride - from).min(2 * PAIRS);
        for slab in slabs {
            let slab = slab.read().unwrap_or_else(|e| e.into_inner());
            let start = slab.layers().start;
            for (offset, row) in slab.values().chunks_exact(stride).enumerate() {
                let j = start + offset;
                let at = order.map_or(j, |order| order[j]);
                gather_columns(&row[from..][..width], lines, n, at);
            }
        }
        first.analyse(lines, &mut hand.fft);
        for (pair, line) in lines.chunks_exact_mut(n).zip((from..).step_by(2)) {
            self.divide(line, pair);
        }
        first.synthesise(lines, &mut hand.fft);
    }

    /// Scatters all batches of `turned` back into `part` and synthesises the remaining axes.
    pub(super) fn scatter_part_batches(
        &self,
        turned: &[RwLock<Vec<Complex64>>],
        part: &mut CellsPart<'_, D>,
        hand: &mut Hand,
    ) {
        let (first, rest) = self.axes.split_first().expect("a layout has 2 or 3 axes");
        let (n, stride, order) = (first.len(), self.stride(0), first.order());
        let start = part.layers().start;
        let plane_len = self.plane();
        for (batch, lines) in turned.iter().enumerate() {
            let lines = lines.read().unwrap_or_else(|e| e.into_inner());
            let from = 2 * PAIRS * batch;
            let width = (stride - from).min(2 * PAIRS);
            for (plane, values) in part.values_mut().chunks_mut(plane_len).enumerate() {
                let layer = start + plane;
                for (j, row) in (layer..).zip(values.chunks_exact_mut(stride)) {
                    let at = order.map_or(j, |order| order[j]);
                    scatter_columns(&lines, &mut row[from..][..width], n, at);
                }
            }
        }
        for values in part.values_mut().chunks_mut(plane_len) {
            for (a, axis) in rest.iter().enumerate() {
                let orders = [None, axis.order()];
                axis.sweep(self.stride(a + 1), values, hand, orders, |lines, fft| {
                    axis.synthesise(lines, fft);
                });
            }
        }
    }

    /// Gathers the lines of axis 0 and runs `change` over them, a batch of pairs at a
    /// time, with the number of the first line in the batch.
    fn gather_first(
        &self,
        cells: &Cells<D>,
        scratch: &mut Scratch,
        change: impl Fn(usize, &mut [Complex64], &mut [Complex64]) + Sync,
    ) {
        let (n, stride, order) = (self.axes[0].len(), self.stride(0), self.axes[0].order());
        let batches = scratch.turned.iter_mut().map(Vec::as_mut_slice).enumerate();
        let hands = scratch.hands.len().min(self.batches());
        share(
            &mut scratch.hands[..hands],
            batches,
            |hand, (batch, lines)| {
                let from = 2 * PAIRS * batch;
                let width = (stride - from).min(2 * PAIRS);
                for (j, row) in cells.values().chunks_exact(stride).enumerate() {
                    let at = order.map_or(j, |order| order[j]);
                    gather_columns(&row[from..][..width], lines, n, at);
                }
                change(from, lines, &mut hand.fft);
            },
        );
    }

    /// Puts the lines of axis 0 back in their own order, and runs `change` over every
    /// plane that is complete.
    fn scatter_first(
        &self,
        cells: &mut Cells<D>,
        scratch: &mut Scratch,
        change: impl Fn(&mut Hand, &mut [f64]) + Sync,
    ) {
        let (n, stride, order) = (self.axes[0].len(), self.stride(0), self.axes[0].order());
        let thickness = thickness(n, scratch.hands.len());
        let turned = &scratch.turned;
        share(
            &mut scratch.hands,
            cells.parts_mut(thickness),
            |hand, mut part| {
                let first = part.layers().start;
                for (plane, values) in part.values_mut().chunks_mut(self.plane()).enumerate() {
                    let first = first + plane;
                    for (batch, lines) in turned.iter().enumerate() {
                        let from = 2 * PAIRS * batch;
                        let width = (stride - from).min(2 * PAIRS);
                        for (j, row) in (first..).zip(values.chunks_exact_mut(stride)) {
                            let at = order.map_or(j, |order| order[j]);
                            scatter_columns(lines, &mut row[from..][..width], n, at);
                        }
                    }
                    change(hand, values);
                }
            },
        );
    }

    /// Cells in a plane of the last two axes.
    fn plane(&self) -> usize {
        self.axes[D - 2..].iter().map(Axis::len).product()
    }

    /// Steps between neighbours along axis `a`.
    fn stride(&self, a: usize) -> usize {
        self.axes[a + 1..].iter().map(Axis::len).product()
    }

    /// The first pair alone contains the constant mode.
    fn divide(&self, line: usize, pair: &mut [Complex64]) {
        let across = (self.across[line], self.across.get(line + 1).copied());
        let eigenvalues = &self.axes[0].eigenvalues;
        // A layout has fewer than 2^64 cells. Above this threshold the
        // normalization cannot turn a finite coefficient subnormal.
        const TINY: f64 = f64::from_bits((1 + 64) << 52);
        let solve = |z: &mut Complex64, along, origin| {
            (z.re, z.im) = mode::pair(origin, (z.re, z.im), along, across, self.scale, |x| {
                x.abs() < TINY
            });
        };
        let first = usize::from(line == 0);
        if line == 0 {
            solve(&mut pair[0], 0.0, true);
        }
        for (z, &along) in pair[first..].iter_mut().zip(&eigenvalues[first..]) {
            solve(z, along, false);
        }
    }
}

/// Of minus the second difference, for coefficient `k` of `n`. It grows with
/// `k` between walls, and up to `n / 2` along a periodic axis.
fn eigenvalue(n: usize, h: f64, walls: bool, k: usize) -> f64 {
    let frequency = mode::wave(n, walls, k) as f64;
    mode::symbol(PI / n as f64, 1.0 / h, walls, frequency, f64::sin)
}

/// For many primes above 31 `rustfft` plans Rader's algorithm, which rounds the mean
/// of a line into its first entry: a step left 5e4 roundings of divergence in one
/// cell of 786,433. Bluestein's left 3 there, no more than a count without such
/// primes.
fn transform(planner: &mut FftPlanner<f64>, n: usize) -> Arc<dyn Fft<f64>> {
    let mut rest = n;
    for prime in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] {
        while rest.is_multiple_of(prime) {
            rest /= prime;
        }
    }
    if rest == 1 {
        return planner.plan_fft_forward(n);
    }
    let inner = planner.plan_fft_forward((2 * n - 1).next_power_of_two());
    Arc::new(BluesteinsAlgorithm::new(n, inner))
}

impl Axis {
    fn new(planner: &mut FftPlanner<f64>, n: usize, h: f64, walls: bool) -> Self {
        let basis = if walls {
            let twiddle = |k| Complex64::cis(-0.5 * PI / n as f64 * k as f64);
            let place = |j| if j % 2 == 0 { j / 2 } else { n - 1 - j / 2 };
            Basis::Cosine {
                order: (0..n).map(place).collect(),
                twiddles: (1..n.div_ceil(2)).map(twiddle).collect(),
            }
        } else {
            Basis::Hartley
        };
        Self {
            fft: transform(planner, n),
            basis,
            eigenvalues: (0..n).map(|k| eigenvalue(n, h, walls, k)).collect(),
        }
    }

    fn len(&self) -> usize {
        self.eigenvalues.len()
    }

    /// The order of samples that [`Axis::analyse`] expects, if not their own.
    fn order(&self) -> Option<&[usize]> {
        match &self.basis {
            Basis::Hartley => None,
            Basis::Cosine { order, .. } => Some(order),
        }
    }

    /// Runs `change` over all lines of this axis in one plane, a batch of pairs at a
    /// time. Sample `j` of a line sits at `orders[0][j]` going in and at `orders[1][j]`
    /// coming out, or at `j`.
    fn sweep(
        &self,
        stride: usize,
        values: &mut [f64],
        hand: &mut Hand,
        orders: [Option<&[usize]>; 2],
        change: impl Fn(&mut [Complex64], &mut [Complex64]),
    ) {
        let n = self.len();
        let Hand { lines, fft } = hand;
        let [going_in, coming_out] =
            orders.map(|order| move |j: usize| order.map_or(j, |order| order[j]));
        if stride == 1 {
            for rows in values.chunks_mut(2 * PAIRS * n) {
                let lines = &mut lines[..rows.len().div_ceil(2 * n) * n];
                gather_rows(rows, lines, n, going_in);
                change(lines, fft);
                scatter_rows(lines, rows, n, coming_out);
            }
            return;
        }
        for from in (0..stride).step_by(2 * PAIRS) {
            let width = (stride - from).min(2 * PAIRS);
            let lines = &mut lines[..width.div_ceil(2) * n];
            for (j, row) in values.chunks_exact(stride).enumerate() {
                gather_columns(&row[from..][..width], lines, n, going_in(j));
            }
            change(lines, fft);
            for (j, row) in values.chunks_exact_mut(stride).enumerate() {
                scatter_columns(lines, &mut row[from..][..width], n, coming_out(j));
            }
        }
    }

    /// Samples, in the order of [`Axis::order`], to coefficients.
    fn analyse(&self, lines: &mut [Complex64], fft: &mut [Complex64]) {
        self.fft.process_with_scratch(lines, fft);
        for line in lines.chunks_exact_mut(self.len()) {
            match &self.basis {
                Basis::Hartley => hartley(line),
                Basis::Cosine { twiddles, .. } => cosine(line, twiddles),
            }
        }
    }

    /// Undoes [`Axis::analyse`], times the length of the line.
    fn synthesise(&self, lines: &mut [Complex64], fft: &mut [Complex64]) {
        if let Basis::Cosine { twiddles, .. } = &self.basis {
            for line in lines.chunks_exact_mut(self.len()) {
                undo_cosine(line, twiddles);
            }
        }
        self.fft.process_with_scratch(lines, fft);
        if let Basis::Hartley = self.basis {
            lines.chunks_exact_mut(self.len()).for_each(hartley);
        }
    }
}

fn zeros(len: usize) -> Result<Vec<Complex64>, TryReserveError> {
    let mut values = Vec::new();
    values.try_reserve_exact(len)?;
    values.resize(len, Complex64::default());
    Ok(values)
}

/// Rows `2p` and `2p + 1` become the parts of line `p`. An odd last row has no
/// partner, and the imaginary part of its line is zero.
fn gather_rows(rows: &[f64], lines: &mut [Complex64], n: usize, at: impl Fn(usize) -> usize) {
    for (pair, line) in rows.chunks(2 * n).zip(lines.chunks_exact_mut(n)) {
        let (re, im) = pair.split_at(n);
        for (j, &re) in re.iter().enumerate() {
            line[at(j)] = re.into();
        }
        for (j, &im) in im.iter().enumerate() {
            line[at(j)].im = im;
        }
    }
}

/// Undoes [`gather_rows`].
fn scatter_rows(lines: &[Complex64], rows: &mut [f64], n: usize, at: impl Fn(usize) -> usize) {
    for (pair, line) in rows.chunks_mut(2 * n).zip(lines.chunks_exact(n)) {
        let (re, im) = pair.split_at_mut(n);
        for (j, re) in re.iter_mut().enumerate() {
            *re = line[at(j)].re;
        }
        for (j, im) in im.iter_mut().enumerate() {
            *im = line[at(j)].im;
        }
    }
}

/// Entries `2p` and `2p + 1` of a row become entry `at` of line `p`. An odd last
/// entry has no partner, as in [`gather_rows`].
fn gather_columns(row: &[f64], lines: &mut [Complex64], n: usize, at: usize) {
    let (pairs, odd) = row.as_chunks();
    let mut lines = lines.chunks_exact_mut(n);
    for (&[re, im], line) in pairs.iter().zip(&mut lines) {
        line[at] = Complex64::new(re, im);
    }
    for (&re, line) in odd.iter().zip(lines) {
        line[at] = re.into();
    }
}

/// Undoes [`gather_columns`].
fn scatter_columns(lines: &[Complex64], row: &mut [f64], n: usize, at: usize) {
    let (pairs, odd) = row.as_chunks_mut();
    let mut lines = lines.chunks_exact(n);
    for (pair, line) in pairs.iter_mut().zip(&mut lines) {
        *pair = [line[at].re, line[at].im];
    }
    for (re, line) in odd.iter_mut().zip(lines) {
        *re = line[at].re;
    }
}

/// Entries `k` and `n - k` for `0 < k < n / 2`.
fn mirrored(line: &mut [Complex64]) -> impl Iterator<Item = (&mut Complex64, &mut Complex64)> {
    let pairs = (line.len() - 1) / 2;
    let (low, high) = line[1..].split_at_mut(pairs);
    low.iter_mut().zip(high.iter_mut().rev())
}

fn times_i(z: Complex64) -> Complex64 {
    Complex64::new(-z.im, z.re)
}

/// Fourier coefficients `Z` to Hartley, `((1 + i) Z_k + (1 - i) Z_(n-k)) / 2`.
/// Entries that are their own mirror image do not change.
fn hartley(line: &mut [Complex64]) {
    for (low, high) in mirrored(line) {
        let (sum, turned) = (0.5 * (*low + *high), times_i(0.5 * (*low - *high)));
        (*low, *high) = (sum + turned, sum - turned);
    }
}

/// Fourier coefficients of reordered samples to those of DCT-II,
/// `(t_k Z_k + conj(t_k) Z_(n-k)) / 2`, where `t_(n-k) = -i conj(t_k)`.
fn cosine(line: &mut [Complex64], twiddles: &[Complex64]) {
    for ((low, high), twiddle) in mirrored(line).zip(twiddles) {
        let (a, b) = (twiddle * *low, twiddle.conj() * *high);
        (*low, *high) = (0.5 * (a + b), times_i(0.5 * (a - b)));
    }
    if line.len().is_multiple_of(2) {
        line[line.len() / 2] *= FRAC_1_SQRT_2;
    }
}

/// Undoes [`cosine`] and leaves the coefficients mirrored, so that the forward
/// Fourier transform acts as the inverse one.
fn undo_cosine(line: &mut [Complex64], twiddles: &[Complex64]) {
    for ((low, high), twiddle) in mirrored(line).zip(twiddles) {
        let (a, b) = (*low, times_i(*high));
        (*low, *high) = (twiddle * (a + b), twiddle.conj() * (a - b));
    }
    if line.len().is_multiple_of(2) {
        line[line.len() / 2] *= SQRT_2;
    }
}

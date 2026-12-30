use alloc::collections::TryReserveError;
use core::{array::from_fn, ops::Range};

use super::drag::{MergedDrags, pulls};
use super::fields::matched;
use super::{Drag, Ends, Faces, FacesPart, Layout, LayoutMismatch, Scalar, Velocity};

use kulisch::{EXACT_WORDS, Insertion, REPORT_WORDS, Weight, Window};

pub(super) mod jumps;
mod kulisch;
mod rounding;
#[cfg(test)]
mod tests;

/// A sum in four parts, each of which holds what the one before has rounded away.
pub(super) type Parts = [f64; 4];

/// Accelerations accumulated as a four-part Shewchuk-compressed non-overlapping `f64`
/// expansion (~212 bits of working significand precision) at each face.
///
/// Strong terms that cancel leave weaker terms intact within ~212 bits of dynamic range
/// between the largest intermediate partial sum and the weak residual. After each
/// completed update, the expansion is truncated to its four leading standard
/// Shewchuk-compressed components; it does not perform signed-digit carry-borrowing to
/// pack wider alternating-sign spans (such as 215-bit sequences) into four slots.
///
/// What a drag or a buoyancy adds is exact when the product, its rounding remainder, and
/// each product of the coefficient with the unrounded operand sum/difference parts lie
/// between 1e-290 and 1e290 or are zero; subnormal low-order products below
/// `f64::MIN_POSITIVE` may lose precision or underflow to zero. All finite inputs,
/// products, and intermediate partial sums are guaranteed overflow-free up to magnitude
/// `1e290`; values or intermediate sums above `1e290` (near `f64::MAX`) may overflow to
/// infinity even when the exact mathematical sum is finite.
#[derive(Debug, Clone)]
pub struct FacesSum<const D: usize>([Faces<D>; 4]);

impl<const D: usize> FacesSum<D> {
    pub fn new(first: Faces<D>) -> Result<Self, TryReserveError> {
        let zeros = || Faces::zeros(first.layout());
        let (second, third, fourth) = (zeros()?, zeros()?, zeros()?);
        Ok(Self([first, second, third, fourth]))
    }

    pub fn layout(&self) -> &Layout<D> {
        self.0[0].layout()
    }

    pub fn add(&mut self, term: &Faces<D>) -> Result<(), LayoutMismatch> {
        matched(self.layout(), term.layout())?;
        for (axis, block) in term.blocks().iter().enumerate() {
            for (at, term) in block.iter().enumerate() {
                self.add_at(axis, at, *term);
            }
        }
        Ok(())
    }

    /// Adds an acceleration of `per_unit` times `scalar`, averaged to each face that moves,
    /// and rounds nothing before.
    pub fn add_buoyancy(
        &mut self,
        scalar: &Scalar<D>,
        per_unit: [f64; D],
    ) -> Result<(), LayoutMismatch> {
        let layout = *self.layout();
        matched(scalar.layout(), &layout)?;
        for (axis, per_unit) in per_unit.into_iter().enumerate() {
            if per_unit == 0.0 {
                continue;
            }
            let stride = layout.strides()[axis];
            for at in moving(layout, axis) {
                let terms = scaled_sum_product(
                    per_unit,
                    scalar.values[at - stride],
                    scalar.values[at],
                    true,
                );
                self.add_terms_at(axis, at, terms);
            }
        }
        Ok(())
    }

    /// Adds the acceleration that `drag` gives the fluid, and rounds nothing before. Visits
    /// only the faces it holds.
    pub fn add_drag(
        &mut self,
        velocity: &Velocity<D>,
        drag: &Drag<D>,
    ) -> Result<(), LayoutMismatch> {
        matched(velocity.layout(), self.layout())?;
        matched(velocity.layout(), drag.layout())?;
        for axis in 0..D {
            for (at, terms) in pulls(velocity, drag, axis) {
                self.add_terms_at(axis, at, terms);
            }
        }
        Ok(())
    }

    /// Adds `term[axis]` to component `axis` at every face that moves.
    pub fn add_uniform(&mut self, term: [f64; D]) {
        for (axis, term) in term.into_iter().enumerate() {
            for at in moving(*self.layout(), axis) {
                self.add_at(axis, at, term);
            }
        }
    }

    /// Takes away what each component has in common at all faces that move, and returns it:
    /// the rounded `f64` total closest to zero (smallest in magnitude), or zero if those
    /// totals have both signs. Because the extracted value is a single `f64`, faces that
    /// differ only beyond `f64` precision can retain small residuals of either sign.
    pub fn take_uniform(&mut self) -> [f64; D] {
        let uniform = from_fn(|axis| {
            let totals = moving(*self.layout(), axis).map(|at| total(self.at(axis, at)));
            let (low, high) = totals.fold((f64::INFINITY, f64::NEG_INFINITY), |(low, high), x| {
                (low.min(x), high.max(x))
            });
            low.max(0.0) + high.min(0.0)
        });
        self.add_uniform(uniform.map(|term| -term));
        uniform
    }

    /// Four that add up to it, each below the last digit of the one before.
    pub fn into_parts(mut self) -> [Faces<D>; 4] {
        for axis in 0..D {
            for at in 0..self.layout().padded_len() {
                self.set(axis, at, settled(self.at(axis, at)));
            }
        }
        self.0
    }

    fn at(&self, axis: usize, at: usize) -> Parts {
        from_fn(|part| self.0[part].blocks()[axis][at])
    }

    fn add_at(&mut self, axis: usize, at: usize, term: f64) {
        let mut parts = self.at(axis, at);
        add_terms(&mut parts, [term]);
        self.set(axis, at, parts);
    }

    fn add_terms_at<const K: usize>(&mut self, axis: usize, at: usize, terms: [f64; K]) {
        let mut parts = self.at(axis, at);
        add_terms(&mut parts, terms);
        self.set(axis, at, parts);
    }

    fn set(&mut self, axis: usize, at: usize, parts: Parts) {
        for (faces, part) in self.0.iter_mut().zip(parts) {
            faces.blocks_mut()[axis][at] = part;
        }
    }
}

/// Allocation-free exact fixed-point (Kulisch) accumulator over all finite `f64` values,
/// binary products, triple products, and 4-factor scaled products (`2^-4352 .. 2^+4287`).
///
/// The active interval omits low zeros and high sign words. The guard word
/// detects overflow before a signed result can wrap. Only conversion to the
/// final `f64` rounds, including subnormal and overflow midpoints.
#[derive(Debug, Clone, Copy)]
pub struct ExactSum {
    words: [u64; EXACT_WORDS],
    window: Window,
    nonfinite: Option<f64>,
}

/// Lossless storage for a sum whose active digits fit in `N` words.
///
/// Use [`ExactSum::compact`] to check the width before retaining many sums.
/// The digit layout is internal and can change between releases.
#[derive(Debug, Clone, Copy)]
pub struct CompactSum<const N: usize> {
    words: [u64; N],
    window: Window,
    nonfinite: Option<f64>,
}

impl<const N: usize> CompactSum<N> {
    pub const ZERO: Self = Self {
        words: [0; N],
        window: kulisch::EMPTY,
        nonfinite: None,
    };

    /// Restores every active digit, including those below the rounding bit.
    pub fn expand(&self) -> ExactSum {
        let mut sum = ExactSum::ZERO;
        sum.nonfinite = self.nonfinite;
        sum.window = self.window;
        if !self.window.is_empty() {
            let digits = &mut sum.words[self.window.lo as usize..=self.window.hi as usize];
            digits.copy_from_slice(&self.words[..digits.len()]);
        }
        sum
    }
}

impl ExactSum {
    /// Returns `None` if the active interval needs more than `N` words.
    /// An empty interval fits even when `N` is zero.
    pub fn compact<const N: usize>(&self) -> Option<CompactSum<N>> {
        let mut saved = CompactSum::ZERO;
        saved.nonfinite = self.nonfinite;
        saved.window = self.window;
        if !self.window.is_empty() {
            let digits = &self.words[self.window.lo as usize..=self.window.hi as usize];
            saved.words.get_mut(..digits.len())?.copy_from_slice(digits);
        }
        Some(saved)
    }
}

impl Default for ExactSum {
    fn default() -> Self {
        Self::new()
    }
}

impl ExactSum {
    pub const ZERO: Self = Self::new();

    pub const fn new() -> Self {
        Self {
            words: [0; EXACT_WORDS],
            window: kulisch::EMPTY,
            nonfinite: None,
        }
    }

    /// Resets the accumulator to zero, clearing only the previously touched words.
    pub fn clear(&mut self) {
        if !self.window.is_empty() {
            self.words[self.window.lo as usize..=self.window.hi as usize].fill(0);
        }
        self.window = kulisch::EMPTY;
        self.nonfinite = None;
    }

    /// Returns `true` if no non-finite value or accumulator overflow has occurred.
    pub fn is_finite(&self) -> bool {
        self.nonfinite.is_none()
    }

    /// Adds or subtracts an unsigned little-endian limb slice (up to 4 limbs) shifted by
    /// `bit_pos` (where `0` means `2^0 = 1.0`).
    fn add_limbs_shifted(&mut self, limbs: &[u64], bit_pos: i32, neg: bool) {
        if self.nonfinite.is_some() {
            return;
        }
        let result = kulisch::insert(&mut self.words, self.window, limbs, bit_pos, neg);
        self.finish_insertion(result, neg);
    }

    #[inline]
    fn finish_insertion(&mut self, result: Insertion, neg: bool) {
        match result {
            Insertion::Stored(next) => self.finish(next),
            Insertion::Below => self.nonfinite = Some(f64::NAN),
            Insertion::Above => {
                self.nonfinite = Some(if neg {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                });
            }
        }
    }

    #[inline]
    fn finish(&mut self, next: Window) {
        self.window = next;
        if self.window.hi as usize == EXACT_WORDS - 1 {
            self.nonfinite = Some(if self.window.sign_ext == 0 {
                f64::INFINITY
            } else {
                f64::NEG_INFINITY
            });
        }
    }

    /// Adds one `f64` term without intermediate rounding loss.
    pub fn add(&mut self, term: f64) {
        if let Some(prev) = self.nonfinite {
            self.nonfinite = Some(prev + term);
            return;
        }
        if !term.is_finite() {
            self.nonfinite = Some(term);
            return;
        }
        let next = kulisch::add_bits(&mut self.words, self.window, term.to_bits());
        self.finish(next);
    }

    /// Adds a fixed array of `f64` terms.
    pub fn add_terms<const K: usize>(&mut self, terms: [f64; K]) {
        for term in terms {
            self.add(term);
        }
    }

    /// Adds `scale * (high - low)` without rounding the difference or its products.
    /// For finite inputs even a difference larger than `f64::MAX` is exact.
    #[inline]
    pub fn add_scaled_difference(&mut self, scale: f64, high: f64, low: f64) {
        super::drag::kernel::difference_products(scale, high, low, &mut |a, b| {
            self.add_product(a, b);
        });
    }

    #[inline]
    pub(super) fn add_product(&mut self, a: f64, b: f64) {
        self.add_pair(a, b, Weight::Full);
    }

    /// A face average halves the product without rounding the factors.
    #[inline]
    fn add_pair(&mut self, a: f64, b: f64, weight: Weight) {
        if !a.is_finite() || !b.is_finite() {
            self.add(a * b);
            return;
        }
        if a == 0.0 || b == 0.0 {
            return;
        }
        let product = kulisch::pair(a.to_bits(), b.to_bits(), weight);
        self.add_limbs_shifted(&product.limbs, product.exponent, product.negative);
    }

    /// Adds the exact triple product `(span * a) * b` without intermediate rounding,
    /// overflow, or subnormal underflow.
    pub fn add_scaled_product(&mut self, span: f64, a: f64, b: f64) {
        if !span.is_finite() || !a.is_finite() || !b.is_finite() {
            self.add((span * a) * b);
            return;
        }
        if a == 0.0 || b == 0.0 || span == 0.0 {
            return;
        }
        let product = kulisch::triple(span.to_bits(), a.to_bits(), b.to_bits());
        self.add_limbs_shifted(&product.limbs, product.exponent, product.negative);
    }

    /// Adds `(span * sum) * b` exactly without rounding `sum` first.
    ///
    /// Exact for every combination of inputs whose scaled nonzero bits stay within the
    /// accumulator's fixed-point window (`2^-4352 .. 2^+4287`, which covers all 4-factor
    /// finite `f64` products including `FacePushTerms`). Any nonzero contribution falling
    /// below `2^-4352` fails closed to `NaN` (`is_finite() == false`), and any exceeding
    /// `2^+4287` fails closed to signed infinity.
    pub fn add_scaled_exact(&mut self, span: f64, sum: &Self, b: f64) {
        if let Some(nf) = sum.nonfinite {
            self.add((span * nf) * b);
            return;
        }
        if !span.is_finite() || !b.is_finite() {
            self.add((span * b) * f64::from(sum.sign()));
            return;
        }
        if span == 0.0 || b == 0.0 || sum.window.is_empty() {
            return;
        }
        let scale = kulisch::pair(span.to_bits(), b.to_bits(), Weight::Full);

        // Multi-limb sources (or a non-finite destination) accumulate the complete scaled
        // product into a clean staging accumulator first so upper-window overflow and
        // non-finite composition are independent of destination sign and limb splitting.
        let use_staged = sum.window.lo < sum.window.hi || self.nonfinite.is_some();
        let mut staged = ExactSum::new();
        let target: &mut ExactSum = if use_staged { &mut staged } else { &mut *self };

        let result = kulisch::add_scaled(
            &mut target.words,
            target.window,
            &sum.words,
            sum.window,
            &scale,
        );
        target.finish_insertion(result, scale.negative ^ (sum.window.sign_ext != 0));
        if use_staged {
            self.merge(&staged);
        }
    }

    /// Adds all components of `other` into `self`.
    pub fn merge(&mut self, other: &Self) {
        self.merge_signed(other, false);
    }

    /// Subtracts all components of `other` from `self`.
    pub fn merge_negated(&mut self, other: &Self) {
        self.merge_signed(other, true);
    }

    fn merge_signed(&mut self, other: &Self, subtract: bool) {
        if let Some(nf) = other.nonfinite {
            let term = if subtract { -nf } else { nf };
            self.nonfinite = Some(match self.nonfinite {
                Some(prev) => prev + term,
                None => term,
            });
            return;
        }
        if self.nonfinite.is_none() {
            let next = kulisch::merge(
                &mut self.words,
                self.window,
                &other.words,
                other.window,
                subtract,
            );
            self.finish(next);
        }
    }

    /// Exact sign (`-1`, `0`, or `+1`) of a finite accumulator without rounding or overflow.
    /// Returns `0` if non-finite.
    pub fn sign(&self) -> i8 {
        if self.nonfinite.is_some() {
            0
        } else {
            kulisch::sign(self.window)
        }
    }

    /// Rounds the exact accumulated value once to the nearest `f64` (ties to even),
    /// preserving signed zero on negative underflow and exact rounding at `f64::MAX`
    /// and subnormal boundaries.
    pub fn total(&self) -> f64 {
        if let Some(nf) = self.nonfinite {
            return nf;
        }
        let mut scratch = [0_u64; EXACT_WORDS];
        let mag = kulisch::magnitude(&self.words, self.window, &mut scratch);
        f64::from_bits(rounding::binary64(mag.words, mag.base, mag.negative, false))
    }

    /// Divides by the product of the counts, then rounds once to binary64.
    /// Passing the factors separately avoids overflow in a plane or time average.
    /// An empty slice leaves the sum unscaled.
    pub fn divided_total(&self, counts: &[core::num::NonZeroU64]) -> f64 {
        if let Some(nf) = self.nonfinite {
            return nf;
        }
        if self.window.is_empty() {
            return 0.0;
        }
        let lo = self.window.lo as usize;
        let hi = self.window.hi as usize;
        let negative = self.window.sign_ext != 0;
        let mut words = [0; EXACT_WORDS];
        for (i, digit) in words[lo..=hi].iter_mut().enumerate() {
            *digit = kulisch::magnitude_digit(self.words[lo + i], negative, i == 0);
        }

        // Dividing the integer quotient again gives the same floor. Any
        // remainder is below 2^-4352, well below the subnormal guard bit.
        let mut sticky = false;
        for count in counts {
            sticky |= kulisch::divide_count(&mut words[..=hi], count.get());
        }
        let base = -(kulisch::ZERO_WORD as i64) * 64;
        f64::from_bits(rounding::binary64(&words[..=hi], base, negative, sticky))
    }

    /// Rounds the exact scaled value `self * a * b` once to the nearest `f64` (ties to
    /// even), preserving signed zero on zero factors or negative underflow and avoiding
    /// both premature overflow when `|self| > f64::MAX` and spurious underflow or range
    /// failure when `|self * a * b|` lies below the fixed-point lower bound or near
    /// subnormal midpoints.
    pub fn scaled_total(&self, a: f64, b: f64) -> f64 {
        self.scaled_total_div(a, b, core::num::NonZeroU32::MIN)
    }

    /// For finite inputs, rounds the exact rational `(self * a * b) / divisor`
    /// once to the nearest `f64` (ties to even). Integer-weighted stages can
    /// share a divisor without first rounding each fractional weight.
    pub fn scaled_total_div(&self, a: f64, b: f64, divisor: core::num::NonZeroU32) -> f64 {
        if let Some(nf) = self.nonfinite {
            return (nf * a) * b;
        }
        if !a.is_finite() || !b.is_finite() {
            return (a * b) * f64::from(self.sign());
        }
        let mut scratch = [0_u64; REPORT_WORDS];
        let q = kulisch::scaled(
            &self.words,
            self.window,
            a.to_bits(),
            b.to_bits(),
            divisor.get(),
            &mut scratch,
        );
        f64::from_bits(rounding::binary64(q.words, q.base, q.negative, q.remainder))
    }
}

/// Exact sum of squared face velocities in a range of first-axis layers.
/// Ghosts and layers beyond the grid are excluded. Merge disjoint
/// parts before rounding the energy
/// with `squares.scaled_total(0.5, velocity.layout().cell_volume())`.
pub fn velocity_squares_in<const D: usize>(
    velocity: &Velocity<D>,
    layers: Range<usize>,
) -> ExactSum {
    let mut words = [0; EXACT_WORDS];
    let mut nonfinite = None;
    for (_, row) in velocity.faces().rows_in(layers) {
        for &u in row {
            if u.is_finite() {
                kulisch::add_square(&mut words, u.to_bits());
            } else {
                nonfinite = Some(nonfinite.unwrap_or(0.0) + u * u);
            }
        }
    }
    let window = kulisch::squares_window(&mut words);
    ExactSum {
        words,
        window,
        nonfinite,
    }
}

/// Finite normalized Wide inputs. Keep scale and divisor outside the
/// reduction so no intermediate rate must be representable as an f64.
pub(super) fn round_rates(
    terms: [(u64, i32); 3],
    weights: [u32; 3],
    scale: f64,
    divisor: core::num::NonZeroU32,
) -> f64 {
    let [a, b, c] = from_fn(|i| kulisch::Rate {
        digits: terms[i].0,
        power: terms[i].1,
        weight: weights[i],
    });
    if !scale.is_finite() {
        let mut words = [0; EXACT_WORDS];
        let sign = match kulisch::stage_sum(&mut words, a, b, c) {
            kulisch::StageSum::Zero { .. } => 0,
            kulisch::StageSum::Live { window, .. } => kulisch::sign(window),
        };
        return f64::from(sign) * scale;
    }
    let mut scratch = [0; REPORT_WORDS];
    let q = kulisch::scaled_rates(a, b, c, scale.to_bits(), divisor.get(), &mut scratch);
    f64::from_bits(rounding::binary64(q.words, q.base, q.negative, q.remainder))
}

/// Exact overflow-free strict ordering `a < b` for two finite [`ExactSum`] values,
/// comparing two's-complement signs and words directly without subtracting.
fn exact_less(a: &ExactSum, b: &ExactSum) -> bool {
    kulisch::less(&a.words, a.window, &b.words, b.window)
}

/// Per-face exact decompositions emitted by [`push_exact`].
///
/// The per-term fields (`force`, `buoyancy`, `drag`) use their own work baselines
/// (`body_force_uniform`, `neutral`, and none respectively). The net acceleration
/// `total` is computed after skipping any identically uniform walled spatial
/// component and subtracting the combined `walled_uniform` hydrostatic offset on walled
/// axes. On walled axes, `total` therefore differs from `force + buoyancy + drag`
/// whenever those hydrostatic offsets differ.
#[non_exhaustive]
pub struct FacePushTerms<'a> {
    /// Face velocity `u`.
    pub velocity: f64,
    /// Constant drive plus spatial force less its hydrostatic offset
    /// (`drive + body_force - body_force_uniform`), for force-work accounting.
    pub force: &'a ExactSum,
    /// Buoyancy acceleration (full on periodic axes, relative to `neutral` on walled
    /// axes), for buoyancy-work accounting.
    pub buoyancy: &'a ExactSum,
    /// Combined acceleration of all drags holding this face (without hydrostatic
    /// subtraction), for drag-work accounting.
    pub drag: &'a ExactSum,
    /// Exact net acceleration after hydrostatic subtraction.
    pub total: &'a ExactSum,
}

impl FacePushTerms<'_> {
    /// The single rounding of `total` written to the face.
    pub fn applied(&self) -> f64 {
        self.total.total()
    }
}

/// Exact `[low, high]` bounds of the combined acceleration along one walled axis across
/// a set of layers, returned by [`walled_push_bounds`].
#[derive(Debug, Clone, Copy)]
pub struct WalledBounds {
    low: ExactSum,
    high: ExactSum,
    has_value: bool,
    nonfinite: bool,
}

impl WalledBounds {
    pub const EMPTY: Self = Self {
        low: ExactSum::ZERO,
        high: ExactSum::ZERO,
        has_value: false,
        nonfinite: false,
    };

    /// Merges another slab's bounds along the same walled axis.
    pub fn merge(&mut self, other: Self) {
        if self.nonfinite {
            return;
        }
        if other.nonfinite {
            self.nonfinite = true;
            return;
        }
        if !other.has_value {
            return;
        }
        if !self.has_value {
            self.low = other.low;
            self.high = other.high;
            self.has_value = true;
            return;
        }
        if exact_less(&other.low, &self.low) {
            self.low = other.low;
        }
        if exact_less(&self.high, &other.high) {
            self.high = other.high;
        }
    }

    fn absorb(&mut self, value: &ExactSum) {
        if self.nonfinite {
            return;
        }
        if !value.is_finite() {
            self.nonfinite = true;
            return;
        }
        if !self.has_value {
            self.low = *value;
            self.high = *value;
            self.has_value = true;
            return;
        }
        if exact_less(value, &self.low) {
            self.low = *value;
        }
        if exact_less(&self.high, value) {
            self.high = *value;
        }
    }

    /// Extracts the shared exact hydrostatic offset (`ExactSum::ZERO` if empty,
    /// non-finite, or straddling zero): `low` when strictly positive and `high` when
    /// strictly negative.
    pub fn common_offset(self) -> ExactSum {
        if self.nonfinite || !self.has_value {
            return ExactSum::ZERO;
        }
        if self.low.sign() > 0 {
            self.low
        } else if self.high.sign() < 0 {
            self.high
        } else {
            ExactSum::ZERO
        }
    }
}

/// Adds buoyancy relative to `neutral` (`per_unit * (0.5 * c_below + 0.5 * c_above - neutral)`)
/// directly into `acc` using exponent-balanced products so overflowing individual
/// differences (`c_below - neutral`) never corrupt finite averaged accelerations.
#[inline]
fn add_relative_buoyancy(
    acc: &mut ExactSum,
    b_axis: f64,
    c_below: f64,
    c_above: f64,
    neutral: f64,
) {
    acc.add_pair(b_axis, c_below, Weight::Half);
    acc.add_pair(b_axis, c_above, Weight::Half);
    acc.add_pair(-b_axis, neutral, Weight::Full);
}

/// Computes per-axis exact `[low, high]` bounds of the combined non-constant acceleration
/// (`body_force + neutral-relative buoyancy + merged drags`) across all moving faces in
/// `layers` for walled axes. Periodic axes return [`WalledBounds::EMPTY`].
///
/// Constant walled forces enter only pressure and are excluded here. Setting
/// `skip_body_force[axis]` likewise omits an identically uniform walled spatial component
/// along that axis, and buoyancy is measured relative to `neutral`, so a uniform scalar
/// equal to `neutral` contributes zero hydrostatic shift (while any constant difference
/// `scalar - neutral` enters the extracted hydrostatic offset).
pub fn walled_push_bounds<const D: usize>(
    velocity: &Velocity<D>,
    body_force: &Faces<D>,
    skip_body_force: [bool; D],
    buoyancy: Option<(&Scalar<D>, [f64; D], f64)>,
    drags: Option<&MergedDrags<D>>,
    layers: Range<usize>,
) -> Result<[WalledBounds; D], LayoutMismatch> {
    push_bounds(
        velocity,
        body_force,
        skip_body_force,
        buoyancy,
        drags,
        layers,
        None,
    )
}

/// Peak absolute acceleration written by [`push_exact`] at the current
/// velocity and scalar. The same combined offset is removed between walls.
/// A rounded overflow saturates here only. The step still refuses it.
pub fn applied_push_peaks<const D: usize>(
    velocity: &Velocity<D>,
    drive: [f64; D],
    body_force: &Faces<D>,
    skip_body_force: [bool; D],
    buoyancy: Option<(&Scalar<D>, [f64; D], f64)>,
    drags: Option<&MergedDrags<D>>,
) -> Result<[f64; D], LayoutMismatch> {
    let layout = velocity.layout();
    let bounds = push_bounds(
        velocity,
        body_force,
        skip_body_force,
        buoyancy,
        drags,
        0..layout.cells()[0],
        Some(drive),
    )?;
    Ok(from_fn(|a| {
        let band = bounds[a];
        if band.nonfinite {
            return f64::INFINITY;
        }
        let offset = if layout.ends()[a] == Ends::Periodic {
            ExactSum::ZERO
        } else {
            band.common_offset()
        };
        // Subtraction of a common value and nearest rounding are monotone.
        let magnitude = |mut endpoint: ExactSum| {
            endpoint.merge_negated(&offset);
            endpoint.total().abs().min(f64::MAX)
        };
        magnitude(band.low).max(magnitude(band.high))
    }))
}

/// The hydrostatic scan skips all periodic axes. The stability scan includes
/// them with their uniform drive and the full, unshifted scalar.
fn push_bounds<const D: usize>(
    velocity: &Velocity<D>,
    body_force: &Faces<D>,
    skip_body_force: [bool; D],
    buoyancy: Option<(&Scalar<D>, [f64; D], f64)>,
    drags: Option<&MergedDrags<D>>,
    layers: Range<usize>,
    periodic_drive: Option<[f64; D]>,
) -> Result<[WalledBounds; D], LayoutMismatch> {
    let layout = *velocity.layout();
    matched(&layout, body_force.layout())?;
    if let Some((scalar, _, _)) = buoyancy {
        matched(&layout, scalar.layout())?;
    }
    if let Some(drags) = drags {
        matched(&layout, drags.layout())?;
    }

    let (n, strides, ends) = (layout.cells()[D - 1], layout.strides(), layout.ends());
    let vel_blocks = velocity.faces().blocks();
    let bf_blocks = body_force.blocks();
    let mut bounds = [WalledBounds::EMPTY; D];
    let mut combined = ExactSum::new();

    for axis in 0..D {
        let periodic = ends[axis] == Ends::Periodic;
        if periodic && periodic_drive.is_none() {
            continue;
        }
        let drive = if periodic {
            periodic_drive.map_or(0.0, |d| d[axis])
        } else {
            0.0
        };
        let include_bf = periodic || !skip_body_force[axis];
        let stride = strides[axis];
        let b_axis = buoyancy.map_or(0.0, |(_, per_unit, _)| per_unit[axis]);
        let held = drags.map_or(&[][..], |d| d.held_in(axis, &layers));
        let mut cursor = 0usize;
        let mut axis_bounds = WalledBounds::EMPTY;

        for row in layout.rows_in(layout.first_moving(axis), layers.clone()) {
            let (base, m) = (layout.padded(row), n - row[D - 1]);
            for k in 0..m {
                let at = base + k;
                let u = vel_blocks[axis][at];

                combined.clear();
                if drive != 0.0 {
                    combined.add(drive);
                }
                if include_bf {
                    combined.add(bf_blocks[axis][at]);
                }
                if let Some((scalar, _, neutral)) = buoyancy
                    && b_axis != 0.0
                {
                    let c_below = scalar.values[at - stride];
                    let c_above = scalar.values[at];
                    let reference = if periodic { 0.0 } else { neutral };
                    add_relative_buoyancy(&mut combined, b_axis, c_below, c_above, reference);
                }
                while cursor < held.len() && held[cursor].at < at {
                    cursor += 1;
                }
                while cursor < held.len() && held[cursor].at == at {
                    let h = held[cursor];
                    combined.add_scaled_difference(h.rate, h.velocity, u);
                    cursor += 1;
                }
                axis_bounds.absorb(&combined);
            }
        }
        bounds[axis] = axis_bounds;
    }
    Ok(bounds)
}

/// Overwrites `out` with the exact net acceleration on every moving face in `out.layers()`
/// from `drive`, `body_force`, optional `buoyancy` (`(scalar, per_unit, neutral)`), and
/// pre-merged `drags`, combining all terms in a stack-only lossless [`ExactSum`] per face
/// and subtracting the exact `walled_uniform` hydrostatic offset on walled axes before
/// rounding once to `f64`. Wall-normal faces are zeroed.
///
/// Caller contract:
/// - `drive[axis]` is the uniform body force on periodic axes and `0.0` on walled axes
///   (where a constant force enters only pressure).
/// - `body_force_uniform[axis]` is `0.0` on periodic axes and the hydrostatic offset of
///   `body_force` on walled axes (excluded from reported [`FacePushTerms::force`] work).
/// - `skip_body_force[axis]` is `true` only on walled axes where `body_force` is
///   identically constant across all moving faces of that axis; it is then omitted from
///   the combined acceleration (and must match the flag passed to [`walled_push_bounds`]).
/// - `walled_uniform[axis]` is [`ExactSum::ZERO`] on periodic axes and the combined exact
///   hydrostatic offset from [`WalledBounds::common_offset`] on walled axes, subtracted
///   only from [`FacePushTerms::total`] (and `out`), not from individual work terms.
///
/// Calls `observe` once per moving face with the velocity and exact terms for work
/// accounting.
#[expect(clippy::too_many_arguments, reason = "exact face push combiner")]
pub fn push_exact<'a, const D: usize>(
    velocity: &Velocity<D>,
    drive: [f64; D],
    body_force: &Faces<D>,
    body_force_uniform: [f64; D],
    skip_body_force: [bool; D],
    walled_uniform: &[ExactSum; D],
    buoyancy: Option<(&Scalar<D>, [f64; D], f64)>,
    drags: Option<&MergedDrags<D>>,
    out: impl Into<FacesPart<'a, D>>,
    mut observe: impl FnMut(&FacePushTerms<'_>),
) -> Result<(), LayoutMismatch> {
    let layout = *velocity.layout();
    let mut out = out.into();
    matched(&layout, body_force.layout())?;
    matched(&layout, out.layout())?;
    if let Some((scalar, _, _)) = buoyancy {
        matched(&layout, scalar.layout())?;
    }
    if let Some(drags) = drags {
        matched(&layout, drags.layout())?;
    }

    out.rows_mut().for_each(|(_, row)| row.fill(0.0));

    let (layers, start) = (out.layers(), out.start());
    let (n, strides, ends) = (layout.cells()[D - 1], layout.strides(), layout.ends());
    let vel_blocks = velocity.faces().blocks();
    let bf_blocks = body_force.blocks();

    let mut force_work = ExactSum::new();
    let mut buoy_work = ExactSum::new();
    let mut drag_parts = ExactSum::new();
    let mut combined = ExactSum::new();

    for (axis, out_block) in out.blocks_mut().enumerate() {
        let drive_axis = drive[axis];
        let neg_bf_offset = -body_force_uniform[axis];
        let walled_offset = &walled_uniform[axis];
        let is_periodic = ends[axis] == Ends::Periodic;
        let skip_bf = !is_periodic && skip_body_force[axis];
        let stride = strides[axis];
        let b_axis = buoyancy.map_or(0.0, |(_, per_unit, _)| per_unit[axis]);
        let held = drags.map_or(&[][..], |d| d.held_in(axis, &layers));
        let mut cursor = 0usize;

        for row in layout.rows_in(layout.first_moving(axis), layers.clone()) {
            let (base, m) = (layout.padded(row), n - row[D - 1]);
            for k in 0..m {
                let at = base + k;
                let u = vel_blocks[axis][at];
                let f = bf_blocks[axis][at];

                force_work.clear();
                force_work.add_terms([drive_axis, f, neg_bf_offset]);

                combined.clear();
                if is_periodic {
                    combined.merge(&force_work);
                } else if !skip_bf {
                    combined.add(f);
                }

                buoy_work.clear();
                if let Some((scalar, _, neutral)) = buoyancy
                    && b_axis != 0.0
                {
                    let c_below = scalar.values[at - stride];
                    let c_above = scalar.values[at];
                    if is_periodic {
                        buoy_work.add_pair(b_axis, c_below, Weight::Half);
                        buoy_work.add_pair(b_axis, c_above, Weight::Half);
                    } else {
                        add_relative_buoyancy(&mut buoy_work, b_axis, c_below, c_above, neutral);
                    }
                    combined.merge(&buoy_work);
                }

                drag_parts.clear();
                while cursor < held.len() && held[cursor].at < at {
                    cursor += 1;
                }
                while cursor < held.len() && held[cursor].at == at {
                    let h = held[cursor];
                    drag_parts.add_scaled_difference(h.rate, h.velocity, u);
                    cursor += 1;
                }
                combined.merge(&drag_parts);

                if !is_periodic {
                    combined.merge_negated(walled_offset);
                }

                let terms = FacePushTerms {
                    velocity: u,
                    force: &force_work,
                    buoyancy: &buoy_work,
                    drag: &drag_parts,
                    total: &combined,
                };
                out_block[at - start] = terms.applied();
                observe(&terms);
            }
        }
    }
    Ok(())
}

/// The places of the faces of component `axis` that lie in no wall.
fn moving<const D: usize>(layout: Layout<D>, axis: usize) -> impl Iterator<Item = usize> {
    layout.rows(layout.first_moving(axis)).flat_map(move |row| {
        let first = layout.padded(row);
        first..first + layout.cells()[D - 1] - row[D - 1]
    })
}

/// Merges up to 4 terms into a 4-part non-overlapping expansion without intermediate
/// truncation, compressing the combined expansion before keeping the top 4 components.
pub(super) fn add_terms<const K: usize>(parts: &mut Parts, terms: [f64; K]) {
    const { assert!(K <= 4) };
    // Fast path for a single term into a 0- or 1-slot expansion.
    if K == 1 {
        let term = terms[0];
        if term == 0.0 {
            return;
        }
        if !term.is_finite() || !parts[0].is_finite() {
            *parts = [parts[0] + term, 0.0, 0.0, 0.0];
            return;
        }
        if parts[0] == 0.0 {
            *parts = [term, 0.0, 0.0, 0.0];
            return;
        }
        if parts[1] == 0.0 {
            let [high, low] = two_sum(parts[0], term);
            if !high.is_finite() {
                *parts = [high, 0.0, 0.0, 0.0];
            } else if high == 0.0 {
                *parts = [0.0; 4];
            } else {
                *parts = [high, low, 0.0, 0.0];
            }
            return;
        }
    }
    if terms.iter().all(|&t| t == 0.0) {
        return;
    }
    if !parts[0].is_finite() || terms.iter().any(|t| !t.is_finite()) {
        let mut sum = parts[0];
        for term in terms {
            sum += term;
        }
        *parts = [sum, 0.0, 0.0, 0.0];
        return;
    }
    match try_merge_terms(*parts, terms) {
        Ok(merged) => *parts = merged,
        Err(overflow) => *parts = [overflow, 0.0, 0.0, 0.0],
    }
}

fn try_merge_terms<const K: usize>(parts: Parts, terms: [f64; K]) -> Result<Parts, f64> {
    // Load existing non-zero parts in least-to-most significant order into an 8-slot buffer.
    let mut exp = [0.0; 8];
    let mut len = 0;
    for &part in parts.iter().rev() {
        if part != 0.0 {
            exp[len] = part;
            len += 1;
        }
    }
    // Grow expansion by every non-zero term before compressing or truncating.
    for term in terms {
        if term == 0.0 {
            continue;
        }
        let mut next = [0.0; 8];
        let mut next_len = 0;
        let mut q = term;
        for &part in &exp[..len] {
            let [sum, err] = two_sum(q, part);
            if !sum.is_finite() {
                return Err(sum);
            }
            if err != 0.0 {
                next[next_len] = err;
                next_len += 1;
            }
            q = sum;
        }
        if q != 0.0 {
            next[next_len] = q;
            next_len += 1;
        }
        exp = next;
        len = next_len;
    }
    if len == 0 {
        return Ok([0.0; 4]);
    }
    let Some(count) = compress(&mut exp, len) else {
        return Err(exp[0]);
    };
    let keep = count.min(4);
    let mut out = [0.0; 4];
    for (slot, value) in out.iter_mut().take(keep).zip(exp[..count].iter().rev()) {
        *slot = *value;
    }
    Ok(out)
}

/// Fixed-capacity non-overlapping expansion in least-to-most significant order,
/// used to retain exact intermediate terms across a bounded number of additions
/// before compressing and rounding once.
pub(super) struct Expansion<const N: usize> {
    buf: [f64; N],
    len: usize,
    nonfinite: Option<f64>,
}

impl<const N: usize> Expansion<N> {
    pub(super) fn new() -> Self {
        Self {
            buf: [0.0; N],
            len: 0,
            nonfinite: None,
        }
    }

    pub(super) fn add(&mut self, term: f64) {
        if term == 0.0 {
            return;
        }
        if let Some(bad) = &mut self.nonfinite {
            *bad += term;
            return;
        }
        if !term.is_finite() {
            let mut sum = term;
            for &part in self.buf[..self.len].iter().rev() {
                sum += part;
            }
            self.nonfinite = Some(sum);
            self.len = 0;
            return;
        }
        if self.len == N {
            let Some(count) = compress(&mut self.buf, self.len) else {
                self.nonfinite = Some(self.buf[0]);
                self.len = 0;
                return;
            };
            if count == N {
                // Drop the least-significant component to preserve a free slot.
                self.buf.copy_within(1..N, 0);
                self.buf[N - 1] = 0.0;
                self.len = N - 1;
            } else {
                self.len = count;
            }
        }
        let mut next = [0.0; N];
        let mut next_len = 0;
        let mut q = term;
        for &part in &self.buf[..self.len] {
            let [sum, err] = two_sum(q, part);
            if !sum.is_finite() {
                self.nonfinite = Some(sum);
                self.len = 0;
                return;
            }
            if err != 0.0 {
                next[next_len] = err;
                next_len += 1;
            }
            q = sum;
        }
        if q != 0.0 {
            next[next_len] = q;
            next_len += 1;
        }
        self.buf = next;
        self.len = next_len;
    }

    /// Compresses the expansion and returns its exact round-to-nearest-even `f64` sum.
    pub(super) fn total(mut self) -> f64 {
        if let Some(bad) = self.nonfinite {
            return bad;
        }
        if self.len == 0 {
            return 0.0;
        }
        let Some(count) = compress(&mut self.buf, self.len) else {
            return self.buf[0];
        };
        total_increasing(&self.buf[..count])
    }

    /// Compresses the expansion and returns its top two non-overlapping components `[hi, lo]`.
    pub(super) fn top_two(mut self) -> [f64; 2] {
        if let Some(bad) = self.nonfinite {
            return [bad, 0.0];
        }
        if self.len == 0 {
            return [0.0, 0.0];
        }
        let Some(count) = compress(&mut self.buf, self.len) else {
            return [self.buf[0], 0.0];
        };
        match count {
            0 => [0.0, 0.0],
            1 => [self.buf[0], 0.0],
            _ => [self.buf[count - 1], self.buf[count - 2]],
        }
    }
}

/// Compacts an increasing-magnitude expansion in `buf[..len]` until every adjacent
/// non-zero pair is non-overlapping. Returns `None` with the non-finite sum in `buf[0]`
/// on overflow.
fn compress<const N: usize>(buf: &mut [f64; N], mut len: usize) -> Option<usize> {
    // Bounded fixed-point sweep for expansions of at most `N` components.
    for _ in 0..(2 * N) {
        if len <= 1 {
            return Some(len);
        }
        let prev = *buf;
        let prev_len = len;
        // Top-down pass (most-to-least significant).
        let mut q = buf[len - 1];
        let mut bottom = len - 1;
        let mut scratch = [0.0; N];
        for i in (0..len - 1).rev() {
            let [sum, err] = two_sum(q, buf[i]);
            if !sum.is_finite() {
                buf[0] = sum;
                return None;
            }
            if err != 0.0 {
                scratch[bottom] = sum;
                bottom -= 1;
                q = err;
            } else {
                q = sum;
            }
        }
        scratch[bottom] = q;
        // Bottom-up pass (least-to-most significant).
        let mut top = 0;
        for &item in &scratch[bottom + 1..len] {
            let [sum, err] = two_sum(item, q);
            if !sum.is_finite() {
                buf[0] = sum;
                return None;
            }
            if err != 0.0 {
                buf[top] = err;
                top += 1;
            }
            q = sum;
        }
        if q != 0.0 {
            buf[top] = q;
            top += 1;
        }
        for slot in &mut buf[top..] {
            *slot = 0.0;
        }
        len = top;
        if len == prev_len && *buf == prev {
            return Some(len);
        }
    }
    Some(len)
}

/// The same sum, with each part below the last digit of the one before.
fn settled(parts: Parts) -> Parts {
    if !parts[0].is_finite() {
        return [parts[0], 0.0, 0.0, 0.0];
    }
    let mut buf = [0.0; 8];
    let mut len = 0;
    for &part in parts.iter().rev() {
        if part != 0.0 {
            buf[len] = part;
            len += 1;
        }
    }
    if len == 0 {
        return [0.0; 4];
    }
    let Some(count) = compress(&mut buf, len) else {
        return [buf[0], 0.0, 0.0, 0.0];
    };
    let mut out = [0.0; 4];
    let keep = count.min(4);
    for (slot, value) in out.iter_mut().take(keep).zip(buf[..count].iter().rev()) {
        *slot = *value;
    }
    out
}

/// Exact round-to-nearest-even `f64` sum of a non-overlapping increasing-magnitude slice,
/// breaking exact half-ulp ties using the sign of the remaining non-zero tail.
fn total_increasing(exp: &[f64]) -> f64 {
    let Some(&p0) = exp.last() else {
        return 0.0;
    };
    let p1 = if exp.len() >= 2 {
        exp[exp.len() - 2]
    } else {
        0.0
    };
    let tail = if exp.len() >= 3 {
        exp[exp.len() - 3]
    } else {
        0.0
    };
    if !p0.is_finite() || p1 == 0.0 {
        return p0;
    }
    if tail != 0.0 && tail.is_sign_positive() == p1.is_sign_positive() {
        let neighbor = if p1 > 0.0 {
            p0.next_up()
        } else {
            p0.next_down()
        };
        if neighbor.is_finite() {
            if neighbor - p0 == 2.0 * p1 {
                return neighbor;
            }
        } else {
            let ulp = if p1 > 0.0 {
                p0 - p0.next_down()
            } else {
                p0.next_up() - p0
            };
            if ulp == 2.0 * p1.abs() {
                return neighbor;
            }
        }
    }
    p0 + p1
}

/// Exact round-to-nearest-even `f64` sum of a non-overlapping 4-part expansion,
/// breaking exact half-ulp ties using the sign of the remaining non-zero tail.
pub(super) fn total(parts: Parts) -> f64 {
    let settled = settled(parts);
    let mut inc = [0.0; 4];
    let mut len = 0;
    for &part in settled.iter().rev() {
        if part != 0.0 {
            inc[len] = part;
            len += 1;
        }
    }
    total_increasing(&inc[..len])
}

/// The sum, and what that rounds away.
///
/// Orders by magnitude (Dekker's `FastTwoSum`) so `sum - a` cannot overflow
/// whenever `sum = a + b` is finite (including `f64::MAX` paired with `-3 * 2^970`).
pub(super) fn two_sum(x: f64, y: f64) -> [f64; 2] {
    let (a, b) = if x.abs() >= y.abs() { (x, y) } else { (y, x) };
    let sum = a + b;
    [sum, b - (sum - a)]
}

/// Four terms whose exact sum is `scale * (a + b)` (or half that when `half` is set),
/// scaling by exact powers of two so neither `a + b` overflows nor a subnormal `scale`
/// underflows when halved.
pub(super) fn scaled_sum_product(mut scale: f64, mut a: f64, mut b: f64, half: bool) -> [f64; 4] {
    if scale == 0.0 {
        return [0.0; 4];
    }
    if !scale.is_finite() || !a.is_finite() || !b.is_finite() {
        let factor = if half { 0.5 * scale } else { scale };
        return [factor * (a + b), 0.0, 0.0, 0.0];
    }
    // 2^1020 and 2^-1021 as exact IEEE-754 f64 constants (no_std).
    const OVERFLOW_GUARD: f64 = f64::from_bits((1023 + 1020) << 52);
    const HALF_SAFE_MIN: f64 = f64::from_bits((1023 - 1021) << 52);
    let mut extra_exp: i32 = if half { -1 } else { 0 };
    if a.abs().max(b.abs()) > OVERFLOW_GUARD {
        a *= 0.5;
        b *= 0.5;
        extra_exp += 1;
    }
    if extra_exp == -1 {
        if scale.abs() >= HALF_SAFE_MIN {
            scale *= 0.5;
        } else {
            a *= 0.5;
            b *= 0.5;
        }
        extra_exp = 0;
    } else if extra_exp == 1 && scale.abs() <= f64::MAX * 0.5 {
        scale *= 2.0;
        extra_exp = 0;
    }
    let [sum_hi, sum_lo] = two_sum(a, b);
    let [p0, p1] = product(scale, sum_hi);
    let [p2, p3] = product(scale, sum_lo);
    if extra_exp == 1 {
        [p0 * 2.0, p1 * 2.0, p2 * 2.0, p3 * 2.0]
    } else {
        [p0, p1, p2, p3]
    }
}

/// The product, and what that rounds away.
///
/// Scales factors by exact powers of two before Veltkamp splitting so extreme finite
/// factors (including zero products with `f64::MAX`) never overflow intermediate splits.
pub(super) fn product(x: f64, y: f64) -> [f64; 2] {
    let prod = x * y;
    if !prod.is_finite() || prod == 0.0 {
        return [prod, 0.0];
    }
    // 2^500 and 2^512 as exact power-of-two IEEE-754 f64 constants (no_std).
    const HI_LIMIT: f64 = f64::from_bits((1023 + 500) << 52);
    const LO_LIMIT: f64 = f64::from_bits((1023 - 500) << 52);
    const SCALE_UP: f64 = f64::from_bits((1023 + 512) << 52);
    const SCALE_DN: f64 = f64::from_bits((1023 - 512) << 52);
    let scale = |v: f64| {
        let a = v.abs();
        if a > HI_LIMIT {
            (v * SCALE_DN, SCALE_UP)
        } else if a < LO_LIMIT {
            (v * SCALE_UP, SCALE_DN)
        } else {
            (v, 1.0)
        }
    };
    let (sx, ux) = scale(x);
    let (sy, uy) = scale(y);
    let sp = sx * sy;
    // Halves of 26 digits, whose products are exact.
    let halves = |v: f64| {
        let shifted = 134_217_729.0 * v;
        let high = shifted - (shifted - v);
        [high, v - high]
    };
    let ([a, b], [c, d]) = (halves(sx), halves(sy));
    let serr = ((a * c - sp) + a * d + b * c) + b * d;
    let err = if ux == uy {
        (serr * ux) * uy
    } else {
        serr * (ux * uy)
    };
    [prod, err]
}

//! Exact sums of binary64 components and scaled products.

use core::cmp::Ordering;

use crate::grid::CellAxis;

use super::{Compensated, MIN_SUBNORMAL, SUBNORMAL_SCALE};

pub(crate) const FRACTION_BITS: u32 = f64::MANTISSA_DIGITS - 1;
pub(crate) const MIN_EXPONENT: i32 = f64::MIN_EXP - f64::MANTISSA_DIGITS as i32;
pub(crate) const WIDENED_BITS: i32 = 64;

const WORD_BITS: usize = u128::BITS as usize;
const UNIT_EXPONENT: i32 = MIN_EXPONENT - WIDENED_BITS;
const PRODUCT_UNIT_EXPONENT: i32 = 2 * MIN_EXPONENT + f64::MIN_EXP - 1;
// The finest input is a subnormal in widened units. Leave room for the
// sum of sixteen maximum finite operands and its two's-complement sign.
const SUM_WORDS: usize = ((f64::MAX_EXP - UNIT_EXPONENT + 5) as usize).div_ceil(WORD_BITS);
// A product can include two least subnormals and a minimum normal scale.
const PRODUCT_SUM_WORDS: usize =
    ((f64::MAX_EXP - PRODUCT_UNIT_EXPONENT + 5) as usize).div_ceil(WORD_BITS);
type ComponentSum = ExactSum<SUM_WORDS, UNIT_EXPONENT>;
type ProductSum = ExactSum<PRODUCT_SUM_WORDS, PRODUCT_UNIT_EXPONENT>;

// A face term can use a minimum normal speed scale and a widened distance.
// Opposing products can exceed binary64 before cancelling. Leave a sign
// bit and enough carry for the 24 coordinate products and the residual.
const AFFINE_EXPONENT: i32 = PRODUCT_UNIT_EXPONENT - WIDENED_BITS;
const AFFINE_WORDS: usize = ((2 * f64::MAX_EXP - AFFINE_EXPONENT + 6) as usize).div_ceil(WORD_BITS);
type AffineSum = ExactSum<AFFINE_WORDS, AFFINE_EXPONENT>;

// Comparing clock-shifted quotients can multiply a clock component by two
// scaled rates. Each physical rate component is smaller than 2 * 2^1024.
// Leave room for their products and the carry from summing all terms.
const FLIGHT_EXPONENT: i32 = 3 * MIN_EXPONENT + 2 * (f64::MIN_EXP - 1);
const FLIGHT_WORDS: usize = ((3 * f64::MAX_EXP - FLIGHT_EXPONENT + 8) as usize).div_ceil(WORD_BITS);
type FlightSum = ExactSum<FLIGHT_WORDS, FLIGHT_EXPONENT>;

// Preserve the first curvature correction v * g * t * t * scale^2 / 2.
const AFFINE_STEP_EXPONENT: i32 = 4 * MIN_EXPONENT + 2 * (f64::MIN_EXP - 1) - WIDENED_BITS - 2;
const AFFINE_STEP_WORDS: usize =
    ((3 * f64::MAX_EXP - AFFINE_STEP_EXPONENT + 8) as usize).div_ceil(WORD_BITS);
type AffineStepSum = ExactSum<AFFINE_STEP_WORDS, AFFINE_STEP_EXPONENT>;

/// The exact numerator of a signed affine sample, in the requested rate units.
/// The plane, point, and face components stay separate through cancellation.
/// Each rate scale is a normal power of two at most one.
pub(crate) struct AffineNumerator {
    sum: AffineSum,
    span_m: f64,
}

pub(crate) struct AffineRateBounds {
    words: [Compensated; 2],
    widened_error: f64,
}

impl AffineNumerator {
    pub(crate) fn new(
        bounds: CellAxis,
        offset_m: Compensated,
        fine_m: Compensated,
        rates: [(Compensated, f64); 2],
    ) -> Option<Self> {
        let mut sum = AffineSum::new([], []);
        let span_m = bounds.size_m;
        for ((rate, scale), (plane_m, direction)) in rates
            .into_iter()
            .zip([(bounds.upper_m, -1.0), (bounds.lower_m, 1.0)])
        {
            let exponent = least_bit(scale);
            for value in [rate.rounded(), rate.residual()].map(|word| direction * word) {
                for term in [
                    offset_m.rounded(),
                    offset_m.residual(),
                    -plane_m.rounded(),
                    -plane_m.residual(),
                ] {
                    sum.add_product_with_limit(term, value, exponent, 2 * f64::MAX_EXP)?;
                }
                for term in [fine_m.rounded(), fine_m.residual()] {
                    sum.add_product_with_limit(
                        term,
                        value,
                        exponent - WIDENED_BITS,
                        2 * f64::MAX_EXP,
                    )?;
                }
            }
        }
        Some(Self { sum, span_m })
    }

    pub(crate) fn rounded(&self) -> f64 {
        self.sum.divide_rounded(self.span_m, 0)
    }

    pub(crate) fn sign(&self) -> Ordering {
        self.sum.sign()
    }

    /// Find a power-of-two rate widening, using the most available precision
    /// if the sample will remain subnormal at the largest feasible scale.
    pub(crate) fn widening_for_small_rate(&self, maximum: i32) -> i32 {
        let normal = |widening| self.sum.divide_rounded(self.span_m, widening).is_normal();
        if !normal(maximum) {
            return maximum;
        }
        let (mut lower, mut upper) = (0, maximum);
        while upper - lower > 1 {
            let midpoint = i32::midpoint(lower, upper);
            if normal(midpoint) {
                upper = midpoint;
            } else {
                lower = midpoint;
            }
        }
        upper
    }

    pub(crate) fn compensated(mut self) -> Option<Compensated> {
        let rounded = self.rounded();
        if !rounded.is_finite() || rounded == 0.0 && !self.sum.is_zero() {
            return None;
        }
        self.sum
            .add_product_with_limit(-rounded, self.span_m, 0, 2 * f64::MAX_EXP)?;
        let residual = self.rounded();
        Some(Compensated { rounded, residual })
    }

    /// Preserve an affine rate contribution below the lattice of its scale
    /// until a short flight multiplies that rate by time.
    pub(crate) fn with_widened_tail(mut self) -> Option<[Compensated; 2]> {
        self.take_widened_words()
    }

    pub(crate) fn bounded_rate(mut self) -> Option<AffineRateBounds> {
        let words = self.take_widened_words()?;
        let widened_error = if self.sum.is_zero() {
            0.0
        } else {
            self.sum
                .divide_rounded(self.span_m, WIDENED_BITS)
                .abs()
                .next_up()
                * if self.sum.is_negative() { -1.0 } else { 1.0 }
        };
        widened_error.is_finite().then_some(AffineRateBounds {
            words,
            widened_error,
        })
    }

    fn take_widened_words(&mut self) -> Option<[Compensated; 2]> {
        let mut take_word = |widening| {
            let word = self.sum.divide_rounded(self.span_m, widening);
            if !word.is_finite() {
                return None;
            }
            self.sum
                .add_product_with_limit(-word, self.span_m, -widening, 2 * f64::MAX_EXP)?;
            Some(word)
        };
        let (rounded, residual) = (take_word(0)?, take_word(0)?);
        let (wide, low) = (take_word(WIDENED_BITS)?, take_word(WIDENED_BITS)?);
        Some([
            Compensated { rounded, residual },
            Compensated::sum(wide, low),
        ])
    }
}

impl<const WORDS: usize, const EXPONENT: i32> ExactSum<WORDS, EXPONENT> {
    fn divide_rounded(mut self, span_m: f64, widening: i32) -> f64 {
        let negative = self.make_nonnegative();
        let len = self.magnitude_len();
        if len == 0 {
            return 0.0;
        }
        let (divisor, span_shift) = binary64_parts(span_m);
        let divisor = u128::from(divisor);
        // Keep at least 120 leading bits when truncating. Division by a
        // 53-bit significand leaves more than a binary64 plus its guard.
        let discarded = len.saturating_sub(120);
        let (top, omitted) = self.bits_at(discarded);
        let quotient = top / divisor;
        let trailing = omitted || !top.is_multiple_of(divisor);
        let unit = EXPONENT + discarded as i32 - MIN_EXPONENT - span_shift as i32 + widening;
        let quotient_len = (u128::BITS - quotient.leading_zeros()) as i32;
        let shift = (quotient_len - f64::MANTISSA_DIGITS as i32).max(MIN_EXPONENT - unit);
        // An untruncated numerator has a unit below the subnormal lattice.
        // A truncated numerator has at least 67 quotient bits.
        let guard = (shift - 1) as u32;
        let with_guard = quotient.checked_shr(guard).unwrap_or(0) as u64;
        let sticky = trailing || quotient.trailing_zeros() < guard;
        let magnitude = round_binary64(with_guard, sticky, unit + shift);
        if negative { -magnitude } else { magnitude }
    }
}

/// Round an affine sample whose face rates are products of two SI factors.
pub(crate) fn interpolate_rate_products(
    bounds: CellAxis,
    offset_m: Compensated,
    fine_m: Compensated,
    rates: [(f64, f64); 2],
) -> Option<f64> {
    let mut numerator = FlightSum::new([], []);
    for ((rate, factor), (plane, direction)) in rates
        .into_iter()
        .zip([(bounds.upper_m, -1.0), (bounds.lower_m, 1.0)])
    {
        if !rate.is_finite() || !factor.is_finite() {
            return None;
        }
        for coordinate in [
            offset_m.rounded(),
            offset_m.residual(),
            -plane.rounded(),
            -plane.residual(),
        ] {
            numerator.try_add_triplet(direction * coordinate, rate, factor, 0)?;
        }
        for coordinate in [fine_m.rounded(), fine_m.residual()] {
            numerator.try_add_triplet(direction * coordinate, rate, factor, -WIDENED_BITS)?;
        }
    }
    Some(numerator.divide_rounded(bounds.size_m, 0))
}

/// Bound the gap left by using the arithmetic mean of the endpoint rates.
/// Compare distance and mean flight in a common numerator over the cell span.
pub(crate) fn affine_mean_residual(
    bounds: CellAxis,
    start: (Compensated, Compensated),
    target: (Compensated, Compensated),
    faces: [Compensated; 2],
    duration_s: Compensated,
    scale_m_s: f64,
) -> Option<f64> {
    let mut numerator = FlightSum::new([], []);
    let mean_power = least_bit(scale_m_s) - 1;
    for ((point, fine), direction) in [(start, -1.0), (target, 1.0)] {
        for value in [point.rounded(), point.residual()] {
            numerator.try_add_triplet(direction * value, bounds.size_m, 1.0, 0)?;
        }
        for value in [fine.rounded(), fine.residual()] {
            numerator.try_add_triplet(direction * value, bounds.size_m, 1.0, -WIDENED_BITS)?;
        }
        for (rate, plane, sign) in [
            (faces[0], bounds.upper_m, 1.0),
            (faces[1], bounds.lower_m, -1.0),
        ] {
            for word in [sign * rate.rounded(), sign * rate.residual()] {
                for time in [duration_s.rounded(), duration_s.residual()] {
                    for coordinate in [
                        point.rounded(),
                        point.residual(),
                        -plane.rounded(),
                        -plane.residual(),
                    ] {
                        numerator.try_add_triplet(word, time, coordinate, mean_power)?;
                    }
                    for coordinate in [fine.rounded(), fine.residual()] {
                        numerator.try_add_triplet(
                            word,
                            time,
                            coordinate,
                            mean_power - WIDENED_BITS,
                        )?;
                    }
                }
            }
        }
    }
    if numerator.is_zero() {
        Some(0.0)
    } else {
        let upper = numerator.divide_rounded(bounds.size_m, 0).abs().next_up();
        upper.is_finite().then_some(upper)
    }
}

/// An exact clock origin plus a directed displacement divided by a scaled rate.
/// Sources are finite, the rates are positive and the scales are normal powers
/// of two. Each scaled rate represents the sum of two finite SI speeds.
/// Widened displacement components are in subnormal units.
#[derive(Clone, Copy)]
pub(crate) struct DyadicFlight {
    pub(crate) clock: Compensated,
    pub(crate) displacement: [f64; 4],
    pub(crate) widened: [f64; 2],
    pub(crate) rate: Compensated,
    pub(crate) scale: f64,
}

impl DyadicFlight {
    pub(crate) fn clock_mark(clock: Compensated) -> Self {
        Self::clock_mark_lifted(clock, Compensated::ZERO)
    }

    pub(crate) fn clock_mark_lifted(clock: Compensated, lifted_s: Compensated) -> Self {
        Self {
            clock,
            displacement: [0.0; 4],
            widened: [lifted_s.rounded(), lifted_s.residual()],
            rate: Compensated::ONE,
            scale: 1.0,
        }
    }

    pub(crate) fn order(self, other: Self) -> Ordering {
        let mut sum = FlightSum::new([], []);
        sum.add_flight_distance(self, other, 1.0);
        sum.add_flight_distance(other, self, -1.0);
        if self.clock != other.clock {
            let exponent = least_bit(self.scale) + least_bit(other.scale);
            for clock in [
                self.clock.rounded(),
                -other.clock.rounded(),
                self.clock.residual(),
                -other.clock.residual(),
            ] {
                for left in [self.rate.rounded(), self.rate.residual()] {
                    for right in [other.rate.rounded(), other.rate.residual()] {
                        sum.add_flight_product(clock, left, right, exponent);
                    }
                }
            }
        }
        sum.sign()
    }

    /// Recover the local duration's residual in widened units when exact.
    pub(crate) fn lifted_residual(self, estimate_s: Compensated) -> Option<Compensated> {
        let mut gap = ProductSum::new(self.displacement, self.widened);
        gap.add_scaled_pair(estimate_s.scaled_by(-1.0), self.rate, self.scale)?;
        if gap.is_zero() {
            return Some(Compensated::ZERO);
        }
        let major = gap.take_rounded(WIDENED_BITS)?;
        let minor = gap.take_rounded(WIDENED_BITS)?;
        let residual = Compensated::sum(major, minor).product_ratio(
            Compensated::ONE,
            self.rate,
            1.0 / self.scale,
        );
        let exact = Self {
            clock: Compensated::ZERO,
            ..self
        };
        (residual.rounded().is_finite()
            && residual.residual().is_finite()
            && exact
                .order(Self::clock_mark_lifted(estimate_s, residual))
                .is_eq())
        .then_some(residual)
    }

    /// Test the exact quotient residual against the subnormal lattice even
    /// when the leading duration word is normal.
    pub(crate) fn residual_is_subnormal(self, estimate_s: Compensated) -> bool {
        let exact = Self {
            clock: Compensated::ZERO,
            ..self
        };
        let bound = f64::MIN_POSITIVE * SUBNORMAL_SCALE;
        [-bound, bound]
            .into_iter()
            .zip([Ordering::Greater, Ordering::Less])
            .all(|(limit, order)| {
                exact.order(Self::clock_mark_lifted(
                    estimate_s,
                    Compensated::from_f64(limit),
                )) == order
            })
    }

    /// The signed displacement made at this arrival on another constant arc.
    pub(crate) fn project(
        self,
        start_s: Compensated,
        rate: Compensated,
        scale: f64,
    ) -> FlightProjection {
        let (mut numerator, mut denominator) = (FlightSum::new([], []), FlightSum::new([], []));
        let other = Self {
            rate,
            scale,
            ..self
        };
        numerator.add_flight_distance(self, other, 1.0);
        let rate_exponent = least_bit(self.scale);
        let product_exponent = rate_exponent + least_bit(scale);
        for word in [self.rate.rounded(), self.rate.residual()] {
            denominator.add_flight_product(word, 1.0, 1.0, rate_exponent);
            for clock in [
                self.clock.rounded(),
                self.clock.residual(),
                -start_s.rounded(),
                -start_s.residual(),
            ] {
                for dependent in [rate.rounded(), rate.residual()] {
                    numerator.add_flight_product(clock, word, dependent, product_exponent);
                }
            }
        }
        FlightProjection {
            numerator,
            denominator,
        }
    }

    /// Project another constant arc when this flight's directed gap is shifted.
    pub(crate) fn project_with_gap_shift(
        self,
        start_s: Compensated,
        rate: Compensated,
        scale: f64,
        shift_m: f64,
    ) -> FlightProjection {
        let mut projection = self.project(start_s, rate, scale);
        let exponent = least_bit(scale);
        for word in [rate.rounded(), rate.residual()] {
            projection
                .numerator
                .add_flight_product(shift_m, word, 1.0, exponent);
        }
        projection
    }
}

/// An exact numerator and positive denominator for a constant terminal
/// observable. Only comparisons and a binary64 rounding are needed.
#[derive(Clone, Copy)]
pub(crate) struct FlightProjection {
    numerator: FlightSum,
    denominator: FlightSum,
}

impl FlightProjection {
    pub(crate) fn with_offset(mut self, offset: Compensated, fine: Compensated) -> Option<Self> {
        for (value, exponent) in [
            (offset.rounded(), 0),
            (offset.residual(), 0),
            (fine.rounded(), -WIDENED_BITS),
            (fine.residual(), -WIDENED_BITS),
        ] {
            self.numerator
                .add_scaled_word_sum(self.denominator, value, exponent)?;
        }
        Some(self)
    }

    pub(crate) fn with_packed_offset(mut self, words: &[u128], exponent: i32) -> Option<Self> {
        for (index, &word) in words.iter().enumerate() {
            self.numerator.add_scaled_significand_sum(
                self.denominator,
                word,
                exponent + (index * WORD_BITS) as i32,
            )?;
        }
        Some(self)
    }

    pub(crate) fn divided_by_significand(
        mut self,
        significand: u128,
        exponent: i32,
    ) -> Option<Self> {
        let mut denominator = FlightSum::new([], []);
        denominator.add_scaled_significand_sum(self.denominator, significand, exponent)?;
        self.denominator = denominator;
        Some(self)
    }

    pub(crate) fn sign(self) -> Ordering {
        self.numerator.sign()
    }

    pub(crate) fn rounded(self) -> Option<f64> {
        self.rounded_at(0)
    }

    fn rounded_at(mut self, widening: i32) -> Option<f64> {
        let negative = self.numerator.make_nonnegative();
        if self.numerator.is_zero() {
            return Some(0.0);
        }
        // Find the binary64 neighbours by comparing exact products. Keep
        // the final half-spacing as an exponent shift even at the origin.
        let mut lower = 0;
        let mut upper = f64::INFINITY.to_bits();
        while upper - lower > 1 {
            let middle = lower + (upper - lower) / 2;
            let mut mark = self.numerator;
            mark.add_scaled_word_sum(self.denominator, -f64::from_bits(middle), -widening)?;
            if mark.sign().is_ge() {
                lower = middle;
            } else {
                upper = middle;
            }
        }
        let first = f64::from_bits(lower);
        let last = f64::from_bits(upper);
        let spacing = if last.is_finite() {
            last - first
        } else {
            first - first.next_down()
        };
        self.numerator
            .add_scaled_word_sum(self.denominator, -first, -widening)?;
        self.numerator
            .add_scaled_word_sum(self.denominator, -spacing, -widening - 1)?;
        let sign = self.numerator.sign();
        let magnitude = if sign.is_gt() || sign.is_eq() && lower & 1 != 0 {
            last
        } else {
            first
        };
        Some(if negative { -magnitude } else { magnitude })
    }

    fn position_components(mut self) -> Option<(Compensated, Compensated)> {
        let mut take_word = |widening| {
            let word = self.rounded_at(widening)?;
            self.numerator
                .add_scaled_word_sum(self.denominator, -word, -widening)?;
            Some(word)
        };
        let (major, minor) = (take_word(0)?, take_word(0)?);
        let (tail_high, tail_low) = (take_word(WIDENED_BITS)?, take_word(WIDENED_BITS)?);
        position_words(major, minor, tail_high, tail_low, self.sign())
    }
}

impl FlightSum {
    fn add_power_scaled_sum(
        &mut self,
        mut value: Self,
        exponent: i32,
        subtract: bool,
    ) -> Option<()> {
        let negative = value.make_nonnegative();
        self.add_scaled_limb(value, 1, exponent, negative ^ subtract)
    }

    fn add_scaled_word_sum(&mut self, positive: Self, value: f64, exponent: i32) -> Option<()> {
        if value == 0.0 {
            return Some(());
        }
        if !value.is_finite() {
            return None;
        }
        let (significand, shift) = binary64_parts(value.abs());
        self.add_scaled_limb(
            positive,
            significand,
            exponent + MIN_EXPONENT + shift as i32,
            value.is_sign_negative(),
        )
    }

    fn add_scaled_significand_sum(
        &mut self,
        positive: Self,
        value: u128,
        exponent: i32,
    ) -> Option<()> {
        self.add_scaled_limb(positive, value as u64, exponent, false)?;
        self.add_scaled_limb(positive, (value >> 64) as u64, exponent + 64, false)
    }

    fn add_scaled_limb(
        &mut self,
        positive: Self,
        factor: u64,
        exponent: i32,
        subtract: bool,
    ) -> Option<()> {
        if factor == 0 {
            return Some(());
        }
        for (index, word) in positive
            .0
            .into_iter()
            .enumerate()
            .filter(|&(_, word)| word != 0)
        {
            let bit = (index * WORD_BITS) as i32 + exponent;
            self.add_signed_product(u128::from(word as u64) * u128::from(factor), bit, subtract)?;
            self.add_signed_product((word >> 64) * u128::from(factor), bit + 64, subtract)?;
        }
        Some(())
    }

    fn add_flight_distance(&mut self, first: DyadicFlight, second: DyadicFlight, sign: f64) {
        let exponent = least_bit(second.scale);
        for rate in [second.rate.rounded(), second.rate.residual()] {
            for term in first.displacement {
                self.add_flight_product(sign * term, rate, 1.0, exponent);
            }
            for term in first.widened {
                self.add_flight_product(sign * term, rate, 1.0, exponent - WIDENED_BITS);
            }
        }
    }
}

/// Round a sum of finite terms and widened terms to nearest, ties to even.
pub(crate) fn round_sum<const N: usize, const M: usize>(terms: [f64; N], widened: [f64; M]) -> f64 {
    ComponentSum::new(terms, widened).rounded(0)
}

pub(crate) fn sum_sign<const N: usize, const M: usize>(
    terms: [f64; N],
    widened: [f64; M],
) -> Ordering {
    ComponentSum::new(terms, widened).sign()
}

/// Compare a coordinate with a nominal plane using all retained components.
pub(crate) fn compare_plane(
    offset_m: Compensated,
    fine_m: Compensated,
    plane_m: Compensated,
) -> Ordering {
    if fine_m == Compensated::ZERO {
        return offset_m.partial_cmp(&plane_m).unwrap_or(Ordering::Equal);
    }
    let terms = [
        offset_m.rounded(),
        -plane_m.rounded(),
        offset_m.residual(),
        -plane_m.residual(),
    ];
    let wide = [fine_m.rounded(), fine_m.residual()];
    if terms.into_iter().chain(wide).all(f64::is_finite) {
        sum_sign(terms, wide)
    } else {
        Ordering::Equal
    }
}

/// Accumulate two widened words for a displacement or position residual.
pub(crate) fn widened_residual<const N: usize, const M: usize>(
    terms: [f64; N],
    widened: [f64; M],
) -> Option<Compensated> {
    let mut sum = ComponentSum::new(terms, widened);
    let rounded = sum.take_rounded(WIDENED_BITS)?;
    let residual = sum.take_rounded(WIDENED_BITS)?;
    Some(Compensated { rounded, residual })
}

/// Return whether scaling or any term of the product can lose bits below
/// the ordinary binary64 lattice. Both operands are nonzero and finite.
pub(crate) fn scaled_product_needs_widening(a: Compensated, b: Compensated, scale: f64) -> bool {
    let least = |value: Compensated| {
        let leading = least_bit(value.rounded());
        if value.residual() == 0.0 {
            leading
        } else {
            leading.min(least_bit(value.residual()))
        }
    };
    let scaled = least(a) + least_bit(scale);
    scaled < MIN_EXPONENT || scaled + least(b) < MIN_EXPONENT
}

/// Add a scaled product to a coordinate whose tail is in widened units.
/// The scale is a positive power of two. Preserve the side of
/// every half-subnormal, including midpoints after coordinate translation.
pub(crate) fn add_scaled_product(
    position: Compensated,
    fine: Compensated,
    a: Compensated,
    lifted_a: Compensated,
    b: Compensated,
    scale: f64,
) -> Option<(Compensated, Compensated)> {
    let mut sum = ProductSum::new(
        [position.rounded(), position.residual()],
        [fine.rounded(), fine.residual()],
    );
    sum.add_scaled_pair(a, b, scale)?;
    if lifted_a != Compensated::ZERO {
        let lifted_scale = scale / SUBNORMAL_SCALE;
        if lifted_scale * SUBNORMAL_SCALE != scale {
            return None;
        }
        sum.add_scaled_pair(lifted_a, b, lifted_scale)?;
    }
    sum.position_components()
}

/// Accumulate a scaled time, starting rate and affine displacement factor
/// without narrowing an intermediate product onto the subnormal lattice.
pub(crate) fn add_scaled_affine_product(
    position: Compensated,
    fine: Compensated,
    time_s: Compensated,
    speeds: [Compensated; 2],
    scale: f64,
    factor: [(Compensated, i32); 2],
) -> Option<(Compensated, Compensated)> {
    affine_product_sum(position, fine, time_s, speeds, 0.0, scale, factor)?.position_components()
}

/// Keep an affine projection only when the entire enclosure lies on one
/// side of every possible binary64 position or signed-gap midpoint.
pub(crate) fn short_affine_position(
    position: Compensated,
    fine: Compensated,
    time_s: Compensated,
    rate: AffineRateBounds,
    scale: f64,
    corrections: [(Compensated, i32); 2],
) -> Option<(Compensated, Compensated)> {
    let endpoint = |side: usize, error| {
        affine_product_sum(
            position,
            fine,
            time_s,
            rate.words,
            error,
            scale,
            [(Compensated::ONE, 0), corrections[side]],
        )
    };
    let lower = endpoint(0, rate.widened_error.min(0.0))?;
    let upper = endpoint(1, rate.widened_error.max(0.0))?;
    if !lower.same_publication_region(upper) {
        return None;
    }
    [lower, upper].into_iter().find_map(|sum| {
        let (point, tail) = sum.position_components()?;
        let represented = AffineStepSum::new(
            [point.rounded(), point.residual()],
            [tail.rounded(), tail.residual()],
        );
        sum.same_publication_region(represented)
            .then_some((point, tail))
    })
}

fn affine_product_sum(
    position: Compensated,
    fine: Compensated,
    time_s: Compensated,
    [speed, speed_tail]: [Compensated; 2],
    widened_speed_error: f64,
    scale: f64,
    factor: [(Compensated, i32); 2],
) -> Option<AffineStepSum> {
    let mut sum = AffineStepSum::new(
        [position.rounded(), position.residual()],
        [fine.rounded(), fine.residual()],
    );
    let scale_exponent = least_bit(scale);
    for (rates, widening) in [
        ([speed.rounded(), speed.residual(), 0.0], 0),
        (
            [
                speed_tail.rounded(),
                speed_tail.residual(),
                widened_speed_error,
            ],
            WIDENED_BITS,
        ),
    ] {
        for duration in [time_s.rounded(), time_s.residual()] {
            for rate in rates {
                for (term, exponent) in factor {
                    for coefficient in [term.rounded(), term.residual()] {
                        sum.try_add_triplet(
                            duration,
                            rate,
                            coefficient,
                            scale_exponent + exponent - widening,
                        )?;
                    }
                }
            }
        }
    }
    Some(sum)
}

impl AffineStepSum {
    fn same_publication_region(&self, other: Self) -> bool {
        // A midpoint between available binary64 coordinates lies on the
        // lattice with spacing q/2. Keep its exact ties distinct from
        // the open intervals on either side, including after translation.
        let cut = (MIN_EXPONENT - 1 - AFFINE_STEP_EXPONENT) as usize;
        let limb = cut / WORD_BITS;
        let shift = cut % WORD_BITS;
        self.0[limb] >> shift == other.0[limb] >> shift
            && self.0[limb + 1..] == other.0[limb + 1..]
            && self.bits_at(cut).1 == other.bits_at(cut).1
    }
}

/// Add an attenuated gap to its equilibrium without rounding the gap
/// or its attenuation onto the ordinary binary64 lattice.
pub(crate) fn add_scaled_coordinate_gap(
    equilibrium_m: Compensated,
    equilibrium_fine_m: Compensated,
    gap_m: [f64; 4],
    gap_fine_m: Compensated,
    (factor, exponent): (Compensated, i32),
) -> Option<(Compensated, Compensated)> {
    let mut sum = AffineStepSum::new([], []);
    for coefficient in [factor.rounded(), factor.residual()] {
        for gap in gap_m {
            sum.try_add_triplet(gap, coefficient, 1.0, exponent)?;
        }
        for gap in [gap_fine_m.rounded(), gap_fine_m.residual()] {
            sum.try_add_triplet(gap, coefficient, 1.0, exponent - WIDENED_BITS)?;
        }
    }
    // A gap which rounds to zero even on the widened lattice cannot
    // sustain a separate sided position at an impermeable face.
    let rounded_gap = sum.rounded(WIDENED_BITS);
    if rounded_gap == 0.0 {
        return Some((equilibrium_m, equilibrium_fine_m));
    }
    // At subnormal spacing in widened units, a sticky residual below
    // the lattice could cancel a one-quantum gap. Keep its nearest word.
    if rounded_gap.is_subnormal() {
        sum = AffineStepSum::new([], [rounded_gap]);
    }
    for term in [equilibrium_m.rounded(), equilibrium_m.residual()] {
        sum.add(term, 0);
    }
    for term in [equilibrium_fine_m.rounded(), equilibrium_fine_m.residual()] {
        sum.add(term, WIDENED_BITS);
    }
    sum.position_components()
}

pub(crate) fn decay_exponent(
    difference: Compensated,
    span_m: f64,
    duration_s: Compensated,
    scale: f64,
) -> Option<f64> {
    let mut sum = AffineSum::new([], []);
    let exponent = least_bit(scale);
    for rate in [difference.rounded(), difference.residual()] {
        for time in [duration_s.rounded(), duration_s.residual()] {
            sum.add_product_with_limit(-rate, time, exponent, 2 * f64::MAX_EXP)?;
        }
    }
    Some(sum.divide_rounded(span_m, 0))
}

pub(crate) struct DecayProjection {
    pub(crate) point_m: Compensated,
    pub(crate) fine_m: Compensated,
    pub(crate) error_fine_m: f64,
    pub(crate) readouts: [f64; 3],
}

/// Fuse the exact equilibrium ratio with the attenuated gap. For face rates
/// v_l > 0 > v_u, the numerator is D*x*e + (u*v_l - l*v_u)*(1-e),
/// where D = v_l - v_u and e is the attenuation. Keep each term separate.
pub(crate) fn bounded_decay_position(
    bounds: CellAxis,
    (start_m, fine_m): (Compensated, Compensated),
    faces: [Compensated; 2],
    attenuation: [(f64, i32); 2],
    error_fine_m: f64,
    (command_m_s, scale_m_s): (f64, f64),
    (origin_m, target_m): (Compensated, Option<Compensated>),
) -> Option<DecayProjection> {
    if !error_fine_m.is_finite() {
        return None;
    }
    let start_rate = AffineNumerator::new(bounds, start_m, fine_m, faces.map(|rate| (rate, 1.0)))?;
    let mut equilibrium = FlightSum::new([], []);
    let mut denominator = FlightSum::new([], []);
    let anchors = [bounds.upper_m, bounds.lower_m];
    let rates = [faces[0], faces[1].scaled_by(-1.0)];
    for (face, rate) in anchors.into_iter().zip(rates) {
        for word in [rate.rounded(), rate.residual()] {
            denominator.add(word, 0);
            for coordinate in [face.rounded(), face.residual()] {
                equilibrium.try_add_triplet(word, coordinate, 1.0, 0)?;
            }
        }
    }
    let (attenuation_upper, upper_exponent) = attenuation[1];
    let position_at = |(factor, exponent), error| {
        let mut numerator = equilibrium;
        for (face, rate) in anchors.into_iter().zip(rates) {
            for word in [rate.rounded(), rate.residual()] {
                for coordinate in [
                    start_m.rounded(),
                    start_m.residual(),
                    -face.rounded(),
                    -face.residual(),
                ] {
                    numerator.try_add_triplet(word, coordinate, factor, exponent)?;
                }
                for coordinate in [fine_m.rounded(), fine_m.residual()] {
                    numerator.try_add_triplet(word, coordinate, factor, exponent - WIDENED_BITS)?;
                }
                numerator.try_add_triplet(
                    word,
                    error,
                    attenuation_upper,
                    upper_exponent - WIDENED_BITS,
                )?;
            }
        }
        Some(FlightProjection {
            numerator,
            denominator,
        })
    };
    let [first, last] = if start_rate.sign().is_gt() {
        [attenuation[1], attenuation[0]]
    } else {
        attenuation
    };
    let lo = position_at(first, -error_fine_m)?;
    let hi = position_at(last, error_fine_m)?;
    let velocity = |projection: FlightProjection| {
        let exponent = least_bit(scale_m_s);
        let mut numerator = FlightSum::new([], []);
        // The commanded rate is (E - D*x)*scale/span. Subtract the
        // exact held command before rounding the ambient readout.
        numerator.add_power_scaled_sum(equilibrium, exponent, false)?;
        numerator.add_power_scaled_sum(projection.numerator, exponent, true)?;
        numerator.try_add_triplet(-command_m_s, bounds.size_m, 1.0, 0)?;
        FlightProjection {
            numerator,
            denominator: FlightSum::new([bounds.size_m], []),
        }
        .rounded()
    };
    let compare_plane = |point: FlightProjection, plane: Compensated| {
        Some(
            point
                .with_offset(plane.scaled_by(-1.0), Compensated::ZERO)?
                .sign(),
        )
    };
    if !compare_plane(lo, bounds.lower_m)?.is_gt() || !compare_plane(hi, bounds.upper_m)?.is_lt() {
        return None;
    }
    let observe = |projection: FlightProjection| {
        let world = projection
            .with_offset(origin_m, Compensated::ZERO)?
            .rounded()?;
        let gap = if let Some(target) = target_m {
            projection
                .with_offset(target.scaled_by(-1.0), Compensated::ZERO)?
                .rounded()?
        } else {
            0.0
        };
        Some([world, velocity(projection)?, gap])
    };
    let first = observe(lo)?;
    let last = observe(hi)?;
    if !first.into_iter().all(f64::is_finite)
        || first[0].to_bits() != last[0].to_bits()
        || first[1].to_bits() != last[1].to_bits()
        || first[2] != last[2]
    {
        return None;
    }
    let mut center = FlightSum::new([], []);
    center.add_power_scaled_sum(lo.numerator, -1, false)?;
    center.add_power_scaled_sum(hi.numerator, -1, false)?;
    let (point_m, fine_m) = FlightProjection {
        numerator: center,
        denominator,
    }
    .position_components()?;
    let error = |projection: FlightProjection| {
        let difference = projection.with_offset(point_m.scaled_by(-1.0), fine_m.scaled_by(-1.0))?;
        if difference.sign().is_eq() {
            Some(0.0)
        } else {
            Some(difference.rounded_at(WIDENED_BITS)?.abs().next_up())
        }
    };
    let error_fine_m = error(lo)?.max(error(hi)?);
    error_fine_m.is_finite().then_some(DecayProjection {
        point_m,
        fine_m,
        error_fine_m,
        readouts: first,
    })
}

/// Compare a compensated coordinate gap with a scaled displacement
/// without rounding either side of the comparison.
pub(crate) fn sum_sign_with_scaled_product<const N: usize, const M: usize>(
    terms: [f64; N],
    widened: [f64; M],
    a: Compensated,
    b: Compensated,
    scale: f64,
) -> Option<Ordering> {
    let mut sum = ProductSum::new(terms, widened);
    sum.add_scaled_pair(a, b, scale)?;
    Some(sum.sign())
}

/// Bound the magnitude of a coordinate residual after a scaled displacement.
pub(crate) fn sum_error_with_scaled_product<const N: usize, const M: usize>(
    terms: [f64; N],
    widened: [f64; M],
    a: Compensated,
    b: Compensated,
    scale: f64,
    wide: bool,
) -> Option<f64> {
    let mut sum = ProductSum::new(terms, widened);
    sum.add_scaled_pair(a, b, scale)?;
    if sum.is_zero() {
        return Some(0.0);
    }
    let widening = if wide { WIDENED_BITS } else { 0 };
    Some(sum.rounded(widening).abs().next_up())
}

#[derive(Clone, Copy)]
struct ExactSum<const WORDS: usize, const EXPONENT: i32>([u128; WORDS]);

impl<const WORDS: usize, const EXPONENT: i32> ExactSum<WORDS, EXPONENT> {
    fn new<const N: usize, const M: usize>(terms: [f64; N], widened: [f64; M]) -> Self {
        debug_assert!(N + M <= 16);
        let mut sum = Self([0; WORDS]);
        for term in terms {
            sum.add(term, 0);
        }
        for term in widened {
            sum.add(term, WIDENED_BITS);
        }
        sum
    }

    fn add(&mut self, term: f64, widening: i32) {
        if term == 0.0 {
            return;
        }
        let (significand, term_shift) = binary64_parts(term.abs());
        self.add_significand(
            u128::from(significand),
            (MIN_EXPONENT - EXPONENT - widening) as usize + term_shift,
            term.is_sign_negative(),
        );
    }

    fn add_scaled_pair(&mut self, a: Compensated, b: Compensated, scale: f64) -> Option<()> {
        let exponent = least_bit(scale);
        for lhs in [a.rounded(), a.residual()] {
            for rhs in [b.rounded(), b.residual()] {
                self.add_product(lhs, rhs, exponent)?;
            }
        }
        Some(())
    }

    fn add_flight_product(&mut self, a: f64, b: f64, c: f64, scale: i32) {
        self.try_add_triplet(a, b, c, scale)
            .expect("finite flight operands fit the exact sum");
    }

    fn try_add_triplet(&mut self, a: f64, b: f64, c: f64, scale: i32) -> Option<()> {
        if a == 0.0 || b == 0.0 || c == 0.0 {
            return Some(());
        }
        let negative = a.is_sign_negative() ^ b.is_sign_negative() ^ c.is_sign_negative();
        let (a, a_shift) = binary64_parts(a.abs());
        let (b, b_shift) = binary64_parts(b.abs());
        let (c, c_shift) = binary64_parts(c.abs());
        let bit = 3 * MIN_EXPONENT - EXPONENT + scale + (a_shift + b_shift + c_shift) as i32;
        let pair = u128::from(a) * u128::from(b);
        self.add_signed_product(u128::from(pair as u64) * u128::from(c), bit, negative)?;
        self.add_signed_product((pair >> 64) * u128::from(c), bit + 64, negative)
    }

    fn add_signed_product(
        &mut self,
        mut product: u128,
        mut bit: i32,
        subtract: bool,
    ) -> Option<()> {
        if product == 0 {
            return Some(());
        }
        if bit < 0 {
            let shift = bit.unsigned_abs();
            if product.trailing_zeros() < shift {
                return None;
            }
            product >>= shift;
            bit = 0;
        }
        let end = bit as usize + (u128::BITS - product.leading_zeros()) as usize;
        if end >= WORDS * WORD_BITS {
            return None;
        }
        self.add_significand(product, bit as usize, subtract);
        Some(())
    }

    fn position_components(mut self) -> Option<(Compensated, Compensated)> {
        let major = self.take_rounded(0)?;
        let minor = self.take_rounded(0)?;
        let tail_high = self.take_rounded(WIDENED_BITS)?;
        let tail_low = self.take_rounded(WIDENED_BITS)?;
        position_words(major, minor, tail_high, tail_low, self.sign())
    }

    fn add_product(&mut self, a: f64, b: f64, exponent: i32) -> Option<()> {
        // This accumulator needs room for sums of finite-size terms.
        self.add_product_with_limit(a, b, exponent, f64::MAX_EXP)
    }

    fn add_product_with_limit(&mut self, a: f64, b: f64, exponent: i32, limit: i32) -> Option<()> {
        if a == 0.0 || b == 0.0 {
            return Some(());
        }
        let (a_bits, a_shift) = binary64_parts(a.abs());
        let (b_bits, b_shift) = binary64_parts(b.abs());
        let product = u128::from(a_bits) * u128::from(b_bits);
        let bit = 2 * MIN_EXPONENT + (a_shift + b_shift) as i32 + exponent - EXPONENT;
        let end = bit + (u128::BITS - product.leading_zeros()) as i32;
        if bit < 0 || end > limit - EXPONENT {
            return None;
        }
        self.add_significand(
            product,
            bit as usize,
            a.is_sign_negative() != b.is_sign_negative(),
        );
        Some(())
    }

    fn add_significand(&mut self, significand: u128, bit: usize, subtract: bool) {
        let index = bit / WORD_BITS;
        let offset = (bit % WORD_BITS) as u32;
        // Carries and borrows are exact integer operations. The fixed
        // signed range contains every complete sum of the supported terms.
        self.add_word(index, significand << offset, subtract);
        let upper = significand.checked_shr(u128::BITS - offset).unwrap_or(0);
        self.add_word(index + 1, upper, subtract);
    }

    fn add_word(&mut self, index: usize, mut amount: u128, subtract: bool) {
        for word in self.0.iter_mut().skip(index) {
            if amount == 0 {
                break;
            }
            let (next, carry) = if subtract {
                word.overflowing_sub(amount)
            } else {
                word.overflowing_add(amount)
            };
            *word = next;
            amount = u128::from(carry);
        }
    }

    fn take_rounded(&mut self, widening: i32) -> Option<f64> {
        let value = self.rounded(widening);
        if !value.is_finite() {
            return None;
        }
        self.add(-value, widening);
        Some(value)
    }

    fn is_negative(&self) -> bool {
        self.0[WORDS - 1] >> (u128::BITS - 1) != 0
    }

    fn is_zero(&self) -> bool {
        self.0.iter().all(|&word| word == 0)
    }

    fn sign(&self) -> Ordering {
        if self.is_negative() {
            Ordering::Less
        } else if self.is_zero() {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }

    fn make_nonnegative(&mut self) -> bool {
        let negative = self.is_negative();
        if negative {
            for word in &mut self.0 {
                *word = !*word;
            }
            self.add_word(0, 1, false);
        }
        negative
    }

    fn magnitude_len(&self) -> usize {
        self.0
            .iter()
            .rposition(|&word| word != 0)
            .map_or(0, |high| {
                high * WORD_BITS + (u128::BITS - self.0[high].leading_zeros()) as usize
            })
    }

    fn bits_at(&self, bit: usize) -> (u128, bool) {
        let index = bit / WORD_BITS;
        let offset = (bit % WORD_BITS) as u32;
        let upper = self.0.get(index + 1).copied().unwrap_or(0);
        let bits = (self.0[index] >> offset) | upper.checked_shl(u128::BITS - offset).unwrap_or(0);
        let sticky = self.0[index].trailing_zeros() < offset
            || self.0[..index].iter().any(|&word| word != 0);
        (bits, sticky)
    }

    fn rounded(mut self, widening: i32) -> f64 {
        let negative = self.make_nonnegative();
        let len = self.magnitude_len() as i32;
        if len == 0 {
            return 0.0;
        }
        // Keep 53 significant bits, or use the fixed subnormal unit when
        // the normal significand would encode a smaller exponent.
        let unit_exponent = EXPONENT + widening;
        let shift = (len - f64::MANTISSA_DIGITS as i32).max(MIN_EXPONENT - unit_exponent);
        let guard = shift - 1;
        let (with_guard, sticky) = if guard == -1 {
            ((self.0[0] as u64) << 1, false)
        } else {
            let (bits, sticky) = self.bits_at(guard as usize);
            (bits as u64, sticky)
        };
        let magnitude = round_binary64(with_guard, sticky, unit_exponent + shift);
        if negative { -magnitude } else { magnitude }
    }
}

fn position_words(
    major: f64,
    minor: f64,
    tail_high: f64,
    mut tail_low: f64,
    remainder: Ordering,
) -> Option<(Compensated, Compensated)> {
    if !remainder.is_eq() {
        let adjacent = if remainder.is_lt() {
            tail_low.next_down()
        } else {
            tail_low.next_up()
        };
        // An odd low word lies strictly on the same side of every
        // coarser aligned midpoint. A larger spacing cannot certify that.
        if (adjacent - tail_low).abs() >= MIN_SUBNORMAL * (0.5 * SUBNORMAL_SCALE) {
            return None;
        }
        if tail_low.to_bits() & 1 == 0 {
            tail_low = adjacent;
        }
    }
    Some((
        Compensated::sum(major, minor),
        Compensated::sum(tail_high, tail_low),
    ))
}

/// The integer significand and shift in units of the smallest subnormal.
pub(crate) fn binary64_parts(value: f64) -> (u64, usize) {
    debug_assert!(value.is_finite() && value > 0.0);
    let implied_bit = 1_u64 << FRACTION_BITS;
    let bits = value.to_bits();
    let fraction = bits & (implied_bit - 1);
    let exponent = (bits >> FRACTION_BITS) as usize;
    if exponent == 0 {
        (fraction, 0)
    } else {
        (fraction | implied_bit, exponent - 1)
    }
}

/// The power of two carried by the lowest set bit of a finite nonzero value.
pub(crate) fn least_bit(value: f64) -> i32 {
    let (significand, shift) = binary64_parts(value.abs());
    MIN_EXPONENT + shift as i32 + significand.trailing_zeros() as i32
}

/// Round a nonnegative integer significand with one guard bit plus a sticky bit.
pub(crate) fn round_binary64(with_guard: u64, sticky: bool, exponent: i32) -> f64 {
    let round_up = with_guard & 1 != 0 && (sticky || with_guard & 2 != 0);
    let significand = (with_guard >> 1) + u64::from(round_up);
    let shifted_exponent = ((exponent - MIN_EXPONENT) as u64) << FRACTION_BITS;
    // The implied bit of normal values, or a rounding carry, advances the
    // encoded exponent. A subnormal needs no separate exponent bits.
    f64::from_bits((shifted_exponent + significand).min(f64::INFINITY.to_bits()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_widened_affine_sample_keeps_the_side_of_a_half_subnormal() {
        let bounds = CellAxis {
            lower_m: Compensated::ZERO,
            upper_m: Compensated::from_f64(0.375),
            size_m: 0.375,
        };
        let midpoint_m = Compensated::from_f64(0.1875);
        let half_speed_fine_m = MIN_SUBNORMAL * (0.25 * SUBNORMAL_SCALE);
        for sign in [-1.0, 1.0] {
            let faces =
                [0.375 * sign, -0.375 * sign].map(|rate| (Compensated::from_f64(rate), 1.0));
            for (fine_m, expected) in [
                (half_speed_fine_m.next_down(), 0.0),
                (half_speed_fine_m, 0.0),
                (half_speed_fine_m.next_up(), -sign * MIN_SUBNORMAL),
                (0.0, 0.0),
            ] {
                let numerator =
                    AffineNumerator::new(bounds, midpoint_m, Compensated::from_f64(fine_m), faces)
                        .unwrap();
                assert_eq!(numerator.rounded(), expected);
                assert_eq!(
                    numerator.compensated().map(Compensated::rounded),
                    (expected != 0.0 || fine_m == 0.0).then_some(expected)
                );
            }
        }
    }

    #[test]
    fn shifted_flight_quotients_order_the_original_widened_components() {
        let middle = DyadicFlight {
            clock: Compensated::from_f64(0.25),
            displacement: [0.5, 0.0, 0.0, 0.0],
            widened: [0.0; 2],
            rate: Compensated::from_f64(8.0),
            scale: 0.5,
        };
        let other = DyadicFlight {
            clock: Compensated::from_f64(0.125),
            displacement: [1.0, -0.25, 0.0, 0.0],
            widened: [0.0; 2],
            rate: Compensated::from_f64(3.0),
            scale: 1.0,
        };
        assert_eq!(other.order(middle), Ordering::Equal);
        let earlier = DyadicFlight {
            widened: [-MIN_SUBNORMAL, 0.0],
            ..other
        };
        let later = DyadicFlight {
            widened: [MIN_SUBNORMAL, 0.0],
            ..other
        };
        for (a, b) in [(earlier, middle), (middle, later), (earlier, later)] {
            assert_eq!(a.order(b), Ordering::Less);
            assert_eq!(b.order(a), Ordering::Greater);
        }
    }

    #[test]
    fn a_remote_signed_bit_selects_the_side_of_either_midpoint_parity() {
        let even = 1.0_f64;
        let odd = even.next_up();
        let half_ulp = 2.0_f64.powi(-53);
        let tiny = 2.0_f64.powi(-1001);
        for (lower, tie) in [(even, even), (odd, odd.next_up())] {
            for sign in [-1.0, 1.0] {
                let above = lower.next_up();
                for (tail, expected) in [(-tiny, lower), (0.0, tie), (tiny, above)] {
                    assert_eq!(
                        round_sum([sign * lower, sign * half_ulp, sign * tail], []),
                        sign * expected
                    );
                }
            }
        }
    }

    #[test]
    fn widened_publication_handles_subnormal_and_overflow_midpoints() {
        let q = f64::from_bits(1);
        let half_widened = q * (0.5 * super::super::SUBNORMAL_SCALE);
        assert_eq!(round_sum([], [half_widened]), 0.0);
        assert_eq!(round_sum([], [half_widened, q]), q);
        assert_eq!(
            round_sum([], [-half_widened, q]).to_bits(),
            (-0.0_f64).to_bits()
        );
        assert_eq!(round_sum([f64::MAX, 2.0_f64.powi(970), -q], []), f64::MAX);
        assert_eq!(round_sum([f64::MAX, 2.0_f64.powi(970)], []), f64::INFINITY);
        assert_eq!(
            round_sum(
                [f64::MAX, f64::MAX, -f64::MAX, -f64::MAX],
                [half_widened, q]
            ),
            q
        );
    }
}

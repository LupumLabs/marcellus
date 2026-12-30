//! Directed rounding for nonnegative rates with a separate binary exponent.
//! Numerators round up, denominators down. Only the final step needs to fit in f64.

use super::Bound;

mod reciprocal;
mod roots;
mod significand;

/// Exact power of two `2^exp` for normal IEEE-754 exponents `exp in -1022..=1023`.
fn exp2_f64(exp: i32) -> f64 {
    debug_assert!((-1022..=1023).contains(&exp));
    f64::from_bits(((exp + 1023) as u64) << 52)
}

/// Non-negative rate `sig * 2^exp` with `sig in [1.0, 2.0)` for positive finite values,
/// `sig == 0.0` (with `exp == 0`) for zero, `+inf` for infinity, and `NaN` for NaN.
/// Keeps intermediate stability rates finite even when `1 / rate` is subnormal.
#[derive(Clone, Copy, Debug)]
pub(in crate::flow) struct Scaled {
    sig: f64,
    exp: i32,
}

impl Scaled {
    pub(in crate::flow) const ZERO: Self = Self { sig: 0.0, exp: 0 };
    pub(super) const INF: Self = Self {
        sig: f64::INFINITY,
        exp: 0,
    };
    const NAN: Self = Self {
        sig: f64::NAN,
        exp: 0,
    };

    pub(in crate::flow) fn from_f64(x: f64) -> Self {
        let sig = x.abs();
        if !sig.is_finite() {
            return Self { sig, exp: 0 };
        }
        let (bits, exp) = significand::decode(sig.to_bits());
        Self {
            sig: f64::from_bits(bits),
            exp,
        }
    }

    /// Opposite signs add magnitudes, even if a binary64 difference
    /// would overflow. For like signs, cancellation may lower the exponent.
    pub(in crate::flow) fn from_abs_diff(a: f64, b: f64) -> Self {
        if !a.is_finite() || !b.is_finite() {
            return Self::from_f64(a - b);
        }
        let (bits, exp) = significand::distance(a.to_bits(), b.to_bits());
        Self {
            sig: f64::from_bits(bits),
            exp,
        }
    }

    /// Fast bound on a nonnegative peak reported by `highest_drag`.
    pub(in crate::flow) fn drag_ceiling(peak: f64) -> Option<Self> {
        let bits = significand::drag_ceiling(peak.to_bits())?;
        Some(Self::from_f64(f64::from_bits(bits)))
    }

    pub(in crate::flow) fn is_zero(self) -> bool {
        self.sig == 0.0
    }

    fn positive_finite(self) -> bool {
        self.sig > 0.0 && self.sig.is_finite()
    }

    /// Include the last carry before checking the exponent range. Only
    /// synthetic inputs can reach either endpoint of the i32 scale.
    fn upper((bits, shift): (u64, i32), exp: i64) -> Self {
        let exp = exp + i64::from(shift);
        match i32::try_from(exp) {
            Ok(exp) => Self {
                sig: f64::from_bits(bits),
                exp,
            },
            Err(_) if exp < 0 => Self {
                sig: 1.0,
                exp: i32::MIN,
            },
            Err(_) => Self::INF,
        }
    }

    fn square_root(self, direction: roots::Direction) -> Self {
        if !self.positive_finite() {
            return self;
        }
        let odd = self.exp.rem_euclid(2) != 0;
        let x = if odd { 2.0 * self.sig } else { self.sig };
        let hint = x.sqrt().to_bits().saturating_sub(roots::BIAS);
        Self::upper(
            roots::sqrt(self.sig.to_bits(), odd, hint, direction),
            i64::from(self.exp.div_euclid(2)),
        )
    }

    fn cube_root(self, direction: roots::Direction) -> Self {
        if !self.positive_finite() {
            return self;
        }
        let rem = self.exp.rem_euclid(3);
        let x = self.sig * exp2_f64(rem);
        let hint = x.cbrt().to_bits().saturating_sub(roots::BIAS);
        Self::upper(
            roots::cbrt(self.sig.to_bits(), rem as u32, hint, direction),
            i64::from(self.exp.div_euclid(3)),
        )
    }

    /// Return positive operands in descending exponent order. A zero or
    /// nonfinite term leaves both the sum and the norm equal to the maximum.
    fn aligned(self, rhs: Self) -> Option<(Self, Self, u32)> {
        if !self.positive_finite() || !rhs.positive_finite() {
            return None;
        }
        let (hi, lo) = if self.exp >= rhs.exp {
            (self, rhs)
        } else {
            (rhs, self)
        };
        Some((hi, lo, hi.exp.abs_diff(lo.exp)))
    }

    /// Floor in the normal or subnormal grid. Infinity denotes no finite restriction.
    pub(in crate::flow) fn recip_to_f64(self) -> f64 {
        if self.is_zero() || !self.sig.is_finite() {
            return 1.0 / self.sig;
        }
        f64::from_bits(reciprocal::bits(self.sig.to_bits(), self.exp))
    }
}

impl Bound for Scaled {
    fn add(self, rhs: Self) -> Self {
        let Some((hi, lo, gap)) = self.aligned(rhs) else {
            return self.max(rhs);
        };
        Self::upper(
            significand::sum(hi.sig.to_bits(), lo.sig.to_bits(), gap),
            i64::from(hi.exp),
        )
    }

    fn mul(self, rhs: Self) -> Self {
        if !self.positive_finite() || !rhs.positive_finite() {
            return Self::from_f64(self.sig * rhs.sig);
        }
        Self::upper(
            significand::product(self.sig.to_bits(), rhs.sig.to_bits()),
            i64::from(self.exp) + i64::from(rhs.exp),
        )
    }

    fn div(self, rhs: Self) -> Self {
        if !self.positive_finite() || !rhs.positive_finite() {
            return Self::from_f64(self.sig / rhs.sig);
        }
        Self::upper(
            significand::quotient(self.sig.to_bits(), rhs.sig.to_bits()),
            i64::from(self.exp) - i64::from(rhs.exp),
        )
    }

    fn max(self, rhs: Self) -> Self {
        if self.sig.is_nan() || rhs.sig.is_nan() {
            return Self::NAN;
        }
        if self.sig.is_infinite() || rhs.sig.is_infinite() {
            return Self::INF;
        }
        if self.sig == 0.0 {
            return rhs;
        }
        if rhs.sig == 0.0 {
            return self;
        }
        if (self.exp, self.sig) >= (rhs.exp, rhs.sig) {
            self
        } else {
            rhs
        }
    }

    fn hypot(self, rhs: Self) -> Self {
        let Some((hi, lo, gap)) = self.aligned(rhs) else {
            return self.max(rhs);
        };
        let guess = if gap >= 53 {
            hi.sig
        } else {
            hi.sig.hypot(lo.sig * exp2_f64(-(gap as i32)))
        };
        let hint = (guess * exp2_f64(52)) as u64;
        Self::upper(
            roots::hypot(hi.sig.to_bits(), lo.sig.to_bits(), gap, hint),
            i64::from(hi.exp),
        )
    }

    fn sqrt(self) -> Self {
        self.square_root(roots::Direction::Up)
    }

    /// Only for the denominator of an upper bound.
    fn sqrt_down(self) -> Self {
        self.square_root(roots::Direction::Down)
    }

    fn cbrt(self) -> Self {
        self.cube_root(roots::Direction::Up)
    }

    fn cbrt_down(self) -> Self {
        self.cube_root(roots::Direction::Down)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_rational::BigRational;
    use proptest::prelude::*;

    fn exact(x: Scaled) -> BigRational {
        BigRational::from_float(x.sig).unwrap() * BigRational::from_integer(2.into()).pow(x.exp)
    }

    fn check_ceiling(x: Scaled, value: BigRational) -> Result<(), TestCaseError> {
        prop_assert!((1.0..2.0).contains(&x.sig));
        prop_assert!(exact(x) >= value);
        let previous = Scaled {
            sig: x.sig.next_down(),
            ..x
        };
        prop_assert!(exact(previous) < value);
        Ok(())
    }

    fn check_reciprocal(x: Scaled, u: &BigRational) -> Result<(), TestCaseError> {
        let dt = x.recip_to_f64();
        let one = BigRational::from_integer(1.into());
        if let Some(finite) = BigRational::from_float(dt) {
            prop_assert!(finite * u <= one);
        } else {
            prop_assert_eq!(dt, f64::INFINITY);
            prop_assert!(BigRational::from_float(f64::MAX).unwrap() * u < one);
        }
        if let Some(next) = BigRational::from_float(dt.next_up()) {
            prop_assert!(next * u > one);
        }
        Ok(())
    }

    fn check_norm(a: Scaled, b: Scaled, hint: u64) -> Result<(), TestCaseError> {
        let (hi, lo, gap) = a.aligned(b).unwrap();
        let r = Scaled::upper(
            roots::hypot(hi.sig.to_bits(), lo.sig.to_bits(), gap, hint),
            i64::from(hi.exp),
        );
        let value = exact(a).pow(2) + exact(b).pow(2);
        let prev = Scaled {
            sig: r.sig.next_down(),
            ..r
        };
        prop_assert!(exact(r).pow(2) >= value && exact(prev).pow(2) < value);
        prop_assert_eq!(exact(r), exact(b.hypot(a)));
        Ok(())
    }

    fn check_roots(x: Scaled, hint: u64) -> Result<(), TestCaseError> {
        let square = |direction| {
            Scaled::upper(
                roots::sqrt(x.sig.to_bits(), x.exp.rem_euclid(2) != 0, hint, direction),
                i64::from(x.exp.div_euclid(2)),
            )
        };
        let cube = |direction| {
            Scaled::upper(
                roots::cbrt(x.sig.to_bits(), x.exp.rem_euclid(3) as u32, hint, direction),
                i64::from(x.exp.div_euclid(3)),
            )
        };
        for (k, lo, hi) in [
            (
                2,
                square(roots::Direction::Down),
                square(roots::Direction::Up),
            ),
            (3, cube(roots::Direction::Down), cube(roots::Direction::Up)),
        ] {
            let value = exact(x);
            prop_assert!(exact(lo).pow(k) <= value && value <= exact(hi).pow(k));
            let next = Scaled {
                sig: lo.sig.next_up(),
                ..lo
            };
            let prev = Scaled {
                sig: hi.sig.next_down(),
                ..hi
            };
            prop_assert!(exact(next).pow(k) > value);
            prop_assert!(exact(prev).pow(k) < value);
        }
        Ok(())
    }

    #[test]
    fn square_root_brackets_perfect_squares_with_bad_hints() {
        for x in [
            0.125,
            0.25,
            0.5,
            1.0,
            2.25,
            3.375,
            4.0_f64.next_down(),
            8.0_f64.next_down(),
        ] {
            let x = Scaled::from_f64(x);
            for hint in [0, 1 << 52, (1 << 53) - 1, u64::MAX] {
                check_roots(x, hint).unwrap();
            }
        }
    }

    #[test]
    fn cube_root_compares_the_low_limb_at_an_exact_cube() {
        // In units of 2^-156 the excess in (1 + eps)^3 is 3 * 2^52 + 1.
        // The high limbs tie, but 1 + eps is too large for the floor.
        let tied = Scaled::from_f64(1.0 + 3.0 * f64::EPSILON);
        assert_eq!(tied.cbrt_down().sig, 1.0);
        assert_eq!(tied.cbrt().sig, 1.0_f64.next_up());

        for x in [3.375_f64.next_down(), 3.375, 3.375_f64.next_up()] {
            let input = Scaled::from_f64(x);
            let (lo, hi) = (input.cbrt_down(), input.cbrt());
            let floor = if x < 3.375 { 1.5_f64.next_down() } else { 1.5 };
            let ceil = if x > 3.375 { 1.5_f64.next_up() } else { 1.5 };
            assert_eq!((lo.sig, lo.exp), (floor, 0));
            assert_eq!((hi.sig, hi.exp), (ceil, 0));
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]
        #[test]
        fn axis_terms_cover_the_exact_and_stencil_coefficients(
            speeds in any::<[u64; 3]>(),
            spacing in any::<[u64; 3]>(),
            rate in 1_u64..f64::INFINITY.to_bits(),
        ) {
            use super::super::envelope;

            let k = Scaled::from_f64(f64::from_bits(rate));
            let mut a = Scaled::ZERO;
            let mut v = Scaled::ZERO;
            let mut advected = exact(a);
            let mut diffused = exact(v);
            for (u, h) in speeds.into_iter().zip(spacing) {
                let u = Scaled::from_f64(f64::from_bits(u % f64::INFINITY.to_bits()));
                let spacing = f64::from_bits(h % f64::MAX.to_bits() + 1);
                let g = 1.0 / spacing;
                let h = Scaled::from_f64(spacing);
                let inv = g.is_finite().then(|| Scaled::from_f64(g));
                a = envelope::advection(a, u, h, inv);
                let term = exact(u) / exact(h);
                advected += match inv {
                    Some(inv) => term.max(exact(inv) * exact(u)),
                    None => term,
                };
                prop_assert!(exact(a) >= advected);

                let stencil = f64::from_bits(rate) * (g * g);
                if let Some(rounded) = BigRational::from_float(stencil) {
                    v = envelope::diffusion(v, k, h, Scaled::from_f64(stencil));
                    diffused += (exact(k) / exact(h).pow(2)).max(rounded);
                    prop_assert!(exact(v) >= diffused);
                }
            }
        }

        // With F = 3 sqrt(G), the change contribution is exactly 10 sqrt(G).
        #[test]
        fn combined_channels_never_admit_a_step_outside_the_exact_ellipse(
            inputs in any::<[u16; 5]>(), exp in -1074_i32..1075,
        ) {
            use super::super::{envelope, stability_region};

            let [a, v, k, d, g] = inputs.map(|x| {
                let mut rate = Scaled::from_f64(f64::from(x));
                if x != 0 {
                    rate.exp += exp;
                }
                rate
            });
            let rates = envelope::Channels {
                advection: a,
                viscosity: v,
                diffusivity: k,
                drag: d,
                change_root: g,
                flux: g.mul(Scaled::from_f64(3.0)),
            };
            let bound = envelope::inverse_limit(rates, stability_region());
            let real = (exact(v) + exact(d)).max(exact(k)) * BigRational::new(10000.into(), 25127.into());
            let wave = exact(a) + exact(g) * BigRational::from_integer(10.into());
            let required = real.pow(2) + wave.pow(2) / BigRational::from_integer(3.into());
            prop_assert!(required <= exact(bound).pow(2));
            let limit = bound.recip_to_f64().min(f64::MAX);
            let time = BigRational::from_float(limit).unwrap();
            prop_assert!(time.pow(2) * required <= BigRational::from_integer(1.into()));
        }

        #[test]
        fn independently_scaled_channels_enclose_the_mixed_radical(
            words in any::<[u64; 6]>(),
        ) {
            use super::super::{envelope, stability_region};

            let [a, v, k, d, g, f] = words.map(|w| {
                Scaled::from_f64(f64::from_bits(w % f64::INFINITY.to_bits()))
            });
            let rates = envelope::Channels {
                advection: a,
                viscosity: v,
                diffusivity: k,
                drag: d,
                change_root: g,
                flux: f,
            };
            let bound = envelope::inverse_limit(rates, stability_region());
            let real = (exact(v) + exact(d)).max(exact(k)) * BigRational::new(10000.into(), 25127.into());
            let growth = BigRational::from_integer(10.into()) * (exact(g).pow(2) + exact(f).pow(2));
            // Isolate 2 A sqrt(growth) before squaring. Check its sign separately.
            let covers = |square: BigRational| {
                let slack = BigRational::from_integer(3.into()) * (square - real.pow(2))
                    - exact(a).pow(2) - &growth;
                slack >= BigRational::from_integer(0.into())
                    && slack.pow(2) >= BigRational::from_integer(4.into()) * exact(a).pow(2) * &growth
            };
            prop_assert!(covers(exact(bound).pow(2)));
            let limit = bound.recip_to_f64().min(f64::MAX);
            if limit > 0.0 {
                prop_assert!(covers(BigRational::from_float(limit).unwrap().pow(-2)));
            }
        }

        #[test]
        fn scaled_norm_rounds_up_once_for_any_library_hint(
            a in 1u64..=f64::MAX.to_bits(), b in 1u64..=f64::MAX.to_bits(), hint in any::<u64>(),
        ) {
            check_norm(Scaled::from_f64(f64::from_bits(a)), Scaled::from_f64(f64::from_bits(b)), hint)?;
        }

        #[test]
        fn square_root_treats_the_library_result_as_a_hint(
            word in 1u64..=f64::MAX.to_bits(), hint in any::<u64>(),
        ) {
            check_roots(Scaled::from_f64(f64::from_bits(word)), hint)?;
        }

        #[test]
        fn rate_operations_enclose_exact_dyadics(
            a in 1u64..=f64::MAX.to_bits(), b in 1u64..=f64::MAX.to_bits(),
        ) {
            let (a, b) = (f64::from_bits(a), f64::from_bits(b));
            let (x, y) = (Scaled::from_f64(a), Scaled::from_f64(b));
            let (u, v) = (BigRational::from_float(a).unwrap(), BigRational::from_float(b).unwrap());
            prop_assert_eq!(exact(x), u.clone());
            check_ceiling(x.add(y), &u + &v)?;
            check_ceiling(Scaled::from_abs_diff(a, -b), &u + &v)?;
            if a == b {
                prop_assert!(Scaled::from_abs_diff(a, b).is_zero());
            } else {
                check_ceiling(Scaled::from_abs_diff(a, b), (&u).max(&v) - (&u).min(&v))?;
            }
            check_ceiling(x.mul(y), &u * &v)?;
            check_ceiling(x.div(y), &u / &v)?;
            prop_assert!(exact(x.hypot(y)).pow(2) >= u.pow(2) + v.pow(2));
            prop_assert!(exact(x.sqrt()).pow(2) >= u && exact(x.sqrt_down()).pow(2) <= u);
            prop_assert!(exact(x.cbrt()).pow(3) >= u && exact(x.cbrt_down()).pow(3) <= u);
            check_reciprocal(x, &u)?;
        }

        #[test]
        fn prescribed_flux_roots_enclose_each_axis_before_summing(
            samples in any::<[[u64; 3]; 3]>(),
        ) {
            use super::super::envelope;

            let two = Scaled::from_f64(2.0);
            let mut buoyancy = Scaled::ZERO;
            let mut roots = Scaled::ZERO;
            let mut flux = Scaled::ZERO;
            let mut spacing = [Scaled::ZERO; 3];
            for (h, [b, q, width]) in spacing.iter_mut().zip(samples) {
                let b = f64::from_bits(b % f64::INFINITY.to_bits());
                let q = f64::from_bits(q % f64::INFINITY.to_bits());
                let width = f64::from_bits(width % f64::MAX.to_bits() + 1);
                *h = Scaled::from_f64(width);
                let (b, half) = (Scaled::from_f64(b), Scaled::from_f64(b * 0.5));
                let next = envelope::buoyancy_norm(buoyancy, b, half, two);
                let component = exact(b).max(exact(half) * exact(two));
                prop_assert!(exact(next).pow(2) >= exact(buoyancy).pow(2) + component.pow(2));
                buoyancy = next;

                let applied = q * (1.0 / width);
                let rounded = applied.is_finite().then(|| Scaled::from_f64(applied));
                let q = Scaled::from_f64(q);
                let next = envelope::injection(roots, q, *h, rounded);
                let required = (exact(q) / exact(*h)).max(exact(rounded.unwrap_or(Scaled::ZERO)));
                prop_assert!((exact(next) - exact(roots)).pow(3) >= required);
                roots = next;
            }
            let product = buoyancy.cbrt().mul(roots);
            prop_assert!(exact(product).pow(3) >= exact(buoyancy) * exact(roots).pow(3));
            for h in spacing {
                let next = envelope::flux_change(flux, product, h);
                let change = exact(next).pow(2) - exact(flux).pow(2);
                prop_assert!(change.pow(3) * exact(h).pow(2) >= exact(product).pow(6));
                flux = next;
            }
        }

        #[test]
        fn change_axes_keep_the_two_acceleration_bounds_separate(
            samples in any::<[[u64; 3]; 3]>(),
            buoyancy in any::<u64>(),
        ) {
            use super::super::driving_change;

            let magnitude = |x: u64| f64::from_bits(x % f64::INFINITY.to_bits());
            let b = Scaled::from_f64(magnitude(buoyancy));
            let force = samples.map(|[f, _, _]| magnitude(f));
            let applied = samples.map(|[_, p, _]| Scaled::from_f64(magnitude(p)));
            let width = samples.map(|[_, _, h]| f64::from_bits(h % f64::MAX.to_bits() + 1));
            let change = driving_change(force, b.sqrt(), applied, width);
            let mut separate = exact(Scaled::ZERO);
            let mut combined = exact(Scaled::ZERO);
            for i in 0..3 {
                let h = exact(Scaled::from_f64(width[i]));
                separate += (exact(Scaled::from_f64(force[i])) + exact(b)) / &h;
                combined += exact(applied[i]) / h;
            }
            prop_assert!(exact(change).pow(2) >= separate.max(combined));
        }

        #[test]
        fn endpoint_bounds_cover_rounded_interior_pushes(
            words in any::<[u64; 4]>(),
            coefficient in 1_u64..f64::INFINITY.to_bits(),
            negative in any::<bool>(),
            force in any::<u64>(),
            held in any::<bool>(),
        ) {
            use crate::flow::{Domain, Flow, Side, Viscosity};

            let finite = |w: u64| {
                let x = f64::from_bits(w % f64::INFINITY.to_bits());
                if w >> 63 == 0 { x } else { -x }
            };
            // Leave room for the integral of the scalar on the 4 by 4 grid.
            let values = words.map(|w| {
                let value = finite(w) / 32.0;
                if held { value.abs().copysign(finite(force)) } else { value }
            });
            let side = if held { Side::Held(0.0) } else { Side::Insulated };
            let b = f64::from_bits(coefficient) * if negative { -1.0 } else { 1.0 };
            let f = finite(force);
            let grid = Domain::channel([4.0; 2]).unwrap();
            let flow = Flow::at_rest(grid, [4; 2], Viscosity::ZERO)
                .unwrap()
                .with_scalar(if held { 0.5 } else { 0.0 }, |_, _| side, |[x, y]| {
                    values[(x as usize + y as usize) % 4]
                })
                .unwrap()
                .with_buoyancy([b; 2])
                .unwrap();
            let scalar = flow.carried.as_ref().unwrap();
            let neutral = scalar.neutral();
            let (root, applied) = scalar.push_bounds([f, 0.0], false);
            let drive = b.mul_add(neutral, f);
            let uniform = b * neutral;
            // A diffusive zero wall extends the range past the cell neutral.
            let zero = if held { -neutral } else { 0.0 };
            let offset = (b * 0.5 * (zero + zero)).clamp(f64::MIN, f64::MAX);
            let offset = BigRational::from_float(offset).unwrap();
            for i in 0..4 {
                let a = values[i] - neutral;
                let c = values[(i + 1) % 4] - neutral;
                let Some(push) = BigRational::from_float((b * 0.5) * (a + c)) else {
                    continue;
                };
                if let Some(drive) = BigRational::from_float(drive) {
                    prop_assert!((&push + drive).pow(2) <= exact(applied[0]).pow(2));
                }
                if let Some(uniform) = BigRational::from_float(uniform) {
                    let required = (&push + uniform).pow(2) + (&push - &offset).pow(2);
                    prop_assert!(required <= exact(root).pow(4));
                }
            }
        }

        #[test]
        fn drag_fast_path_covers_both_roundings(
            bits in any::<[u64; 2]>(),
            rate in 1_u64..f64::INFINITY.to_bits(),
            other in 0_u64..f64::INFINITY.to_bits(),
        ) {
            let [u, v] = bits.map(|w| {
                let x = f64::from_bits(w % f64::INFINITY.to_bits());
                if w >> 63 == 0 { x } else { -x }
            });
            let k = f64::from_bits(rate);
            let raw = (k * (v - u)).abs();
            let u = BigRational::from_float(u).unwrap();
            let v = BigRational::from_float(v).unwrap();
            let pull = BigRational::from_float(k).unwrap() * ((&u).max(&v) - (&u).min(&v));
            for peak in [raw, raw.max(f64::from_bits(other))] {
                let padded = peak.next_up().next_up();
                let fast = Scaled::drag_ceiling(peak);
                prop_assert_eq!(fast.is_some(), peak.is_normal() && padded.is_finite());
                if let Some(bound) = fast {
                    prop_assert!(exact(bound) >= pull);
                    prop_assert_eq!(exact(bound), BigRational::from_float(padded).unwrap());
                }
            }
        }

        #[test]
        fn the_reciprocal_is_maximal_on_both_binary64_grids(
            fraction in 0u64..(1 << 52),
            exp in prop_oneof![-1200_i32..=1200, -1025..=-1023, 1021..=1075],
        ) {
            let x = Scaled { sig: f64::from_bits(1.0_f64.to_bits() + fraction), exp };
            check_reciprocal(x, &exact(x))?;
        }
    }

    #[test]
    fn drag_peak_rescans_at_both_ends_of_the_normal_range() {
        let last = f64::MAX.next_down().next_down();
        for peak in [
            0.0,
            f64::MIN_POSITIVE.next_down(),
            f64::MAX.next_down(),
            f64::MAX,
            f64::INFINITY,
        ] {
            assert!(Scaled::drag_ceiling(peak).is_none());
        }
        for peak in [f64::MIN_POSITIVE, 1.0_f64.next_down(), last] {
            let bound = Scaled::drag_ceiling(peak).unwrap();
            assert_eq!(
                exact(bound),
                BigRational::from_float(peak.next_up().next_up()).unwrap()
            );
        }
    }

    #[test]
    fn absolute_differences_cover_cancellation_and_half_spacing() {
        let tiny = f64::from_bits(1);
        for x in [
            tiny,
            f64::MIN_POSITIVE,
            0.5,
            1.0,
            2.0_f64.next_down(),
            f64::MAX,
        ] {
            assert!(Scaled::from_abs_diff(x, x).is_zero());
            assert_eq!(
                exact(Scaled::from_abs_diff(-0.0, -x)),
                exact(Scaled::from_f64(x))
            );
            for y in [
                x.next_down(),
                x * 0.5,
                x * exp2_f64(-53),
                x * exp2_f64(-54),
                tiny,
            ] {
                let u = BigRational::from_float(x).unwrap();
                let v = BigRational::from_float(y).unwrap();
                if y != x {
                    check_ceiling(Scaled::from_abs_diff(x, y), &u - &v).unwrap();
                    check_ceiling(Scaled::from_abs_diff(-y, -x), &u - &v).unwrap();
                }
                check_ceiling(Scaled::from_abs_diff(-x, y), &u + &v).unwrap();
            }
        }
        assert!(
            Scaled::from_abs_diff(f64::INFINITY, f64::INFINITY)
                .sig
                .is_nan()
        );
        assert!(
            Scaled::from_abs_diff(f64::NEG_INFINITY, 1.0)
                .sig
                .is_infinite()
        );
    }

    #[test]
    fn rate_arithmetic_rounds_once_across_binades() {
        let edge = [1.0, 1.0_f64.next_up(), 1.5, 2.0_f64.next_down()];
        for a in edge.map(Scaled::from_f64) {
            for b in edge.map(Scaled::from_f64) {
                for gap in [0, 1, 52, 53, 54, 1024] {
                    let lo = Scaled { exp: -gap, ..b };
                    check_ceiling(a.add(lo), exact(a) + exact(lo)).unwrap();
                    check_norm(a, lo, 0).unwrap();
                    check_norm(a, lo, u64::MAX).unwrap();
                }
                check_ceiling(a.mul(b), exact(a) * exact(b)).unwrap();
                check_ceiling(a.div(b), exact(a) / exact(b)).unwrap();
            }
        }

        let large = Scaled {
            sig: 1.5,
            exp: i32::MAX,
        };
        let small = Scaled {
            sig: 1.5,
            exp: i32::MIN,
        };
        assert!(large.mul(large).sig.is_infinite());
        assert!(large.div(small).sig.is_infinite());
        assert_eq!(small.mul(small).sig, 1.0);
        assert_eq!(small.div(large).exp, i32::MIN);
        // Include the -1 shift before deciding whether the exponent fits.
        let half_binade = Scaled { sig: 1.75, exp: -1 };
        assert_eq!(large.div(half_binade).exp, i32::MAX);
        assert!(large.div(half_binade).sig.is_finite());
    }

    #[test]
    fn scaled_rate_handles_specials_huge_gaps_and_downward_subnormal_reciprocals() {
        assert_eq!(Scaled::ZERO.recip_to_f64(), f64::INFINITY);
        assert_eq!(Scaled::INF.recip_to_f64(), 0.0);
        assert!(Scaled::NAN.recip_to_f64().is_nan());
        assert!(Scaled::ZERO.mul(Scaled::INF).recip_to_f64().is_nan());
        assert!(Scaled::ZERO.div(Scaled::ZERO).recip_to_f64().is_nan());
        assert!(Scaled::INF.div(Scaled::INF).recip_to_f64().is_nan());
        assert_eq!(Scaled::from_f64(1.0).div(Scaled::ZERO).recip_to_f64(), 0.0);

        // Huge exponent gaps (including i32::MAX - i32::MIN) never overflow or panic.
        let huge = Scaled {
            sig: 1.5,
            exp: i32::MAX,
        };
        let tiny = Scaled {
            sig: 1.25,
            exp: i32::MIN,
        };
        assert_eq!(huge.add(tiny).exp, i32::MAX);
        assert_eq!(tiny.hypot(huge).exp, i32::MAX);
        // Even a tiny positive term can carry the upper bound out of range.
        let top = Scaled {
            sig: 2.0_f64.next_down(),
            ..huge
        };
        assert!(top.add(tiny).sig.is_infinite());
        assert!(tiny.hypot(top).sig.is_infinite());
        assert_eq!(huge.recip_to_f64(), 0.0);
        assert_eq!(tiny.recip_to_f64(), f64::INFINITY);

        let reciprocal = |sig, exp| Scaled { sig, exp }.recip_to_f64();
        assert_eq!(reciprocal(1.0, 1022), f64::MIN_POSITIVE);
        assert_eq!(
            reciprocal(1.0 + f64::EPSILON, 1022),
            f64::MIN_POSITIVE.next_down()
        );
        assert_eq!(reciprocal(1.0, 1023), 0.5 * f64::MIN_POSITIVE);
        assert_eq!(reciprocal(1.0, 1074).to_bits(), 1);
        assert_eq!(reciprocal(1.5, 1074), 0.0);
        assert_eq!(reciprocal(1.0, 1075), 0.0);
        // 8 / 1.6 rounds to 5.0 in f64 although the exact quotient is below 5.
        assert_eq!(reciprocal(1.6, 1071).to_bits(), 4);

        let min_sub = Scaled::from_f64(f64::from_bits(1));
        assert_eq!(min_sub.sig, 1.0);
        assert_eq!(min_sub.exp, -1074);
        assert_eq!(reciprocal(1.0, -1024), f64::INFINITY);
        // One upward ulp of rate moves the reciprocal below MAX.
        assert_eq!(reciprocal(1.0_f64.next_up(), -1024), f64::MAX.next_down());
        let large_recip = reciprocal(1.5, -1024);
        assert!(large_recip.is_finite());
        assert!((large_recip / ((4.0 / 3.0) * 2.0_f64.powi(1023)) - 1.0).abs() <= f64::EPSILON);

        // Overflowing difference stays finite via `from_abs_diff`.
        let diff = Scaled::from_abs_diff(f64::MAX, -f64::MAX);
        assert_eq!(diff.exp, 1024);
        assert!(diff.sig >= 1.0 && diff.sig < 2.0);

        // Finite subtraction rounded to `f64::MAX` with an outward residual carries into
        // `exp = 1024` rather than overflowing to infinity.
        let carry = Scaled::from_abs_diff(f64::MAX, -1.0);
        assert_eq!(carry.sig, 1.0);
        assert_eq!(carry.exp, 1024);

        // The squared norm detects the `-2^-156` residual (`r^2 - a^2 - b^2 < 0`) and advances upward.
        let a = 1.125 + 2.0_f64.powi(-52);
        let b = 1.5 * 2.0_f64.powi(-26) + 2.0_f64.powi(-78);
        let h = Scaled::from_f64(a).hypot(Scaled::from_f64(b));
        assert_eq!(h.exp, 0);
        assert_eq!(h.sig, (1.125 + 2.0_f64.powi(-51)).next_up());
    }
}

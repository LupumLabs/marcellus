use std::cmp::Ordering;

use super::{HallCtError, HallCtStage, check_finite};

/// Split a finite `f64` into `(mantissa, exp2)` such that `value == mantissa * 2^exp2`
/// exactly (`mantissa == 0.0` if zero, else `1.0 <= |mantissa| < 2.0`).
pub(crate) fn split_pow2(value: f64) -> (f64, i32) {
    debug_assert!(value.is_finite());
    let bits = value.to_bits();
    let sign = bits & (1_u64 << 63);
    let mag = bits & 0x7fff_ffff_ffff_ffff;
    if mag == 0 {
        return (0.0, 0);
    }
    let raw_exp = (mag >> 52) as i32;
    if raw_exp != 0 {
        let m = f64::from_bits(sign | (1023_u64 << 52) | (mag & ((1_u64 << 52) - 1)));
        (m, raw_exp - 1023)
    } else {
        let (m, e) = split_pow2(value * ((1_u64 << 54) as f64));
        (m, e - 54)
    }
}

/// Exact power-of-two scaling `value * 2^exp2` without spurious intermediate overflow/underflow.
pub(crate) fn scale_pow2(mut value: f64, mut exp2: i32) -> f64 {
    if value == 0.0 || !value.is_finite() || exp2 == 0 {
        return value;
    }
    while exp2 > 1022 {
        value *= f64::from_bits((1023_u64 + 1022) << 52);
        exp2 -= 1022;
    }
    while exp2 < -1022 {
        value *= f64::from_bits((1023_u64 - 1022) << 52);
        exp2 += 1022;
    }
    value * f64::from_bits(((1023 + exp2) as u64) << 52)
}

/// Binary64 value with an unbounded `i32` binary exponent (`value == m * 2^e`),
/// keeping `m == 0.0` (`e == 0`) or `1.0 <= |m| < 2.0`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct ScaledVal {
    pub(crate) m: f64,
    pub(crate) e: i32,
}

impl ScaledVal {
    pub(crate) const ZERO: Self = Self::new(0.0, 0);
    pub(crate) const fn new(m: f64, e: i32) -> Self {
        Self { m, e }
    }
    pub(crate) fn from_f64(value: f64) -> Self {
        Self::normalize(value, 0)
    }
    pub(crate) fn normalize(m: f64, e: i32) -> Self {
        if m == 0.0 {
            Self::ZERO
        } else {
            let (nm, ne) = split_pow2(m);
            Self::new(nm, e + ne)
        }
    }
    pub(crate) fn neg(self) -> Self {
        if self.m == 0.0 {
            Self::ZERO
        } else {
            Self::new(-self.m, self.e)
        }
    }
    pub(crate) fn scale_exp(self, shift: i32) -> Self {
        if self.m == 0.0 {
            Self::ZERO
        } else {
            Self::new(self.m, self.e + shift)
        }
    }
    pub(crate) fn div(self, rhs: Self) -> Self {
        debug_assert!(rhs.m != 0.0);
        if self.m == 0.0 {
            Self::ZERO
        } else {
            Self::normalize(self.m / rhs.m, self.e - rhs.e)
        }
    }

    /// Outward-rounded sum of two nonnegative magnitudes `|self| + |rhs|` without overflow/underflow.
    pub(crate) fn add_abs_up(self, rhs: Self) -> Self {
        let a = Self::new(self.m.abs(), self.e);
        let b = Self::new(rhs.m.abs(), rhs.e);
        if a.m == 0.0 {
            return b;
        }
        if b.m == 0.0 {
            return a;
        }
        let (hi, lo) = if a.e >= b.e { (a, b) } else { (b, a) };
        let diff = lo.e - hi.e;
        let sum = if diff < -54 {
            hi.m.next_up()
        } else {
            let y = scale_pow2(lo.m, diff);
            let s = hi.m + y;
            if y - (s - hi.m) > 0.0 { s.next_up() } else { s }
        };
        Self::normalize(sum, hi.e)
    }
    fn round_up_if(v: f64, bump: bool, e: i32) -> Self {
        Self::normalize(if bump { v.next_up() } else { v }, e)
    }
    /// Outward-rounded product of magnitudes `|self| * |rhs|` without overflow/underflow.
    pub(crate) fn mul_abs_up(self, rhs: Self) -> Self {
        if self.m == 0.0 || rhs.m == 0.0 {
            return Self::ZERO;
        }
        let (a, b) = (self.m.abs(), rhs.m.abs());
        let hi = a * b;
        Self::round_up_if(hi, a.mul_add(b, -hi) > 0.0, self.e + rhs.e)
    }
    /// Inward-rounded (lower-bound) product of magnitudes `<= |self| * |rhs|` without overflow/underflow.
    pub(crate) fn mul_abs_down(self, rhs: Self) -> Self {
        if self.m == 0.0 || rhs.m == 0.0 {
            return Self::ZERO;
        }
        let (a, b) = (self.m.abs(), rhs.m.abs());
        let hi = a * b;
        let lo = if a.mul_add(b, -hi) < 0.0 {
            hi.next_down()
        } else {
            hi
        };
        Self::normalize(lo, self.e + rhs.e)
    }
    /// Outward-rounded quotient of magnitudes `|self| / |rhs|` without overflow/underflow.
    pub(crate) fn div_abs_up(self, rhs: Self) -> Self {
        debug_assert!(rhs.m != 0.0);
        if self.m == 0.0 {
            return Self::ZERO;
        }
        let (a, b) = (self.m.abs(), rhs.m.abs());
        let q = a / b;
        Self::round_up_if(q, (-q).mul_add(b, a) > 0.0, self.e - rhs.e)
    }
    /// Maximum magnitude `max(|self|, |rhs|)` in unbounded [`ScaledVal`].
    pub(crate) fn max_abs(self, rhs: Self) -> Self {
        let (am, bm) = (self.m.abs(), rhs.m.abs());
        if am == 0.0 {
            Self::new(bm, rhs.e)
        } else if bm == 0.0 || self.e > rhs.e || (self.e == rhs.e && am >= bm) {
            Self::new(am, self.e)
        } else {
            Self::new(bm, rhs.e)
        }
    }
    /// True iff the outward `f64` magnitude upper bound of `self` is `<= limit`.
    pub(crate) fn abs_up_le_f64(self, limit: f64) -> bool {
        self.m == 0.0
            || (self.e <= 1023
                && self
                    .to_abs_f64_up(HallCtStage::Solver)
                    .is_ok_and(|v| v <= limit))
    }
    /// Outward-rounded finite `f64` upper bound on `|self|` (exact round-toward-`+inf`).
    pub(crate) fn to_abs_f64_up(self, stage: HallCtStage) -> Result<f64, HallCtError> {
        if self.m == 0.0 {
            return Ok(0.0);
        }
        let mag = self.m.abs();
        if self.e > 1023 {
            return Err(HallCtError::NonFinite(stage));
        }
        if self.e < -1074 {
            return Ok(f64::from_bits(1));
        }
        let v = check_finite(scale_pow2(mag, self.e), stage)?;
        if self.e < -1022 {
            let rt = Self::from_f64(v);
            if rt.m == 0.0 || rt.e < self.e || (rt.e == self.e && rt.m < mag) {
                return check_finite(v.next_up(), stage);
            }
        }
        Ok(v)
    }
    pub(crate) fn to_f64(self) -> f64 {
        if self.m == 0.0 {
            0.0
        } else {
            scale_pow2(self.m, self.e)
        }
    }
    pub(crate) fn to_f64_checked(self, stage: HallCtStage) -> Result<f64, HallCtError> {
        check_finite(self.to_f64(), stage)
    }
}

/// 106-bit scaled value `hi + lo` with unbounded binary exponent plus an outward
/// upper bound `err >= |exact - (hi + lo)|`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct ScaledPairErr {
    pub(crate) hi: ScaledVal,
    pub(crate) lo: ScaledVal,
    pub(crate) err: ScaledVal,
}

/// True when `(hi, lo)` sits on an exact nearest-even half-ulp midpoint of `hi`.
pub(crate) fn is_exact_half_ulp(hi: ScaledVal, lo: ScaledVal) -> bool {
    if hi.m == 0.0 || lo.m == 0.0 || (hi.m.to_bits() & 1) != 0 {
        return false;
    }
    let half_up = lo.m.abs() == 1.0
        && hi.e - lo.e == 53
        && ((hi.m > 0.0) == (lo.m > 0.0) || hi.m.abs() > 1.0);
    let half_dn =
        hi.m.abs() == 1.0 && lo.m.abs() == 1.0 && hi.e - lo.e == 54 && (hi.m > 0.0) != (lo.m > 0.0);
    half_up || half_dn
}

fn resolve_half_ulp_tie(hi: &mut ScaledVal, lo: &mut ScaledVal, tie: ScaledVal) {
    if is_exact_half_ulp(*hi, *lo) && tie.m != 0.0 && (tie.m > 0.0) == (lo.m > 0.0) {
        let b = if lo.m > 0.0 {
            hi.m.next_up()
        } else {
            hi.m.next_down()
        };
        (*hi, *lo) = (ScaledVal::normalize(b, hi.e), lo.neg());
    }
}

fn dominates(x: ScaledPairErr, bound: ScaledVal) -> bool {
    x.hi.m != 0.0 && (bound.m == 0.0 || x.hi.e >= bound.e + 2)
}

/// Multi-band exact signed summation across arbitrary exponent spans using 1992-bit bands,
/// keeping signed remainders when `(hi, lo)` lands on an exact half-ulp midpoint.
pub(crate) fn run_banded_sum(
    initial_peak: i32,
    base_err: ScaledVal,
    on_scan: &mut impl FnMut() -> Result<(), HallCtError>,
    mut feed_band: impl FnMut(&mut BandAccum),
) -> Result<ScaledPairErr, HallCtError> {
    let (mut hi, mut lo, mut err) = (ScaledVal::ZERO, ScaledVal::ZERO, base_err);
    let (mut carry_hi, mut carry_lo) = (ScaledVal::ZERO, ScaledVal::ZERO);
    let (mut upper_excl, mut band_peak) = (None, Some(initial_peak));
    let fold = |e: &mut ScaledVal, a: ScaledVal, b: ScaledVal| *e = e.add_abs_up(a).add_abs_up(b);
    while let Some(peak_e) = band_peak {
        on_scan()?;
        let mut band = BandAccum::new(upper_excl, peak_e);
        if carry_hi.m != 0.0 {
            band.add_scaled(carry_hi, false);
            if carry_lo.m != 0.0 {
                if carry_lo.e - peak_e >= -1992 {
                    band.add_scaled(carry_lo, false);
                } else {
                    err = err.add_abs_up(carry_lo);
                }
            }
            (carry_hi, carry_lo) = (ScaledVal::ZERO, ScaledVal::ZERO);
        }
        feed_band(&mut band);
        upper_excl = Some(peak_e - 1992);
        let (part, rem) = band.sum.finish_band_with_rem(peak_e - 970);
        let (next_peak, below_abs) = (band.next_peak, band.below_abs);
        if part.hi.m == 0.0 {
            fold(&mut err, part.err, rem.abs_up());
            band_peak = next_peak;
            continue;
        }
        if let Some(np) = next_peak
            && part.hi.e - np <= 1992
        {
            fold(&mut err, part.err, rem.abs_up());
            (carry_hi, carry_lo, band_peak) = (part.hi, part.lo, Some(part.hi.e));
            continue;
        }
        if hi.m == 0.0 {
            (hi, lo, err) = (part.hi, part.lo, err.add_abs_up(part.err));
            if is_exact_half_ulp(hi, lo) {
                if rem.hi.m == 0.0 {
                    err = err.add_abs_up(rem.err);
                    band_peak = next_peak;
                    continue;
                }
                if dominates(rem, below_abs) {
                    resolve_half_ulp_tie(&mut hi, &mut lo, rem.hi);
                    fold(&mut err, rem.abs_up(), below_abs);
                    break;
                }
                err = err.add_abs_up(rem.err);
                (carry_hi, carry_lo) = (rem.hi, rem.lo);
                band_peak = Some(next_peak.map_or(rem.hi.e, |np| rem.hi.e.max(np)));
                continue;
            }
            err = err.add_abs_up(rem.abs_up());
            if lo.m != 0.0 {
                err = err.add_abs_up(below_abs);
                break;
            }
            band_peak = next_peak;
        } else if lo.m == 0.0 {
            lo = part.hi;
            let tail = rem.abs_up().add_abs_up(below_abs);
            fold(&mut err, part.lo.add_abs_up(part.err), tail);
            break;
        } else if let Some(np) = next_peak
            && !dominates(part, below_abs)
        {
            fold(&mut err, part.err, rem.abs_up());
            (carry_hi, carry_lo, band_peak) = (part.hi, part.lo, Some(part.hi.e.max(np)));
        } else {
            resolve_half_ulp_tie(&mut hi, &mut lo, part.hi);
            fold(&mut err, part.abs_up(), rem.abs_up().add_abs_up(below_abs));
            break;
        }
    }
    Ok(ScaledPairErr { hi, lo, err })
}

impl ScaledPairErr {
    pub(crate) const ZERO: Self = Self::new(ScaledVal::ZERO, ScaledVal::ZERO, ScaledVal::ZERO);
    pub(crate) const fn new(hi: ScaledVal, lo: ScaledVal, err: ScaledVal) -> Self {
        Self { hi, lo, err }
    }
    pub(crate) fn from_f64(x: f64) -> Self {
        Self::new(ScaledVal::from_f64(x), ScaledVal::ZERO, ScaledVal::ZERO)
    }
    pub(crate) const fn from_scaled(hi: ScaledVal) -> Self {
        Self::new(hi, ScaledVal::ZERO, ScaledVal::ZERO)
    }
    pub(crate) fn from_pair(pair: (ScaledVal, ScaledVal)) -> Self {
        Self::new(pair.0, pair.1, ScaledVal::ZERO)
    }
    pub(crate) fn mul_exact(self, rhs: Self) -> Self {
        Self::dot_exact(&[(self, rhs)])
    }
    pub(crate) fn neg(self) -> Self {
        Self::new(self.hi.neg(), self.lo.neg(), self.err)
    }
    pub(crate) fn abs_val_up(self) -> ScaledVal {
        self.hi.add_abs_up(self.lo)
    }
    /// Tight outward magnitude upper bound `>= |exact|` from the signed sum `hi + lo` plus `err`.
    pub(crate) fn abs_up(self) -> ScaledVal {
        if self.hi.m == 0.0 {
            return ScaledVal::new(self.lo.m.abs(), self.lo.e).add_abs_up(self.err);
        }
        let hi_abs = ScaledVal::new(self.hi.m.abs(), self.hi.e);
        if self.lo.m == 0.0 || (self.hi.m > 0.0) == (self.lo.m > 0.0) {
            return hi_abs.add_abs_up(self.lo.add_abs_up(self.err));
        }
        let lo_abs = ScaledVal::new(self.lo.m.abs(), self.lo.e);
        let err_le_lo = self.err.m == 0.0
            || self.err.e < lo_abs.e
            || (self.err.e == lo_abs.e && self.err.m.abs() <= lo_abs.m);
        if err_le_lo && hi_abs.e - lo_abs.e > 54 {
            return hi_abs;
        }
        let mut peak_e = hi_abs.e.max(lo_abs.e);
        if self.err.m != 0.0 {
            peak_e = peak_e.max(self.err.e);
        }
        let mut band = BandAccum::new(None, peak_e);
        band.add_scaled(hi_abs, false);
        band.add_scaled(lo_abs.neg(), false);
        band.add_scaled(self.err, false);
        let res = band
            .sum
            .to_abs_scaled_up_extra(peak_e - 970, band.below_abs.m != 0.0);
        if res.m == 0.0 { band.below_abs } else { res }
    }
    fn shifted_to_f64(
        self,
        delta: ScaledVal,
        out_bias: i8,
        stage: HallCtStage,
    ) -> Result<f64, HallCtError> {
        let terms = [self.hi, self.lo, delta];
        let Some(peak_e) = terms.iter().filter(|v| v.m != 0.0).map(|v| v.e).max() else {
            return Ok(0.0);
        };
        let (mut band, mut dropped_neg) = (BandAccum::new(None, peak_e), false);
        for v in terms {
            if v.m != 0.0 && v.e - peak_e < -1992 {
                dropped_neg = v.m < 0.0;
            }
            band.add_scaled(v, false);
        }
        if band.below_abs.m != 0.0 {
            let (neg, bit) = if out_bias == 0 {
                (dropped_neg, 0)
            } else {
                (out_bias < 0, 54)
            };
            band.sum.add_mantissa_at(neg, 1, bit);
        }
        match band.sum.signed_diff() {
            Some((neg, diff)) => wide_to_f64(
                &diff,
                peak_e - 2044,
                neg,
                false,
                RoundMode::NearestEven,
                stage,
            ),
            None => Ok(0.0),
        }
    }
    /// Round `self.hi + self.lo` to nearest-even `f64` across normal and subnormal ranges.
    pub(crate) fn to_f64_checked(self, stage: HallCtStage) -> Result<f64, HallCtError> {
        if self.hi.m == 0.0 {
            return self.lo.to_f64_checked(stage);
        }
        if self.hi.e >= -1022 {
            let down = self.hi.m.abs() == 1.0 && (self.hi.m > 0.0) != (self.lo.m > 0.0);
            let cut = self.hi.e - if down { 54 } else { 53 };
            if self.lo.m == 0.0 || self.lo.e < cut || (self.lo.e == cut && self.lo.m.abs() == 1.0) {
                return self.hi.to_f64_checked(stage);
            }
        }
        self.shifted_to_f64(ScaledVal::ZERO, 0, stage)
    }
    /// Conservative lower and upper nearest-even `f64` roundings across `hi + lo +- err`.
    pub(crate) fn to_f64_ne_bounds(
        self,
        stage: HallCtStage,
    ) -> (Result<f64, HallCtError>, Result<f64, HallCtError>) {
        let e = ScaledVal::new(self.err.m.abs(), self.err.e);
        (
            self.shifted_to_f64(e.neg(), -1, stage),
            self.shifted_to_f64(e, 1, stage),
        )
    }
    /// Cluster-exact sum of [`ScaledVal`] terms plus outward error using 1992-bit bands.
    pub(crate) fn sum_exact_vals(vals: &[ScaledVal], err_acc: ScaledVal) -> Self {
        let Some(peak_e) = vals.iter().filter(|v| v.m != 0.0).map(|v| v.e).max() else {
            return Self::new(ScaledVal::ZERO, ScaledVal::ZERO, err_acc);
        };
        run_banded_sum(peak_e, err_acc, &mut || Ok(()), |band| {
            for &v in vals {
                band.add_scaled(v, true);
            }
        })
        .unwrap_or_else(|_| unreachable!("in-memory scan never fails"))
    }
    /// Exact sum of up to 8 [`ScaledPairErr`] values with outward error propagation.
    pub(crate) fn sum_slice(items: &[Self]) -> Self {
        debug_assert!(items.len() <= 8);
        let (mut vals, mut err_acc) = ([ScaledVal::ZERO; 16], ScaledVal::ZERO);
        for (i, &item) in items.iter().enumerate() {
            err_acc = err_acc.add_abs_up(item.err);
            (vals[2 * i], vals[2 * i + 1]) = (item.hi, item.lo);
        }
        Self::sum_exact_vals(&vals[..2 * items.len()], err_acc)
    }
    /// Exact sum of up to 4 products `sum_i u_i * v_i` with outward error propagation.
    pub(crate) fn dot_exact(pairs: &[(Self, Self)]) -> Self {
        debug_assert!(pairs.len() <= 4);
        let (mut vals, mut n, mut err) = ([ScaledVal::ZERO; 32], 0usize, ScaledVal::ZERO);
        for &(u, v) in pairs {
            if u.err.m != 0.0 || v.err.m != 0.0 {
                let pe = u
                    .abs_val_up()
                    .mul_abs_up(v.err)
                    .add_abs_up(u.err.mul_abs_up(v.abs_val_up()))
                    .add_abs_up(u.err.mul_abs_up(v.err));
                err = err.add_abs_up(pe);
            }
            for ui in [u.hi, u.lo] {
                for vj in [v.hi, v.lo] {
                    if ui.m != 0.0 && vj.m != 0.0 {
                        (vals[n], vals[n + 1]) = exact_mul_pair(ui, vj);
                        n += 2;
                    }
                }
            }
        }
        Self::sum_exact_vals(&vals[..n], err)
    }
    /// Exact bilinear difference `a * b - c * d` with outward error propagation.
    pub(crate) fn bilinear_diff(a: Self, b: Self, c: Self, d: Self) -> Self {
        Self::dot_exact(&[(a, b), (c.neg(), d)])
    }
    /// 106-bit compensated quotient `self / den` (`den > 0`) with exact outward remainder error.
    ///
    /// Carries zero error whenever `self == q * den` exactly, even for non-power-of-two `den`.
    pub(crate) fn div_exact(self, den: Self) -> Self {
        debug_assert!(den.hi.m > 0.0);
        if self.hi.m == 0.0 && self.lo.m == 0.0 && self.err.m == 0.0 {
            return Self::ZERO;
        }
        if den.hi.m == 1.0 && den.lo.m == 0.0 && den.err.m == 0.0 {
            let s = -den.hi.e;
            return Self::new(
                self.hi.scale_exp(s),
                self.lo.scale_exp(s),
                self.err.scale_exp(s),
            );
        }
        let q0 = self.hi.div(den.hi);
        let rem1 = Self::sum_slice(&[self, den.mul_scaled(q0).neg()]);
        let q1 = rem1.hi.div(den.hi);
        let q_pair = Self::sum_slice(&[Self::from_scaled(q0), Self::from_scaled(q1)]);
        let rem2 = Self::sum_slice(&[self, den.mul_exact(q_pair).neg()]);
        let den_lo = if den.lo.add_abs_up(den.err).m == 0.0 {
            den.hi
        } else {
            ScaledVal::normalize(den.hi.m.abs() * (1.0 - 2.0_f64.powi(-48)), den.hi.e)
        };
        Self::new(q_pair.hi, q_pair.lo, rem2.abs_up().div_abs_up(den_lo))
    }
    pub(crate) fn mul_scaled(self, factor: ScaledVal) -> Self {
        self.mul_exact(Self::from_scaled(factor))
    }
}

/// Exact arithmetic midpoint `0.5 * (a + b)` without rounding or overflow.
pub(crate) fn midpoint_exact(a: f64, b: f64) -> ScaledPairErr {
    let (hi, lo) = exact_sum_pair(a, b);
    ScaledPairErr::from_pair((hi.scale_exp(-1), lo.scale_exp(-1)))
}

/// Exact non-overlapping sum `(hi, lo)` such that `hi + lo == a + b` without overflow/underflow.
pub(crate) fn exact_sum_pair(a: f64, b: f64) -> (ScaledVal, ScaledVal) {
    if a == 0.0 {
        return (ScaledVal::from_f64(b), ScaledVal::ZERO);
    }
    if b == 0.0 {
        return (ScaledVal::from_f64(a), ScaledVal::ZERO);
    }
    let (mut sa, mut sb) = (ScaledVal::from_f64(a), ScaledVal::from_f64(b));
    if sb.e > sa.e {
        core::mem::swap(&mut sa, &mut sb);
    }
    if sa.e - sb.e > 54 {
        return (sa, sb);
    }
    let (x, y) = (sa.m, scale_pow2(sb.m, sb.e - sa.e));
    let s = x + y;
    let bb = s - x;
    (
        ScaledVal::normalize(s, sa.e),
        ScaledVal::normalize((x - (s - bb)) + (y - bb), sa.e),
    )
}

/// Exact non-overlapping product `(hi, lo)` such that `hi + lo == x * y` via IEEE-754 FMA.
pub(crate) fn exact_mul_pair(x: ScaledVal, y: ScaledVal) -> (ScaledVal, ScaledVal) {
    if x.m == 0.0 || y.m == 0.0 {
        return (ScaledVal::ZERO, ScaledVal::ZERO);
    }
    let (p_hi, exp) = (x.m * y.m, x.e + y.e);
    let p_lo = x.m.mul_add(y.m, -p_hi);
    (
        ScaledVal::normalize(p_hi, exp),
        ScaledVal::normalize(p_lo, exp),
    )
}

#[derive(Clone, Copy)]
enum RoundMode {
    NearestEven,
    Up,
}

/// Convert `(-1)^neg * limbs * 2^base_exp` (with optional nonzero `extra_tail` below bit 0)
/// to binary64 using a single IEEE-754 rounding in nearest-even or outward-up mode.
fn wide_to_f64<const N: usize>(
    limbs: &[u64; N],
    base_exp: i32,
    neg: bool,
    extra_tail: bool,
    mode: RoundMode,
    stage: HallCtStage,
) -> Result<f64, HallCtError> {
    let Some(top_limb) = limbs.iter().rposition(|&x| x != 0) else {
        return Ok(0.0);
    };
    let top_bit = top_limb * 64 + (63 - limbs[top_limb].leading_zeros() as usize);
    let msb_exp = base_exp + (top_bit as i32);
    if msb_exp > 1023 {
        return Err(HallCtError::NonFinite(stage));
    }
    let sign_bit = u64::from(neg) << 63;
    let tiny = || match mode {
        RoundMode::Up => f64::from_bits(sign_bit | 1),
        RoundMode::NearestEven => 0.0,
    };
    if msb_exp < -1075 || (msb_exp < -1074 && matches!(mode, RoundMode::Up)) {
        return Ok(tiny());
    }
    let is_normal = msb_exp >= -1022;
    let kept = if is_normal {
        53
    } else {
        (msb_exp + 1075) as usize
    };
    let shift = (top_bit + 1).saturating_sub(kept);
    let sig = if top_bit + 1 >= kept {
        extract_bits(limbs, shift, kept)
    } else {
        extract_bits(limbs, 0, top_bit + 1) << (kept - (top_bit + 1))
    };
    let (half_bit, sticky) = if shift == 0 {
        (false, extra_tail)
    } else {
        let (bw, bb) = ((shift - 1) / 64, (shift - 1) % 64);
        let hb = ((limbs[bw] >> bb) & 1) != 0;
        let low = bb > 0 && (limbs[bw] & ((1_u64 << bb) - 1)) != 0;
        (hb, extra_tail || low || limbs[..bw].iter().any(|&l| l != 0))
    };
    let round_up = match mode {
        RoundMode::NearestEven => half_bit && (sticky || (sig & 1) != 0),
        RoundMode::Up => half_bit || sticky,
    };
    let mut rounded = sig + u64::from(round_up);
    if is_normal {
        let mut exp_biased = (msb_exp + 1023) as u64;
        if rounded == (1_u64 << 53) {
            rounded >>= 1;
            exp_biased += 1;
            if exp_biased >= 2047 {
                return Err(HallCtError::NonFinite(stage));
            }
        }
        Ok(f64::from_bits(
            sign_bit | (exp_biased << 52) | (rounded & ((1_u64 << 52) - 1)),
        ))
    } else if rounded == 0 {
        Ok(tiny())
    } else {
        Ok(f64::from_bits(sign_bit | rounded))
    }
}

fn extract_bits<const N: usize>(limbs: &[u64; N], start: usize, count: usize) -> u64 {
    debug_assert!(count <= 53);
    if count == 0 {
        return 0;
    }
    let (w, b) = (start / 64, start % 64);
    let lo = if w < N { limbs[w] >> b } else { 0 };
    let hi = if b == 0 || w + 1 >= N {
        0
    } else {
        limbs[w + 1] << (64 - b)
    };
    (lo | hi) & ((1_u64 << count) - 1)
}

/// Zero-allocation, permutation-invariant exact stack accumulator for finite binary64 terms.
#[derive(Clone, Debug)]
pub(crate) struct StackExactSum {
    pos: [u64; 34],
    neg: [u64; 34],
}

impl StackExactSum {
    pub(crate) const fn new() -> Self {
        Self {
            pos: [0; 34],
            neg: [0; 34],
        }
    }
    fn add_mantissa_at(&mut self, neg: bool, mantissa: u64, shift: usize) {
        if mantissa == 0 {
            return;
        }
        let target = if neg { &mut self.neg } else { &mut self.pos };
        let (word, bit) = (shift / 64, shift % 64);
        let (lo, hi) = (
            mantissa << bit,
            if bit == 0 { 0 } else { mantissa >> (64 - bit) },
        );
        let (s0, c0) = target[word].overflowing_add(lo);
        target[word] = s0;
        let mut carry = u64::from(c0);
        if word + 1 < 34 {
            let (s1, c1) = target[word + 1].overflowing_add(hi);
            let (s1, c2) = s1.overflowing_add(carry);
            target[word + 1] = s1;
            carry = u64::from(c1) + u64::from(c2);
        }
        let mut idx = word + 2;
        while carry != 0 && idx < 34 {
            let (s, c) = target[idx].overflowing_add(carry);
            target[idx] = s;
            carry = u64::from(c);
            idx += 1;
        }
    }
    pub(crate) fn add(&mut self, value: f64) {
        debug_assert!(value.is_finite());
        let bits = value.to_bits();
        let mag = bits & 0x7fff_ffff_ffff_ffff;
        if mag == 0 {
            return;
        }
        let (exp, frac) = ((mag >> 52) as usize, mag & ((1_u64 << 52) - 1));
        let (mantissa, shift) = if exp == 0 {
            (frac, 0)
        } else {
            (frac | (1_u64 << 52), exp - 1)
        };
        self.add_mantissa_at((bits >> 63) != 0, mantissa, shift);
    }
    fn signed_diff(&self) -> Option<(bool, [u64; 34])> {
        let (big, small, neg) = match self.pos.iter().rev().cmp(self.neg.iter().rev()) {
            Ordering::Equal => return None,
            Ordering::Greater => (&self.pos, &self.neg, false),
            Ordering::Less => (&self.neg, &self.pos, true),
        };
        let (mut diff, mut borrow) = ([0_u64; 34], 0_u64);
        for i in 0..34 {
            let (d0, b0) = big[i].overflowing_sub(small[i]);
            let (d1, b1) = d0.overflowing_sub(borrow);
            diff[i] = d1;
            borrow = u64::from(b0) + u64::from(b1);
        }
        Some((neg, diff))
    }
    /// Compute `exact_sum / divisor` with a single IEEE-754 round-to-nearest-even.
    pub(crate) fn div_u64_to_f64(
        &self,
        divisor: u64,
        stage: HallCtStage,
    ) -> Result<f64, HallCtError> {
        debug_assert!(divisor > 0);
        let Some((neg, diff)) = self.signed_diff() else {
            return Ok(0.0);
        };
        let (mut q, mut rem, d) = ([0_u64; 36], 0_u128, u128::from(divisor));
        for i in (0..36).rev() {
            let cur = (rem << 64) | u128::from(if i < 2 { 0 } else { diff[i - 2] });
            q[i] = (cur / d) as u64;
            rem = cur % d;
        }
        wide_to_f64(&q, -1202, neg, rem != 0, RoundMode::NearestEven, stage)
    }
    fn extract_scaled(
        diff: &[u64; 34],
        neg: bool,
        extra: bool,
        mode: RoundMode,
        shift_exp: i32,
    ) -> ScaledVal {
        let top = diff.iter().rposition(|&x| x != 0).unwrap_or(0);
        let top_bit = top * 64 + (63 - diff[top].leading_zeros() as usize);
        let m = wide_to_f64(
            diff,
            -(top_bit as i32),
            neg,
            extra,
            mode,
            HallCtStage::Operator,
        )
        .unwrap_or(0.0);
        ScaledVal::normalize(m, shift_exp + (top_bit as i32) - 1074)
    }
    /// Outward-rounded magnitude upper bound `|exact_sum * 2^shift_exp|` in unbounded [`ScaledVal`].
    pub(crate) fn to_abs_scaled_up(&self, shift_exp: i32) -> ScaledVal {
        self.to_abs_scaled_up_extra(shift_exp, false)
    }
    /// Decompose the exact accumulated sum into non-overlapping [`ScaledVal`] terms with zero error.
    pub(crate) fn exact_terms(&self) -> ([ScaledVal; 68], usize) {
        let mut out = [ScaledVal::ZERO; 68];
        let Some((neg, diff)) = self.signed_diff() else {
            return (out, 0);
        };
        let mut n = 0usize;
        for (word_idx, &w) in diff.iter().enumerate() {
            if w == 0 {
                continue;
            }
            let base_exp = (word_idx as i32) * 64 - 1074;
            let lo = (w & 0xffff_ffff) as u32;
            if lo != 0 {
                let sv = ScaledVal::from_f64(f64::from(lo)).scale_exp(base_exp);
                out[n] = if neg { sv.neg() } else { sv };
                n += 1;
            }
            let hi = (w >> 32) as u32;
            if hi != 0 {
                let sv = ScaledVal::from_f64(f64::from(hi)).scale_exp(base_exp + 32);
                out[n] = if neg { sv.neg() } else { sv };
                n += 1;
            }
        }
        (out, n)
    }
    fn to_abs_scaled_up_extra(&self, shift_exp: i32, extra: bool) -> ScaledVal {
        self.signed_diff().map_or(ScaledVal::ZERO, |(_, diff)| {
            Self::extract_scaled(&diff, false, extra, RoundMode::Up, shift_exp)
        })
    }
    fn pop_scaled_nearest(&mut self, shift_exp: i32) -> (ScaledVal, bool) {
        let Some((neg, diff)) = self.signed_diff() else {
            return (ScaledVal::ZERO, false);
        };
        let v = Self::extract_scaled(&diff, neg, false, RoundMode::NearestEven, shift_exp);
        let rel = v.e - shift_exp;
        let mantissa = (v.m.to_bits() & ((1_u64 << 52) - 1)) | (1_u64 << 52);
        let bit_pos = rel + 1022;
        if bit_pos >= 0 && (bit_pos as usize) + 53 <= 34 * 64 {
            self.add_mantissa_at(v.m > 0.0, mantissa, bit_pos as usize);
            (v, true)
        } else if (-1074..-1022).contains(&rel) {
            self.add_mantissa_at(v.m > 0.0, mantissa >> ((-1022 - rel) as u32), 0);
            (v, true)
        } else {
            (v, false)
        }
    }
    fn pop_pair(&mut self, shift_exp: i32) -> (ScaledPairErr, bool) {
        let hu = |v: ScaledVal| ScaledVal::new(1.0, v.e - 52).scale_exp(0);
        let (hi, sub1) = self.pop_scaled_nearest(shift_exp);
        if !sub1 {
            let err = if hi.m == 0.0 { ScaledVal::ZERO } else { hu(hi) };
            return (ScaledPairErr::new(hi, ScaledVal::ZERO, err), false);
        }
        let (lo, sub2) = self.pop_scaled_nearest(shift_exp);
        if !sub2 {
            let err = if lo.m == 0.0 { ScaledVal::ZERO } else { hu(lo) };
            return (ScaledPairErr::new(hi, lo, err), false);
        }
        (ScaledPairErr::new(hi, lo, ScaledVal::ZERO), true)
    }
    fn finish_band_with_rem(&mut self, shift_exp: i32) -> (ScaledPairErr, ScaledPairErr) {
        let (part, ok) = self.pop_pair(shift_exp);
        if !ok {
            return (part, ScaledPairErr::ZERO);
        }
        let (mut rem, rok) = self.pop_pair(shift_exp);
        if rok {
            rem.err = self.to_abs_scaled_up(shift_exp);
        }
        (part, rem)
    }
}

/// One 1992-bit exact band `[peak_e - 1992, upper_excl)` inside a multi-band signed sum.
pub(crate) struct BandAccum {
    sum: StackExactSum,
    upper_excl: Option<i32>,
    peak_e: i32,
    next_peak: Option<i32>,
    below_abs: ScaledVal,
}

impl BandAccum {
    const fn new(upper_excl: Option<i32>, peak_e: i32) -> Self {
        Self {
            sum: StackExactSum::new(),
            upper_excl,
            peak_e,
            next_peak: None,
            below_abs: ScaledVal::ZERO,
        }
    }
    fn add_scaled(&mut self, v: ScaledVal, apply_upper: bool) {
        if v.m == 0.0 || (apply_upper && self.upper_excl.is_some_and(|u| v.e >= u)) {
            return;
        }
        let rel = v.e - self.peak_e;
        if rel >= -1992 {
            let m = (v.m.to_bits() & ((1_u64 << 52) - 1)) | (1_u64 << 52);
            self.sum
                .add_mantissa_at(v.m < 0.0, m, (rel + 1992) as usize);
        } else {
            self.next_peak = Some(self.next_peak.map_or(v.e, |p| p.max(v.e)));
            self.below_abs = self.below_abs.add_abs_up(v);
        }
    }
    /// Accumulate `(w0 + w1) * (u0 + u1) * (v0 + v1)` into this 1992-bit band.
    pub(crate) fn add_trilinear(
        &mut self,
        w: (ScaledVal, ScaledVal),
        u: (ScaledVal, ScaledVal),
        v: (ScaledVal, ScaledVal),
    ) {
        for wi in [w.0, w.1] {
            for ui in [u.0, u.1] {
                for vj in [v.0, v.1] {
                    if wi.m == 0.0 || ui.m == 0.0 || vj.m == 0.0 {
                        continue;
                    }
                    let (p0, p1) = exact_mul_pair(ui, vj);
                    for p in [p0, p1] {
                        let (q0, q1) = exact_mul_pair(p, wi);
                        self.add_scaled(q0, true);
                        self.add_scaled(q1, true);
                    }
                }
            }
        }
    }
}

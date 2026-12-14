//! Checks a supplied convection factor `C` for the bilinear
//! estimate `||B(a, b)||_rho <= C ||a||_rho H_rho(b)`.
//!
//! For nonzero `p, q` in `Lambda` with `w(l) = (l_a/L_a)_a`,
//! `kappa_l = 2 pi w(l)`, `theta` the angle of `w(p)` and `w(q)`, `t = cos(theta)`
//! and the triangle defect `d(p, q) = |kappa_p| + |kappa_q| - |kappa_(p+q)| >= 0`,
//! the two-input kernels are
//!
//! ```text
//! chi_C(p, q) = sin(theta) e^(-rho d(p, q))                               Complex
//! chi_R(p, q) = (sin(theta)/2) (e^(-rho d(p, q)) + e^(-rho d(p, -q)))    Real
//! ```
//!
//! [`check_convection_kernel`] proves `chi <= C` for every such pair, for the
//! kernel of the problem's [`FieldClass`], at `rho` and at a buffer radius
//! `rho_lo < rho`. `chi_R` is the average of two `chi_C` channels, so every
//! complex target that passes also holds for real fields.
//!
//! Finite part. Both inputs in the box `E`, `|l_a| <= box_a`. With the scaled
//! integers `W = M w` of the pressure checker,
//! `sin^2 = |W_p x W_q|^2/(|W_p|^2 |W_q|^2)` is exact. With `s(l) <= |w(l)| <= S(l)`
//! the dyadic square-root brackets at `2^-64`,
//! `f = max(0, s(p) + s(q) - S(p + q)) <= d/(2 pi)`, `x` the multiple of
//! `2^-64` at or below `2 pi_lo r f` and
//! `e = ceil(2^128/T_n(x))/2^128 >= e^(-r d)` for the Taylor lower
//! `T_n(x) = sum_(m < n) x^m/m!`, each pair passes `sin^2 e^2 <= C^2`
//! (complex) or `sin^2 (e + e')^2 <= 4 C^2` (real, `e'` for `p - q`). No
//! square root of a comparison operand is taken.
//!
//! Tail. If an input is outside `E`, some `|l_a| >= box_a + 1`, so its length
//! is at least `b = min_a (box_a + 1)/L_a`; the other is at least
//! `a = s(g) <= sqrt(g)` for the gap `g` of the embedded
//! [`LatticeGapCertificate`], checked on the same box. The defect is
//! nondecreasing in each length, so
//! `d >= 2 pi f(t)`, `f(t) = max(0, a + b - S(a^2 + b^2 + 2 a b t))`, which
//! decreases in `t`. `m` equal intervals cover `[-1, 1]`; on
//! `[t_i, t_(i+1)]`, `sin^2 <= 1 - min t^2` (one if the interval holds zero),
//! the `+` channel is bounded at `t_(i+1)` and the `-` channel, of cosine
//! `-t`, at `-t_i`. Each interval passes the same squared inequality.
//!
//! Buffer. `chi` is nonincreasing in the radius, so the check at `rho_lo`
//! bounds every kernel on `[rho_lo, rho]`. The checker encloses the kernel at both radii.
//! The N4 regression uses `rho_lo = 1999/100000`.
//!
//! Enclosure. The largest finite upper is retained with its least maximizing
//! `[p, q]` and a lower bound of the same pair's squared kernel from
//! `S(p) + S(q) - s(p + q)`, `pi_hi`, an argument rounded up to `2^-64` and
//! the Taylor upper
//! `T_n(x) + x^n (n + 1)/(n! n) >= e^x` on `[0, 1]` (zero above one).
//!
//! Memory. Pairs are formed and judged one at a time, a pass per radius;
//! the check holds the box points (at most 256 under `CONVECTION_WORK`),
//! at most `MEMO_ENTRIES` memoized damping values and the running maxima.
//!
//! Evidence. The arithmetic is exact. The kernel-to-norm lemma, lattice
//! invariance of the exact solution and the auxiliary-radius comparison are
//! prose, so the certificate is `Conditional`.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::identity::SupportId;
use super::pressure::{
    LatticeGapCertificate, Scale, box_points, check_lattice_gap, checked, cross, edges, norm,
    pinned,
};
use super::problem::{FieldClass, TerminalProblem3};
use super::support::SupportLattice;
use super::verdict::{SupplierEvidence, admitted};
use std::cmp::Ordering;

/// Largest admitted number of tail intervals.
pub const CONVECTION_TAIL_INTERVALS: u32 = 4096;
/// Largest admitted `(prod_a (2 box_a + 1))^2`, a bound on the finite pairs.
pub(super) const CONVECTION_WORK: u64 = 1 << 16;
/// `355/113 > pi`, the least admitted `pi_hi`.
const PI_UPPER: (i128, u128) = (355, 113);
/// Fractional bits of every square-root bracket.
const SQRT_BITS: u32 = 64;
/// Fractional bits of every rounded exponential bound.
const EXP_BITS: u32 = 128;

/// Supplier operands of the kernel check; unchecked until
/// [`check_convection_kernel`] admits them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConvectionKernelOperands {
    /// The box `E`, `|l_a| <= box_a`, in `1..=64` per axis.
    pub window: [u32; 3],
    /// `n` in every Taylor bound, in `1..=16`.
    pub taylor_order: u32,
    /// `pi_lo` in `(0, 333/106]`.
    pub pi_lower: CertificateRational,
    /// `pi_hi >= 355/113`, read only by the lower enclosure.
    pub pi_upper: CertificateRational,
    /// `m`, the equal cosine intervals covering `[-1, 1]`.
    pub tail_intervals: u32,
    /// `rho_lo` in `(0, rho)`, in m.
    pub radius_lower: CertificateRational,
}

/// The squared kernel bounds at one radius.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelEnclosure {
    radius: CertificateRational,
    maximizer: [[i64; 3]; 2],
    finite_lower: CertificateRational,
    finite_upper: CertificateRational,
    tail_interval: u32,
    tail_upper: CertificateRational,
}

/// A checked bound `chi <= C` on `Lambda` for one field class, at `rho` and
/// at the buffer radius.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConvectionKernelCertificate {
    lattice_gap: LatticeGapCertificate,
    field_class: FieldClass,
    target: CertificateRational,
    pi_upper: CertificateRational,
    tail_intervals: u32,
    lattice_points: usize,
    pairs: usize,
    at_radius: KernelEnclosure,
    at_buffer: KernelEnclosure,
}

/// One nonzero lattice point of `E` with `W` and its length bracket.
struct Point {
    l: [i64; 3],
    w: [i128; 3],
    length: [CertificateRational; 2],
}

/// The radius-free data of one check; pairs are formed on the fly, never
/// held.
struct Kernel {
    scale: Scale,
    points: Vec<Point>,
    /// `a = s(g)`, `a + b`, `a^2 + b^2` and `2 a b` of the tail defect.
    reach: CertificateRational,
    base: CertificateRational,
    cross: CertificateRational,
    m: u32,
    real: bool,
    order: u32,
    pi_lower: CertificateRational,
    pi_upper: CertificateRational,
    /// `C^2`.
    limit: CertificateRational,
}

/// Defect brackets `[f, F]` of one pair, one per sign channel.
type Channels = Vec<[CertificateRational; 2]>;

/// Largest number of memoized damping values per radius.
const MEMO_ENTRIES: usize = 1 << 10;

/// Damping values at one radius keyed by the exact defect lower end, in
/// insertion order with an index sorted by key; at most `MEMO_ENTRIES`, then
/// evaluated without memoizing. Values are exact, so results do not depend
/// on what is held.
#[derive(Default)]
struct Memo {
    keys: Vec<CertificateRational>,
    values: Vec<CertificateRational>,
    sorted: Vec<usize>,
}

impl Memo {
    /// `kernel.damping(radius, f)`, found by binary search when held.
    fn damping(
        &mut self,
        kernel: &Kernel,
        radius: &CertificateRational,
        f: &CertificateRational,
    ) -> Result<CertificateRational, CertificateRefusal> {
        let (mut low, mut high) = (0, self.sorted.len());
        while low < high {
            let middle = low + (high - low) / 2;
            let index = self.sorted[middle];
            match self.keys[index].compare(f)? {
                Ordering::Less => low = middle + 1,
                Ordering::Greater => high = middle,
                Ordering::Equal => return Ok(self.values[index].clone()),
            }
        }
        let value = kernel.damping(radius, f)?;
        if self.keys.len() < MEMO_ENTRIES {
            self.keys.push(f.clone());
            self.values.push(value.clone());
            self.sorted.insert(low, self.keys.len() - 1);
        }
        Ok(value)
    }
}

fn positive(value: &CertificateRational) -> bool {
    !value.is_negative() && !value.is_zero()
}

/// Whether `value` is above the incumbent, or there is none.
fn exceeds(
    value: &CertificateRational,
    incumbent: Option<&CertificateRational>,
) -> Result<bool, CertificateRefusal> {
    Ok(match incumbent {
        None => true,
        Some(b) => value.compare(b)? == Ordering::Greater,
    })
}

fn capacity<T>(value: Option<T>) -> Result<T, CertificateRefusal> {
    value.ok_or(CertificateRefusal::Capacity)
}

/// `[s, S]` with `s <= |w| <= S`, both multiples of `2^-64`.
fn length(scale: &Scale, w: [i128; 3]) -> Result<[CertificateRational; 2], CertificateRefusal> {
    let squared = CertificateRational::new(norm(w)?, scale.squared)?;
    Ok([
        squared.sqrt_lower_dyadic(SQRT_BITS)?,
        squared.sqrt_upper_dyadic(SQRT_BITS)?,
    ])
}

/// `max(0, lower)` as a rational lower bound of a nonnegative quantity.
fn clamped(lower: CertificateRational) -> CertificateRational {
    if lower.is_negative() {
        CertificateRational::zero()
    } else {
        lower
    }
}

fn combine(a: [i128; 3], b: [i128; 3], sign: i128) -> Result<[i128; 3], CertificateRefusal> {
    let mut out = [0; 3];
    for ((slot, x), y) in out.iter_mut().zip(a).zip(b) {
        *slot = checked(y.checked_mul(sign).and_then(|y| x.checked_add(y)))?;
    }
    Ok(out)
}

/// `floor(x 2^k)/2^k` for `x >= 0` and `k < 128`: the ceiling, less `2^-k`
/// unless exact.
fn floor(x: &CertificateRational, bits: u32) -> Result<CertificateRational, CertificateRefusal> {
    let ceiling = x.dyadic_ceiling(bits)?;
    if ceiling == *x {
        return Ok(ceiling);
    }
    let unit = CertificateRational::new(1, capacity(1_u128.checked_shl(bits))?)?;
    Ok(ceiling.subtract(&unit)?)
}

/// `sum_(m < n) x^m/m! + x^n (n + 1)/(n! n)`, at least `e^x` on `[0, 1]`.
fn taylor_upper(
    x: &CertificateRational,
    order: u32,
) -> Result<CertificateRational, CertificateRefusal> {
    let mut power = CertificateRational::integer(1);
    let mut factorial = 1_u128;
    for m in 1..=order {
        power = power.multiply(x)?;
        factorial = capacity(factorial.checked_mul(u128::from(m)))?;
    }
    let tail = CertificateRational::new(
        i128::from(order) + 1,
        capacity(factorial.checked_mul(u128::from(order)))?,
    )?;
    Ok(x.taylor_lower(order)?.add(&power.multiply(&tail)?)?)
}

impl Kernel {
    /// `ceil_128(1/T_n(2 pi_lo r f)) >= e^(-r d)` for `d >= 2 pi f >= 0`.
    fn damping(
        &self,
        radius: &CertificateRational,
        f: &CertificateRational,
    ) -> Result<CertificateRational, CertificateRefusal> {
        let x = self
            .pi_lower
            .add(&self.pi_lower)?
            .multiply(radius)?
            .multiply(f)?;
        let t = floor(&x, SQRT_BITS)?.taylor_lower(self.order)?;
        capacity(t.reciprocal())?.dyadic_ceiling(EXP_BITS)
    }

    /// `1/ceil_128(T_up(x)) <= e^(-r d)` for `d <= 2 pi f` and `x` the
    /// multiple of `2^-64` at or above `2 pi_hi r f`; zero when `x > 1`.
    fn damping_lower(
        &self,
        radius: &CertificateRational,
        f: &CertificateRational,
    ) -> Result<CertificateRational, CertificateRefusal> {
        // Rounding `x` up only lowers the bound and keeps `T_up` narrow.
        let x = self
            .pi_upper
            .add(&self.pi_upper)?
            .multiply(radius)?
            .multiply(f)?
            .dyadic_ceiling(SQRT_BITS)?;
        if x.compare(&CertificateRational::integer(1))? == Ordering::Greater {
            return Ok(CertificateRational::zero());
        }
        let t = taylor_upper(&x, self.order)?.dyadic_ceiling(EXP_BITS)?;
        capacity(t.reciprocal())
    }

    /// `sin^2 (sum e)^2`, divided by four for the real average.
    fn squared(
        &self,
        sine: &CertificateRational,
        sum: CertificateRational,
    ) -> Result<CertificateRational, CertificateRefusal> {
        let value = sine.multiply(&sum.square()?)?;
        if self.real {
            Ok(value.half()?.half()?)
        } else {
            Ok(value)
        }
    }

    /// `sin^2` and the defect brackets `[f, F]` of `(p, q)` (and `(p, -q)`
    /// for the real kernel); no bracket when `sin^2 = 0`.
    fn pair(
        &self,
        p: &Point,
        q: &Point,
    ) -> Result<(CertificateRational, Channels), CertificateRefusal> {
        let c = norm(cross(p.w, q.w)?)?;
        let denominator = capacity(
            norm(p.w)?
                .unsigned_abs()
                .checked_mul(norm(q.w)?.unsigned_abs()),
        )?;
        let sine = CertificateRational::new(c, denominator)?;
        let mut channels = Vec::new();
        if !sine.is_zero() {
            let signs: &[i128] = if self.real { &[1, -1] } else { &[1] };
            for &sign in signs {
                let [low, high] = length(&self.scale, combine(p.w, q.w, sign)?)?;
                channels.push([
                    clamped(p.length[0].add(&q.length[0])?.subtract(&high)?),
                    p.length[1].add(&q.length[1])?.subtract(&low)?,
                ]);
            }
        }
        Ok((sine, channels))
    }

    /// `f(t_j) = max(0, a + b - S(a^2 + b^2 + 2 a b t_j))`, `t_j = (2 j - m)/m`.
    fn grid(&self, j: u32) -> Result<CertificateRational, CertificateRefusal> {
        let cosine = CertificateRational::new(
            i128::from(2 * i64::from(j) - i64::from(self.m)),
            u128::from(self.m),
        )?;
        let root = self.base.add(&self.cross.multiply(&cosine)?)?;
        Ok(clamped(
            self.reach.subtract(&root.sqrt_upper_dyadic(SQRT_BITS)?)?,
        ))
    }

    /// `1 - min t^2` on interval `i`, or one if it holds zero.
    fn interval_sine(&self, i: u32) -> Result<CertificateRational, CertificateRefusal> {
        let (m, i) = (i64::from(self.m), i64::from(i));
        let (left, right) = (2 * i - m, 2 * i + 2 - m);
        if left <= 0 && right >= 0 {
            return Ok(CertificateRational::integer(1));
        }
        let k = i128::from(left.abs().min(right.abs()));
        let square = i128::from(m) * i128::from(m);
        CertificateRational::new(square - k * k, square.unsigned_abs())
    }

    /// One pass over `E x E` in lexicographic `(p, q)` order, then the tail,
    /// holding only the running maxima and a bounded memo.
    fn enclose(&self, radius: &CertificateRational) -> Result<KernelEnclosure, CertificateRefusal> {
        let mut memo = Memo::default();
        let mut best: Option<(CertificateRational, usize, usize)> = None;
        for (i, p) in self.points.iter().enumerate() {
            for (j, q) in self.points.iter().enumerate() {
                let (sine, channels) = self.pair(p, q)?;
                let mut sum = CertificateRational::zero();
                for [lower, _] in &channels {
                    sum = sum.add(&memo.damping(self, radius, lower)?)?;
                }
                let upper = self.squared(&sine, sum)?;
                if upper.compare(&self.limit)? == Ordering::Greater {
                    return Err(CertificateRefusal::KernelPairExceeded { p: p.l, q: q.l });
                }
                // Ties keep the least pair.
                if exceeds(&upper, best.as_ref().map(|(b, ..)| b))? {
                    best = Some((upper, i, j));
                }
            }
        }
        let (finite_upper, i, j) = capacity(best)?;
        let (p, q) = (&self.points[i], &self.points[j]);
        let (sine, channels) = self.pair(p, q)?;
        let mut sum = CertificateRational::zero();
        for [_, upper] in &channels {
            sum = sum.add(&self.damping_lower(radius, upper)?)?;
        }
        let finite_lower = self.squared(&sine, sum)?;
        let mut tail: Option<(CertificateRational, u32)> = None;
        for interval in 0..self.m {
            let mut sum = self.damping(radius, &self.grid(interval + 1)?)?;
            if self.real {
                sum = sum.add(&self.damping(radius, &self.grid(self.m - interval)?)?)?;
            }
            let upper = self.squared(&self.interval_sine(interval)?, sum)?;
            if upper.compare(&self.limit)? == Ordering::Greater {
                return Err(CertificateRefusal::KernelTailExceeded { interval });
            }
            if exceeds(&upper, tail.as_ref().map(|(b, _)| b))? {
                tail = Some((upper, interval));
            }
        }
        let (tail_upper, tail_interval) = capacity(tail)?;
        Ok(KernelEnclosure {
            radius: radius.clone(),
            maximizer: [p.l, q.l],
            finite_lower,
            finite_upper,
            tail_interval,
            tail_upper,
        })
    }
}

/// `target` is `C`; the kernel is the problem's field class. Refusals in
/// order: a lattice of another problem (`ProblemMismatch`), operand widths
/// of `rho`, `C`, `pi_hi` and `rho_lo`, `rho` not positive, `C` outside
/// `(0, 1]` (`ConvectionTarget`), `rho_lo` outside `(0, rho)`
/// (`RadiusBuffer`), `pi_hi < 355/113` (`PiUpperBound`), `m` outside
/// `1..=CONVECTION_TAIL_INTERVALS` (`ConvectionTailIntervals`), a box work
/// `(prod_a (2 box_a + 1))^2` above `CONVECTION_WORK` (`ConvectionWork`),
/// the refusals of [`check_lattice_gap`] on the same box, then at `rho` and
/// then at `rho_lo` the first failing pair in lexicographic `(p, q)` order
/// (`KernelPairExceeded`) and the first failing tail interval
/// (`KernelTailExceeded`).
pub fn check_convection_kernel(
    problem: &TerminalProblem3,
    lattice: &SupportLattice,
    rho: CertificateRational,
    target: CertificateRational,
    operands: ConvectionKernelOperands,
) -> Result<ConvectionKernelCertificate, CertificateRefusal> {
    let ConvectionKernelOperands {
        window,
        taylor_order,
        pi_lower,
        pi_upper,
        tail_intervals,
        radius_lower,
    } = operands;
    if lattice.problem() != problem.id() {
        return Err(CertificateRefusal::ProblemMismatch);
    }
    for value in [&rho, &target, &pi_upper, &radius_lower] {
        admitted(value)?;
    }
    if !positive(&rho) {
        return Err(CertificateRefusal::NonPositiveAnalyticRadius);
    }
    let one = CertificateRational::integer(1);
    if !positive(&target) || target.compare(&one)? == Ordering::Greater {
        return Err(CertificateRefusal::ConvectionTarget);
    }
    if !positive(&radius_lower) || radius_lower.compare(&rho)? != Ordering::Less {
        return Err(CertificateRefusal::RadiusBuffer);
    }
    if pi_upper.compare(&pinned(PI_UPPER))? == Ordering::Less {
        return Err(CertificateRefusal::PiUpperBound);
    }
    if tail_intervals == 0 || tail_intervals > CONVECTION_TAIL_INTERVALS {
        return Err(CertificateRefusal::ConvectionTailIntervals);
    }
    let cells = window
        .iter()
        .fold(1_u64, |w, &b| w.saturating_mul(2 * u64::from(b) + 1));
    if cells.saturating_mul(cells) > CONVECTION_WORK {
        return Err(CertificateRefusal::ConvectionWork);
    }
    let lattice_gap = check_lattice_gap(
        problem,
        lattice,
        rho.clone(),
        window,
        taylor_order,
        pi_lower.clone(),
    )?;
    let field_class = problem.field_class();
    let scale = Scale::new(problem)?;
    let points = box_points(lattice, window)?
        .into_iter()
        .map(|l| {
            let w = scale.apply(l)?;
            Ok(Point {
                l,
                w,
                length: length(&scale, w)?,
            })
        })
        .collect::<Result<Vec<_>, CertificateRefusal>>()?;
    let mut edge: Option<CertificateRational> = None;
    for e in edges(problem, window)? {
        let lower = match &edge {
            None => true,
            Some(b) => e.compare(b)? == Ordering::Less,
        };
        if lower {
            edge = Some(e);
        }
    }
    let b = capacity(edge)?;
    let a = lattice_gap.gap().sqrt_lower_dyadic(SQRT_BITS)?;
    let ab = a.multiply(&b)?;
    let kernel = Kernel {
        scale,
        reach: a.add(&b)?,
        base: a.square()?.add(&b.square()?)?,
        cross: ab.add(&ab)?,
        m: tail_intervals,
        real: field_class == FieldClass::Real,
        order: taylor_order,
        pi_lower,
        pi_upper: pi_upper.clone(),
        limit: target.square()?,
        points,
    };
    let at_radius = kernel.enclose(&rho)?;
    let at_buffer = kernel.enclose(&radius_lower)?;
    let lattice_points = kernel.points.len();
    Ok(ConvectionKernelCertificate {
        lattice_gap,
        field_class,
        target,
        pi_upper,
        tail_intervals,
        lattice_points,
        pairs: lattice_points * lattice_points,
        at_radius,
        at_buffer,
    })
}

impl KernelEnclosure {
    /// The radius, in m.
    pub fn radius(&self) -> &CertificateRational {
        &self.radius
    }
    /// The least `[p, q]` attaining [`Self::finite_upper`].
    pub fn maximizer(&self) -> [[i64; 3]; 2] {
        self.maximizer
    }
    /// A lower bound of `chi^2` at the maximizer, hence of `sup chi^2` on `E x E`.
    pub fn finite_lower(&self) -> &CertificateRational {
        &self.finite_lower
    }
    /// The largest squared upper over `E x E`, at least `sup chi^2` there.
    pub fn finite_upper(&self) -> &CertificateRational {
        &self.finite_upper
    }
    /// The least tail interval attaining [`Self::tail_upper`].
    pub fn tail_interval(&self) -> u32 {
        self.tail_interval
    }
    /// The largest squared tail upper, at least `chi^2` off `E x E`.
    pub fn tail_upper(&self) -> &CertificateRational {
        &self.tail_upper
    }
}

impl ConvectionKernelCertificate {
    /// The embedded gap certificate, checked on the box `E` at `rho`.
    pub fn lattice_gap(&self) -> &LatticeGapCertificate {
        &self.lattice_gap
    }
    pub fn support(&self) -> &SupportId {
        self.lattice_gap.support()
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        self.lattice_gap.analytic_radius()
    }
    /// `rho_lo`, in m.
    pub fn radius_lower(&self) -> &CertificateRational {
        &self.at_buffer.radius
    }
    /// The class whose kernel was checked: `chi_C` or `chi_R`.
    pub fn field_class(&self) -> FieldClass {
        self.field_class
    }
    /// `C`.
    pub fn target(&self) -> &CertificateRational {
        &self.target
    }
    /// `pi_hi`.
    pub fn pi_upper(&self) -> &CertificateRational {
        &self.pi_upper
    }
    /// `m`.
    pub fn tail_intervals(&self) -> u32 {
        self.tail_intervals
    }
    /// Nonzero lattice points in `E`.
    pub fn lattice_points(&self) -> usize {
        self.lattice_points
    }
    /// Checked ordered pairs, `lattice_points^2`.
    pub fn pairs(&self) -> usize {
        self.pairs
    }
    /// The bounds at `rho`.
    pub fn at_radius(&self) -> &KernelEnclosure {
        &self.at_radius
    }
    /// The bounds at `rho_lo`.
    pub fn at_buffer(&self) -> &KernelEnclosure {
        &self.at_buffer
    }
    /// `Conditional`: the kernel-to-norm lemma, lattice invariance and the
    /// auxiliary-radius comparison are premises.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

#[cfg(test)]
mod tests;

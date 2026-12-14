//! The extractable integer core of the static terminal row.
//!
//! This is the future Charon/Aeneas root of the row supplier; it is not
//! extracted yet. It uses only fixed-width words (`i64` endpoints, `i128`
//! intermediates), flat `Vec`s and fixed arrays indexed by `usize`, `while`
//! loops whose bounds are fixed before they start and `Result` refusals; no
//! floats, closures, iterator adaptors, hash maps, recursion or
//! `unsigned_abs`, and every negation is bound to a local. Every word bound
//! is decided once, in [`shape`] and [`check`], so the arithmetic inside the loops is exact
//! up to its stated directed roundings; one runtime magnitude check per mode
//! guards the projection.
//!
//! Fixed point. Every value `x` is an integer interval `[lo, hi]` in units of
//! `2^-48` with `lo <= x 2^48 <= hi`. Products of two such values are exact
//! in `2^-96` and are rounded once, the lower end toward minus infinity
//! (`>>` on `i128` is the floor of division by a power of two) and the upper
//! toward plus infinity. Products with integers and sums are exact.
//!
//! Row. For a lattice mode `l != 0` of the box `|l_a| <= N_a`, with
//! `g = ell'_l = (c_a l_a)_a` so that `kappa_l = (2 pi/P) g`, the kernel
//! encloses
//!
//! ```text
//! X_l = i V S_l u_l + 2 sum_s S_(l+s) (g_(l+s) . v~_s) g_(l+s) / |g_(l+s)|^2   (pressure only for i = a)
//! u_l = g_a e_i + g_i e_a,   V = nu 2 pi/P,   S_l = S(l_b, h_b) S(l_c, h_c)
//! ```
//!
//! with `v~_s = e^(2 pi i tau(l_s)) v_s` over the signed support `s`. The
//! patch row of Lean `Observation.row` is `s area e^(2 pi i tau(l)) X_l`, and
//! `|s e^(2 pi i tau(l))| = 1`, so `||Pi_l row_l|| = area ||Pi_l X_l||`; the
//! area enters outside. `Pi_l x = x - (g . x) g/|g|^2` acts on real and
//! imaginary parts. The weight is `w_l >= e^(-rho |kappa_l|)` from
//! `e^(-x) <= 1/T_n(x)`, `T_n(x) = sum_(k <= n) x^k/k! <= e^x` for `x >= 0`,
//! at a lower `x_lo = 2 (rho pi)_lo |g|_lo/P` with `|g|_lo` the floor of
//! `|g| 2^32`. The result is an upper of `max_l ||Pi_l X_l|| w_l` over the
//! box's lattice modes, `Lambda = {l : |det K| divides adj(K) l}`.
//!
//! Word bounds, with the caps of [`check`]: `|g_a| <= 2^20` over the box
//! widened by the support, so `|g|^2 < 2^42`; `|g . v~| < 3 2^76` and, times
//! `|S| <= 2^48`, below `2^126`; a pressure coefficient below `2^78`, a term
//! below `2^99` and at most `2^12` of them below `2^111`; the viscous term
//! below `2^77`. After the check `|X| <= 2^59`, `|g . X| < 2^81`, and
//! `t = (g . X)/|g|^2` rounded outward has `|t g_a| <= sqrt(3) 2^59 + 2^20`,
//! so `|Pi X| < 2^60.5` and the six squares sum below `2^124`. The weight
//! takes `|g|^2 2^64 < 2^106`, a root below `2^53` and `x_lo <= 8`; each
//! term is below `e^8 2^48 < 2^60` and `x_lo` times a term over `2^48`,
//! `k` times the next, below `x e^x 2^48 < 2^63`, so it divides in `u64`.
//! The optional heat collection consumes the same row and projection
//! bounds. It stays outside the static extraction interface.

use super::super::super::CertificateRefusal;
use super::ROW_WORK;
use super::mixed::Collector;

/// Fractional bits of every fixed-point value.
pub(super) const FRACTION: u32 = 48;
/// `2^48`, the fixed-point one.
pub(super) const ONE: i128 = 1 << FRACTION;
/// Order `n` of the weight bound `e^(-x) <= 1/T_n(x)`; `n = 3` is the
/// intake's cubic, which overshoots the X patch normal sup by `2.6e-6` and
/// its tangential sup by about 2 %.
pub(super) const WEIGHT_ORDER: i128 = 24;
/// The weight's argument is clamped at 8, which keeps it a lower bound;
/// `e^(-8) < 3.4e-4` is far below any row sup of interest.
const WEIGHT_REACH: i128 = 8 * ONE;
/// Largest admitted box half-width.
pub(super) const ROW_BOX: i64 = 1 << 12;
/// Largest admitted `|g_a| = |c_a p_a|` over the box widened by the support.
const FREQUENCY: i128 = 1 << 20;
/// Largest admitted `|v~|` endpoint, viscous scale and `rho pi`: `2^8`.
pub(super) const VALUE: i128 = 1 << 56;
/// Largest admitted `P`, `|det K|` and adjugate entry.
const LATTICE: i64 = 1 << 40;
/// Largest admitted signed support.
pub(super) const ROW_SUPPORT: usize = 1 << 12;
/// Largest admitted table of sinc products.
const TABLE: i64 = 1 << 20;
/// Largest admitted row endpoint before projection: `2^11` in value.
const ACCUMULATED: i128 = 1 << 59;

/// The integer data of one row family: everything the enclosure layer
/// rounds outward, nothing it still owes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Frame {
    /// `c` with `g_l = (c_a l_a)_a` and `kappa_l = (2 pi/P) g_l`.
    pub scale: [i64; 3],
    /// `P`.
    pub period: i64,
    /// The box half-widths `N`.
    pub half: [i64; 3],
    /// `adj(K)` and `|det K|`: `l in Lambda` iff `|det K|` divides `adj(K) l`.
    pub adjugate: [[i64; 3]; 3],
    pub determinant: i64,
    /// The patch axis `a` and the traction component `i`.
    pub axis: usize,
    pub component: usize,
    /// The signed support frequencies `l_s`.
    pub support: Vec<[i64; 3]>,
    /// `v~_s`, per component `[re_lo, re_hi, im_lo, im_hi]`.
    pub values: Vec<[[i64; 4]; 3]>,
    /// `S(n, h_t)` at index `n + E_t` for `|n| <= E_t`, tangents `b`, `c`.
    pub sinc: [Vec<[i64; 2]>; 2],
    /// `E_b`, `E_c`.
    pub extent: [i64; 2],
    /// `V = nu 2 pi/P`.
    pub viscous: [i64; 2],
    /// A lower bound of `rho pi`.
    pub decay: i64,
}

/// The box enumeration's result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Sup {
    /// Upper of `max_l ||Pi_l X_l|| e^(-rho |kappa_l|)`, in units of `2^-48`.
    pub upper: i128,
    /// The first lattice mode in scan order that attains `upper`.
    pub peak: [i64; 3],
    /// Lattice modes enumerated, `l = 0` excluded.
    pub modes: u64,
}

/// Optional normal-row heat operands, normalized by patch area and in units
/// of `2^-48`.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct HeatRows {
    /// Maxima of the analytic row bound and the bound times an upper of `q`.
    /// `q >= 4*i` in bin `i`. The last bin includes all larger radii.
    pub bins: Vec<[i128; 2]>,
    /// Unweighted projected norm uppers on both signs of the positive
    /// residual catalogue, stored at one representative.
    pub defects: DefectRows,
}

pub(super) type DefectRows = Vec<([i64; 3], DefectRow)>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct DefectRow {
    pub upper: i128,
    bin: u8,
    signs: u8,
}

impl std::fmt::Debug for HeatRows {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let bins = self.bins.iter().filter(|pair| pair[0] != 0).count();
        f.debug_struct("HeatRows")
            .field("bins", &bins)
            .field("defects", &self.defects.len())
            .finish()
    }
}

impl DefectRow {
    pub(super) const EMPTY: Self = Self {
        upper: 0,
        bin: (HeatRows::COUNT - 1) as u8,
        signs: 0,
    };

    pub(super) fn bin(self) -> usize {
        usize::from(self.bin)
    }
}

impl HeatRows {
    pub(super) const WIDTH: i128 = 4;
    pub(super) const COUNT: usize = 64;

    fn include(
        &mut self,
        frame: &Frame,
        pi: [i128; 2],
        l: [i64; 3],
        norm: i128,
        lower: i128,
        raw: i128,
    ) -> i128 {
        let bound = ceil_shift(raw * weight_from_root(lower, frame.period, frame.decay));
        // The upper Q32 root is below 2^53. With period >= 1 and
        // 2*pi < 8, qhi in Q32 is below 2^56 and bound * qhi below 2^118.
        let upper = lower + i128::from(lower * lower < norm << 64);
        let period = i128::from(frame.period);
        let bin = 2 * pi[0] * lower / ((period << 32) * Self::WIDTH * ONE);
        let bin = least(bin, Self::COUNT as i128 - 1) as usize;
        let qhi = ceil_div(2 * pi[1] * upper, period << FRACTION);
        self.bins[bin][0] = greatest(self.bins[bin][0], bound);
        self.bins[bin][1] = greatest(self.bins[bin][1], ceil_div(bound * qhi, 1 << 32));
        let key = signed_key(l);
        if let Ok(index) = self.defects.binary_search_by_key(&key, |entry| entry.0) {
            let (_, row) = &mut self.defects[index];
            row.upper = greatest(row.upper, raw);
            row.bin = row.bin.min(bin as u8);
            row.signs |= if l == key { 1 } else { 2 };
        }
        bound
    }
}

/// Pair the two physical signs for lookup, independently of raw catalogue order.
pub(super) fn signed_key(l: [i64; 3]) -> [i64; 3] {
    if l < [0; 3] { l.map(|x| -x) } else { l }
}

fn least(x: i128, y: i128) -> i128 {
    if x < y { x } else { y }
}

fn greatest(x: i128, y: i128) -> i128 {
    if x > y { x } else { y }
}

fn absolute(x: i128) -> i128 {
    let negated = -x;
    if x < 0 { negated } else { x }
}

/// `ceil(x 2^-48)`.
fn ceil_shift(x: i128) -> i128 {
    let negated = -x;
    let floor = negated >> FRACTION;
    -floor
}

/// `floor(x/d)` for `d > 0`.
pub(super) fn floor_div(x: i128, d: i128) -> i128 {
    let quotient = x / d;
    if x % d < 0 { quotient - 1 } else { quotient }
}

/// `ceil(x/d)` for `d > 0`.
pub(super) fn ceil_div(x: i128, d: i128) -> i128 {
    let quotient = x / d;
    if x % d > 0 { quotient + 1 } else { quotient }
}

/// The exact hull of the four endpoint products; the caller bounds them
/// below `2^127`.
pub(super) fn product(x: [i128; 2], y: [i128; 2]) -> [i128; 2] {
    let a = x[0] * y[0];
    let b = x[0] * y[1];
    let c = x[1] * y[0];
    let d = x[1] * y[1];
    [
        least(least(a, b), least(c, d)),
        greatest(greatest(a, b), greatest(c, d)),
    ]
}

/// `x 2^-48`, rounded outward: a product of two fixed-point values back to
/// fixed point.
pub(super) fn rounded(x: [i128; 2]) -> [i128; 2] {
    [x[0] >> FRACTION, ceil_shift(x[1])]
}

/// `x y` for an integer `y`, exact.
pub(super) fn scaled(x: [i128; 2], y: i128) -> [i128; 2] {
    let lower = x[0] * y;
    let upper = x[1] * y;
    if y < 0 {
        [upper, lower]
    } else {
        [lower, upper]
    }
}

/// `x/d` for `d > 0`, rounded outward.
pub(super) fn divided(x: [i128; 2], d: i128) -> [i128; 2] {
    [floor_div(x[0], d), ceil_div(x[1], d)]
}

fn add(x: [i128; 2], y: [i128; 2]) -> [i128; 2] {
    [x[0] + y[0], x[1] + y[1]]
}

fn subtract(x: [i128; 2], y: [i128; 2]) -> [i128; 2] {
    [x[0] - y[1], x[1] - y[0]]
}

/// `max(|lo|, |hi|)`, an upper bound of `|x|` on the interval.
fn magnitude(x: [i128; 2]) -> i128 {
    greatest(absolute(x[0]), absolute(x[1]))
}

/// `floor(sqrt(x))` for `0 <= x < 2^126`, digit by digit over 63 base-4
/// places.
pub(super) fn root_floor(x: i128) -> i128 {
    let mut remainder = x;
    let mut root = 0_i128;
    let mut place = 1_i128 << 124;
    let mut step = 0;
    while step < 63 {
        if remainder >= root + place {
            remainder -= root + place;
            root = (root >> 1) + place;
        } else {
            root >>= 1;
        }
        place >>= 2;
        step += 1;
    }
    root
}

/// `ceil(sqrt(x))` for `0 <= x < 2^126`.
pub(super) fn root_ceil(x: i128) -> i128 {
    let root = root_floor(x);
    if root * root < x { root + 1 } else { root }
}

/// An upper of `e^(-rho |kappa|)` for `|kappa| = (2 pi/P) sqrt(norm)`, in
/// units of `2^-48`: `ceil(2^96/T_n(x_lo))` with every term of `T_n`
/// rounded down at the lower `x_lo`.
pub(super) fn weight(norm: i128, period: i64, decay: i64) -> i128 {
    let root = root_floor(norm << 64);
    weight_from_root(root, period, decay)
}

pub(super) fn weight_from_root(root: i128, period: i64, decay: i64) -> i128 {
    let scale = i128::from(period) << 32;
    let reach = floor_div(2 * i128::from(decay) * root, scale);
    decay_fixed(reach)
}

/// Q48 upper of `exp(-x)` at a nonnegative Q48 lower of `x`.
fn decay_fixed(x: i128) -> i128 {
    let x = least(x, WEIGHT_REACH);
    let mut term = ONE;
    let mut sum = ONE;
    let mut k = 1;
    while k <= WEIGHT_ORDER {
        // Nonnegative: `floor(floor(t x/2^48)/k) = floor(t x/(2^48 k))`.
        let scaled = (term * x) >> FRACTION;
        term = i128::from(scaled as u64 / k as u64);
        sum += term;
        k += 1;
    }
    ceil_div(ONE * ONE, sum)
}

/// Box-bin heat decay at the Q48 lower bound `0 <= a <= 2*ONE` of `nu*lag`.
/// The product with `q^2 < 2^16` fits in 66 bits. Four powers reuse the
/// existing Taylor word bounds at `x/4`, with a cap on `x` of 32.
pub(super) fn bin_decay(a: i128, bin: usize) -> i128 {
    let q = bin as i128 * HeatRows::WIDTH;
    let x_quarter = a * q * q / 4;
    let upper = decay_fixed(x_quarter);
    let square = ceil_shift(upper * upper);
    ceil_shift(square * square)
}

/// `S(l_b, h_b) S(l_c, h_c)` for every pair of the widened box, rounded
/// outward, indexed `(n_b + E_b)(2 E_c + 1) + n_c + E_c`.
pub(super) fn sinc_products(frame: &Frame) -> Vec<[i128; 2]> {
    let first = &frame.sinc[0];
    let second = &frame.sinc[1];
    let mut out = Vec::with_capacity(first.len() * second.len());
    let mut i = 0;
    while i < first.len() {
        let x = [i128::from(first[i][0]), i128::from(first[i][1])];
        let mut j = 0;
        while j < second.len() {
            let y = [i128::from(second[j][0]), i128::from(second[j][1])];
            out.push(rounded(product(x, y)));
            j += 1;
        }
        i += 1;
    }
    out
}

fn sinc_at(frame: &Frame, products: &[[i128; 2]], b: i64, c: i64) -> [i128; 2] {
    let width = 2 * frame.extent[1] + 1;
    let index = (b + frame.extent[0]) * width + c + frame.extent[1];
    products[index as usize]
}

/// Whether `|det K|` divides every component of `adj(K) l`.
pub(super) fn on_lattice(frame: &Frame, l: [i64; 3]) -> bool {
    let d = i128::from(frame.determinant);
    let mut row = 0;
    while row < 3 {
        let mut sum = 0_i128;
        let mut a = 0;
        while a < 3 {
            sum += i128::from(frame.adjugate[row][a]) * i128::from(l[a]);
            a += 1;
        }
        if sum % d != 0 {
            return false;
        }
        row += 1;
    }
    true
}

pub(super) fn frequency(frame: &Frame, l: [i64; 3]) -> [i128; 3] {
    [
        i128::from(frame.scale[0]) * i128::from(l[0]),
        i128::from(frame.scale[1]) * i128::from(l[1]),
        i128::from(frame.scale[2]) * i128::from(l[2]),
    ]
}

pub(super) fn squared(g: [i128; 3]) -> i128 {
    g[0] * g[0] + g[1] * g[1] + g[2] * g[2]
}

/// The enclosed `X_l` of the module docs, per component
/// `[re_lo, re_hi, im_lo, im_hi]`.
pub(super) fn row(frame: &Frame, products: &[[i128; 2]], l: [i64; 3]) -> [[i128; 4]; 3] {
    let a = frame.axis;
    let b = (a + 1) % 3;
    let c = (a + 2) % 3;
    let i = frame.component;
    let g = frequency(frame, l);
    let x = viscous_seed(a, i, g, frame.viscous, sinc_at(frame, products, l[b], l[c]));
    if i != a {
        return x;
    }
    pressure_fold(x, frame, products, l, b, c)
}

/// Construct the viscous Q48 row for the checked axes and widened wave.
fn viscous_seed(
    a: usize,
    i: usize,
    g: [i128; 3],
    viscous: [i64; 2],
    sinc: [i128; 2],
) -> [[i128; 4]; 3] {
    let scale = rounded(product(
        [i128::from(viscous[0]), i128::from(viscous[1])],
        sinc,
    ));
    let ga = g[a];
    let gi = g[i];
    [
        viscous_component(scale, 0, i, a, ga, gi),
        viscous_component(scale, 1, i, a, ga, gi),
        viscous_component(scale, 2, i, a, ga, gi),
    ]
}

fn viscous_component(
    scale: [i128; 2],
    k: usize,
    i: usize,
    a: usize,
    ga: i128,
    gi: i128,
) -> [i128; 4] {
    let first = if k == i { ga } else { 0 };
    let second = if k == a { gi } else { 0 };
    let imaginary = scaled(scale, first + second);
    [0, 0, imaginary[0], imaginary[1]]
}

/// Accumulate the signed normal pressure entries in admitted support order.
fn pressure_fold(
    mut x: [[i128; 4]; 3],
    frame: &Frame,
    products: &[[i128; 2]],
    l: [i64; 3],
    b: usize,
    c: usize,
) -> [[i128; 4]; 3] {
    let mut s = 0;
    while s < frame.support.len() {
        let m = frame.support[s];
        let p = [l[0] + m[0], l[1] + m[1], l[2] + m[2]];
        let sinc = sinc_at(frame, products, p[b], p[c]);
        x = pressure_step(x, frame.values[s], sinc, frequency(frame, p));
        s += 1;
    }
    x
}

/// Add one normalized signed pressure shift to the Q48 row enclosure.
/// The checked frame supplies the widened frequency and endpoint caps.
fn pressure_step(
    x: [[i128; 4]; 3],
    v: [[i64; 4]; 3],
    sinc: [i128; 2],
    gp: [i128; 3],
) -> [[i128; 4]; 3] {
    let [ga, gb, gc] = gp;
    // Positive frame scales make a zero physical wave equivalent to p = 0.
    let zero_wave = (ga == 0) & (gb == 0) & (gc == 0);
    let zero_sinc = (sinc[0] == 0) & (sinc[1] == 0);
    if zero_wave | zero_sinc {
        return x;
    }
    let divisor = squared(gp) * ONE;
    let [a, b, c] = v;
    let re = pressure_part(
        [
            [i128::from(a[0]), i128::from(a[1])],
            [i128::from(b[0]), i128::from(b[1])],
            [i128::from(c[0]), i128::from(c[1])],
        ],
        gp,
        sinc,
        divisor,
    );
    let im = pressure_part(
        [
            [i128::from(a[2]), i128::from(a[3])],
            [i128::from(b[2]), i128::from(b[3])],
            [i128::from(c[2]), i128::from(c[3])],
        ],
        gp,
        sinc,
        divisor,
    );
    let [u, v, w] = x;
    [
        accumulate_pressure(u, re, im, ga),
        accumulate_pressure(v, re, im, gb),
        accumulate_pressure(w, re, im, gc),
    ]
}

fn pressure_part(x: [[i128; 2]; 3], g: [i128; 3], sinc: [i128; 2], divisor: i128) -> [i128; 2] {
    let [a, b, c] = x;
    let [ga, gb, gc] = g;
    let dot = add(add(scaled(a, ga), scaled(b, gb)), scaled(c, gc));
    divided(product(sinc, dot), divisor)
}

fn accumulate_pressure(x: [i128; 4], re: [i128; 2], im: [i128; 2], g: i128) -> [i128; 4] {
    let factor = 2 * g;
    let real = add([x[0], x[1]], scaled(re, factor));
    let imaginary = add([x[2], x[3]], scaled(im, factor));
    [real[0], real[1], imaginary[0], imaginary[1]]
}

/// An upper of `||Pi_l X_l||`, in units of `2^-48`. Refuses an endpoint
/// above `2^59` before projection (`Capacity`).
pub(super) fn projected_norm(
    frame: &Frame,
    products: &[[i128; 2]],
    l: [i64; 3],
) -> Result<i128, CertificateRefusal> {
    let x = row(frame, products, l);
    project_checked_row(x, frame, l)
}

fn project_checked_row(
    x: [[i128; 4]; 3],
    frame: &Frame,
    l: [i64; 3],
) -> Result<i128, CertificateRefusal> {
    let mut j = 0;
    while j < 12 {
        if absolute(x[j / 4][j % 4]) > ACCUMULATED {
            return Err(CertificateRefusal::Capacity);
        }
        j += 1;
    }
    Ok(root_ceil(projected_square(x, frequency(frame, l))))
}

/// Squared Leray projection bound for a checked Q48 row and nonzero mode.
/// Endpoints have magnitude at most ACCUMULATED and frequency components
/// at most FREQUENCY. The surrounding check supplies these ranges.
fn projected_square(x: [[i128; 4]; 3], g: [i128; 3]) -> i128 {
    let norm = squared(g);
    let [a, b, c] = x;
    let real = [[a[0], a[1]], [b[0], b[1]], [c[0], c[1]]];
    let imaginary = [[a[2], a[3]], [b[2], b[3]], [c[2], c[3]]];
    projected_part_square(real, g, norm) + projected_part_square(imaginary, g, norm)
}

fn projected_part_square(x: [[i128; 2]; 3], g: [i128; 3], norm: i128) -> i128 {
    let [a, b, c] = x;
    let [ga, gb, gc] = g;
    let dot = add(add(scaled(a, ga), scaled(b, gb)), scaled(c, gc));
    let t = divided(dot, norm);
    let ma = magnitude(subtract(a, scaled(t, ga)));
    let mb = magnitude(subtract(b, scaled(t, gb)));
    let mc = magnitude(subtract(c, scaled(t, gc)));
    ma * ma + mb * mb + mc * mc
}

/// An upper of `||Pi_l X_l|| e^(-rho |kappa_l|)` at one lattice mode
/// `l != 0`, in units of `2^-48`.
pub(super) fn mode_bound(
    frame: &Frame,
    products: &[[i128; 2]],
    l: [i64; 3],
) -> Result<i128, CertificateRefusal> {
    let norm = projected_norm(frame, products, l)?;
    let w = weight(squared(frequency(frame, l)), frame.period, frame.decay);
    Ok(ceil_shift(norm * w))
}

fn interval(x: [i64; 2], limit: i128) -> bool {
    let lo = i128::from(x[0]);
    let hi = i128::from(x[1]);
    let bound = -limit;
    lo <= hi && bound <= lo && hi <= limit
}

fn shape_base_reach(half: [i64; 3], scale: [i64; 3]) -> Result<[i64; 3], CertificateRefusal> {
    let capacity = Err(CertificateRefusal::Capacity);
    let mut reach = [0_i64; 3];
    let mut a = 0;
    while a < 3 {
        if half[a] < 0 || half[a] > ROW_BOX || scale[a] < 1 {
            return capacity;
        }
        reach[a] = half[a];
        a += 1;
    }
    Ok(reach)
}

fn shape_support_row(
    half: [i64; 3],
    reach: &mut [i64; 3],
    frequency: &[i64; 3],
    limit: i64,
    bound: i64,
) -> Result<(), CertificateRefusal> {
    let capacity = Err(CertificateRefusal::Capacity);
    let mut a = 0;
    while a < 3 {
        let x = frequency[a];
        if x < bound || x > limit {
            return capacity;
        }
        let negated = -x;
        let size = if x < 0 { negated } else { x };
        if half[a] + size > reach[a] {
            reach[a] = half[a] + size;
        }
        a += 1;
    }
    Ok(())
}

fn shape_support_reach(
    half: [i64; 3],
    mut reach: [i64; 3],
    support: &[[i64; 3]],
    n: usize,
) -> Result<[i64; 3], CertificateRefusal> {
    let limit = FREQUENCY as i64;
    let bound = -limit;
    let mut s = 0;
    while s < n {
        shape_support_row(half, &mut reach, &support[s], limit, bound)?;
        s += 1;
    }
    Ok(reach)
}

fn shape_frequency_check(scale: [i64; 3], reach: [i64; 3]) -> Result<(), CertificateRefusal> {
    let capacity = Err(CertificateRefusal::Capacity);
    let mut a = 0;
    while a < 3 {
        if i128::from(scale[a]) * i128::from(reach[a]) > FREQUENCY {
            return capacity;
        }
        a += 1;
    }
    Ok(())
}

/// The widened tangent extents `E_t = N_t + max_s |l_(s,t)|` of a frame's
/// shape, decided before any table exists: indices, at most `2^12` signed
/// support modes, half-widths in `0..=2^12`, positive scales, support
/// frequencies and `|c_a p_a|` over the widened box at most `2^20`, at most
/// `2^20` sinc products (all `Capacity`); then the work: `prod (2 N_a + 1)`
/// box points, times `1 + |support|` when the pressure row enters, at most
/// [`ROW_WORK`] (`RowWork`). A frame's sinc tables then hold at most `2^20`
/// entries each.
pub(super) fn shape(
    axis: usize,
    component: usize,
    half: [i64; 3],
    scale: [i64; 3],
    support: &[[i64; 3]],
) -> Result<[i64; 2], CertificateRefusal> {
    let capacity = Err(CertificateRefusal::Capacity);
    if axis >= 3 || component >= 3 {
        return capacity;
    }
    let n = support.len();
    if n > ROW_SUPPORT {
        return capacity;
    }
    let reach = shape_base_reach(half, scale)?;
    let reach = shape_support_reach(half, reach, support, n)?;
    shape_frequency_check(scale, reach)?;
    let extent = [reach[(axis + 1) % 3], reach[(axis + 2) % 3]];
    if (2 * extent[0] + 1) * (2 * extent[1] + 1) > TABLE {
        return capacity;
    }
    // At most `(2^13 + 1)^3 (2^12 + 1) < 2^53`.
    let mut work = 1_u64;
    let mut a = 0;
    while a < 3 {
        work *= (2 * half[a] + 1) as u64;
        a += 1;
    }
    if component == axis {
        work *= 1 + n as u64;
    }
    if work > ROW_WORK {
        return Err(CertificateRefusal::RowWork);
    }
    Ok(extent)
}

/// [`shape`], then every other word bound of the module docs: tables of at
/// least the widened extents and at most `2^20` products, endpoints in their
/// caps, one value per support mode (`Capacity`).
pub(super) fn check(frame: &Frame) -> Result<(), CertificateRefusal> {
    let reach = shape(
        frame.axis,
        frame.component,
        frame.half,
        frame.scale,
        &frame.support,
    )?;
    let capacity = Err(CertificateRefusal::Capacity);
    if frame.period < 1 || frame.period > LATTICE {
        return capacity;
    }
    if frame.determinant < 1 || frame.determinant > LATTICE {
        return capacity;
    }
    let bound = -LATTICE;
    let mut row = 0;
    while row < 3 {
        let mut a = 0;
        while a < 3 {
            let entry = frame.adjugate[row][a];
            if entry < bound || entry > LATTICE {
                return capacity;
            }
            a += 1;
        }
        row += 1;
    }
    let n = frame.support.len();
    if frame.values.len() != n {
        return capacity;
    }
    let mut s = 0;
    while s < n {
        let mut a = 0;
        while a < 3 {
            let v = frame.values[s][a];
            if !interval([v[0], v[1]], VALUE) || !interval([v[2], v[3]], VALUE) {
                return capacity;
            }
            a += 1;
        }
        s += 1;
    }
    let limit = FREQUENCY as i64;
    let mut t = 0;
    while t < 2 {
        let extent = frame.extent[t];
        if extent < reach[t] || extent > limit {
            return capacity;
        }
        if frame.sinc[t].len() as i64 != 2 * extent + 1 {
            return capacity;
        }
        let mut e = 0;
        while e < frame.sinc[t].len() {
            if !interval(frame.sinc[t][e], ONE) {
                return capacity;
            }
            e += 1;
        }
        t += 1;
    }
    if (2 * frame.extent[0] + 1) * (2 * frame.extent[1] + 1) > TABLE {
        return capacity;
    }
    let viscous = frame.viscous;
    if viscous[0] < 0 || !interval(viscous, VALUE) {
        return capacity;
    }
    if frame.decay < 0 || i128::from(frame.decay) > VALUE {
        return capacity;
    }
    Ok(())
}

/// The box enumeration in scan order `l_0`, `l_1`, `l_2` ascending; refusals
/// of [`check`], then `Capacity` from [`mode_bound`].
pub(super) fn evaluate(frame: &Frame) -> Result<Sup, CertificateRefusal> {
    check(frame)?;
    let products = sinc_products(frame);
    let n = frame.half;
    let mut best = 0_i128;
    let mut peak = [0_i64; 3];
    let mut modes = 0_u64;
    let start = [-n[0], -n[1], -n[2]];
    let mut l0 = start[0];
    while l0 <= n[0] {
        let mut l1 = start[1];
        while l1 <= n[1] {
            let mut l2 = start[2];
            while l2 <= n[2] {
                let l = [l0, l1, l2];
                if (l0 != 0 || l1 != 0 || l2 != 0) && on_lattice(frame, l) {
                    modes += 1;
                    let bound = mode_bound(frame, &products, l)?;
                    if bound > best {
                        best = bound;
                        peak = l;
                    }
                }
                l2 += 1;
            }
            l1 += 1;
        }
        l0 += 1;
    }
    Ok(Sup {
        upper: best,
        peak,
        modes,
    })
}

/// Collect bounded heat data during the same normal-row enumeration.
pub(super) fn evaluate_heat(
    frame: &Frame,
    pi: [i128; 2],
    defects: DefectRows,
) -> Result<(Sup, Option<HeatRows>), CertificateRefusal> {
    evaluate_heat_inner::<false>(frame, pi, defects, None)
}

pub(super) fn evaluate_heat_with_mixed(
    frame: &Frame,
    pi: [i128; 2],
    defects: DefectRows,
    collector: &mut Collector,
) -> Result<(Sup, Option<HeatRows>), CertificateRefusal> {
    evaluate_heat_inner::<true>(frame, pi, defects, Some(collector))
}

fn evaluate_heat_inner<const COLLECT_MIXED: bool>(
    frame: &Frame,
    pi: [i128; 2],
    defects: DefectRows,
    mut collector: Option<&mut Collector>,
) -> Result<(Sup, Option<HeatRows>), CertificateRefusal> {
    if pi[0] <= 0 || pi[0] > pi[1] || pi[1] >= 4 * ONE {
        return Ok((evaluate(frame)?, None));
    }
    check(frame)?;
    let mut bins = Vec::new();
    bins.try_reserve_exact(HeatRows::COUNT)
        .map_err(|_| CertificateRefusal::Capacity)?;
    bins.resize(HeatRows::COUNT, [0; 2]);
    let mut heat = HeatRows { bins, defects };
    let products = sinc_products(frame);
    let [n0, n1, n2] = frame.half;
    let mut sup = Sup {
        upper: 0,
        peak: [0; 3],
        modes: 0,
    };
    for l0 in -n0..=n0 {
        for l1 in -n1..=n1 {
            for l2 in -n2..=n2 {
                let l = [l0, l1, l2];
                if l != [0; 3] && on_lattice(frame, l) {
                    sup.modes += 1;
                    let raw = projected_norm(frame, &products, l)?;
                    let norm = squared(frequency(frame, l));
                    let root = root_floor(norm << 64);
                    let bound = heat.include(frame, pi, l, norm, root, raw);
                    if COLLECT_MIXED && let Some(ref mut collector) = collector {
                        collector.include(l, norm, root, raw, bound);
                    }
                    if bound > sup.upper {
                        sup.upper = bound;
                        sup.peak = l;
                    }
                }
            }
        }
    }
    // Every requested mode must have occurred in the existing checked box.
    let complete = heat.defects.iter().all(|entry| entry.1.signs == 3);
    Ok((sup, complete.then_some(heat)))
}

#[cfg(test)]
mod heat_tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational as R;

    #[test]
    fn bin_decay_bounds_the_exponential_including_zero_lag_and_the_last_bin() {
        for (a, bin) in [
            (0, HeatRows::COUNT - 1),
            (ONE, 0),
            (ONE / 32, 1),
            (ONE / 128, 3),
            (ONE / 100_000, HeatRows::COUNT - 1),
            (2 * ONE, 2),
        ] {
            let q = bin as i128 * HeatRows::WIDTH;
            let x = R::new((a * q * q).into(), ONE.into());
            let mut term = R::from_integer(1.into());
            let mut polynomial = term.clone();
            for k in 1..=160 {
                term = term * &x / BigInt::from(k);
                polynomial += &term;
            }
            // 1 / T_160(x) >= exp(-x), independently of the four powers.
            let upper = R::new(bin_decay(a, bin).into(), ONE.into());
            assert!(upper >= polynomial.recip());
            if a == 0 || bin == 0 {
                assert_eq!(upper, R::from_integer(1.into()));
            }
        }
    }

    #[test]
    fn shared_scan_keeps_the_static_result_and_requires_every_defect_mode() {
        let full = [ONE as i64; 2];
        let mut frame = Frame {
            scale: [1; 3],
            period: 1,
            half: [1; 3],
            adjugate: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
            determinant: 1,
            axis: 0,
            component: 0,
            support: Vec::new(),
            values: Vec::new(),
            sinc: [vec![full; 3], vec![full; 3]],
            extent: [1; 2],
            viscous: full,
            decay: 0,
        };
        let pi = super::super::pi_fixed().unwrap();
        let mode = [1, 1, 0];
        let plain = evaluate(&frame).unwrap();
        let (same, heat) =
            evaluate_heat(&frame, pi, vec![(signed_key(mode), DefectRow::EMPTY)]).unwrap();
        assert_eq!(plain, same);
        let heat = heat.unwrap();
        let row = heat.defects[0].1;
        assert_eq!(row.bin(), 2); // q = 2 pi sqrt(2) lies in [8, 12).
        let products = sinc_products(&frame);
        let [pos, neg] =
            [mode, mode.map(|x| -x)].map(|l| projected_norm(&frame, &products, l).unwrap());
        assert_eq!(row.upper, pos.max(neg));
        let [plain, first] = heat.bins[row.bin()];
        assert!(plain >= row.upper);
        // Exact independent lower bound on q from (2*pi)^2 |l|^2 > 79.
        assert!(first * first * 100 >= 7_890 * row.upper * row.upper);
        let (same, heat) = evaluate_heat(&frame, pi, vec![([2, 0, 0], DefectRow::EMPTY)]).unwrap();
        assert_eq!(same, evaluate(&frame).unwrap());
        assert!(heat.is_none());

        frame.viscous = [0; 2];
        let (same, heat) =
            evaluate_heat(&frame, pi, vec![(signed_key(mode), DefectRow::EMPTY)]).unwrap();
        assert_eq!(same, evaluate(&frame).unwrap());
        assert_eq!(same.upper, 0);
        assert_eq!(same.peak, [0; 3]);
        assert_eq!(heat.unwrap().defects[0].1.upper, 0);
    }

    #[test]
    fn bin_assignment_encloses_physical_radius_at_boundaries_and_after_clipping() {
        let mut frame = Frame {
            scale: [1; 3],
            period: 157,
            half: [1, 0, 0],
            adjugate: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
            determinant: 1,
            axis: 0,
            component: 0,
            support: Vec::new(),
            values: Vec::new(),
            sinc: std::array::from_fn(|_| vec![[ONE as i64; 2]]),
            extent: [0; 2],
            viscous: [0; 2],
            decay: 0,
        };
        let pi = super::super::pi_fixed().unwrap();
        let pi_lo = R::new(
            314_159_265_358_979_323_846_i128.into(),
            10_i128.pow(20).into(),
        );
        let pi_hi = R::new(
            314_159_265_358_979_323_847_i128.into(),
            10_i128.pow(20).into(),
        );
        let mode = [1, 0, 0];
        for (scale, period, expected) in [(99, 157, 0), (100, 157, 1), (1 << 20, 1, 63)] {
            frame.scale[0] = scale;
            frame.period = period;
            check(&frame).unwrap();
            let mut heat = HeatRows {
                bins: vec![[0; 2]; HeatRows::COUNT],
                defects: vec![(mode, DefectRow::EMPTY)],
            };
            let norm = squared(frequency(&frame, mode));
            let root = root_floor(norm << 64);
            let bound = heat.include(&frame, pi, mode, norm, root, ONE);
            let bin = heat.defects[0].1.bin();
            assert_eq!(bin, expected);
            let frequency = R::new((2 * scale).into(), period.into());
            let q_lo = &pi_lo * &frequency;
            let q_hi = &pi_hi * &frequency;
            let lower = R::from_integer((bin as i128 * HeatRows::WIDTH).into());
            assert!(lower <= q_lo);
            if bin < HeatRows::COUNT - 1 {
                assert!(q_hi < lower + R::from_integer(HeatRows::WIDTH.into()));
            }
            // The derivative bin still uses the full q even in the clipped bin.
            let derivative = R::new(heat.bins[bin][1].into(), bound.into());
            assert!(q_hi <= derivative);
        }
    }
}

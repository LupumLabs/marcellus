//! The per-cell defect kernel, in the extractable dialect.
//!
//! The checker is written for extraction to Lean through
//! Charon and Aeneas. Here that means: fixed-width words (`i64`, `i128`, the
//! four-limb [`Wide`]), flat `Vec`s and fixed arrays indexed by `usize`,
//! `while` loops whose bounds are fixed before they start, `Result`
//! refusals, and no hash maps, closures, iterator adaptors, floats,
//! recursion or dyadics. Every word bound is decided once, in
//! [`Frame::new`], so the arithmetic inside the loops is exact.
//!
//! Three Rust forms that Aeneas does not translate are avoided: an early
//! exit (`return`, `?`, `let ... else`) from a nested loop, or from a loop
//! that another loop follows in the same function, so each such loop is a
//! function of its own, called with `?`; a negation stored directly into a
//! place, so it is bound to a local first; and `unsigned_abs`, an external
//! function to Aeneas, replaced by [`abs64`] and [`abs128`].
//!
//! Layout. Signed input `i < R` is support row `i`; input `R + i` is its
//! conjugate `-l`, carrying `-b`. An output is a positive representative
//! `l` that is a support row or a sum `p + q` of signed inputs with `p` not
//! parallel to `q`; outputs are numbered in the scan order of the dense box
//! `|l_a| <= 2 max |l_a|`. Slot `3 j + a` of an output holds component `a`
//! of the coefficient of `B_j^12`, multiplied by `C(12, j)`, so every slot
//! is an integer.

use super::super::super::CertificateRefusal;
use super::super::super::energy::ENERGY_BOX_WORK;
use super::{DEFECT_OUTPUT_ROWS, DEFECT_PAIR_WORK};

/// Controls of one row on one cell.
pub(super) const CONTROLS: usize = 7;
/// Bernstein coefficients of a degree-12 product.
pub(super) const TERMS: usize = 13;
/// Coefficient slots of one output: [`TERMS`] times three components.
pub(super) const SLOTS: usize = 3 * TERMS;
/// A box point without an output, or an output without a support row.
pub(super) const EMPTY: u32 = u32::MAX;
/// `|C(6, k) m| <= 20 2^63 < 2^68`.
const SCALED_BITS: u32 = 68;
/// The largest admitted bit length of a signed word inside the loops.
const WORD_BITS: u32 = 254;

pub(super) const BINOMIAL6: [i128; 7] = [1, 6, 15, 20, 15, 6, 1];
pub(super) const BINOMIAL12: [i128; 13] = [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1];
const BINOMIAL5: [i128; 6] = [1, 5, 10, 10, 5, 1];
const BINOMIAL7: [i128; 8] = [1, 7, 21, 35, 35, 21, 7, 1];

/// `|x|`, exact at `i64::MIN`: `-(x + 1)` cannot overflow.
pub(super) fn abs64(x: i64) -> u64 {
    if x < 0 {
        let below = -(x + 1);
        below as u64 + 1
    } else {
        x as u64
    }
}

/// `|x|`, exact at `i128::MIN`: `-(x + 1)` cannot overflow.
pub(super) fn abs128(x: i128) -> u128 {
    if x < 0 {
        let below = -(x + 1);
        below as u128 + 1
    } else {
        x as u128
    }
}

/// A signed integer modulo `2^256` in two's complement, least significant
/// limb first; exact while [`Frame::new`]'s bound keeps it below `2^254`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Wide {
    limbs: [u64; 4],
}

impl Wide {
    pub(super) const ZERO: Self = Self { limbs: [0; 4] };

    pub(super) fn from_i128(value: i128) -> Self {
        let low = value as u128;
        let fill = if value < 0 { u64::MAX } else { 0 };
        Self {
            limbs: [low as u64, (low >> 64) as u64, fill, fill],
        }
    }

    fn add(self, other: Self) -> Self {
        let mut limbs = [0_u64; 4];
        let mut carry = 0_u128;
        let mut i = 0;
        while i < 4 {
            let sum = u128::from(self.limbs[i]) + u128::from(other.limbs[i]) + carry;
            limbs[i] = sum as u64;
            carry = sum >> 64;
            i += 1;
        }
        Self { limbs }
    }

    pub(super) fn negate(self) -> Self {
        let mut limbs = [0_u64; 4];
        let mut i = 0;
        while i < 4 {
            limbs[i] = !self.limbs[i];
            i += 1;
        }
        Self { limbs }.add(Self::from_i128(1))
    }

    fn subtract(self, other: Self) -> Self {
        self.add(other.negate())
    }

    /// `positive - negative` of two unsigned accumulators.
    pub(super) fn difference(positive: [u64; 4], negative: [u64; 4]) -> Self {
        Self { limbs: positive }.subtract(Self { limbs: negative })
    }

    pub(super) fn is_negative(self) -> bool {
        self.limbs[3] >> 63 == 1
    }

    /// `|self|`, unsigned, least significant limb first.
    pub(super) fn magnitude(self) -> [u64; 4] {
        if self.is_negative() {
            self.negate().limbs
        } else {
            self.limbs
        }
    }

    /// `self factor`.
    pub(super) fn times(self, factor: i64) -> Self {
        let magnitude = self.magnitude();
        let f = u128::from(abs64(factor));
        let mut limbs = [0_u64; 4];
        let mut carry = 0_u128;
        let mut i = 0;
        while i < 4 {
            // A limb product plus a limb carry fits u128.
            let wide = u128::from(magnitude[i]) * f + carry;
            limbs[i] = wide as u64;
            carry = wide >> 64;
            i += 1;
        }
        let product = Self { limbs };
        if self.is_negative() != (factor < 0) {
            product.negate()
        } else {
            product
        }
    }
}

/// The exact 256-bit product `x y`, least significant limb first.
fn wide_product(x: u128, y: u128) -> [u64; 4] {
    let mask = u128::from(u64::MAX);
    let (x1, x0) = (x >> 64, x & mask);
    let (y1, y0) = (y >> 64, y & mask);
    let low = x0 * y0;
    let (left, right) = (x0 * y1, x1 * y0);
    let high = x1 * y1;
    let middle = (low >> 64) + (left & mask) + (right & mask);
    let upper = (middle >> 64) + (left >> 64) + (right >> 64) + (high & mask);
    [
        low as u64,
        middle as u64,
        upper as u64,
        ((upper >> 64) + (high >> 64)) as u64,
    ]
}

/// `acc + x y`, modulo `2^256`.
fn accumulate(acc: &mut [u64; 4], x: u128, y: u128) {
    let product = wide_product(x, y);
    let mut carry = 0_u128;
    let mut i = 0;
    while i < 4 {
        let sum = u128::from(acc[i]) + u128::from(product[i]) + carry;
        acc[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
}

/// Adds `d_i y_(k, a)` to slot `3 (i + k) + a`, into `positive` or
/// `negative` by the sign of the product; `y` is read from `offset`, three
/// components per control.
pub(super) fn convolve(
    d: &[i128; CONTROLS],
    y: &[i128],
    offset: usize,
    positive: &mut [[u64; 4]; SLOTS],
    negative: &mut [[u64; 4]; SLOTS],
) {
    let mut i = 0;
    while i < CONTROLS {
        let x = d[i];
        if x != 0 {
            let mut k = 0;
            while k < CONTROLS {
                let mut a = 0;
                while a < 3 {
                    let z = y[offset + 3 * k + a];
                    if z != 0 {
                        let slot = 3 * (i + k) + a;
                        if (x < 0) == (z < 0) {
                            accumulate(&mut positive[slot], abs128(x), abs128(z));
                        } else {
                            accumulate(&mut negative[slot], abs128(x), abs128(z));
                        }
                    }
                    a += 1;
                }
                k += 1;
            }
        }
        i += 1;
    }
}

/// `C(12, j)` times the degree-12 Bernstein coefficients of
/// `sum_i m_i B_i^6`: `sum_i C(6, i) C(6, j - i) m_i`.
pub(super) fn elevation(m: &[i128; CONTROLS]) -> [i128; TERMS] {
    let mut out = [0_i128; TERMS];
    let mut i = 0;
    while i < CONTROLS {
        let mut k = 0;
        while k < CONTROLS {
            out[i + k] += BINOMIAL6[i] * BINOMIAL6[k] * m[i];
            k += 1;
        }
        i += 1;
    }
    out
}

/// `C(12, j)` times the degree-12 Bernstein coefficients of
/// `(1/6) d/ds sum_k m_k B_k^6 = sum_k (m_(k+1) - m_k) B_k^5`, elevated by
/// seven: `sum_k C(5, k) C(7, j - k) (m_(k+1) - m_k)`.
pub(super) fn derivative(m: &[i128; CONTROLS]) -> [i128; TERMS] {
    let mut out = [0_i128; TERMS];
    let mut k = 0;
    while k < CONTROLS - 1 {
        let step = m[k + 1] - m[k];
        let mut t = 0;
        while t < 8 {
            out[k + t] += BINOMIAL5[k] * BINOMIAL7[t] * step;
            t += 1;
        }
        k += 1;
    }
    out
}

/// A vector of `count` copies of `value`.
fn filled<T: Copy>(value: T, count: usize) -> Vec<T> {
    let mut out = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        out.push(value);
        i += 1;
    }
    out
}

/// Whether the first nonzero component is positive.
fn positive(l: &[i64; 3]) -> bool {
    let mut a = 0;
    while a < 3 {
        if l[a] != 0 {
            return l[a] > 0;
        }
        a += 1;
    }
    false
}

fn parallel(p: &[i64; 3], q: &[i64; 3]) -> bool {
    let (p0, p1, p2) = (i128::from(p[0]), i128::from(p[1]), i128::from(p[2]));
    let (q0, q1, q2) = (i128::from(q[0]), i128::from(q[1]), i128::from(q[2]));
    p1 * q2 == p2 * q1 && p2 * q0 == p0 * q2 && p0 * q1 == p1 * q0
}

/// The bit length of `value`.
fn bits(value: u128) -> u32 {
    128 - value.leading_zeros()
}

/// A dense index over the box `|l_a| <= reach_a`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BoxIndex {
    reach: [i64; 3],
    sides: [usize; 3],
    slots: Vec<u32>,
}

impl BoxIndex {
    /// Every slot [`EMPTY`]. Refuses a negative reach or more than
    /// [`ENERGY_BOX_WORK`] points (`Capacity`), before allocating.
    pub(super) fn new(reach: [i64; 3]) -> Result<Self, CertificateRefusal> {
        let mut sides = [0_usize; 3];
        let mut work = 1_u64;
        let mut a = 0;
        while a < 3 {
            let side = match reach[a].checked_mul(2) {
                Some(twice) if reach[a] >= 0 && twice < i64::MAX => twice + 1,
                _ => return Err(CertificateRefusal::Capacity),
            };
            work = match work.checked_mul(side as u64) {
                Some(work) if work <= ENERGY_BOX_WORK => work,
                _ => return Err(CertificateRefusal::Capacity),
            };
            sides[a] = side as usize;
            a += 1;
        }
        Ok(Self {
            reach,
            sides,
            slots: filled(EMPTY, work as usize),
        })
    }

    /// The position of `l`, or `None` outside the box.
    pub(super) fn position(&self, l: &[i64; 3]) -> Option<usize> {
        let mut position = 0_usize;
        let mut a = 0;
        while a < 3 {
            if l[a] < -self.reach[a] || l[a] > self.reach[a] {
                return None;
            }
            position = position * self.sides[a] + (l[a] + self.reach[a]) as usize;
            a += 1;
        }
        Some(position)
    }

    /// The point at `position`.
    fn point(&self, position: usize) -> [i64; 3] {
        let mut l = [0_i64; 3];
        let mut rest = position;
        let mut a = 3;
        while a > 0 {
            a -= 1;
            l[a] = (rest % self.sides[a]) as i64 - self.reach[a];
            rest /= self.sides[a];
        }
        l
    }

    /// The output at `l`, or `None` when there is none.
    pub(super) fn get(&self, l: &[i64; 3]) -> Option<usize> {
        match self.position(l) {
            Some(position) if self.slots[position] != EMPTY => Some(self.slots[position] as usize),
            _ => None,
        }
    }

    pub(super) fn points(&self) -> usize {
        self.slots.len()
    }
}

/// The cell-independent data: signed inputs, outputs, the box index and the
/// pair lists, with every word bound checked.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Frame {
    rows: usize,
    waves: Vec<[i64; 3]>,
    index: BoxIndex,
    outputs: Vec<[i64; 3]>,
    output_waves: Vec<[i64; 3]>,
    output_norms: Vec<i64>,
    output_rows: Vec<u32>,
    offsets: Vec<usize>,
    pairs: Vec<[u32; 2]>,
}

impl Frame {
    /// The frame of the support rows `frequencies` with waves
    /// `n_a = factors_a l_a`. Refusals: no rows (`BernsteinShape`); more than
    /// `row_cap` rows, a box above [`ENERGY_BOX_WORK`] points, more than
    /// [`DEFECT_PAIR_WORK`] pairs or [`DEFECT_OUTPUT_ROWS`] outputs, a word
    /// bound above 254 bits, or overflow (`Capacity`), all before any cell.
    pub(super) fn new(
        frequencies: &[[i64; 3]],
        factors: [i64; 3],
        row_cap: usize,
    ) -> Result<Self, CertificateRefusal> {
        let rows = frequencies.len();
        if rows == 0 {
            return Err(CertificateRefusal::BernsteinShape);
        }
        if rows > row_cap {
            return Err(CertificateRefusal::Capacity);
        }
        let mut signed = filled([0_i64; 3], 2 * rows);
        let mut waves = filled([0_i64; 3], 2 * rows);
        let mut reach = [0_i64; 3];
        let mut input_reach = 0_u128;
        fill_inputs(
            frequencies,
            &factors,
            &mut signed,
            &mut waves,
            &mut reach,
            &mut input_reach,
        )?;
        let mut index = BoxIndex::new(reach)?;
        let mut counts = filled(0_u32, index.points());
        // Mark the support rows and every positive sum; count the pairs.
        mark_rows(rows, &signed, &mut index)?;
        let mut total = 0_usize;
        mark_all(&signed, &mut index, &mut counts, &mut total)?;
        let mut numbered = Numbered {
            outputs: Vec::new(),
            waves: Vec::new(),
            norms: Vec::new(),
            offsets: filled(0_usize, 1),
            reach: 0,
            most: 0,
        };
        number_outputs(&factors, &counts, &mut index, &mut numbered)?;
        let Numbered {
            outputs,
            waves: output_waves,
            norms: output_norms,
            offsets,
            reach: output_reach,
            most,
        } = numbered;
        let mut output_rows = filled(EMPTY, outputs.len());
        row_outputs(rows, &signed, &index, &mut output_rows)?;
        // |d| = |n_q . C(6, i) m| < 2^dot; each slot sums at most 7 most
        // products below 2^(dot + 68); the projection multiplies by at most
        // 6 max |n_a|^2.
        if output_reach >= 1 << 60 {
            return Err(CertificateRefusal::Capacity);
        }
        let dot = SCALED_BITS + bits(3 * input_reach);
        let slot = dot + SCALED_BITS + bits(7 * most);
        let projected = slot + bits(6 * output_reach * output_reach);
        if dot > 126 || projected > WORD_BITS {
            return Err(CertificateRefusal::Capacity);
        }
        let mut cursor = filled(0_usize, outputs.len());
        let mut o = 0;
        while o < outputs.len() {
            cursor[o] = offsets[o];
            o += 1;
        }
        let mut pairs = filled([0_u32; 2], total);
        place_all(&signed, &index, &mut cursor, &mut pairs)?;
        Ok(Self {
            rows,
            waves,
            index,
            outputs,
            output_waves,
            output_norms,
            output_rows,
            offsets,
            pairs,
        })
    }

    #[cfg(test)]
    pub(super) fn index(&self) -> &BoxIndex {
        &self.index
    }
    /// The positive output representatives, in box scan order.
    pub(super) fn outputs(&self) -> &[[i64; 3]] {
        &self.outputs
    }
    /// `|n_l|^2` per output.
    pub(super) fn output_norms(&self) -> &[i64] {
        &self.output_norms
    }
    /// The support row of each output, or [`EMPTY`].
    pub(super) fn output_rows(&self) -> &[u32] {
        &self.output_rows
    }
    /// Ordered signed pairs `(p, q)`, `p + q` a positive output.
    pub(super) fn pair_count(&self) -> usize {
        self.pairs.len()
    }
}

fn sum(p: &[i64; 3], q: &[i64; 3]) -> [i64; 3] {
    // Both lie in the box, whose reach fits `i64`.
    [p[0] + q[0], p[1] + q[1], p[2] + q[2]]
}

/// `-l`; no component is `i64::MIN`.
fn negated(l: &[i64; 3]) -> [i64; 3] {
    let (x, y, z) = (-l[0], -l[1], -l[2]);
    [x, y, z]
}

/// Signed inputs and their waves: row `r` at `r`, its conjugate at `R + r`.
fn fill_inputs(
    frequencies: &[[i64; 3]],
    factors: &[i64; 3],
    signed: &mut [[i64; 3]],
    waves: &mut [[i64; 3]],
    reach: &mut [i64; 3],
    input_reach: &mut u128,
) -> Result<(), CertificateRefusal> {
    let rows = frequencies.len();
    let mut r = 0;
    while r < rows {
        let l = frequencies[r];
        let n = input_wave(&l, factors, reach, input_reach)?;
        signed[r] = l;
        signed[rows + r] = negated(&l);
        waves[r] = n;
        waves[rows + r] = negated(&n);
        r += 1;
    }
    Ok(())
}

/// The wave `n_a = factors_a l_a` of one support row, with `l`, `n` and
/// `2 l` checked against `i64` (`Capacity`); `reach_a` is raised to
/// `2 |l_a|` and `input_reach` to `|n_a|` where smaller.
fn input_wave(
    l: &[i64; 3],
    factors: &[i64; 3],
    reach: &mut [i64; 3],
    input_reach: &mut u128,
) -> Result<[i64; 3], CertificateRefusal> {
    let mut n = [0_i64; 3];
    let mut a = 0;
    while a < 3 {
        let w = match factors[a].checked_mul(l[a]) {
            Some(w) if w != i64::MIN && l[a] != i64::MIN => w,
            _ => return Err(CertificateRefusal::Capacity),
        };
        n[a] = w;
        let twice = match abs64(l[a]).checked_mul(2) {
            Some(twice) if twice <= i64::MAX as u64 => twice as i64,
            _ => return Err(CertificateRefusal::Capacity),
        };
        if twice > reach[a] {
            reach[a] = twice;
        }
        if u128::from(abs64(w)) > *input_reach {
            *input_reach = u128::from(abs64(w));
        }
        a += 1;
    }
    Ok(n)
}

/// Marks each support row; one outside the box is `Capacity`.
fn mark_rows(
    rows: usize,
    signed: &[[i64; 3]],
    index: &mut BoxIndex,
) -> Result<(), CertificateRefusal> {
    let mut r = 0;
    while r < rows {
        match index.position(&signed[r]) {
            Some(position) => index.slots[position] = 0,
            None => return Err(CertificateRefusal::Capacity),
        }
        r += 1;
    }
    Ok(())
}

/// Marks every positive sum of two non-parallel signed inputs and counts
/// its pairs; more than [`DEFECT_PAIR_WORK`] pairs is `Capacity`.
fn mark_all(
    signed: &[[i64; 3]],
    index: &mut BoxIndex,
    counts: &mut [u32],
    total: &mut usize,
) -> Result<(), CertificateRefusal> {
    let mut p = 0;
    while p < signed.len() {
        mark_from(p, signed, index, counts, total)?;
        p += 1;
    }
    Ok(())
}

/// [`mark_all`] for the pairs `(p, q)` of one `p`.
fn mark_from(
    p: usize,
    signed: &[[i64; 3]],
    index: &mut BoxIndex,
    counts: &mut [u32],
    total: &mut usize,
) -> Result<(), CertificateRefusal> {
    let mut q = 0;
    while q < signed.len() {
        let l = sum(&signed[p], &signed[q]);
        if !parallel(&signed[p], &signed[q]) && positive(&l) {
            let Some(position) = index.position(&l) else {
                return Err(CertificateRefusal::Capacity);
            };
            index.slots[position] = 0;
            counts[position] += 1;
            *total += 1;
            if *total > DEFECT_PAIR_WORK {
                return Err(CertificateRefusal::Capacity);
            }
        }
        q += 1;
    }
    Ok(())
}

/// The outputs of [`number_outputs`]: representatives, waves, `|n|^2`, pair
/// offsets, `max |n_a|` and the largest pair count of an output.
struct Numbered {
    outputs: Vec<[i64; 3]>,
    waves: Vec<[i64; 3]>,
    norms: Vec<i64>,
    offsets: Vec<usize>,
    reach: u128,
    most: u128,
}

/// Numbers the marked points in scan order, writing each output's number
/// into its slot; more than [`DEFECT_OUTPUT_ROWS`] outputs is `Capacity`.
fn number_outputs(
    factors: &[i64; 3],
    counts: &[u32],
    index: &mut BoxIndex,
    numbered: &mut Numbered,
) -> Result<(), CertificateRefusal> {
    let mut position = 0;
    while position < index.points() {
        if index.slots[position] != EMPTY {
            if numbered.outputs.len() == DEFECT_OUTPUT_ROWS {
                return Err(CertificateRefusal::Capacity);
            }
            index.slots[position] = numbered.outputs.len() as u32;
            let l = index.point(position);
            let (n, norm) = output_wave(&l, factors, &mut numbered.reach)?;
            numbered.outputs.push(l);
            numbered.waves.push(n);
            numbered.norms.push(norm);
            let count = counts[position] as usize;
            let next = numbered.offsets[numbered.offsets.len() - 1] + count;
            numbered.offsets.push(next);
            if count as u128 > numbered.most {
                numbered.most = count as u128;
            }
        }
        position += 1;
    }
    Ok(())
}

/// The wave of one output and `|n|^2`, checked against `i64` (`Capacity`);
/// `reach` is raised to `|n_a|` where smaller.
fn output_wave(
    l: &[i64; 3],
    factors: &[i64; 3],
    reach: &mut u128,
) -> Result<([i64; 3], i64), CertificateRefusal> {
    let mut n = [0_i64; 3];
    let mut norm = 0_i64;
    let mut a = 0;
    while a < 3 {
        let w = match factors[a].checked_mul(l[a]) {
            Some(w) if w != i64::MIN => w,
            _ => return Err(CertificateRefusal::Capacity),
        };
        n[a] = w;
        let square = match w.checked_mul(w) {
            Some(square) => square,
            None => return Err(CertificateRefusal::Capacity),
        };
        norm = match norm.checked_add(square) {
            Some(norm) => norm,
            None => return Err(CertificateRefusal::Capacity),
        };
        if u128::from(abs64(w)) > *reach {
            *reach = u128::from(abs64(w));
        }
        a += 1;
    }
    Ok((n, norm))
}

/// The output of each support row.
fn row_outputs(
    rows: usize,
    signed: &[[i64; 3]],
    index: &BoxIndex,
    output_rows: &mut [u32],
) -> Result<(), CertificateRefusal> {
    let mut r = 0;
    while r < rows {
        match index.get(&signed[r]) {
            Some(o) => output_rows[o] = r as u32,
            None => return Err(CertificateRefusal::Capacity),
        }
        r += 1;
    }
    Ok(())
}

/// Writes every pair at its output's `cursor`, in the order [`mark_all`]
/// counted them.
fn place_all(
    signed: &[[i64; 3]],
    index: &BoxIndex,
    cursor: &mut [usize],
    pairs: &mut [[u32; 2]],
) -> Result<(), CertificateRefusal> {
    let mut p = 0;
    while p < signed.len() {
        place_from(p, signed, index, cursor, pairs)?;
        p += 1;
    }
    Ok(())
}

/// [`place_all`] for the pairs `(p, q)` of one `p`.
fn place_from(
    p: usize,
    signed: &[[i64; 3]],
    index: &BoxIndex,
    cursor: &mut [usize],
    pairs: &mut [[u32; 2]],
) -> Result<(), CertificateRefusal> {
    let mut q = 0;
    while q < signed.len() {
        let l = sum(&signed[p], &signed[q]);
        if !parallel(&signed[p], &signed[q]) && positive(&l) {
            let Some(o) = index.get(&l) else {
                return Err(CertificateRefusal::Capacity);
            };
            pairs[cursor[o]] = [p as u32, q as u32];
            cursor[o] += 1;
        }
        q += 1;
    }
    Ok(())
}

/// Per-cell buffers, sized once per frame.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Workspace {
    /// `C(6, k) m_(i, k, a)` at `21 i + 3 k + a`, per signed input `i`.
    scaled: Vec<i128>,
    live: Vec<bool>,
    /// `|n_l|^2 Pi_l Z_l` per output and slot, `Z` the convolution.
    convection: Vec<Wide>,
    /// `(T, E)` per output and slot: the derivative and the elevated
    /// `m - U`; zero off the support.
    linear: Vec<[i128; 2]>,
}

impl Workspace {
    pub(super) fn new(frame: &Frame) -> Self {
        Self {
            scaled: filled(0, 2 * frame.rows * 3 * CONTROLS),
            live: filled(false, 2 * frame.rows),
            convection: filled(Wide::ZERO, frame.outputs.len() * SLOTS),
            linear: filled([0; 2], frame.outputs.len() * SLOTS),
        }
    }
    pub(super) fn convection(&self) -> &[Wide] {
        &self.convection
    }
    pub(super) fn linear(&self) -> &[[i128; 2]] {
        &self.linear
    }
}

/// Fills `work` for one cell: `controls` holds the seven controls of every
/// row, control-major (`k R + r`), `datum` the packed `U` per row. Refuses
/// other lengths (`BernsteinShape`).
pub(super) fn cell(
    frame: &Frame,
    controls: &[[i64; 3]],
    datum: &[[i64; 3]],
    work: &mut Workspace,
) -> Result<(), CertificateRefusal> {
    let rows = frame.rows;
    let outputs = frame.outputs.len();
    if controls.len() != CONTROLS * rows
        || datum.len() != rows
        || work.live.len() != 2 * rows
        || work.scaled.len() != 6 * CONTROLS * rows
        || work.convection.len() != outputs * SLOTS
        || work.linear.len() != outputs * SLOTS
    {
        return Err(CertificateRefusal::BernsteinShape);
    }
    let stride = 3 * CONTROLS;
    let mut r = 0;
    while r < rows {
        let mut live = false;
        let mut k = 0;
        while k < CONTROLS {
            let mut a = 0;
            while a < 3 {
                let value = BINOMIAL6[k] * i128::from(controls[k * rows + r][a]);
                let opposite = -value;
                work.scaled[r * stride + 3 * k + a] = value;
                work.scaled[(rows + r) * stride + 3 * k + a] = opposite;
                live = live || value != 0;
                a += 1;
            }
            k += 1;
        }
        work.live[r] = live;
        work.live[rows + r] = live;
        r += 1;
    }
    let mut o = 0;
    while o < outputs {
        let mut positive = [[0_u64; 4]; SLOTS];
        let mut negative = [[0_u64; 4]; SLOTS];
        let mut t = frame.offsets[o];
        while t < frame.offsets[o + 1] {
            let p = frame.pairs[t][0] as usize;
            let q = frame.pairs[t][1] as usize;
            if work.live[p] && work.live[q] {
                let n = frame.waves[q];
                let (n0, n1, n2) = (i128::from(n[0]), i128::from(n[1]), i128::from(n[2]));
                let mut d = [0_i128; CONTROLS];
                let mut i = 0;
                while i < CONTROLS {
                    let base = p * stride + 3 * i;
                    d[i] = n0 * work.scaled[base]
                        + n1 * work.scaled[base + 1]
                        + n2 * work.scaled[base + 2];
                    i += 1;
                }
                convolve(&d, &work.scaled, q * stride, &mut positive, &mut negative);
            }
            t += 1;
        }
        // |n|^2 Pi_l z = |n|^2 z - n (n . z).
        let n = frame.output_waves[o];
        let norm = frame.output_norms[o];
        let mut j = 0;
        while j < TERMS {
            let mut z = [Wide::ZERO; 3];
            let mut a = 0;
            while a < 3 {
                z[a] = Wide::difference(positive[3 * j + a], negative[3 * j + a]);
                a += 1;
            }
            let along = z[0].times(n[0]).add(z[1].times(n[1])).add(z[2].times(n[2]));
            a = 0;
            while a < 3 {
                work.convection[o * SLOTS + 3 * j + a] =
                    z[a].times(norm).subtract(along.times(n[a]));
                a += 1;
            }
            j += 1;
        }
        let row = frame.output_rows[o];
        let mut a = 0;
        while a < 3 {
            let mut m = [0_i128; CONTROLS];
            let mut u = 0_i128;
            if row != EMPTY {
                let row = row as usize;
                let mut k = 0;
                while k < CONTROLS {
                    m[k] = i128::from(controls[k * rows + row][a]);
                    k += 1;
                }
                u = i128::from(datum[row][a]);
            }
            let rate = derivative(&m);
            let level = elevation(&m);
            j = 0;
            while j < TERMS {
                work.linear[o * SLOTS + 3 * j + a] = [rate[j], level[j] - BINOMIAL12[j] * u];
                j += 1;
            }
            a += 1;
        }
        o += 1;
    }
    Ok(())
}

use num_bigint::{BigInt, BigUint, Sign};
use std::{cell::RefCell, cmp::Ordering, rc::Rc};

pub(super) const INTEGER_BITS: u64 = 16_384;
pub(super) const STORAGE_CAP: usize = 16 * 1024 * 1024;
// Includes limb capacity, value headers and arithmetic scratch. A live value
// reserves 32 times the maximum integer payload; raw quotient temporaries also
// hold tickets. No exact field-sized array is retained.
const VALUE_BYTES: usize = 65_536;
const SCRATCH_BYTES: usize = 1024 * 1024;

#[derive(Debug)]
struct Counts {
    primitives: u64,
    cap: u64,
    live: usize,
    peak: usize,
    widest: u64,
}
#[derive(Clone, Debug)]
pub(super) struct Work(Rc<RefCell<Counts>>);
impl Default for Work {
    fn default() -> Self {
        Self::new(0)
    }
}
impl Work {
    pub fn new(cap: u64) -> Self {
        Self(Rc::new(RefCell::new(Counts {
            primitives: 0,
            cap,
            live: 0,
            peak: SCRATCH_BYTES,
            widest: 0,
        })))
    }
    fn primitive(&self) {
        let mut c = self.0.borrow_mut();
        assert!(c.primitives < c.cap, "dyadic primitive admission");
        c.primitives += 1;
    }
    fn width(&self, bits: u64) {
        assert!(bits <= INTEGER_BITS, "dyadic integer width {bits}");
        let mut c = self.0.borrow_mut();
        c.widest = c.widest.max(bits);
    }
    fn ticket(&self) -> Ticket {
        let mut c = self.0.borrow_mut();
        let live = c.live.checked_add(VALUE_BYTES).unwrap();
        assert!(live + SCRATCH_BYTES <= STORAGE_CAP, "dyadic storage cap");
        c.live = live;
        c.peak = c.peak.max(live + SCRATCH_BYTES);
        Ticket(self.clone())
    }
    pub fn counts(&self) -> (u64, usize, u64) {
        let c = self.0.borrow();
        (c.primitives, c.peak, c.widest)
    }
    pub fn word(&self, x: f64) -> D {
        self.primitive();
        let bits = x.to_bits();
        let e = ((bits >> 52) & 2047) as i32;
        assert_ne!(e, 2047, "nonfinite exact input");
        let m = (bits & ((1_u64 << 52) - 1)) | if e == 0 { 0 } else { 1_u64 << 52 };
        self.width(53);
        let ticket = self.ticket();
        let mut n = BigInt::from(m);
        if bits >> 63 != 0 {
            n = -n;
        }
        D {
            n,
            e: if e == 0 { -1074 } else { e - 1075 },
            ticket,
        }
    }
}
#[derive(Debug)]
struct Ticket(Work);
impl Drop for Ticket {
    fn drop(&mut self) {
        self.0.0.borrow_mut().live -= VALUE_BYTES;
    }
}

/// Signed integer times a binary power. All operations check result-width
/// bounds before allocating or executing potentially growing integer work.
#[derive(Debug)]
pub(super) struct D {
    n: BigInt,
    e: i32,
    ticket: Ticket,
}
impl D {
    fn work(&self) -> &Work {
        &self.ticket.0
    }
    pub fn copy(&self) -> Self {
        self.work().primitive();
        let ticket = self.work().ticket();
        Self {
            n: self.n.clone(),
            e: self.e,
            ticket,
        }
    }
    pub fn neg(mut self) -> Self {
        self.work().primitive();
        self.n = -self.n;
        self
    }
    pub fn scale(mut self, exponent: i32) -> Self {
        self.work().primitive();
        self.e = self.e.checked_add(exponent).unwrap();
        self
    }
    pub fn integer(mut self, factor: i32) -> Self {
        let bits = u64::from(32 - factor.unsigned_abs().leading_zeros());
        self.work().width(self.n.bits().checked_add(bits).unwrap());
        self.work().primitive();
        self.n *= factor;
        self
    }
    fn shifted(&self, exponent: i32) -> (BigInt, Ticket) {
        let shift = usize::try_from(self.e.checked_sub(exponent).unwrap()).unwrap();
        self.work()
            .width(self.n.bits().checked_add(shift as u64).unwrap());
        self.work().primitive();
        let ticket = self.work().ticket();
        (&self.n << shift, ticket)
    }
    pub fn add(&self, rhs: &Self) -> Self {
        assert!(Rc::ptr_eq(&self.work().0, &rhs.work().0));
        let e = self.e.min(rhs.e);
        let left_bits = self.n.bits() + (self.e - e) as u64;
        let right_bits = rhs.n.bits() + (rhs.e - e) as u64;
        self.work()
            .width(left_bits.max(right_bits).checked_add(1).unwrap());
        let (left, _left) = self.shifted(e);
        let (right, _right) = rhs.shifted(e);
        self.work().primitive();
        let ticket = self.work().ticket();
        Self {
            n: left + right,
            e,
            ticket,
        }
    }
    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.copy().neg())
    }
    pub fn mul(&self, rhs: &Self) -> Self {
        assert!(Rc::ptr_eq(&self.work().0, &rhs.work().0));
        self.work()
            .width(self.n.bits().checked_add(rhs.n.bits()).unwrap());
        self.work().primitive();
        let ticket = self.work().ticket();
        Self {
            n: &self.n * &rhs.n,
            e: self.e.checked_add(rhs.e).unwrap(),
            ticket,
        }
    }
    pub fn abs_cmp(&self, rhs: &Self) -> Ordering {
        let e = self.e.min(rhs.e);
        let (left, _left) = self.shifted(e);
        let (right, _right) = rhs.shifted(e);
        self.work().primitive();
        left.magnitude().cmp(right.magnitude())
    }
    pub fn is_zero(&self) -> bool {
        self.n.sign() == Sign::NoSign
    }
    pub fn description(&self) -> String {
        format!("{}*2^{}", self.n, self.e)
    }

    /// Correct round-to-nearest, ties-to-even of an exact dyadic quotient.
    /// Division is only a readout; threshold decisions use cross products.
    pub fn quotient(&self, denominator: &Self) -> f64 {
        assert!(denominator.n.sign() == Sign::Plus);
        let w = self.work();
        if self.is_zero() {
            return 0.0;
        }
        let negative = self.n.sign() == Sign::Minus;
        // Eight raw temporaries bound shifts, quotient, remainder and tie work.
        let _scratch = (0..8).map(|_| w.ticket()).collect::<Vec<_>>();
        let n = self.n.magnitude();
        let d = denominator.n.magnitude();
        let ratio_exponent = n.bits() as i32 - d.bits() as i32;
        let (left, right) = if ratio_exponent >= 0 {
            w.width(d.bits() + ratio_exponent as u64);
            w.primitive();
            w.primitive();
            (n.clone(), d << ratio_exponent as usize)
        } else {
            w.width(n.bits() + (-ratio_exponent) as u64);
            w.primitive();
            w.primitive();
            (n << (-ratio_exponent) as usize, d.clone())
        };
        w.primitive();
        let adjustment = i32::from(left < right);
        drop((left, right));
        let mut exponent = ratio_exponent - adjustment + self.e - denominator.e;
        let sign = u64::from(negative) << 63;
        if exponent > 1023 {
            return f64::from_bits(sign | (2047_u64 << 52));
        }
        if exponent < -1075 {
            return f64::from_bits(sign);
        }
        let unit = if exponent < -1022 {
            -1074
        } else {
            exponent - 52
        };
        let shift = self.e - denominator.e - unit;
        let (n, d) = if shift >= 0 {
            w.width(n.bits() + shift as u64);
            w.primitive();
            w.primitive();
            (n << shift as usize, d.clone())
        } else {
            w.width(d.bits() + (-shift) as u64);
            w.primitive();
            w.primitive();
            (n.clone(), d << (-shift) as usize)
        };
        w.primitive();
        let mut q = &n / &d;
        w.primitive();
        let r = &n % &d;
        w.width(r.bits() + 1);
        w.primitive();
        let twice = r << 1_usize;
        w.primitive();
        let cmp = twice.cmp(&d);
        if cmp == Ordering::Greater || (cmp == Ordering::Equal && q.bit(0)) {
            w.width(q.bits() + 1);
            w.primitive();
            q += BigUint::from(1_u8);
        }
        assert!(q.bits() <= 54);
        let digits = q.to_u64_digits();
        let mut mantissa = digits.first().copied().unwrap_or(0);
        if unit == -1074 && exponent < -1022 {
            return f64::from_bits(sign | mantissa);
        }
        if mantissa == 1_u64 << 53 {
            mantissa >>= 1;
            exponent += 1;
        }
        if exponent > 1023 {
            return f64::from_bits(sign | (2047_u64 << 52));
        }
        f64::from_bits(sign | (((exponent + 1023) as u64) << 52) | (mantissa - (1_u64 << 52)))
    }
}

#[derive(Debug)]
pub(super) struct Maximum {
    h: D,
    denominator: D,
    pub face: usize,
}
impl Maximum {
    pub fn new(denominator: D) -> Self {
        let h = denominator.work().word(0.0);
        Self {
            h,
            denominator,
            face: 0,
        }
    }
    pub fn update(&mut self, h: D, face: usize) {
        if h.abs_cmp(&self.h) == Ordering::Greater {
            self.h = h;
            self.face = face;
        }
    }
    pub fn within(&self, limit: f64) -> bool {
        assert!(limit.is_finite() && limit >= 0.0);
        let bound = self.denominator.mul(&self.denominator.work().word(limit));
        self.h.abs_cmp(&bound) != Ordering::Greater
    }
    pub fn readout(&self) -> f64 {
        self.h.quotient(&self.denominator)
    }
    pub fn description(&self) -> String {
        format!(
            "H={} denominator={} face={}",
            self.h.description(),
            self.denominator.description(),
            self.face
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ChannelMethod3, coordinates::Grid, observer, resources::Harness};
    use std::{collections::BTreeMap, fs, io::Write, path::Path};

    fn scalar_fixtures(h: &mut Harness) -> usize {
        let w = h.exact.clone();
        let mut fixtures = 0;
        let mut check = |actual: f64, expected: f64| {
            h.rows(1);
            fixtures += 1;
            assert_eq!(actual.to_bits(), expected.to_bits());
        };
        for x in [
            0.0,
            -0.0,
            f64::from_bits(1),
            -f64::from_bits(1),
            f64::MIN_POSITIVE,
            1.0,
            -1.0,
            f64::MAX,
            -f64::MAX,
        ] {
            check(
                w.word(x).quotient(&w.word(1.0)),
                if x == 0.0 { 0.0 } else { x },
            );
        }
        let one = w.word(1.0);
        let half_ulp = w.word(1.0).scale(-53);
        check(one.add(&half_ulp).quotient(&one), 1.0);
        check(
            one.add(&half_ulp.copy().integer(3)).quotient(&one),
            f64::from_bits(1.0_f64.to_bits() + 2),
        );
        check(w.word(f64::from_bits(1)).scale(-1).quotient(&one), 0.0);
        check(
            w.word(f64::from_bits(1))
                .integer(3)
                .scale(-1)
                .quotient(&one),
            f64::from_bits(2),
        );
        check(
            w.word(f64::MAX).add(&w.word(1.0).scale(970)).quotient(&one),
            f64::INFINITY,
        );
        for dt in [0.01, 1.0 / 768.0, f64::from_bits(1), f64::MAX] {
            let denominator = w.word(dt).integer(2);
            let mut m = Maximum::new(denominator.copy());
            m.update(denominator.copy(), 0);
            assert!(m.within(1.0));
            assert!(!m.within(f64::from_bits(1.0_f64.to_bits() - 1)));
            assert!(m.within(f64::from_bits(1.0_f64.to_bits() + 1)));
            let above = denominator.add(&denominator.copy().scale(-54));
            m.update(above, 0);
            check(m.readout(), 1.0);
            assert!(
                !m.within(1.0),
                "rounded equality cannot accept strict failure"
            );
            let below = denominator.sub(&denominator.copy().scale(-54));
            let mut m = Maximum::new(denominator.copy());
            m.update(below, 0);
            assert!(m.within(1.0));
            check(one.quotient(&w.word(dt)), 1.0 / dt);
        }
        let old = [-0.5434328718173532];
        let a = [-0.5413939785904085];
        let b = [-0.5373290557166628];
        let u = [&a[..], &b[..]];
        let n = observer::exact_numerator(ChannelMethod3::RadauIIA, old[0], &u, 1, 0, &w);
        check(
            n.quotient(&w.word(1.0 / 512.0).integer(2)),
            3.1152746140031127,
        );
        check(
            observer::derivative(ChannelMethod3::RadauIIA, &old, &u, 1, 0, 1.0 / 512.0),
            3.115274614002942,
        );
        let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            w.word(1.0)
                .add(&w.word(1.0).scale(-(INTEGER_BITS as i32 + 1)))
        }));
        assert!(refused.is_err());
        check(0.0, 0.0);
        fixtures
    }

    fn grid(ny: usize) -> Grid {
        Grid {
            shape: [3, ny, 4],
            n: 12 * ny,
            m: 12 * (3 * ny - 1),
            inv: [0.25, 0.5, 0.125],
            rates: [0.03125, 0.0625, 0.015625],
            volume: 0.375,
        }
    }
    fn finite_input_temporal_overflow_is_visible(h: &mut Harness) -> usize {
        let source = [f64::MAX];
        let u = [&source[..], &source[..]];
        for i in 0..2 {
            h.rows(1);
            let n =
                observer::exact_numerator(ChannelMethod3::RadauIIA, source[0], &u, i, 0, &h.exact);
            assert!(n.is_zero());
            let ordinary = observer::derivative(ChannelMethod3::RadauIIA, &source, &u, i, 0, 0.01);
            assert!(ordinary.is_nan());
            let exact = n.quotient(&h.exact.word(0.01).integer(2));
            assert_eq!(exact, 0.0);
            assert_eq!(observer::discrepancy(ordinary, exact), f64::INFINITY);
            let mut maximum = Maximum::new(h.exact.word(0.01).integer(2));
            maximum.update(n, 0);
            assert!(maximum.within(0.0));
        }
        eprintln!("EXACT_CONTROL finite_input_temporal_overflow_is_visible=PASS");
        2
    }
    fn words(n: usize, offset: usize, h: &mut Harness) -> Vec<f64> {
        (0..n)
            .map(|k| {
                h.rows(1);
                (((7 * k + offset) % 19) as f64 - 9.0) / 8.0
            })
            .collect()
    }

    #[test]
    fn exact_dyadic_scalar_and_coordinate_controls() {
        let mut h = Harness::new(1_000_000, 8_000_000);
        h.exact = Work::new(2_000_000);
        let fixtures = scalar_fixtures(&mut h) + finite_input_temporal_overflow_is_visible(&mut h);
        let mut momentum_rows = 0;
        for ny in [1, 2, 3, 5] {
            let g = grid(ny);
            let old = words(g.m, 1, &mut h);
            let velocities = [words(g.m, 3, &mut h), words(g.m, 5, &mut h)];
            let pressures = [words(g.n, 7, &mut h), words(g.n, 9, &mut h)];
            for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
                let s = crate::stages(method);
                let u = velocities[..s]
                    .iter()
                    .map(Vec::as_slice)
                    .collect::<Vec<_>>();
                let mut forces = Vec::new();
                for i in 0..s {
                    let (c, _, _) = g.convection(&velocities[i], &mut h);
                    let a = g.viscous(&velocities[i], &mut h);
                    let p = g.gradient(&pressures[i], &mut h);
                    let f = (0..g.m)
                        .map(|k| {
                            h.rows(1);
                            observer::derivative(method, &old, &u, i, k, 0.125) + c[k] - a[k] + p[k]
                        })
                        .collect::<Vec<_>>();
                    forces.push(f);
                }
                for corruption in 0..3 {
                    let mut p = pressures.clone();
                    let mut f = forces.clone();
                    if corruption == 1 {
                        for f in &mut f {
                            for x in f {
                                h.rows(1);
                                *x += 0.125;
                            }
                        }
                    }
                    let delta = if corruption == 2 {
                        let delta = (0..g.n)
                            .map(|k| {
                                h.rows(1);
                                k as f64 / 32.0
                            })
                            .collect::<Vec<_>>();
                        for (x, d) in p[0].iter_mut().zip(&delta) {
                            h.rows(1);
                            *x += d;
                        }
                        g.gradient(&delta, &mut h)
                    } else {
                        vec![0.0; g.m]
                    };
                    let pairs = (0..s)
                        .map(|i| (&velocities[i][..], &p[i][..]))
                        .collect::<Vec<_>>();
                    let f = f.iter().map(Vec::as_slice).collect::<Vec<_>>();
                    let o = observer::assess(g, method, &old, &pairs, &f, 0.125, &mut h);
                    momentum_rows += s * g.m;
                    for (i, stage) in o.stages.iter().enumerate() {
                        for (k, r) in stage.residual.iter().enumerate() {
                            h.rows(1);
                            assert_eq!(
                                *r,
                                match corruption {
                                    1 => -0.125,
                                    2 if i == 0 => delta[k],
                                    _ => 0.0,
                                }
                            );
                            assert_eq!(*r, stage.ordinary_residual[k]);
                        }
                        if corruption == 1 {
                            assert!(stage.exact_momentum.within(0.125));
                            assert!(
                                !stage
                                    .exact_momentum
                                    .within(f64::from_bits(0.125_f64.to_bits() - 1))
                            );
                        } else if corruption == 2 && i == 0 {
                            assert!(!stage.exact_momentum.within(0.0));
                        } else {
                            assert!(stage.exact_momentum.within(0.0));
                        }
                        assert_eq!(stage.derivative_discrepancy, 0.0);
                    }
                }
            }
            // Lower and upper cuts remain separate even on the sole V row.
            if ny >= 2 {
                let mut u = vec![0.0; g.m];
                u[g.face(1, [0, 0, 0])] = 1.0;
                u[g.face(1, [0, ny - 2, 0])] = if ny == 2 { 1.0 } else { 2.0 };
                for (side, y) in [(0, 0), (1, ny - 2)] {
                    h.rows(1);
                    momentum_rows += 1;
                    let row = g.exact_spatial(&u, &vec![0.0; g.n], 1, [0, y, 0], &h.exact, false);
                    let value = u[g.face(1, [0, y, 0])];
                    let expected = [1.0, -1.0][side] * g.volume * g.inv[1] * value * value / 4.0;
                    assert_eq!(row.cuts[side].quotient(&h.exact.word(1.0)), expected);
                }
            }
        }
        assert!(fixtures <= 128 && momentum_rows <= 4096);
        eprintln!(
            "EXACT_PHASE_A scalar_fixtures={fixtures} momentum_rows={momentum_rows} logical_entries={} primitives={} native=0",
            h.units,
            h.exact.counts().0
        );
    }

    fn captured(
        path: &Path,
        h: &mut Harness,
        bytes: &mut usize,
        words: &mut usize,
    ) -> BTreeMap<String, Vec<f64>> {
        let size = fs::metadata(path).unwrap().len() as usize;
        assert!(*bytes + size <= 837_969);
        *bytes += size;
        // The one admitted read. No numerical hash scan occurs here.
        let data = fs::read(path).unwrap();
        assert_eq!(data.len(), size);
        let mut at = 0;
        let mut fields = BTreeMap::new();
        fn integer(data: &[u8], at: &mut usize) -> usize {
            let value = usize::try_from(u64::from_le_bytes(data[*at..*at + 8].try_into().unwrap()))
                .unwrap();
            *at += 8;
            value
        }
        while at < data.len() {
            let len = integer(&data, &mut at);
            let name = std::str::from_utf8(&data[at..at + len]).unwrap().to_owned();
            at += len;
            let n = integer(&data, &mut at);
            assert!(*words + n <= 104_708);
            *words += n;
            let values = data[at..at + 8 * n]
                .as_chunks::<8>()
                .0
                .iter()
                .map(|chunk| {
                    h.rows(1);
                    f64::from_bits(u64::from_le_bytes(*chunk))
                })
                .collect();
            at += 8 * n;
            assert!(fields.insert(name, values).is_none());
        }
        assert_eq!(at, data.len());
        fields
    }

    #[test]
    #[ignore = "one captured replay requires the parent's explicit repair admission"]
    fn exact_captured_failed_candidate_replay() {
        assert_eq!(
            std::env::var("NAVIER_CHANNEL3_EXACT_REPLAY").unwrap(),
            "one-zero-native-failed-candidate-837969"
        );
        let output =
            std::path::PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_REPAIR_OUTPUT").unwrap());
        fs::create_dir(&output).unwrap();
        let mut h = Harness::new(1_000_000, 8_000_000);
        h.exact = Work::new(8_000_000);
        h.admit(220_000);
        let root = Path::new(
            "/private/tmp/navier-channel3-qualification-bdiKIPxg/campaign-histories/Autonomous-n16-RadauIIA-s64-d64-tight",
        );
        let (mut bytes, mut scalar_words) = (0, 0);
        let input = captured(
            &root.join("input-0000.bin"),
            &mut h,
            &mut bytes,
            &mut scalar_words,
        );
        let stage = captured(
            &root.join("stage-0000.bin"),
            &mut h,
            &mut bytes,
            &mut scalar_words,
        );
        let op = crate::operator(
            [16; 3],
            [2.0 * std::f64::consts::PI, 1.0, 2.0 * std::f64::consts::PI],
            0.15,
        );
        // Only stored geometry words are read; no native equation or solve runs.
        let g = Grid::new(&op);
        let dt = input["times"][3];
        assert_eq!(dt, 1.0 / 512.0);
        let old = &input["source_u"];
        let u = [&stage["stage0_u"][..], &stage["stage1_u"][..]];
        let mut log = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(output.join("replay.txt"))
            .unwrap();
        writeln!(log, "grid={g:?} dt_bits={:016x} limit_bits={:016x} native_receipt_maxima=[4.841548760142047e-13,9.17159102866467e-13]", dt.to_bits(), 1e-12_f64.to_bits()).unwrap();
        let mut classifications = Vec::new();
        let (mut momentum_rows, mut continuity_rows) = (0, 0);
        for i in 0..2 {
            let p = &stage[&format!("stage{i}_p")];
            let force = &input[&format!("force{i}")];
            let denominator = h.exact.word(dt).integer(2);
            let mut max = Maximum::new(denominator.copy());
            let mut c_difference = Maximum::new(h.exact.word(1.0));
            let (mut derivative_difference, mut residual_difference) = (0.0_f64, 0.0_f64);
            let mut rows = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(output.join(format!("stage{i}-exact-rows.tsv")))
                .unwrap();
            writeln!(rows, "face\tH\tresidual_bits\tordinary_residual_bits\texact_derivative_bits\tc_average_difference").unwrap();
            g.each(|k, a, q| {
                h.rows(1);
                momentum_rows += 1;
                let n =
                    observer::exact_numerator(ChannelMethod3::RadauIIA, old[k], &u, i, k, &h.exact);
                let spatial = g.exact_spatial(u[i], p, a, q, &h.exact, true);
                let scaled = observer::exact_h(&n, &spatial, force[k], &denominator, &h.exact);
                let r = scaled.quotient(&denominator);
                let derivative = n.quotient(&denominator);
                let ordinary_derivative =
                    observer::derivative(ChannelMethod3::RadauIIA, old, &u, i, k, dt);
                let ordinary_r = stage[&format!("stage{i}_r")][k];
                derivative_difference = derivative_difference
                    .max(observer::discrepancy(ordinary_derivative, derivative));
                residual_difference = residual_difference.max(observer::discrepancy(ordinary_r, r));
                let cd = spatial
                    .rounded_average_convection
                    .as_ref()
                    .unwrap()
                    .sub(&spatial.convection);
                h.rows(1);
                writeln!(
                    rows,
                    "{k}\t{}\t{:016x}\t{:016x}\t{:016x}\t{}",
                    scaled.description(),
                    r.to_bits(),
                    ordinary_r.to_bits(),
                    derivative.to_bits(),
                    cd.description()
                )
                .unwrap();
                max.update(scaled, k);
                c_difference.update(cd, k);
            });
            rows.flush().unwrap();
            let mut dmax = Maximum::new(h.exact.word(1.0));
            let mut d_difference = 0.0_f64;
            for z in 0..16 {
                for y in 0..16 {
                    for x in 0..16 {
                        h.rows(1);
                        continuity_rows += 1;
                        let q = [x, y, z];
                        let d = g.exact_divergence(u[i], q, &h.exact);
                        d_difference = d_difference.max(
                            (d.quotient(&h.exact.word(1.0))
                                - stage[&format!("stage{i}_d")][g.cell(q)])
                            .abs(),
                        );
                        dmax.update(d, g.cell(q));
                    }
                }
            }
            let pass = max.within(1e-12);
            classifications.push(pass);
            writeln!(log, "stage={i} exact_pass={pass} exact_max={:.17e} {} divergence_max={:.17e} derivative_discrepancy={derivative_difference:.17e} residual_discrepancy={residual_difference:.17e} rounded_average_C_difference={:.17e} {} divergence_discrepancy={d_difference:.17e}", max.readout().abs(), max.description(), dmax.readout().abs(), c_difference.readout().abs(), c_difference.description()).unwrap();
            log.flush().unwrap();
        }
        assert_eq!(bytes, 837_969);
        assert_eq!(scalar_words, 104_708);
        assert_eq!(momentum_rows, 24_064);
        assert_eq!(continuity_rows, 8192);
        writeln!(log, "classifications={classifications:?} bytes={bytes} scalar_words={scalar_words} momentum_rows={momentum_rows} continuity_rows={continuity_rows} logical_entries={} primitives={} native=0", h.units, h.exact.counts().0).unwrap();
        log.flush().unwrap();
        eprintln!(
            "EXACT_PHASE_B classifications={classifications:?} bytes={bytes} scalar_words={scalar_words} momentum_rows={momentum_rows} continuity_rows={continuity_rows} logical_entries={} primitives={} native=0",
            h.units,
            h.exact.counts().0
        );
        assert!(
            classifications.into_iter().all(|pass| pass),
            "captured exact original equation refused"
        );
    }
}

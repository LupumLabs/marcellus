use super::*;
use std::sync::atomic::{AtomicU64, Ordering};
use std::{
    cell::RefCell,
    fs::OpenOptions,
    io::{self, Write},
    path::PathBuf,
    rc::Rc,
};

pub const SMALL_PRODUCTION_CAP: u64 = 50_000_000;
pub const SMALL_HARNESS_CAP: u64 = 200_000_000;
pub const SMALL_SLOTS: usize = 4_000_000;
pub const HISTORICAL_ADMITTED_NATIVE: u64 = 21_951_771;
pub const ADMITTED_NATIVE: u64 = 27_680_537;
pub const ADMITTED_HARNESS: u64 = 81_742_568;
static SPENT: AtomicU64 = AtomicU64::new(0);

/// Units are coordinate row visits, dense scalar entries, analytic term
/// evaluations and quadrature point evaluations. They are not FLOPs.
#[derive(Default, Debug)]
pub(super) struct Harness {
    pub units: u64,
    pub cap: u64,
    pub peak_slots: usize,
    pub slot_cap: usize,
    pub exact: exact::Work,
    pub debit_path: Option<PathBuf>,
}
impl Harness {
    pub fn small() -> Self {
        Self {
            cap: ADMITTED_HARNESS,
            slot_cap: SMALL_SLOTS,
            units: 0,
            peak_slots: 0,
            exact: exact::Work::new(ADMITTED_HARNESS * 512),
            debit_path: None,
        }
    }
    pub fn new(cap: u64, slot_cap: usize) -> Self {
        Self {
            cap,
            slot_cap,
            units: 0,
            peak_slots: 0,
            exact: exact::Work::new(cap.checked_mul(512).unwrap()),
            debit_path: None,
        }
    }
    pub fn rows(&mut self, n: usize) {
        self.units = self.units.checked_add(n as u64).unwrap();
        assert!(
            self.units <= self.cap,
            "harness units {} > {}",
            self.units,
            self.cap
        );
    }
    pub fn admit(&mut self, n: usize) {
        assert!(n <= self.slot_cap, "live slots {n} > {}", self.slot_cap);
        self.peak_slots = self.peak_slots.max(n);
    }
    pub fn zeros(&mut self, n: usize) -> Vec<f64> {
        assert!(n <= self.slot_cap);
        let mut v = Vec::new();
        v.try_reserve_exact(n).expect("harness allocation");
        v.resize(n, 0.0);
        v
    }
    pub fn copy(&mut self, values: &[f64]) -> Vec<f64> {
        let mut v = self.zeros(values.len());
        v.copy_from_slice(values);
        self.rows(values.len());
        v
    }
}
impl Drop for Harness {
    fn drop(&mut self) {
        let (primitives, bytes, bits) = self.exact.counts();
        if let Some(path) = &self.debit_path {
            let _ = std::fs::write(
                path,
                format!(
                    "logical={} dyadic={} peak_slots={} exact_reserved_bytes={} width_bound_bits={}\n",
                    self.units, primitives, self.peak_slots, bytes, bits
                ),
            );
        }
        eprintln!(
            "DYADIC_DEBIT primitives={primitives} peak_reserved_bytes={bytes} widest_bits={bits}"
        );
        eprintln!(
            "HARNESS_DEBIT units={} peak_slots={} admitted_entries={} slot_cap={}",
            self.units, self.peak_slots, self.cap, self.slot_cap
        );
    }
}

#[derive(Clone)]
pub(super) struct NumericalIo(Rc<RefCell<IoCounts>>);
struct IoCounts {
    read: u64,
    hashed: u64,
    cap: u64,
    log: std::fs::File,
    events: usize,
}
impl NumericalIo {
    pub fn new(path: PathBuf, cap: u64) -> io::Result<Self> {
        Ok(Self(Rc::new(RefCell::new(IoCounts {
            read: 0,
            hashed: 0,
            cap,
            events: 0,
            log: OpenOptions::new().write(true).create_new(true).open(path)?,
        }))))
    }
    /// One payload read, with one digest over those same bytes. Reserve before
    /// I/O; failed or interrupted reads retain their whole file allowance.
    pub fn payload(&self, bytes: u64, label: &str) -> io::Result<()> {
        let mut c = self.0.borrow_mut();
        if c.events >= 4096 || label.len() > 80 {
            return Err(io::Error::other("numeric I/O ledger admission"));
        }
        let read = c
            .read
            .checked_add(bytes)
            .ok_or_else(|| io::Error::other("numeric read overflow"))?;
        let hashed = c
            .hashed
            .checked_add(bytes)
            .ok_or_else(|| io::Error::other("numeric hash overflow"))?;
        if read > c.cap || hashed > c.cap {
            return Err(io::Error::other("numeric I/O admission"));
        }
        c.read = read;
        c.hashed = hashed;
        c.events += 1;
        writeln!(
            c.log,
            "RESERVE bytes={bytes} read={read} hashed={hashed} label={label}"
        )?;
        c.log.flush()
    }
    pub fn counts(&self) -> (u64, u64) {
        let c = self.0.borrow();
        (c.read, c.hashed)
    }
}

/// Failed attempts retain their full admitted allowance unless explicitly
/// reconciled from the surviving budget. Serial test execution is prescribed.
pub(super) struct Native {
    pub budget: ChannelBudget3,
    reservation: u64,
    reconciled: bool,
}
impl Native {
    pub fn new(bound: u64) -> Self {
        let old = SPENT.fetch_add(bound, Ordering::SeqCst);
        assert!(
            old.checked_add(bound).unwrap() <= SMALL_PRODUCTION_CAP,
            "small native cap"
        );
        Self {
            budget: ChannelBudget3::new(bound),
            reservation: bound,
            reconciled: false,
        }
    }
    pub fn finish(mut self, label: &str) -> u64 {
        let spent = self.reservation - self.budget.remaining();
        SPENT.fetch_sub(self.budget.remaining(), Ordering::SeqCst);
        self.reconciled = true;
        eprintln!(
            "NATIVE_DEBIT label={label} admitted={} spent={spent} cumulative={}",
            self.reservation,
            SPENT.load(Ordering::SeqCst)
        );
        spent
    }
}
impl Drop for Native {
    fn drop(&mut self) {
        if !self.reconciled {
            eprintln!(
                "NATIVE_UNRECONCILED admitted={} retained={} cumulative={}",
                self.reservation,
                self.reservation,
                SPENT.load(Ordering::SeqCst)
            );
        }
    }
}

pub fn linear(shape: [usize; 3], s: u64) -> u64 {
    let [nx, ny, nz] = shape.map(|v| v as u64);
    let n = nx * ny * nz;
    let b = 4 * s + 1;
    let rows = s * (4 * ny - 1);
    nx * nz * rows * (2 * b * b + 8 * b + 32)
        + (32 * s + 16) * n
        + ((3 + 7 * s) * ny - (1 + 2 * s)) * (nx + nz)
}
/// The original producer's bound, retained only to authenticate old receipts.
pub fn historical_nonlinear(shape: [usize; 3], s: u64, it: u64) -> u64 {
    let [nx, ny, nz] = shape.map(|v| v as u64);
    let n = nx * ny * nz;
    let m = nx * nz * (3 * ny - 1);
    let e = if ny == 1 { 2 * m } else { 3 * m - nx * nz };
    (3 + 2 * s) * m + s * n + it * (linear(shape, s) + s * e + (2 + 4 * s) * m + s * n)
}
pub fn nonlinear(shape: [usize; 3], s: u64, it: u64) -> u64 {
    let [nx, ny, nz] = shape.map(|v| v as u64);
    let n = nx * ny * nz;
    let m = nx * nz * (3 * ny - 1);
    // One total mixed correction, including both pressure-gauge traversals.
    let correction =
        linear(shape, s) + (2 + 8 * s) * m + 8 * s * n + s * ny * (nx + nz) + 2 * s * ny + 12 * s;
    historical_nonlinear(shape, s, it) + correction
}
pub fn assessment(shape: [usize; 3], s: u64) -> u64 {
    let [nx, ny, nz] = shape.map(|v| v as u64);
    let n = nx * ny * nz;
    let m = nx * nz * (3 * ny - 1);
    (2 + 2 * s) * m + s * n
}
pub fn observer_bound(shape: [usize; 3], s: u64) -> u64 {
    let [nx, ny, nz] = shape.map(|v| v as u64);
    let n = nx * ny * nz;
    let m = nx * nz * (3 * ny - 1);
    (34 * s + 8) * m + (16 * s + 2) * n
}
pub(super) fn workspace(shape: [usize; 3], s: usize) -> (usize, usize) {
    let [nx, ny, nz] = shape;
    let n = nx * ny * nz;
    let m = nx * nz * (3 * ny - 1);
    let b = 4 * s + 1;
    let rows = s * (4 * ny - 1);
    let mut planner = rustfft::FftPlanner::<f64>::new();
    let mut scratch = 0;
    for len in [nx, nz] {
        for direction in [
            rustfft::FftDirection::Forward,
            rustfft::FftDirection::Inverse,
        ] {
            scratch = scratch.max(planner.plan_fft(len, direction).get_inplace_scratch_len());
        }
    }
    (
        (2 + 3 * s) * m
            + 3 * s * n
            + rows * (6 * b + 5)
            + 2 * (nx.max(nz) + scratch)
            + 4096
            // Four f64 slots per carried Sum, plus the correction's five
            // other cell vectors. This count is independent of native types.
            + 4 * s * m
            + 9 * s * n
            + 4096,
        scratch,
    )
}
pub(super) fn campaign_live(cases: &[campaign::Case]) -> usize {
    let retained = cases
        .iter()
        .map(|c| c.n * c.n * (4 * c.n - 1))
        .sum::<usize>();
    cases
        .iter()
        .map(|c| {
            let n = c.n.pow(3);
            let m = c.n * c.n * (3 * c.n - 1);
            let s = stages(c.method);
            let native = workspace([c.n; 3], s).0;
            let observer = (8 + (11 + 2 * usize::from(c.linear)) * s) * m + (3 + 4 * s) * n;
            let runtime =
                native + observer + 2 * (m + n) + (7 * m + n) + m + 2 * s * m + retained + 24_576;
            let compile = 16 * m + 5 * n + 16384 + retained;
            runtime.max(compile)
        })
        .max()
        .unwrap()
}

#[test]
fn frozen_production_schedule_has_independently_counted_bounds() {
    const {
        assert!(HISTORICAL_ADMITTED_NATIVE <= SMALL_PRODUCTION_CAP);
        assert!(ADMITTED_HARNESS <= SMALL_HARNESS_CAP);
    }
    for (n, be, rk) in [
        (8, 3386496, 13487232),
        (16, 27440768, 109490560),
        (24, 93003264, 371319552),
        (32, 220914432, 882283776),
    ] {
        assert_eq!(historical_nonlinear([n; 3], 1, 12), be);
        assert_eq!(historical_nonlinear([n; 3], 2, 12), rk);
    }
    let historical_bound = |c: &campaign::Case| {
        c.steps as u64
            * if c.linear {
                linear([c.n; 3], stages(c.method) as u64)
            } else {
                historical_nonlinear([c.n; 3], stages(c.method) as u64, 12)
            }
    };
    let core = campaign::schedule()
        .iter()
        .map(historical_bound)
        .sum::<u64>();
    let probes = campaign::probes().iter().map(historical_bound).sum::<u64>();
    assert_eq!(core, 238_556_040_192);
    assert_eq!(probes, 2_508_673_280);
    assert_eq!(core + probes, 241_064_713_472);
}

#[test]
fn current_refinement_cost_and_workspace_match_independent_bounds() {
    for (shape, be, rk, be_slots, rk_slots) in [
        ([8; 3], 3_673_324, 14_620_776, 28_685, 47_706),
        ([16; 3], 29_763_660, 118_690_104, 167_869, 306_474),
        ([24; 3], 100_874_796, 402_515_592, 545_517, 1_005_562),
        ([32; 3], 239_610_508, 956_404_824, 1_281_437, 2_366_154),
        ([3, 1, 4], 68_158, 267_726, 8_665, 9_226),
        ([3, 2, 4], 157_517, 622_343, 9_273, 10_562),
        ([3, 3, 4], 246_732, 976_672, 9_881, 11_898),
        ([3, 5, 4], 425_162, 1_685_330, 11_097, 14_570),
        ([37, 2, 3], 1_451_381, 5_746_979, 16_170, 23_300),
    ] {
        assert_eq!(nonlinear(shape, 1, 12), be);
        assert_eq!(nonlinear(shape, 2, 12), rk);
        let op = operator(shape, [6.0, 1.0, 6.0], 0.15);
        assert_eq!(
            op.transport_cost(ChannelMethod3::BackwardEuler, 12)
                .unwrap()
                .worst_case_operations,
            be
        );
        assert_eq!(
            op.transport_cost(ChannelMethod3::RadauIIA, 12)
                .unwrap()
                .worst_case_operations,
            rk
        );
        for (method, s, slots) in [
            (ChannelMethod3::BackwardEuler, 1, be_slots),
            (ChannelMethod3::RadauIIA, 2, rk_slots),
        ] {
            let (workspace, scratch) = workspace(shape, s);
            let minimum = op
                .transport_cost(method, 12)
                .unwrap()
                .minimum_workspace_values;
            assert_eq!(minimum, slots);
            assert_eq!(workspace, minimum + 2 * scratch);
            eprintln!(
                "CURRENT_NATIVE_STORAGE shape={shape:?} method={method:?} actual_fft_scratch={scratch} values={workspace}"
            );
        }
    }
    let core = campaign::schedule().iter().map(|c| c.bound()).sum::<u64>();
    assert_eq!(core, 258_503_401_072);
    let probes = campaign::probes().iter().map(|c| c.bound()).sum::<u64>();
    assert_eq!(probes, 2_719_453_312);
    assert_eq!(core + probes, 261_222_854_384);
    let harness = campaign::schedule()
        .iter()
        .chain(campaign::probes().iter())
        .map(|c| c.harness_bound())
        .sum::<u64>();
    let bytes = campaign::schedule()
        .iter()
        .chain(campaign::probes().iter())
        .map(|c| c.field_bytes())
        .sum::<u64>();
    let live = campaign_live(&campaign::schedule());
    let probe_live = campaign_live(&campaign::probes());
    assert!(live <= 8_000_000 && probe_live <= 8_000_000);
    eprintln!(
        "CURRENT_RESOURCES core={core} probes={probes} total={} harness_entries={harness} artifact_bytes={bytes} history_live_bound={live} probe_live_bound={probe_live} live_slots=8000000",
        core + probes
    );
}

#[test]
fn current_default_native_reservations_fit_small_cap() {
    let dense = [1, 2, 3, 5]
        .into_iter()
        .map(|ny| nonlinear([3, ny, 4], 1, 12) + nonlinear([3, ny, 4], 2, 12))
        .sum::<u64>();
    // Thirteen history allowances (including the two-call cancellation
    // budget), plus four count/clock/source-divergence allowances, one short.
    let lifecycle = 17 * nonlinear([3, 3, 4], 2, 12) - 1
        + 3 * nonlinear([3, 1, 4], 2, 12)
        + nonlinear([37, 2, 3], 2, 12);
    let measurements = linear([3, 3, 4], 2)
        + 3 * assessment([3, 3, 4], 2)
        + [1, 2, 3, 5]
            .into_iter()
            .map(|ny| assessment([3, ny, 4], 1))
            .sum::<u64>()
        + assessment([3; 3], 1)
        + assessment([3, 1, 4], 1);
    assert_eq!(dense, 4_449_640);
    assert_eq!(measurements, 77_317);
    let total = dense + lifecycle + measurements;
    assert_eq!(total, ADMITTED_NATIVE);
    assert!(total <= SMALL_PRODUCTION_CAP);
    eprintln!("CURRENT_DEFAULT_NATIVE reservation_bound={total} cap={SMALL_PRODUCTION_CAP}");
}

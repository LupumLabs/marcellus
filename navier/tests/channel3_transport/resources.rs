use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

pub const SMALL_PRODUCTION_CAP: u64 = 50_000_000;
pub const SMALL_SLOTS: usize = 4_000_000;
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
}
impl Harness {
    pub fn small() -> Self {
        Self {
            cap: ADMITTED_HARNESS,
            slot_cap: SMALL_SLOTS,
            units: 0,
            peak_slots: 0,
            exact: exact::Work::new(ADMITTED_HARNESS * 512),
        }
    }
    pub fn new(cap: u64, slot_cap: usize) -> Self {
        Self {
            cap,
            slot_cap,
            units: 0,
            peak_slots: 0,
            exact: exact::Work::new(cap.checked_mul(512).unwrap()),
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
}
impl Drop for Harness {
    fn drop(&mut self) {
        let (primitives, bytes, bits) = self.exact.counts();
        eprintln!(
            "DYADIC_DEBIT primitives={primitives} peak_reserved_bytes={bytes} widest_bits={bits}"
        );
        eprintln!(
            "HARNESS_DEBIT units={} peak_slots={} admitted_entries={} slot_cap={}",
            self.units, self.peak_slots, self.cap, self.slot_cap
        );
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
/// The bound before the one mixed correction.
fn uncorrected_nonlinear(shape: [usize; 3], s: u64, it: u64) -> u64 {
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
    uncorrected_nonlinear(shape, s, it) + correction
}
pub fn assessment(shape: [usize; 3], s: u64) -> u64 {
    let [nx, ny, nz] = shape.map(|v| v as u64);
    let n = nx * ny * nz;
    let m = nx * nz * (3 * ny - 1);
    (2 + 2 * s) * m + s * n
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

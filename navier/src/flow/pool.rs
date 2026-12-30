//! Persistent worker pool for multi-threaded time steps without per-step thread spawns
//! or heap allocations.
use std::{
    any::Any,
    collections::TryReserveError,
    io,
    panic::{AssertUnwindSafe, catch_unwind, resume_unwind},
    sync::{
        Arc, Condvar, Mutex, RwLock,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
    thread::{self, Builder, JoinHandle},
};

use navier_core::staggered::{
    Cells, CellsSlab, ExactSum, FacesSlab, Layout, Velocity, Wall, WalledBounds, add_convection,
    add_viscosity, divergence, subtract_gradient, velocity_squares_in,
};
use rustfft::num_complex::Complex64;

use super::{
    Checked, Equations, ONE_LAYOUT, StageForcing,
    poisson::{Hand, Poisson},
    rk3::Stage,
    scalar::Carried,
    step::{LayerSums, StepSums, change},
    threads::thickness,
};

/// Parameters of one parallel phase. Strictly `Copy` so dispatching allocates nothing.
#[derive(Clone, Copy)]
pub(super) enum Phase<const D: usize> {
    WallBounds {
        stage: Stage,
        neutral: f64,
    },
    RateAndScalar {
        stage: Stage,
        drive: [f64; D],
        neutral: f64,
        dt: f64,
    },
    VelocityUpdate {
        stage: Stage,
        dt: f64,
    },
    AnalysePlanes,
    GatherFirst,
    ScatterFirst,
    SubtractGradient,
    TabulateChange,
    TabulateKinetic,
}

/// Flow fields borrowed by value for the duration of a single multi-threaded step and
/// restored unconditionally by [`Session::drop`].
pub(super) struct StepContext<const D: usize> {
    pub(super) equations: Equations<D>,
    pub(super) velocity: Velocity<D>,
    pub(super) stage: Velocity<D>,
    pub(super) pressure: Cells<D>,
    pub(super) carried: Option<Carried<D>>,
}

/// Scalar slabs and per-thread scalar scratch, allocated only once a scalar is attached.
struct ScalarStorage<const D: usize> {
    slabs: Vec<Mutex<CellsSlab<D>>>,
    rates: Vec<Mutex<CellsSlab<D>>>,
}

impl<const D: usize> ScalarStorage<D> {
    fn new(layout: &Layout<D>, threads: usize) -> Result<Self, TryReserveError> {
        let layers = layout.cells()[0];
        let step = thickness(layers, threads);
        let count = layers.div_ceil(step);

        let mut slabs = Vec::new();
        slabs.try_reserve_exact(count)?;
        for start in (0..layers).step_by(step) {
            let range = start..layers.min(start + step);
            slabs.push(Mutex::new(CellsSlab::zeros(layout, range)?));
        }

        let mut rates = Vec::new();
        rates.try_reserve_exact(threads)?;
        for _ in 0..threads {
            rates.push(Mutex::new(CellsSlab::zeros(layout, 0..step.min(layers))?));
        }

        // Touch locks once during setup so lazy platform lock allocations never occur on
        // the first step.
        for slab in &slabs {
            drop(slab.lock());
        }
        for rate in &rates {
            drop(rate.lock());
        }

        Ok(Self { slabs, rates })
    }
}

struct PoolStorage<const D: usize> {
    rate_slabs: Vec<Mutex<FacesSlab<D>>>,
    stage_slabs: Vec<Mutex<FacesSlab<D>>>,
    pressure_slabs: Vec<RwLock<CellsSlab<D>>>,
    scalar: RwLock<Option<ScalarStorage<D>>>,
    sums_slabs: Vec<Mutex<Vec<LayerSums<D>>>>,
    step_sums: Vec<Mutex<Vec<StepSums>>>,
    /// One pair of exact extrema per axis, shared only at the end of a bounds scan.
    bounds: Mutex<Vec<WalledBounds>>,
    turned_batches: Vec<RwLock<Vec<Complex64>>>,
}

struct Shared<const D: usize> {
    /// Per-worker dispatch epoch so only active workers are woken on narrow phases.
    worker_epochs: Vec<AtomicUsize>,
    #[cfg(test)]
    worker_wakeups: Vec<AtomicUsize>,
    next: AtomicUsize,
    total_parts: AtomicUsize,
    remaining: AtomicUsize,
    ready: AtomicUsize,
    shutdown: AtomicBool,
    /// Pool-owned completion signal so no caller `Thread` handle is retained across steps.
    done_lock: Mutex<()>,
    done_cv: Condvar,
    phase: Mutex<Option<Phase<D>>>,
    panic: Mutex<Option<Box<dyn Any + Send + 'static>>>,
    #[cfg(test)]
    inject_panic_worker: AtomicUsize,
    #[cfg(test)]
    inject_panic_main: AtomicBool,
    /// Always holds exactly one `PoolStorage`, allocated fallibly before `Arc::new`.
    storage: Vec<PoolStorage<D>>,
    /// Capacity 1, allocated fallibly; holds the active `StepContext` during a `Session`.
    context: RwLock<Vec<StepContext<D>>>,
}

/// Reusable worker pool owned by a [`super::Workspace`] when stepping on more than one
/// thread. Joins all worker threads cleanly on drop.
pub(super) struct Pool<const D: usize> {
    threads: usize,
    shared: Arc<Shared<D>>,
    workers: Vec<JoinHandle<()>>,
    main_hand: Hand,
}

/// Fallibly allocated pool storage ready to spawn workers once any replaced pool has
/// joined its old workers.
pub(super) struct PreparedPool<const D: usize> {
    threads: usize,
    shared: Arc<Shared<D>>,
    workers: Vec<JoinHandle<()>>,
    main_hand: Hand,
    worker_hands: Vec<Hand>,
}

/// RAII guard that moves flow fields into the pool for one step and restores them on exit
/// or unwind.
pub(super) struct Session<'a, const D: usize> {
    pool: &'a mut Pool<D>,
    equations: &'a mut Checked<Equations<D>>,
    velocity: &'a mut Checked<Velocity<D>>,
    stage: &'a mut Checked<Velocity<D>>,
    pressure: &'a mut Checked<Cells<D>>,
    carried: &'a mut Option<Carried<D>>,
    turned: &'a mut Vec<Vec<Complex64>>,
    completed: bool,
}

impl<const D: usize> Pool<D> {
    /// Allocates all per-part slabs and per-thread scratch fallibly and spawns worker
    /// threads. If the OS refuses to spawn a worker, the started workers and the calling
    /// thread still complete every part.
    pub(super) fn new(
        layout: &Layout<D>,
        poisson: &Poisson<D>,
        threads: usize,
        with_scalar: bool,
        walled_force: bool,
    ) -> Result<Self, TryReserveError> {
        Ok(Self::prepare(layout, poisson, threads, with_scalar, walled_force)?.start())
    }

    /// Allocates all per-part slabs and per-thread scratch fallibly without spawning any
    /// worker threads yet, so callers replacing an existing pool can join old workers first.
    /// Scalar slabs and per-thread scalar scratch are allocated only when `with_scalar` is
    /// true.
    pub(super) fn prepare(
        layout: &Layout<D>,
        poisson: &Poisson<D>,
        threads: usize,
        with_scalar: bool,
        walled_force: bool,
    ) -> Result<PreparedPool<D>, TryReserveError> {
        debug_assert!(threads > 1);
        let layers = layout.cells()[0];
        let step = thickness(layers, threads);
        let count = layers.div_ceil(step);
        let batches = poisson.batches();

        let mut hands = poisson.hands(threads)?;
        let scalar = if with_scalar {
            Some(ScalarStorage::new(layout, threads)?)
        } else {
            None
        };

        let mut rate_slabs = Vec::new();
        let mut stage_slabs = Vec::new();
        let mut pressure_slabs = Vec::new();
        let mut sums_slabs = Vec::new();
        let mut step_sums = Vec::new();
        let mut turned_batches = Vec::new();
        rate_slabs.try_reserve_exact(count)?;
        stage_slabs.try_reserve_exact(count)?;
        pressure_slabs.try_reserve_exact(count)?;
        sums_slabs.try_reserve_exact(count)?;
        step_sums.try_reserve_exact(threads)?;
        turned_batches.try_reserve_exact(batches)?;

        for start in (0..layers).step_by(step) {
            let range = start..layers.min(start + step);
            let len = range.end - range.start;
            rate_slabs.push(Mutex::new(FacesSlab::zeros(layout, range.clone())?));
            stage_slabs.push(Mutex::new(FacesSlab::zeros(layout, range.clone())?));
            pressure_slabs.push(RwLock::new(CellsSlab::zeros(layout, range)?));
            let mut sums = Vec::new();
            sums.try_reserve_exact(len)?;
            sums.resize(len, LayerSums::default());
            sums_slabs.push(Mutex::new(sums));
        }
        for _ in 0..threads {
            let mut slot = Vec::new();
            slot.try_reserve_exact(1)?;
            slot.push(StepSums::ZERO);
            step_sums.push(Mutex::new(slot));
        }
        for _ in 0..batches {
            turned_batches.push(RwLock::new(Vec::new()));
        }

        let mut bounds = Vec::new();
        if walled_force {
            reserve_bounds::<D>(&mut bounds)?;
        }
        let mut storage = Vec::new();
        storage.try_reserve_exact(1)?;
        storage.push(PoolStorage {
            rate_slabs,
            stage_slabs,
            pressure_slabs,
            scalar: RwLock::new(scalar),
            sums_slabs,
            step_sums,
            bounds: Mutex::new(bounds),
            turned_batches,
        });

        let mut context = Vec::new();
        context.try_reserve_exact(1)?;

        let mut workers = Vec::new();
        workers.try_reserve_exact(threads - 1)?;

        let mut worker_epochs = Vec::new();
        worker_epochs.try_reserve_exact(threads - 1)?;
        for _ in 0..threads - 1 {
            worker_epochs.push(AtomicUsize::new(0));
        }

        #[cfg(test)]
        let worker_wakeups = {
            let mut wakeups = Vec::new();
            wakeups.try_reserve_exact(threads - 1)?;
            for _ in 0..threads - 1 {
                wakeups.push(AtomicUsize::new(0));
            }
            wakeups
        };

        // Size-limit probe before `Arc::new` and lazy platform lock initialization; does not
        // eliminate concurrent global OOM, but fails closed under per-allocation size caps.
        let mut probe = Vec::<u8>::new();
        probe.try_reserve_exact((size_of::<Shared<D>>() + 64).max(256))?;
        drop(probe);

        let shared = Arc::new(Shared {
            worker_epochs,
            #[cfg(test)]
            worker_wakeups,
            next: AtomicUsize::new(0),
            total_parts: AtomicUsize::new(0),
            remaining: AtomicUsize::new(0),
            ready: AtomicUsize::new(0),
            shutdown: AtomicBool::new(false),
            done_lock: Mutex::new(()),
            done_cv: Condvar::new(),
            phase: Mutex::new(None),
            panic: Mutex::new(None),
            #[cfg(test)]
            inject_panic_worker: AtomicUsize::new(0),
            #[cfg(test)]
            inject_panic_main: AtomicBool::new(false),
            storage,
            context: RwLock::new(context),
        });

        // Touch locks and condvar once during setup so lazy platform lock allocations never
        // happen on the first step.
        drop(shared.context.read());
        drop(shared.done_lock.lock());
        shared.done_cv.notify_one();
        drop(shared.phase.lock());
        drop(shared.panic.lock());
        let storage = &shared.storage[0];
        drop(storage.scalar.read());
        for slab in &storage.rate_slabs {
            drop(slab.lock());
        }
        for slab in &storage.stage_slabs {
            drop(slab.lock());
        }
        for slab in &storage.pressure_slabs {
            drop(slab.read());
        }
        for slab in &storage.sums_slabs {
            drop(slab.lock());
        }
        drop(storage.bounds.lock());
        for slot in &storage.step_sums {
            drop(slot.lock());
        }
        for batch in &storage.turned_batches {
            drop(batch.read());
        }

        let main_hand = hands.remove(0);

        Ok(PreparedPool {
            threads,
            shared,
            workers,
            main_hand,
            worker_hands: hands,
        })
    }

    /// Allocates scalar slabs and per-thread scalar scratch lazily when a scalar is
    /// attached to a flow that already owns a worker pool.
    pub(super) fn ensure_scalar(&mut self, layout: &Layout<D>) -> Result<(), TryReserveError> {
        let mut slot = self.shared.storage[0]
            .scalar
            .write()
            .unwrap_or_else(|e| e.into_inner());
        if slot.is_none() {
            *slot = Some(ScalarStorage::new(layout, self.threads)?);
        }
        Ok(())
    }

    pub(super) fn ensure_bounds(&mut self) -> Result<(), TryReserveError> {
        let mut bounds = self.shared.storage[0]
            .bounds
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        reserve_bounds::<D>(&mut bounds)
    }

    /// Updates one no-slip wall's tangential velocity across all pre-allocated pool slabs
    /// without allocating. Call only between steps while workers are parked.
    pub(super) fn set_wall_velocity(&mut self, axis: usize, wall: Wall, velocity: [f64; D]) {
        let storage = &self.shared.storage[0];
        for slab in &storage.rate_slabs {
            slab.lock()
                .unwrap_or_else(|e| e.into_inner())
                .set_wall_velocity(axis, wall, velocity)
                .expect(ONE_LAYOUT);
        }
        for slab in &storage.stage_slabs {
            slab.lock()
                .unwrap_or_else(|e| e.into_inner())
                .set_wall_velocity(axis, wall, velocity)
                .expect(ONE_LAYOUT);
        }
        for slab in &storage.pressure_slabs {
            slab.write()
                .unwrap_or_else(|e| e.into_inner())
                .set_wall_velocity(axis, wall, velocity)
                .expect(ONE_LAYOUT);
        }
        if let Some(scalar) = &mut *storage.scalar.write().unwrap_or_else(|e| e.into_inner()) {
            for slab in &scalar.slabs {
                slab.lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .set_wall_velocity(axis, wall, velocity)
                    .expect(ONE_LAYOUT);
            }
            for rate in &scalar.rates {
                rate.lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .set_wall_velocity(axis, wall, velocity)
                    .expect(ONE_LAYOUT);
            }
        }
    }

    pub(super) fn threads(&self) -> usize {
        self.threads
    }

    pub(super) fn enter<'a>(
        &'a mut self,
        equations: &'a mut Checked<Equations<D>>,
        velocity: &'a mut Checked<Velocity<D>>,
        stage: &'a mut Checked<Velocity<D>>,
        pressure: &'a mut Checked<Cells<D>>,
        carried: &'a mut Option<Carried<D>>,
        turned: &'a mut Vec<Vec<Complex64>>,
    ) -> Session<'a, D> {
        let ctx = StepContext {
            equations: equations.take(),
            velocity: velocity.take(),
            stage: stage.take(),
            pressure: pressure.take(),
            carried: carried.take(),
        };
        {
            let mut slot = self
                .shared
                .context
                .write()
                .unwrap_or_else(|e| e.into_inner());
            slot.clear();
            slot.push(ctx);
        }
        let storage = &self.shared.storage[0];
        for (dst, src) in storage.turned_batches.iter().zip(turned.iter_mut()) {
            std::mem::swap(&mut *dst.write().unwrap_or_else(|e| e.into_inner()), src);
        }
        Session {
            pool: self,
            equations,
            velocity,
            stage,
            pressure,
            carried,
            turned,
            completed: false,
        }
    }
}

impl<const D: usize> Session<'_, D> {
    /// Collect once, after every worker has finished its final slab.
    /// Keep the assembled walls for commit even during an unrelated unwind.
    pub(super) fn finish(mut self, totals: &mut StepSums) {
        for slot in &self.pool.shared.storage[0].step_sums {
            let slot = slot.lock().unwrap_or_else(|e| e.into_inner());
            totals.merge(&slot[0]);
        }
        self.completed = true;
    }

    pub(super) fn with_context<R>(&mut self, f: impl FnOnce(&mut StepContext<D>) -> R) -> R {
        let mut slot = self
            .pool
            .shared
            .context
            .write()
            .unwrap_or_else(|e| e.into_inner());
        f(&mut slot[0])
    }

    pub(super) fn run(&mut self, phase: Phase<D>) {
        let shared = &self.pool.shared;
        let storage = &shared.storage[0];
        if matches!(phase, Phase::WallBounds { .. }) {
            storage
                .bounds
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .fill(WalledBounds::EMPTY);
        }
        let total = match phase {
            Phase::GatherFirst => storage.turned_batches.len(),
            _ => storage.rate_slabs.len(),
        };
        let active_workers = self.pool.workers.len().min(total.saturating_sub(1));
        if active_workers == 0 {
            shared.next.store(0, Ordering::Relaxed);
            shared.total_parts.store(total, Ordering::Relaxed);
            execute_parts(shared, 0, phase, &mut self.pool.main_hand);
            return;
        }

        *shared.phase.lock().unwrap_or_else(|e| e.into_inner()) = Some(phase);
        shared.next.store(0, Ordering::Relaxed);
        shared.total_parts.store(total, Ordering::Relaxed);
        shared.remaining.store(active_workers, Ordering::Release);
        for (worker, epoch) in self.pool.workers[..active_workers]
            .iter()
            .zip(&shared.worker_epochs[..active_workers])
        {
            epoch.fetch_add(1, Ordering::Release);
            worker.thread().unpark();
        }

        let main_result = catch_unwind(AssertUnwindSafe(|| {
            execute_parts(shared, 0, phase, &mut self.pool.main_hand);
        }));

        if shared.remaining.load(Ordering::Acquire) != 0 {
            let mut guard = shared.done_lock.lock().unwrap_or_else(|e| e.into_inner());
            while shared.remaining.load(Ordering::Acquire) != 0 {
                guard = shared
                    .done_cv
                    .wait(guard)
                    .unwrap_or_else(|e| e.into_inner());
            }
        }
        *shared.phase.lock().unwrap_or_else(|e| e.into_inner()) = None;
        // Always drain any worker panic before resuming so a caught unwind never leaves a
        // stale panic payload for a later dispatch.
        let worker_panic = shared
            .panic
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take();

        if let Err(payload) = main_result {
            resume_unwind(payload);
        }
        if let Some(payload) = worker_panic {
            resume_unwind(payload);
        }
    }

    pub(super) fn collect_sums(&self, dest: &mut [LayerSums<D>]) {
        let mut offset = 0;
        for slab in &self.pool.shared.storage[0].sums_slabs {
            let sums = slab.lock().unwrap_or_else(|e| e.into_inner());
            dest[offset..offset + sums.len()].copy_from_slice(&sums);
            offset += sums.len();
        }
    }

    pub(super) fn assemble_stage(&mut self) {
        let storage = &self.pool.shared.storage[0];
        let mut slot = self
            .pool
            .shared
            .context
            .write()
            .unwrap_or_else(|e| e.into_inner());
        slot[0].stage.update(|faces| {
            for slab in &storage.stage_slabs {
                let slab = slab.lock().unwrap_or_else(|e| e.into_inner());
                slab.copy_into(faces).expect(ONE_LAYOUT);
            }
        });
    }

    pub(super) fn assemble_pressure(&mut self) {
        let storage = &self.pool.shared.storage[0];
        let mut slot = self
            .pool
            .shared
            .context
            .write()
            .unwrap_or_else(|e| e.into_inner());
        for slab in &storage.pressure_slabs {
            let slab = slab.read().unwrap_or_else(|e| e.into_inner());
            slab.copy_into(&mut slot[0].pressure).expect(ONE_LAYOUT);
        }
    }

    pub(super) fn assemble_scalar(&mut self) {
        let storage = &self.pool.shared.storage[0];
        let mut slot = self
            .pool
            .shared
            .context
            .write()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(carried) = &mut slot[0].carried {
            let scalar_guard = storage.scalar.read().unwrap_or_else(|e| e.into_inner());
            let scalar = scalar_guard
                .as_ref()
                .expect("scalar pool storage allocated when scalar is attached");
            let dest = carried.stage_mut();
            for slab in &scalar.slabs {
                let slab = slab.lock().unwrap_or_else(|e| e.into_inner());
                slab.copy_into(dest).expect(ONE_LAYOUT);
            }
            carried.sync_walled_from_stage();
        }
    }
}

impl<const D: usize> Drop for Session<'_, D> {
    fn drop(&mut self) {
        let storage = &self.pool.shared.storage[0];
        // Clear every worker on success, rejection and unwinding.
        for slot in &storage.step_sums {
            slot.lock().unwrap_or_else(|e| e.into_inner())[0] = StepSums::ZERO;
        }
        for (src, dst) in storage.turned_batches.iter().zip(self.turned.iter_mut()) {
            std::mem::swap(&mut *src.write().unwrap_or_else(|e| e.into_inner()), dst);
        }
        let mut slot = self
            .pool
            .shared
            .context
            .write()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(mut ctx) = slot.pop() {
            // If exiting without `finish()` (early refusal or panic), restore committed
            // scalar walls unconditionally. Using an explicit flag rather than
            // `thread::panicking()` keeps steps taken inside destructors during an outer
            // unwind consistent.
            if !self.completed
                && let Some(carried) = &mut ctx.carried
            {
                carried.restore();
            }
            self.equations.put(ctx.equations);
            self.velocity.put(ctx.velocity);
            self.stage.put(ctx.stage);
            self.pressure.put(ctx.pressure);
            *self.carried = ctx.carried;
        }
    }
}

impl<const D: usize> Drop for Pool<D> {
    fn drop(&mut self) {
        self.shared.shutdown.store(true, Ordering::Release);
        for (worker, epoch) in self.workers.iter().zip(&self.shared.worker_epochs) {
            epoch.fetch_add(1, Ordering::Release);
            worker.thread().unpark();
        }
        for worker in self.workers.drain(..) {
            let _ = worker.join();
        }
    }
}

fn worker_loop<const D: usize>(shared: &Shared<D>, worker_id: usize, hand: &mut Hand) {
    // Initialize this thread's parker before signaling startup complete.
    thread::park_timeout(std::time::Duration::ZERO);
    {
        let _guard = shared.done_lock.lock().unwrap_or_else(|e| e.into_inner());
        shared.ready.fetch_add(1, Ordering::Release);
        shared.done_cv.notify_one();
    }
    let epoch = &shared.worker_epochs[worker_id - 1];
    let mut seen = 0;
    loop {
        let mut target = epoch.load(Ordering::Acquire);
        while target == seen {
            if shared.shutdown.load(Ordering::Acquire) {
                return;
            }
            thread::park();
            target = epoch.load(Ordering::Acquire);
        }
        if shared.shutdown.load(Ordering::Acquire) {
            return;
        }
        seen = target;
        #[cfg(test)]
        shared.worker_wakeups[worker_id - 1].fetch_add(1, Ordering::Relaxed);
        let phase = *shared.phase.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(phase) = phase {
            let result = catch_unwind(AssertUnwindSafe(|| {
                execute_parts(shared, worker_id, phase, hand);
            }));
            if let Err(payload) = result {
                let mut slot = shared.panic.lock().unwrap_or_else(|e| e.into_inner());
                if slot.is_none() {
                    *slot = Some(payload);
                }
            }
        }
        if shared.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            let _guard = shared.done_lock.lock().unwrap_or_else(|e| e.into_inner());
            shared.done_cv.notify_one();
        }
    }
}

fn reserve_bounds<const D: usize>(bounds: &mut Vec<WalledBounds>) -> Result<(), TryReserveError> {
    if bounds.is_empty() {
        bounds.try_reserve_exact(D)?;
        bounds.resize(D, WalledBounds::EMPTY);
    }
    Ok(())
}

fn scan_walls<const D: usize>(
    shared: &Shared<D>,
    ctx: &StepContext<D>,
    stage: Stage,
    neutral: f64,
) {
    let body = ctx
        .equations
        .body
        .as_ref()
        .expect("wall scan requires a body force");
    let source = if matches!(stage, Stage::First) {
        &ctx.velocity
    } else {
        &ctx.stage
    };
    let carried = ctx.carried.as_ref().map(|c| (c, neutral));
    let storage = &shared.storage[0];
    let mut local = [WalledBounds::EMPTY; D];
    loop {
        let i = shared.next.fetch_add(1, Ordering::Relaxed);
        let Some(slab) = storage.rate_slabs.get(i) else {
            break;
        };
        let layers = slab.lock().unwrap_or_else(|e| e.into_inner()).layers();
        for (range, part) in local.iter_mut().zip(body.bounds(source, carried, layers)) {
            range.merge(part);
        }
    }
    // No other lock is taken while holding the reduction slot.
    let mut bounds = storage.bounds.lock().unwrap_or_else(|e| e.into_inner());
    for (range, part) in bounds.iter_mut().zip(local) {
        range.merge(part);
    }
}

fn execute_parts<const D: usize>(
    shared: &Shared<D>,
    worker_id: usize,
    phase: Phase<D>,
    hand: &mut Hand,
) {
    let storage = &shared.storage[0];
    let context_guard = shared.context.read().unwrap_or_else(|e| e.into_inner());
    let ctx = &context_guard[0];
    #[cfg(test)]
    {
        if worker_id == 0 && shared.inject_panic_main.swap(false, Ordering::AcqRel) {
            panic!("injected caller panic");
        }
        if worker_id > 0
            && shared
                .inject_panic_worker
                .compare_exchange(worker_id, 0, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
        {
            panic!("injected worker panic");
        }
    }
    if let Phase::GatherFirst = phase
        && worker_id >= ctx.equations.poisson.batches()
    {
        return;
    }

    if let Phase::WallBounds { stage, neutral } = phase {
        return scan_walls(shared, ctx, stage, neutral);
    }
    let offsets =
        if matches!(phase, Phase::RateAndScalar { .. }) && ctx.equations.has_walled_force() {
            let bounds = storage.bounds.lock().unwrap_or_else(|e| e.into_inner());
            Some(std::array::from_fn(|a| bounds[a].common_offset()))
        } else {
            None
        };
    let scalar_guard = match phase {
        Phase::RateAndScalar { .. } if ctx.carried.is_some() => {
            Some(storage.scalar.read().unwrap_or_else(|e| e.into_inner()))
        }
        _ => None,
    };
    let mut scalar_rate = scalar_guard.as_ref().map(|guard| {
        guard
            .as_ref()
            .expect("scalar pool storage allocated when scalar is attached")
            .rates[worker_id]
            .lock()
            .unwrap_or_else(|e| e.into_inner())
    });
    let mut step_slot = match phase {
        Phase::RateAndScalar { .. } | Phase::TabulateKinetic => Some(
            storage.step_sums[worker_id]
                .lock()
                .unwrap_or_else(|e| e.into_inner()),
        ),
        _ => None,
    };

    let total = shared.total_parts.load(Ordering::Relaxed);
    loop {
        let idx = shared.next.fetch_add(1, Ordering::Relaxed);
        if idx >= total {
            break;
        }
        match phase {
            Phase::WallBounds { .. } => unreachable!("wall scan has its own reduction"),
            Phase::RateAndScalar {
                stage,
                drive,
                neutral,
                dt,
            } => {
                let weight = f64::from(stage.weight());
                let source = if matches!(stage, Stage::First) {
                    &ctx.velocity
                } else {
                    &ctx.stage
                };
                let mut rate_slab = storage.rate_slabs[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                let mut sums = storage.sums_slabs[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                let mut rate = rate_slab.as_part_mut();
                let carried = ctx.carried.as_ref().map(|carried| (carried, neutral));
                let totals = &mut step_slot
                    .as_deref_mut()
                    .expect("per-worker step sums locked for RateAndScalar")[0];
                ctx.equations
                    .account(source, weight, rate.layers(), &mut sums, &mut totals.work);
                let forcing = StageForcing {
                    weight,
                    drive,
                    carried,
                    offsets: offsets.as_ref().unwrap_or(&[ExactSum::ZERO; D]),
                };
                ctx.equations
                    .push(source, forcing, &mut rate, &mut totals.work);
                add_convection(source, &mut rate).expect(ONE_LAYOUT);
                add_viscosity(source, ctx.equations.viscosity.get(), &mut rate).expect(ONE_LAYOUT);
                if let Some(carried) = &ctx.carried {
                    let scalar = scalar_guard
                        .as_ref()
                        .and_then(|guard| guard.as_ref())
                        .expect("scalar pool storage allocated when scalar is attached");
                    let mut scalar_slab =
                        scalar.slabs[idx].lock().unwrap_or_else(|e| e.into_inner());
                    let rate_buf = scalar_rate
                        .as_deref_mut()
                        .expect("per-worker scalar rate scratch locked");
                    carried.advance_slab(source, dt, stage, &mut scalar_slab, rate_buf);
                    totals.observe_scalar(stage, scalar_slab.values());
                }
            }
            Phase::VelocityUpdate { stage, dt } => {
                let rate = storage.rate_slabs[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                let mut stage_slab = storage.stage_slabs[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                let layers = stage_slab.layers();
                let mut faces = stage_slab.as_part_mut();
                let from = ctx.velocity.faces().rows_in(layers).zip(rate.rows());
                for ((_, u), ((_, from), (_, rate))) in faces.rows_mut().zip(from) {
                    stage.update(dt, u, from, rate);
                }
            }
            Phase::AnalysePlanes => {
                let mut slab = storage.pressure_slabs[idx]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                let mut part = slab.as_part_mut();
                ctx.equations.poisson.analyse_part(
                    |p| divergence(&ctx.stage, p).expect(ONE_LAYOUT),
                    &mut part,
                    hand,
                );
            }
            Phase::GatherFirst => {
                let mut lines = storage.turned_batches[idx]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                ctx.equations.poisson.gather_batch_slabs(
                    &storage.pressure_slabs,
                    idx,
                    &mut lines,
                    hand,
                );
            }
            Phase::ScatterFirst => {
                let mut slab = storage.pressure_slabs[idx]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                let mut part = slab.as_part_mut();
                ctx.equations.poisson.scatter_part_batches(
                    &storage.turned_batches,
                    &mut part,
                    hand,
                );
            }
            Phase::SubtractGradient => {
                let mut stage_slab = storage.stage_slabs[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                subtract_gradient(&ctx.pressure, stage_slab.as_part_mut()).expect(ONE_LAYOUT);
            }
            Phase::TabulateChange => {
                let mut sums = storage.sums_slabs[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner());
                let start = storage.rate_slabs[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .layers()
                    .start;
                for (offset, entry) in sums.iter_mut().enumerate() {
                    *entry = LayerSums {
                        change: change(&ctx.velocity, &ctx.stage, start + offset),
                        ..LayerSums::default()
                    };
                }
            }
            Phase::TabulateKinetic => {
                let layers = storage.rate_slabs[idx]
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .layers();
                let totals = &mut step_slot
                    .as_deref_mut()
                    .expect("per-worker step sums locked for TabulateKinetic")[0];
                totals
                    .squares
                    .merge(&velocity_squares_in(&ctx.stage, layers));
            }
        }
    }
}

impl<const D: usize> PreparedPool<D> {
    pub(super) fn start(self) -> Pool<D> {
        self.start_with(|| Ok(Builder::new()))
    }

    pub(super) fn start_with(
        mut self,
        mut builder: impl FnMut() -> io::Result<Builder>,
    ) -> Pool<D> {
        for (index, mut hand) in self.worker_hands.into_iter().enumerate() {
            let worker_id = index + 1;
            let shared = Arc::clone(&self.shared);
            let spawned = builder().and_then(|thread| {
                thread.spawn(move || {
                    worker_loop(&shared, worker_id, &mut hand);
                })
            });
            match spawned {
                Ok(handle) => self.workers.push(handle),
                Err(_) => break,
            }
        }

        // Wait for every spawned worker to finish OS/stdlib startup and initialize its
        // thread-local parker before `set_threads` returns, so even the first step is
        // completely free of cross-thread heap activity.
        let started = self.workers.len();
        if started > 0 {
            let mut guard = self
                .shared
                .done_lock
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            while self.shared.ready.load(Ordering::Acquire) < started {
                guard = self
                    .shared
                    .done_cv
                    .wait(guard)
                    .unwrap_or_else(|e| e.into_inner());
            }
        }

        Pool {
            threads: self.threads,
            shared: self.shared,
            workers: self.workers,
            main_hand: self.main_hand,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use super::*;
    use crate::flow::{Domain, Flow, TimeStep, Viscosity};

    #[test]
    fn partial_or_zero_worker_spawns_still_step_bit_identically() {
        let domain = Domain::periodic([1.0; 2]).unwrap();
        let speed = |axis: usize, x: [f64; 2]| (axis as f64 + x[0] + 2.0 * x[1]).sin();
        let base = Flow::new(domain, [16, 12], Viscosity::new(0.01).unwrap(), speed).unwrap();
        let mut expected = base.clone();
        let want = expected.step(TimeStep::Cfl(0.5)).unwrap();

        for allow in 0..=3 {
            let mut flow = base.clone();
            let mut started = 0;
            let pool = Pool::prepare(
                flow.velocity.layout(),
                &flow.equations.poisson,
                4,
                false,
                false,
            )
            .unwrap()
            .start_with(|| {
                started += 1;
                if started <= allow {
                    Ok(Builder::new())
                } else {
                    Err(io::Error::from(io::ErrorKind::WouldBlock))
                }
            });
            assert_eq!(pool.workers.len(), allow);
            flow.work.pool = Some(pool);
            let got = flow.step(TimeStep::Cfl(0.5)).unwrap();
            assert_eq!(got, want);
        }
    }

    #[test]
    fn scalar_pool_storage_is_allocated_lazily_and_matches_serial() {
        use crate::flow::Side;

        let domain = Domain::periodic([1.0; 2]).unwrap();
        let speed = |axis: usize, x: [f64; 2]| (axis as f64 + x[0] + 2.0 * x[1]).sin();
        let mut flow = Flow::new(domain, [16, 12], Viscosity::new(0.01).unwrap(), speed).unwrap();
        flow.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
        assert!(
            flow.work.pool.as_ref().unwrap().shared.storage[0]
                .scalar
                .read()
                .unwrap()
                .is_none()
        );
        let cloned = flow.clone();
        assert!(
            cloned.work.pool.as_ref().unwrap().shared.storage[0]
                .scalar
                .read()
                .unwrap()
                .is_none()
        );

        // Attaching a scalar after `set_threads` populates scalar storage lazily without
        // changing bit-exact results relative to single-threaded stepping.
        let mut with_scalar = flow
            .with_scalar(0.02, |_, _| Side::Insulated, |[x, y]| x - y)
            .unwrap()
            .with_buoyancy([0.0, 0.5])
            .unwrap();
        assert!(
            with_scalar.work.pool.as_ref().unwrap().shared.storage[0]
                .scalar
                .read()
                .unwrap()
                .is_some()
        );
        let mut serial = with_scalar.clone();
        serial.set_threads(NonZeroUsize::new(1).unwrap()).unwrap();
        let r_pool = with_scalar.step(TimeStep::Cfl(0.5)).unwrap();
        let r_serial = serial.step(TimeStep::Cfl(0.5)).unwrap();
        assert_eq!(r_pool, r_serial);
        assert_eq!(
            with_scalar.scalar().unwrap().values(),
            serial.scalar().unwrap().values()
        );
    }

    #[test]
    fn gather_first_skips_waking_workers_beyond_poisson_batches() {
        let domain = Domain::periodic([1.0; 2]).unwrap();
        // Stride along axis 0 is 40 -> ceil(40 / 32) = 2 batches, so with 7 threads (6
        // workers) only worker 1 should wake for `GatherFirst`, leaving workers 2..=6 idle.
        let mut flow = Flow::at_rest(domain, [24, 40], Viscosity::new(0.01).unwrap()).unwrap();
        flow.set_threads(NonZeroUsize::new(7).unwrap()).unwrap();
        assert_eq!(flow.equations.poisson.batches(), 2);

        {
            let pool = flow.work.pool.as_mut().unwrap();
            for wakeup in &pool.shared.worker_wakeups {
                wakeup.store(0, Ordering::Relaxed);
            }
            let mut session = pool.enter(
                &mut flow.equations,
                &mut flow.velocity,
                &mut flow.work.stage,
                &mut flow.work.pressure,
                &mut flow.carried,
                &mut flow.work.scratch.turned,
            );
            session.run(Phase::GatherFirst);
            let mut totals = StepSums::ZERO;
            session.finish(&mut totals);
        }

        let wakeups: Vec<usize> = flow
            .work
            .pool
            .as_ref()
            .unwrap()
            .shared
            .worker_wakeups
            .iter()
            .map(|count| count.load(Ordering::Relaxed))
            .collect();
        assert_eq!(wakeups, vec![1, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn downsizing_releases_old_workers_before_spawning_replacements() {
        let domain = Domain::periodic([1.0; 2]).unwrap();
        let mut flow = Flow::at_rest(domain, [16, 12], Viscosity::new(0.01).unwrap()).unwrap();
        flow.set_threads(NonZeroUsize::new(8).unwrap()).unwrap();
        let old_shared = Arc::downgrade(&flow.work.pool.as_ref().unwrap().shared);
        assert_eq!(old_shared.strong_count(), 8);

        let quota = 7usize;
        let mut spawned_new = 0usize;
        flow.set_threads_with(NonZeroUsize::new(4).unwrap(), || {
            let live_old = old_shared.strong_count().saturating_sub(1);
            assert_eq!(old_shared.strong_count(), 0);
            if live_old + spawned_new < quota {
                spawned_new += 1;
                Ok(Builder::new())
            } else {
                Err(io::Error::from(io::ErrorKind::WouldBlock))
            }
        })
        .unwrap();

        assert_eq!(flow.threads().get(), 4);
        assert_eq!(flow.work.pool.as_ref().unwrap().workers.len(), 3);
    }

    #[test]
    fn repeated_thread_changes_and_drops_join_cleanly() {
        let domain = Domain::periodic([1.0; 2]).unwrap();
        let mut flow = Flow::at_rest(domain, [16, 12], Viscosity::new(0.01).unwrap()).unwrap();
        for threads in [4, 2, 1, 7, 1, 4] {
            flow.set_threads(NonZeroUsize::new(threads).unwrap())
                .unwrap();
            assert_eq!(flow.threads().get(), threads);
            let _ = flow.step(TimeStep::Fixed(1e-3)).unwrap();
        }
        let cloned = flow.clone();
        assert_eq!(cloned.threads(), flow.threads());
        drop(cloned);
        drop(flow);
    }

    #[test]
    fn simultaneous_caller_and_worker_panics_drain_before_reuse() {
        let domain = Domain::periodic([1.0; 2]).unwrap();
        let speed = |axis: usize, x: [f64; 2]| (axis as f64 + x[0] + 2.0 * x[1]).sin();
        let mut flow = Flow::new(domain, [16, 12], Viscosity::new(0.01).unwrap(), speed).unwrap();
        let mut twin = flow.clone();
        flow.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();
        {
            let pool = flow.work.pool.as_ref().unwrap();
            pool.shared.inject_panic_main.store(true, Ordering::Release);
            pool.shared.inject_panic_worker.store(1, Ordering::Release);
        }
        let caught = catch_unwind(AssertUnwindSafe(|| {
            let _ = flow.step(TimeStep::Cfl(0.5));
        }));
        assert!(caught.is_err());
        // No stale worker panic remains, and a retry matches the undisturbed twin bit-for-bit.
        let got = flow.step(TimeStep::Cfl(0.5)).unwrap();
        let want = twin.step(TimeStep::Cfl(0.5)).unwrap();
        assert_eq!(got, want);
    }

    #[test]
    fn panic_after_scalar_assembly_restores_committed_scalar_walls() {
        interrupt_scalar_assembly(&[Stage::First]);
    }

    #[test]
    fn panic_before_collecting_final_slabs_discards_every_worker_total() {
        interrupt_scalar_assembly(&Stage::ORDER);
    }

    fn interrupt_scalar_assembly(stages: &[Stage]) {
        use crate::flow::{Side, Wall};

        let domain = Domain::couette([1.0; 2], crate::flow::WallSpeed::new(0.5).unwrap()).unwrap();
        let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { -1.0 });
        let mut flow = Flow::at_rest(domain, [16, 12], Viscosity::new(0.05).unwrap())
            .unwrap()
            .with_scalar(0.05, sides, |[x, y]| 0.5 - y + 0.2 * x)
            .unwrap()
            .with_buoyancy([0.0, 1.0])
            .unwrap();
        let mut twin = flow.clone();
        flow.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();

        let flux_before = flow.scalar_flux(1, Wall::Lower).unwrap();
        let nusselt_before = flow.nusselt(1).unwrap();

        let caught = catch_unwind(AssertUnwindSafe(|| {
            let pool = flow.work.pool.as_mut().unwrap();
            let mut session = pool.enter(
                &mut flow.equations,
                &mut flow.velocity,
                &mut flow.work.stage,
                &mut flow.work.pressure,
                &mut flow.carried,
                &mut flow.work.scratch.turned,
            );
            for &stage in stages {
                session.run(Phase::RateAndScalar {
                    stage,
                    drive: [0.0; 2],
                    neutral: 0.0,
                    dt: 1e-3,
                });
                session.assemble_scalar();
            }
            panic!("simulated failure after scalar assembly");
        }));
        assert!(caught.is_err());

        // Committed scalar walls and diagnostics must match the pre-panic state bit-for-bit.
        assert_eq!(
            flow.scalar_flux(1, Wall::Lower).unwrap().to_bits(),
            flux_before.to_bits()
        );
        assert_eq!(flow.nusselt(1).unwrap().to_bits(), nusselt_before.to_bits());

        let got = flow.step(TimeStep::Cfl(0.5)).unwrap();
        let want = twin.step(TimeStep::Cfl(0.5)).unwrap();
        assert_eq!(got, want);
        assert_eq!(
            flow.scalar().unwrap().values(),
            twin.scalar().unwrap().values()
        );
    }

    #[test]
    fn stepping_inside_a_destructor_during_an_outer_unwind_keeps_scalar_walls_current() {
        use crate::flow::{Side, Wall};

        let domain = Domain::couette([1.0; 2], crate::flow::WallSpeed::new(0.5).unwrap()).unwrap();
        let sides = |_, wall| Side::Held(if wall == Wall::Lower { 1.0 } else { -1.0 });
        let mut flow = Flow::at_rest(domain, [16, 12], Viscosity::new(0.05).unwrap())
            .unwrap()
            .with_scalar(0.05, sides, |[x, y]| 0.5 - y + 0.2 * x)
            .unwrap()
            .with_buoyancy([0.0, 1.0])
            .unwrap();
        let mut twin = flow.clone();
        flow.set_threads(NonZeroUsize::new(4).unwrap()).unwrap();

        struct StepOnDrop<'a>(&'a mut Flow<2>);
        impl Drop for StepOnDrop<'_> {
            fn drop(&mut self) {
                self.0.step(TimeStep::Cfl(0.5)).unwrap();
            }
        }

        let caught = catch_unwind(AssertUnwindSafe(|| {
            let _guard = StepOnDrop(&mut flow);
            panic!("unrelated outer unwind");
        }));
        assert!(caught.is_err());

        twin.step(TimeStep::Cfl(0.5)).unwrap();
        assert_eq!(
            flow.scalar_flux(1, Wall::Lower).unwrap().to_bits(),
            twin.scalar_flux(1, Wall::Lower).unwrap().to_bits()
        );
        assert_eq!(
            flow.nusselt(1).unwrap().to_bits(),
            twin.nusselt(1).unwrap().to_bits()
        );

        let got = flow.step(TimeStep::Cfl(0.5)).unwrap();
        let want = twin.step(TimeStep::Cfl(0.5)).unwrap();
        assert_eq!(got, want);
        assert_eq!(
            flow.scalar().unwrap().values(),
            twin.scalar().unwrap().values()
        );
    }
}

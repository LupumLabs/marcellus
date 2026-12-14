//! Bounded test-only custody of raw, correction and refined trials.
use super::*;
use crate::cartesian::channel3::transport::step::{
    Capture, CapturedMeasurement, CapturedRefinement, CapturedTrial,
};
use std::{
    cell::Cell,
    fs::{self, File, OpenOptions},
    io::{self, BufWriter, Read, Write},
    panic::{AssertUnwindSafe, catch_unwind},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    rc::Rc,
};

mod probe;

const INPUT: &str = "/private/tmp/navier-channel3-requalification-v4-2a7b2449-0991-4d84-bd92-c917f5406157/Autonomous-n16-RadauIIA-s64-d64-tight/input-0001.bin";
const INPUT_SHA: &str = "ee4d070dc42596d1866d95b41b2f26162905f95e28d783dfb0ef3ee5775e72b2";
const INPUT_BYTES: usize = 321_681;
const N: usize = 4096;
const M: usize = 12032;
const NATIVE_BOUND: u64 = 118_690_104;
const FULL_PROBE_IO_BOUND: u64 = 10_053_705;
const TRACE_BUFFER: usize = 8192;
const TRACE_CAP: u64 = 709_632;
const OUTPUT_CAP: u64 = 10 * 1024 * 1024;
const APPROVAL: &str = "centered-channel3-refined-step1-118690104";

fn refusal(label: &str) -> io::Error {
    io::Error::other(label)
}
fn fresh(path: &Path) -> io::Result<File> {
    OpenOptions::new().write(true).create_new(true).open(path)
}
fn bounded_read(mut input: impl Read, expected: usize) -> io::Result<Vec<u8>> {
    let size = expected
        .checked_add(1)
        .ok_or_else(|| refusal("read size"))?;
    let mut bytes = vec![0; size];
    let mut read = 0;
    while read < size {
        let n = input.read(&mut bytes[read..])?;
        if n == 0 {
            break;
        }
        read += n;
    }
    if read != expected {
        return Err(refusal("exact bounded input size"));
    }
    bytes.truncate(expected);
    Ok(bytes)
}
fn digest(bytes: &[u8]) -> io::Result<String> {
    let mut child = Command::new("/usr/bin/shasum")
        .args(["-a", "256"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let write = child.stdin.take().unwrap().write_all(bytes);
    if let Err(error) = write {
        let _ = child.kill();
        let _ = child.wait();
        return Err(error);
    }
    let result = child.wait_with_output()?;
    if !result.status.success() {
        return Err(refusal("SHA256 child"));
    }
    let output = String::from_utf8(result.stdout).map_err(|_| refusal("SHA256 text"))?;
    let hash = output.split_whitespace().next().unwrap_or("");
    if hash.len() != 64
        || !hash
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err(refusal("SHA256 shape"));
    }
    Ok(hash.to_owned())
}
fn verify_digest(bytes: &[u8], expected: &str) -> io::Result<()> {
    if digest(bytes)? != expected {
        return Err(refusal("expected SHA256 identity"));
    }
    Ok(())
}

#[derive(Clone)]
struct Counts(Rc<CountState>);
struct CountState {
    logical: Cell<u64>,
    cap: u64,
    numerical_io: Cell<u64>,
    io_cap: u64,
    output_bytes: Cell<u64>,
    root: PathBuf,
}
impl Counts {
    fn new(root: &Path, cap: u64, io_cap: u64) -> Self {
        Self(Rc::new(CountState {
            logical: Cell::new(0),
            cap,
            numerical_io: Cell::new(0),
            io_cap,
            output_bytes: Cell::new(0),
            root: root.to_owned(),
        }))
    }
    fn logical(&self, n: usize) -> io::Result<()> {
        let next = self
            .0
            .logical
            .get()
            .checked_add(n as u64)
            .ok_or_else(|| refusal("logical overflow"))?;
        if next > self.0.cap {
            return Err(refusal("logical admission"));
        }
        self.0.logical.set(next);
        Ok(())
    }
    fn reserve_io(&self, n: u64, label: &str) -> io::Result<()> {
        let next = self
            .0
            .numerical_io
            .get()
            .checked_add(n)
            .ok_or_else(|| refusal("I/O overflow"))?;
        if next > self.0.io_cap {
            return Err(refusal("numerical I/O admission"));
        }
        let mut log = OpenOptions::new()
            .create(true)
            .append(true)
            .open(self.0.root.join("numeric-io-ledger.txt"))?;
        writeln!(log, "RESERVE bytes={n} cumulative={next} label={label}")?;
        log.flush()?;
        self.0.numerical_io.set(next);
        Ok(())
    }
    fn persist(&self) -> io::Result<()> {
        fs::write(
            self.0.root.join("capture-debits.txt"),
            format!(
                "logical={} numerical_io={} output_bytes={} capture_hook_measurement_passes_added=0 dyadic=0\n",
                self.0.logical.get(),
                self.0.numerical_io.get(),
                self.0.output_bytes.get()
            ),
        )
    }
}
impl Drop for CountState {
    fn drop(&mut self) {
        let _ = fs::write(
            self.root.join("capture-debits.txt"),
            format!(
                "logical={} numerical_io={} output_bytes={} capture_hook_measurement_passes_added=0 dyadic=0\n",
                self.logical.get(),
                self.numerical_io.get(),
                self.output_bytes.get()
            ),
        );
    }
}

struct Fixture {
    times: [f64; 4],
    source: Vec<f64>,
    pressure: Vec<f64>,
    forcing: [Vec<f64>; 2],
}
struct Cursor<'a> {
    bytes: &'a [u8],
    offset: usize,
}
impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> io::Result<&'a [u8]> {
        let end = self
            .offset
            .checked_add(n)
            .ok_or_else(|| refusal("record size"))?;
        let value = self
            .bytes
            .get(self.offset..end)
            .ok_or_else(|| refusal("truncated record"))?;
        self.offset = end;
        Ok(value)
    }
    fn integer(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn vector(&mut self, name: &str, len: usize, counts: &Counts) -> io::Result<Vec<f64>> {
        if self.integer()? != name.len() as u64
            || self.take(name.len())? != name.as_bytes()
            || self.integer()? != len as u64
        {
            return Err(refusal("record schema"));
        }
        let mut result = Vec::new();
        result
            .try_reserve_exact(len)
            .map_err(|_| refusal("record allocation"))?;
        for _ in 0..len {
            counts.logical(1)?;
            let value = f64::from_bits(self.integer()?);
            if !value.is_finite() {
                return Err(refusal("nonfinite fixture word"));
            }
            result.push(value);
        }
        Ok(result)
    }
}
fn fixture(bytes: &[u8], m: usize, n: usize, counts: &Counts) -> io::Result<Fixture> {
    if bytes.len() > INPUT_BYTES || m > M || n > N {
        return Err(refusal("fixture admission"));
    }
    let mut c = Cursor { bytes, offset: 0 };
    let times: [f64; 4] = c.vector("times", 4, counts)?.try_into().unwrap();
    let source = c.vector("source_u", m, counts)?;
    let pressure = c.vector("source_p", n, counts)?;
    let forcing = [
        c.vector("force0", m, counts)?,
        c.vector("force1", m, counts)?,
    ];
    if c.offset != bytes.len() {
        return Err(refusal("trailing fixture record"));
    }
    Ok(Fixture {
        times,
        source,
        pressure,
        forcing,
    })
}

struct Limited<W> {
    out: W,
    remaining: u64,
    counts: Counts,
}
impl<W: Write> Write for Limited<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() as u64 > self.remaining {
            return Err(refusal("trace file byte admission"));
        }
        if self
            .counts
            .0
            .output_bytes
            .get()
            .checked_add(bytes.len() as u64)
            .is_none_or(|n| n > OUTPUT_CAP)
        {
            return Err(refusal("total capture output admission"));
        }
        let n = self.out.write(bytes)?;
        self.remaining -= n as u64;
        self.counts
            .0
            .output_bytes
            .set(self.counts.0.output_bytes.get() + n as u64);
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.out.flush()
    }
}
fn vector(
    out: &mut impl Write,
    name: &str,
    values: &[f64],
    counts: &Counts,
) -> io::Result<(f64, usize)> {
    counts.logical(values.len())?;
    out.write_all(&(name.len() as u64).to_le_bytes())?;
    out.write_all(name.as_bytes())?;
    out.write_all(&(values.len() as u64).to_le_bytes())?;
    let mut maximum = (0.0_f64, 0);
    for (i, value) in values.iter().enumerate() {
        out.write_all(&value.to_bits().to_le_bytes())?;
        if value.abs() > maximum.0 {
            maximum = (value.abs(), i);
        }
    }
    Ok(maximum)
}
type TraceFile = Limited<BufWriter<File>>;
struct Trace {
    root: PathBuf,
    counts: Counts,
    log: TraceFile,
    paths: Vec<PathBuf>,
    current: Option<TraceFile>,
    iteration: usize,
    measured: usize,
    trial: Option<CapturedTrial>,
    corrections: usize,
    rhs: usize,
    compatibility: usize,
    stages: usize,
    finalized: bool,
    last_words: Vec<Vec<u64>>,
}
impl Trace {
    fn new(root: &Path, counts: Counts, stages: usize) -> io::Result<Self> {
        let log = Limited {
            out: BufWriter::with_capacity(TRACE_BUFFER, fresh(&root.join("iterations.txt"))?),
            remaining: 256 * 1024,
            counts: counts.clone(),
        };
        Ok(Self {
            root: root.to_owned(),
            counts,
            log,
            paths: Vec::with_capacity(15),
            current: None,
            iteration: 0,
            measured: 0,
            trial: None,
            corrections: 0,
            rhs: 0,
            compatibility: 0,
            stages,
            finalized: false,
            last_words: Vec::new(),
        })
    }
    fn finalize(&mut self) -> io::Result<()> {
        if self.finalized {
            return Err(refusal("trace already finalized"));
        }
        self.finalized = true;
        if let Some(mut current) = self.current.take() {
            current.flush()?;
        }
        self.log.flush()?;
        let mut manifest = fresh(&self.root.join("fields.sha256"))?;
        for path in &self.paths {
            let size = fs::metadata(path)?.len();
            if size > TRACE_CAP {
                return Err(refusal("trace hash size"));
            }
            self.counts
                .reserve_io(size + 1, "closed trace hash plus sentinel")?;
            // This is the sole output hash pass, after all buffered writes drop.
            let bytes = bounded_read(File::open(path)?, size as usize)?;
            writeln!(manifest, "{}  {}", digest(&bytes)?, path.display())?;
        }
        manifest.flush()?;
        self.counts.persist()
    }
}
impl Capture for Trace {
    fn baseline(&mut self, source_cfl: f64, initial_residual: f64) {
        self.counts.logical(2).unwrap();
        writeln!(
            self.log,
            "BASELINE source_cfl={source_cfl:.17e} initial_residual={initial_residual:.17e}"
        )
        .unwrap();
        self.log.flush().unwrap();
    }
    fn solved(
        &mut self,
        trial: CapturedTrial,
        effective: &ChannelForcing3<'_>,
        pairs: &[(Vec<f64>, Vec<f64>)],
    ) {
        let (iteration, label) = match trial {
            CapturedTrial::Raw(i) => {
                assert_eq!(i, self.iteration + 1);
                assert_eq!(self.measured, self.iteration);
                (i, "raw")
            }
            CapturedTrial::Refined(i) => {
                assert_eq!(i, self.iteration);
                assert_eq!(self.measured, i);
                assert_eq!(self.corrections, 1);
                assert_eq!(self.trial, Some(CapturedTrial::Raw(i)));
                (i, "refined")
            }
        };
        assert!(iteration <= 12 && self.current.is_none());
        assert_eq!(pairs.len(), self.stages);
        let path = self
            .root
            .join(format!("iteration-{iteration:02}-{label}.bin"));
        let file = Limited {
            out: BufWriter::with_capacity(TRACE_BUFFER, fresh(&path).unwrap()),
            remaining: TRACE_CAP,
            counts: self.counts.clone(),
        };
        self.paths.push(path);
        self.iteration = iteration;
        self.trial = Some(trial);
        // Keep the partial writer owned if a write or admission panics.
        self.current = Some(file);
        let file = self.current.as_mut().unwrap();
        for (i, (u, p)) in pairs.iter().enumerate() {
            vector(file, &format!("stage{i}_u"), u, &self.counts).unwrap();
            vector(file, &format!("stage{i}_p"), p, &self.counts).unwrap();
            vector(
                file,
                &format!("stage{i}_effective_f"),
                &effective.at(i).unwrap().values,
                &self.counts,
            )
            .unwrap();
        }
        self.last_words = pairs
            .iter()
            .map(|(u, p)| {
                self.counts.logical(u.len() + p.len()).unwrap();
                u.iter().chain(p).map(|v| v.to_bits()).collect()
            })
            .collect();
        file.flush().unwrap();
    }
    fn defect(
        &mut self,
        iteration: usize,
        momentum: &[Vec<f64>],
        divergence: &[Vec<f64>],
        linear: [f64; 2],
        continuity: [f64; 2],
    ) {
        assert_eq!(self.trial, Some(CapturedTrial::Raw(iteration)));
        assert_eq!(self.measured, iteration);
        assert_eq!(self.rhs, 0);
        assert!(self.current.is_none());
        self.rhs = 1;
        let path = self.root.join(format!("iteration-{iteration:02}-rhs.bin"));
        let file = Limited {
            out: BufWriter::with_capacity(TRACE_BUFFER, fresh(&path).unwrap()),
            remaining: TRACE_CAP,
            counts: self.counts.clone(),
        };
        self.paths.push(path);
        self.current = Some(file);
        let file = self.current.as_mut().unwrap();
        for i in 0..self.stages {
            vector(
                file,
                &format!("stage{i}_momentum_rhs"),
                &momentum[i],
                &self.counts,
            )
            .unwrap();
            vector(
                file,
                &format!("stage{i}_divergence_rhs"),
                &divergence[i],
                &self.counts,
            )
            .unwrap();
        }
        file.flush().unwrap();
        drop(self.current.take());
        self.counts.logical(16).unwrap();
        writeln!(self.log, "RHS_COMPLETE iteration={iteration} linear_before={linear:?} divergence_before={continuity:?}").unwrap();
        self.log.flush().unwrap();
    }
    fn compatibility(
        &mut self,
        iteration: usize,
        sum: [[f64; 2]; 2],
        first: [[f64; 2]; 2],
        inverse_normalization: f64,
    ) {
        assert_eq!(self.rhs, 1);
        assert_eq!(self.compatibility, 0);
        self.compatibility = 1;
        self.counts.logical(64).unwrap();
        writeln!(self.log,"COMPATIBILITY_COMPLETE iteration={iteration} sum={sum:?} first={first:?} adjustment={:?} inverse_normalization={inverse_normalization:.17e}",sum.map(|v|v.map(|x|-x))).unwrap();
        self.log.flush().unwrap();
    }
    fn correction(&mut self, iteration: usize, pairs: &[(Vec<f64>, Vec<f64>)]) {
        assert_eq!(self.trial, Some(CapturedTrial::Raw(iteration)));
        assert_eq!(self.rhs, 1);
        assert_eq!(self.compatibility, 1);
        assert_eq!(self.corrections, 0);
        assert!(self.current.is_none());
        self.corrections = 1;
        let path = self
            .root
            .join(format!("iteration-{iteration:02}-correction.bin"));
        self.current = Some(Limited {
            out: BufWriter::with_capacity(TRACE_BUFFER, fresh(&path).unwrap()),
            remaining: TRACE_CAP,
            counts: self.counts.clone(),
        });
        self.paths.push(path);
        let file = self.current.as_mut().unwrap();
        for (i, (u, p)) in pairs.iter().enumerate() {
            vector(file, &format!("stage{i}_delta_u"), u, &self.counts).unwrap();
            vector(file, &format!("stage{i}_delta_p"), p, &self.counts).unwrap();
        }
        file.flush().unwrap();
        drop(self.current.take());
        writeln!(self.log, "CORRECTION_COMPLETE iteration={iteration}").unwrap();
        self.log.flush().unwrap();
    }
    fn refinement(&mut self, phase: CapturedRefinement, record: &ChannelTransportRefinement3) {
        self.counts.logical(128).unwrap();
        writeln!(self.log, "REFINEMENT phase={phase:?} record={record:?}").unwrap();
        self.log.flush().unwrap();
    }
    fn measured(&mut self, sample: CapturedMeasurement<'_>) {
        assert_eq!(self.trial, Some(sample.trial));
        assert_eq!(sample.diagnostics.stages.len(), self.stages);
        let file = self
            .current
            .as_mut()
            .expect("solved event precedes measurement");
        // Fixed scalar-record allowances exceed the complete header/work tuple.
        self.counts.logical(64).unwrap();
        writeln!(self.log, "ITERATION trial={:?} previous={:.17e} actual={:.17e} residual={:?} outgoing_cfl={:?} operations={} converged={} source_divergence={:.17e} work={:?}", sample.trial, sample.previous_residual, sample.actual, sample.residual, sample.outgoing_cfl, sample.operations, sample.converged, sample.diagnostics.source_divergence, sample.diagnostics.work).unwrap();
        for (i, stage) in sample.diagnostics.stages.iter().enumerate() {
            let r = vector(
                file,
                &format!("stage{i}_native_r"),
                stage.momentum_residual(),
                &self.counts,
            )
            .unwrap();
            let d = vector(
                file,
                &format!("stage{i}_native_d"),
                stage.divergence(),
                &self.counts,
            )
            .unwrap();
            assert_eq!(r.0.to_bits(), sample.residual[i].to_bits());
            self.counts.logical(128).unwrap();
            let f = stage.flow();
            writeln!(self.log, "STAGE trial={:?} stage={i} momentum={r:?} divergence={d:?} inheritance={:.17e} residual_rounding={:.17e} velocity_imaginary={:.17e} pressure_imaginary={:.17e} gauge={:.17e} reconstruction={:.17e} derivative_rounding={:.17e} work={:?}", sample.trial, stage.divergence_inheritance, stage.residual_rounding, f.velocity_imaginary, f.pressure_imaginary, f.pressure_gauge, f.reconstruction, f.derivative_rounding, stage.work).unwrap();
        }
        file.flush().unwrap();
        drop(self.current.take());
        self.measured = self.iteration;
        self.log.flush().unwrap();
    }
}
impl Drop for Trace {
    fn drop(&mut self) {
        if let Some(current) = &mut self.current {
            let _ = current.flush();
        }
        let _ = self.log.flush();
    }
}

fn operator_record(op: &ChannelStokes3) -> String {
    let bits = |v: [f64; 3]| v.map(f64::to_bits);
    let cost = op.transport_cost(ChannelMethod3::RadauIIA, 12).unwrap();
    format!(
        "shape={:?}\nlength_bits={:?}\nspacing_bits={:?}\ninverse_bits={:?}\nrate_bits={:?}\nvolume_bits={}\nviscosity_bits={}\nminimum_workspace_values={}\nworst_case_operations={}\nlimits={:?}\n",
        op.shape(),
        bits(op.lengths()),
        bits(op.spacing()),
        bits(op.inverse_spacing()),
        bits(op.rates()),
        op.volume().to_bits(),
        op.viscosity().to_bits(),
        cost.minimum_workspace_values,
        cost.worst_case_operations,
        physical_limits(op)
    )
}
fn physical_operator() -> ChannelStokes3 {
    ChannelStokes3::new(
        [16; 3],
        [2.0 * std::f64::consts::PI, 1.0, 2.0 * std::f64::consts::PI],
        0.15,
        GridLimits {
            cells: N,
            faces: usize::MAX,
        },
    )
    .unwrap()
}
fn physical_limits(op: &ChannelStokes3) -> ChannelTransportLimits3 {
    ChannelTransportLimits3 {
        flow: ChannelLimits3 {
            workspace_values: 96 * op.cells() + 1024 * op.shape()[1] + 32768,
            source_divergence: 1e-9,
            momentum: 1e-12,
            divergence: 1e-9,
            velocity_imaginary: 1e-9,
            pressure_imaginary: 1e-8,
            clock_error: 1e-14,
            residual_work: 1e-7,
            pressure_work: 1e-7,
            external_work: 1e6,
            temporal_loss: 1e6,
            viscous_loss: 1e6,
            wall_momentum: 1e6,
            momentum_balance: 1e-8,
            work_balance: 1e-8,
            reconstruction: 1e-10,
            derivative_rounding: 1e-9,
        },
        max_iterations: 12,
        outgoing_cfl: 0.25,
        divergence_inheritance: 1e-11,
        absolute_divergence_work: 1e-7,
        convection_pairing: 1e-8,
        cut_balance: 1e-8,
        residual_rounding: 1e-9,
    }
}

struct NativeAttempt {
    budget: ChannelBudget3,
    initial: u64,
    log: File,
    reconciled: bool,
}
impl NativeAttempt {
    fn new(root: &Path) -> io::Result<Self> {
        Self::bounded(root, NATIVE_BOUND)
    }
    fn bounded(root: &Path, initial: u64) -> io::Result<Self> {
        let mut log = fresh(&root.join("production-ledger.txt"))?;
        writeln!(log, "scope=relative outer_controller_owns_cumulative_debt")?;
        writeln!(log, "RESERVE bound={initial}")?;
        log.flush()?;
        Ok(Self {
            budget: ChannelBudget3::new(initial),
            initial,
            log,
            reconciled: false,
        })
    }
    fn reconcile(&mut self, status: &str) -> io::Result<()> {
        let actual = self.initial - self.budget.remaining();
        writeln!(self.log, "RECONCILE actual={actual} status={status}")?;
        self.log.flush()?;
        self.reconciled = true;
        Ok(())
    }
}
impl Drop for NativeAttempt {
    fn drop(&mut self) {
        if !self.reconciled {
            let _ = writeln!(self.log, "UNRECONCILED bound={}", self.initial);
            let _ = self.log.flush();
        }
    }
}
enum Outcome {
    Refused(Error),
    PreparedDropped,
}

#[test]
#[ignore = "new producer full-step reproduction requires separate physical admission"]
fn capture_refined_original_step_without_commit() {
    assert_eq!(
        std::env::var("NAVIER_CHANNEL3_CAPTURE_APPROVAL").unwrap(),
        APPROVAL
    );
    let root = PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_CAPTURE_OUTPUT").unwrap());
    fs::create_dir(&root).unwrap();
    // Development is deducted once by the outer cumulative controller.
    let counts = Counts::new(&root, 2_000_000, FULL_PROBE_IO_BOUND);
    let result = catch_unwind(AssertUnwindSafe(|| {
        let operator_path =
            PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_CAPTURE_CONSTRUCTOR").unwrap());
        let expected_sha = std::env::var("NAVIER_CHANNEL3_CAPTURE_CONSTRUCTOR_SHA256").unwrap();
        let size = usize::try_from(fs::metadata(&operator_path).unwrap().len()).unwrap();
        assert!(size <= 65536);
        let constructor_bytes = bounded_read(File::open(&operator_path).unwrap(), size).unwrap();
        verify_digest(&constructor_bytes, &expected_sha).unwrap();
        let op = physical_operator();
        assert_eq!(constructor_bytes, operator_record(&op).as_bytes());
        let limits = physical_limits(&op);
        let cost = op
            .transport_cost(ChannelMethod3::RadauIIA, limits.max_iterations)
            .unwrap();
        assert_eq!(cost.worst_case_operations, NATIVE_BOUND);
        assert!(cost.minimum_workspace_values <= limits.flow.workspace_values);
        let outer_values = limits.flow.workspace_values + 4 * M + 2 * N + 1_048_576;
        assert!(outer_values <= 8_000_000);
        fs::write(root.join("constructor.txt"), &constructor_bytes).unwrap();
        fs::write(root.join("limits.txt"), format!("{limits:?}\nsource_step=1 previous_frame=None(unused_by_prepare) input={INPUT} input_sha256={INPUT_SHA}\n")).unwrap();
        counts
            .reserve_io(
                INPUT_BYTES as u64 + 1,
                "original input read/hash plus sentinel",
            )
            .unwrap();
        let bytes = bounded_read(File::open(INPUT).unwrap(), INPUT_BYTES).unwrap();
        verify_digest(&bytes, INPUT_SHA).unwrap();
        let input = fixture(&bytes, M, N, &counts).unwrap();
        drop(bytes);
        counts.logical(128 + 3 * M + N).unwrap();
        assert_eq!(input.times[0].to_bits(), (1.0_f64 / 512.0).to_bits());
        assert_eq!(input.times[3].to_bits(), (1.0_f64 / 512.0).to_bits());
        let mut state = op
            .state(input.source, input.pressure, input.times[0])
            .unwrap();
        state.current.step = 1;
        let times = state
            .stage_times(ChannelMethod3::RadauIIA, input.times[3])
            .unwrap();
        assert_eq!(
            [
                times.source,
                times.stages[0],
                times.stages[1],
                input.times[3]
            ]
            .map(f64::to_bits),
            input.times.map(f64::to_bits)
        );
        assert!(state.previous.is_none());
        counts.logical(M + N).unwrap();
        let before = snapshot(&state);
        let [f0, f1] = input.forcing;
        let forcing = ChannelForcing3::RadauIIA {
            one_third: op.acceleration(f0).unwrap(),
            endpoint: op.acceleration(f1).unwrap(),
        };
        let mut trace = Trace::new(&root, counts.clone(), 2).unwrap();
        let mut work = NativeAttempt::new(&root).unwrap();
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            match state.prepare_centered_captured(
                forcing,
                input.times[3],
                limits,
                &mut work.budget,
                &mut trace,
            ) {
                Ok(prepared) => {
                    probe::link_prepared(&mut trace, &prepared).unwrap();
                    fs::write(
                        root.join("refinement.txt"),
                        format!("{:?}\n", prepared.receipt().refinement()),
                    )
                    .unwrap();
                    assert!(prepared.receipt().refinement().is_some());
                    drop(prepared);
                    Outcome::PreparedDropped
                }
                Err(error) => Outcome::Refused(error),
            }
        }));
        let status = match &outcome {
            Ok(Outcome::Refused(error)) => format!("refused {error:?}"),
            Ok(Outcome::PreparedDropped) => "PREPARED_DROPPED_WITHOUT_COMMIT".into(),
            Err(_) => "PANIC_DURING_PREPARE".into(),
        };
        work.reconcile(&status).unwrap();
        fs::write(root.join("outcome.txt"), format!("{status}\n")).unwrap();
        let finalize = trace.finalize();
        if let Err(error) = &finalize {
            let _ = fs::write(root.join("custody-failure.txt"), format!("{error}\n"));
        }
        finalize.unwrap();
        counts.logical(2 * (M + N)).unwrap();
        assert_eq!(snapshot(&state), before);
        assert!(state.previous.is_none());
        match outcome.unwrap() {
            Outcome::PreparedDropped => assert_eq!(trace.corrections, 1),
            Outcome::Refused(error) => panic!("refined full step refused: {error:?}"),
        }
        fs::write(
            root.join("refined-step-captured.txt"),
            "new producer prepared and dropped, no commit, independent qualification pending\n",
        )
        .unwrap();
    }));
    counts.persist().unwrap();
    if let Err(error) = result {
        std::panic::resume_unwind(error);
    }
}

#[test]
#[ignore = "bounded synthetic capture controls require a private output root"]
fn synthetic_capture_parser_stream_and_refusal_custody() {
    let root = PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_CAPTURE_SYNTHETIC_OUTPUT").unwrap());
    fs::create_dir(&root).unwrap();
    let counts = Counts::new(&root, 100_000, 900_000);
    let result = catch_unwind(AssertUnwindSafe(|| {
        // Bounded tiny fixture construction, schema comparisons and assertions.
        counts.logical(2048).unwrap();
        let mut bytes = Vec::new();
        let words = [0.0, -0.0, f64::from_bits(1), 1.0, -2.0];
        vector(&mut bytes, "times", &[1.0, 2.0, 3.0, 0.5], &counts).unwrap();
        vector(&mut bytes, "source_u", &words, &counts).unwrap();
        vector(&mut bytes, "source_p", &[0.0, 4.0], &counts).unwrap();
        vector(&mut bytes, "force0", &words, &counts).unwrap();
        vector(&mut bytes, "force1", &words, &counts).unwrap();
        let parsed = fixture(&bytes, 5, 2, &counts).unwrap();
        assert_eq!(
            parsed
                .source
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>(),
            words.map(f64::to_bits)
        );
        for cut in [0, 7, 16, bytes.len() - 1] {
            assert!(fixture(&bytes[..cut], 5, 2, &counts).is_err());
        }
        let mut corrupt = bytes.clone();
        corrupt.push(0);
        assert!(fixture(&corrupt, 5, 2, &counts).is_err());
        corrupt = bytes.clone();
        corrupt[8] = b'x';
        assert!(fixture(&corrupt, 5, 2, &counts).is_err());
        corrupt = bytes.clone();
        let first_word = 8 + "times".len() + 8;
        corrupt[first_word..first_word + 8].copy_from_slice(&f64::NAN.to_bits().to_le_bytes());
        assert!(fixture(&corrupt, 5, 2, &counts).is_err());
        assert!(bounded_read(&b"abc"[..], 2).is_err());
        assert!(bounded_read(&b"a"[..], 2).is_err());
        assert_eq!(bounded_read(&b"ab"[..], 2).unwrap(), b"ab");
        let mut small = Limited {
            out: Vec::new(),
            remaining: 7,
            counts: counts.clone(),
        };
        assert!(small.write_all(&[0; 8]).is_err());
        assert!(small.out.is_empty());
        let op = operator(1);
        let pairs = vec![(
            (0..op.face_count())
                .map(|k| -(k as f64) / 16.0)
                .collect::<Vec<_>>(),
            (0..op.cells()).map(|k| k as f64 / 4.0).collect::<Vec<_>>(),
        )];
        let force = ChannelForcing3::BackwardEuler(
            op.acceleration((0..op.face_count()).map(|k| (k + 1) as f64 / 8.0).collect())
                .unwrap(),
        );
        let mut trace = Trace::new(&root, counts.clone(), 1).unwrap();
        trace.baseline(0.0, 1.0);
        trace.solved(CapturedTrial::Raw(1), &force, &pairs);
        let diagnostics = ChannelTransportDiagnostics3 {
            stages: vec![ChannelTransportStageDiagnostics3 {
                flow: ChannelStageDiagnostics3 {
                    momentum: vec![0.0; op.face_count()],
                    divergence: vec![0.0; op.cells()],
                    velocity_imaginary: 0.0,
                    pressure_imaginary: 0.0,
                    pressure_gauge: 0.0,
                    work: ChannelStageWork3::default(),
                    reconstruction: 0.0,
                    derivative_rounding: 0.0,
                },
                work: ChannelTransportStageWork3::default(),
                divergence_inheritance: 0.0,
                residual_rounding: 0.0,
            }],
            source_divergence: 0.0,
            work: ChannelTransportWork3::default(),
        };
        trace.measured(CapturedMeasurement {
            trial: CapturedTrial::Raw(1),
            diagnostics: &diagnostics,
            previous_residual: 1.0,
            residual: [0.0; 2],
            actual: 0.0,
            outgoing_cfl: [0.0; 2],
            operations: 0,
            converged: false,
        });
        assert!(trace.current.is_none());
        trace.finalize().unwrap();
        let tiny_path = root.join("iteration-01-raw.bin");
        let tiny_size = fs::metadata(&tiny_path).unwrap().len();
        counts
            .reserve_io(tiny_size + 1, "synthetic tiny trace read/hash")
            .unwrap();
        let tiny = bounded_read(File::open(&tiny_path).unwrap(), tiny_size as usize).unwrap();
        let manifest = fs::read_to_string(root.join("fields.sha256")).unwrap();
        verify_digest(&tiny, manifest.split_whitespace().next().unwrap()).unwrap();
        let mut cursor = Cursor {
            bytes: &tiny,
            offset: 0,
        };
        for (name, expected) in [
            ("stage0_u", pairs[0].0.as_slice()),
            ("stage0_p", pairs[0].1.as_slice()),
            ("stage0_effective_f", force.at(0).unwrap().values.as_slice()),
            ("stage0_native_r", diagnostics.stages[0].momentum_residual()),
            ("stage0_native_d", diagnostics.stages[0].divergence()),
        ] {
            let actual = cursor.vector(name, expected.len(), &counts).unwrap();
            counts.logical(expected.len()).unwrap();
            assert!(
                actual
                    .iter()
                    .zip(expected)
                    .all(|(a, b)| a.to_bits() == b.to_bits())
            );
        }
        assert_eq!(cursor.offset, tiny.len());
        counts
            .reserve_io(tiny_size, "synthetic stale digest from same buffer")
            .unwrap();
        assert!(verify_digest(&tiny, &"0".repeat(64)).is_err());
        let io = counts.0.numerical_io.get();
        assert!(trace.finalize().is_err());
        assert_eq!(counts.0.numerical_io.get(), io);
        // A partial solved event is retained when unwinding before measurement.
        let partial = root.join("partial");
        fs::create_dir(&partial).unwrap();
        let mut trace = Trace::new(&partial, counts.clone(), 1).unwrap();
        let panic = catch_unwind(AssertUnwindSafe(|| {
            trace.solved(CapturedTrial::Raw(1), &force, &pairs);
            panic!("synthetic pre-refusal interruption");
        }));
        assert!(panic.is_err());
        trace.finalize().unwrap();
        let meta = fs::metadata(partial.join("iteration-01-raw.bin")).unwrap();
        assert!(meta.len() > 0);
        let mut cursor = Cursor {
            bytes: &bytes,
            offset: 0,
        };
        assert!(cursor.take(usize::MAX).is_err());
        let geometry = physical_operator();
        let record = operator_record(&geometry);
        counts.logical(64).unwrap();
        fs::write(root.join("constructor.txt"), &record).unwrap();
        fs::write(
            root.join("constructor.sha256"),
            format!("{}\n", digest(record.as_bytes()).unwrap()),
        )
        .unwrap();
        assert_eq!(geometry.face_count(), M);
        assert_eq!(geometry.cells(), N);
        assert_eq!(
            geometry
                .transport_cost(ChannelMethod3::RadauIIA, 12)
                .unwrap()
                .worst_case_operations,
            NATIVE_BOUND
        );
        // Largest scheduled capture payload, using synthetic arrays only.
        let largest = root.join("largest");
        fs::create_dir(&largest).unwrap();
        let pairs = (0..2)
            .map(|_| (vec![0.0; M], vec![0.0; N]))
            .collect::<Vec<_>>();
        let force = ChannelForcing3::RadauIIA {
            one_third: geometry.acceleration(vec![0.0; M]).unwrap(),
            endpoint: geometry.acceleration(vec![0.0; M]).unwrap(),
        };
        let diagnostics = ChannelTransportDiagnostics3 {
            stages: (0..2)
                .map(|_| ChannelTransportStageDiagnostics3 {
                    flow: ChannelStageDiagnostics3 {
                        momentum: vec![0.0; M],
                        divergence: vec![0.0; N],
                        velocity_imaginary: 0.0,
                        pressure_imaginary: 0.0,
                        pressure_gauge: 0.0,
                        work: ChannelStageWork3::default(),
                        reconstruction: 0.0,
                        derivative_rounding: 0.0,
                    },
                    work: ChannelTransportStageWork3::default(),
                    divergence_inheritance: 0.0,
                    residual_rounding: 0.0,
                })
                .collect(),
            source_divergence: 0.0,
            work: ChannelTransportWork3::default(),
        };
        let mut trace = Trace::new(&largest, counts.clone(), 2).unwrap();
        trace.solved(CapturedTrial::Raw(1), &force, &pairs);
        trace.measured(CapturedMeasurement {
            trial: CapturedTrial::Raw(1),
            diagnostics: &diagnostics,
            previous_residual: 1.0,
            residual: [0.0; 2],
            actual: 0.0,
            outgoing_cfl: [0.0; 2],
            operations: 0,
            converged: false,
        });
        trace.finalize().unwrap();
        let actual = fs::metadata(largest.join("iteration-01-raw.bin"))
            .unwrap()
            .len();
        assert!(actual <= TRACE_CAP);
        let mut under = Limited {
            out: io::sink(),
            remaining: actual - 1,
            counts: counts.clone(),
        };
        assert!(under.write_all(&vec![0; actual as usize]).is_err());
        assert!(counts.0.output_bytes.get() < OUTPUT_CAP);
    }));
    counts.persist().unwrap();
    eprintln!(
        "SYNTHETIC_CAPTURE logical={} dyadic=0 native_solver=0 retained_payload_reads=0 numerical_io={} output_bytes={}",
        counts.0.logical.get(),
        counts.0.numerical_io.get(),
        counts.0.output_bytes.get()
    );
    if let Err(error) = result {
        std::panic::resume_unwind(error);
    }
}

#[test]
fn typed_trial_files_are_unique_and_correction_is_single_use() {
    let (root, temporary) =
        if let Some(path) = std::env::var_os("NAVIER_CHANNEL3_REFINEMENT_TAP_OUTPUT") {
            let root = PathBuf::from(path);
            fs::create_dir(&root).unwrap();
            (root, false)
        } else {
            let mut created = None;
            for attempt in 0..32 {
                let candidate = std::env::temp_dir().join(format!(
                    "navier-channel3-refinement-tap-{}-{attempt}",
                    std::process::id()
                ));
                match fs::create_dir(&candidate) {
                    Ok(()) => {
                        created = Some(candidate);
                        break;
                    }
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(error) => panic!("fresh refinement tap directory {candidate:?}: {error}"),
                }
            }
            (
                created.expect("fresh refinement tap directory admission"),
                true,
            )
        };
    eprintln!("REFINEMENT_TAP_OUTPUT={}", root.display());
    let counts = Counts::new(&root, 8192, 16384);
    let op = operator(1);
    let pairs = vec![(vec![0.0; op.face_count()], vec![0.0; op.cells()])];
    let force =
        ChannelForcing3::BackwardEuler(op.acceleration(vec![0.0; op.face_count()]).unwrap());
    let diagnostics = ChannelTransportDiagnostics3 {
        stages: vec![ChannelTransportStageDiagnostics3 {
            flow: ChannelStageDiagnostics3 {
                momentum: vec![0.0; op.face_count()],
                divergence: vec![0.0; op.cells()],
                velocity_imaginary: 0.0,
                pressure_imaginary: 0.0,
                pressure_gauge: 0.0,
                work: ChannelStageWork3::default(),
                reconstruction: 0.0,
                derivative_rounding: 0.0,
            },
            work: ChannelTransportStageWork3::default(),
            divergence_inheritance: 0.0,
            residual_rounding: 0.0,
        }],
        source_divergence: 0.0,
        work: ChannelTransportWork3::default(),
    };
    let mut tap = Trace::new(&root, counts.clone(), 1).unwrap();
    tap.solved(CapturedTrial::Raw(1), &force, &pairs);
    tap.measured(CapturedMeasurement {
        trial: CapturedTrial::Raw(1),
        diagnostics: &diagnostics,
        previous_residual: 1.0,
        residual: [0.0; 2],
        actual: 0.0,
        outgoing_cfl: [0.0; 2],
        operations: 0,
        converged: false,
    });
    let momentum = vec![vec![0.0; op.face_count()]];
    let divergence = vec![vec![0.0; op.cells()]];
    tap.defect(1, &momentum, &divergence, [0.0; 2], [0.0; 2]);
    tap.compatibility(1, [[0.0; 2]; 2], [[0.0; 2]; 2], 1.0 / 12.0);
    tap.correction(1, &pairs);
    tap.refinement(
        CapturedRefinement::Correction,
        &ChannelTransportRefinement3::default(),
    );
    tap.refinement(
        CapturedRefinement::Linear,
        &ChannelTransportRefinement3::default(),
    );
    tap.solved(CapturedTrial::Refined(1), &force, &pairs);
    tap.measured(CapturedMeasurement {
        trial: CapturedTrial::Refined(1),
        diagnostics: &diagnostics,
        previous_residual: 1.0,
        residual: [0.0; 2],
        actual: 0.0,
        outgoing_cfl: [0.0; 2],
        operations: 0,
        converged: true,
    });
    tap.refinement(
        CapturedRefinement::Original,
        &ChannelTransportRefinement3::default(),
    );
    assert!(catch_unwind(AssertUnwindSafe(|| tap.correction(1, &pairs))).is_err());
    tap.finalize().unwrap();
    assert_eq!(tap.paths.len(), 4);
    for label in ["raw", "rhs", "correction", "refined"] {
        assert!(root.join(format!("iteration-01-{label}.bin")).is_file());
    }
    eprintln!(
        "REFINEMENT_TAP logical={} numerical_io={} output_bytes={}",
        counts.0.logical.get(),
        counts.0.numerical_io.get(),
        counts.0.output_bytes.get()
    );
    drop(tap);
    if temporary {
        fs::remove_dir_all(&root).unwrap();
    }
}

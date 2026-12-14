use super::*;
use analytic::Fields;
use coordinates::Grid;
use resources::Harness;
use std::{
    fs::{self, File, OpenOptions},
    io::{self, BufWriter, Write},
    path::{Path, PathBuf},
    process::Command,
};

const HORIZON: f64 = 1.0 / 8.0;
const APPROVAL: &str = "centered-channel3-241064713472";
const PROBE_APPROVAL: &str = "centered-channel3-nine-probes-2508673280";
const CAMPAIGN_CAP: u64 = 300_000_000_000;
#[path = "compact_history.rs"]
mod compact_history;
#[path = "requalification.rs"]
mod requalification;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Spatial,
    Temporal,
    Autonomous,
}
#[derive(Clone, Copy, Debug)]
pub(super) struct Case {
    pub kind: Kind,
    pub n: usize,
    pub method: ChannelMethod3,
    pub steps: usize,
    pub timestep_steps: usize,
    pub tight: bool,
    pub linear: bool,
}
impl Case {
    fn dt(self) -> f64 {
        HORIZON / self.timestep_steps as f64
    }
    pub fn bound(self) -> u64 {
        self.steps as u64
            * if self.linear {
                resources::linear([self.n; 3], 2)
            } else {
                resources::nonlinear([self.n; 3], stages(self.method) as u64, 12)
            }
    }
    fn label(self) -> String {
        format!(
            "{:?}-n{}-{:?}-s{}-d{}-{}{}",
            self.kind,
            self.n,
            self.method,
            self.steps,
            self.timestep_steps,
            if self.tight { "tight" } else { "normal" },
            if self.linear { "-stokes" } else { "" }
        )
    }
    fn momentum(self) -> f64 {
        match (self.kind, self.tight) {
            (Kind::Spatial, false) => 1e-10,
            (Kind::Spatial, true) => 1e-11,
            (_, false) => 1e-11,
            (_, true) => 1e-12,
        }
    }
    pub fn harness_bound(self) -> u64 {
        let n = (self.n as u64).pow(3);
        let m = (self.n as u64).pow(2) * (3 * self.n as u64 - 1);
        65_536
            + 1024 * m
            + 128 * n
            + self.steps as u64
                * (resources::observer_bound([self.n; 3], stages(self.method) as u64)
                    + 40 * m
                    + 12 * n
                    + if self.linear {
                        4 * stages(self.method) as u64 * m
                    } else {
                        0
                    })
    }
    pub fn field_bytes(self) -> u64 {
        let n = (self.n as u64).pow(3);
        let m = (self.n as u64).pow(2) * (3 * self.n as u64 - 1);
        let s = stages(self.method) as u64;
        // Source pair, forces, stage pairs, exact-readout and ordinary R, D.
        8 * ((m + n)
            + self.steps as u64
                * ((1 + (4 + 2 * u64::from(self.linear)) * s) * m + (1 + 2 * s) * n))
            + 73_728 * self.steps as u64
            + 8192
    }
}
fn case(kind: Kind, n: usize, method: ChannelMethod3, steps: usize, tight: bool) -> Case {
    Case {
        kind,
        n,
        method,
        steps,
        timestep_steps: steps,
        tight,
        linear: false,
    }
}
pub(super) fn schedule() -> Vec<Case> {
    use ChannelMethod3::{BackwardEuler as BE, RadauIIA as RK};
    let mut v = Vec::new();
    for (n, steps) in [(16, 32), (24, 32), (32, 32), (32, 64)] {
        v.push(case(Kind::Spatial, n, RK, steps, false));
    }
    for steps in [32, 64] {
        v.push(case(Kind::Spatial, 32, RK, steps, true));
    }
    for method in [BE, RK] {
        for steps in [4, 8, 16, 32] {
            v.push(case(Kind::Temporal, 8, method, steps, false));
        }
        for steps in [16, 32] {
            v.push(case(Kind::Temporal, 8, method, steps, true));
        }
    }
    for steps in [8, 16, 32, 64, 128] {
        v.push(case(Kind::Autonomous, 16, RK, steps, false));
    }
    v.push(case(Kind::Autonomous, 16, BE, 32, false));
    v.push(Case {
        linear: true,
        ..case(Kind::Autonomous, 16, RK, 128, false)
    });
    for steps in [8, 64, 128] {
        v.push(case(Kind::Autonomous, 16, RK, steps, true));
    }
    v.push(case(Kind::Autonomous, 16, BE, 32, true));
    v
}
pub(super) fn probes() -> Vec<Case> {
    use ChannelMethod3::{BackwardEuler as BE, RadauIIA as RK};
    vec![
        case(Kind::Spatial, 16, RK, 32, false),
        case(Kind::Spatial, 24, RK, 32, false),
        case(Kind::Spatial, 32, RK, 32, false),
        case(Kind::Spatial, 32, RK, 64, false),
        case(Kind::Temporal, 8, BE, 4, false),
        case(Kind::Temporal, 8, RK, 4, false),
        case(Kind::Autonomous, 16, RK, 8, false),
        case(Kind::Autonomous, 16, RK, 128, false),
        case(Kind::Autonomous, 16, BE, 32, false),
    ]
    .into_iter()
    .map(|mut c| {
        // A probe retains its selected dt, but admission is one step.
        c.steps = 1;
        c
    })
    .collect()
}

struct Ledger {
    cap: u64,
    spent: u64,
    log: BufWriter<File>,
}
impl Ledger {
    fn new(root: &Path, prior: u64) -> Self {
        assert!(prior < CAMPAIGN_CAP);
        let f = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(root.join("production-ledger.txt"))
            .unwrap();
        let mut v = Self {
            cap: CAMPAIGN_CAP,
            spent: prior,
            log: BufWriter::new(f),
        };
        writeln!(v.log, "prior_debit={prior} cap={CAMPAIGN_CAP}").unwrap();
        v.log.flush().unwrap();
        v
    }
    fn reserve(&mut self, label: &str, bound: u64) -> ChannelBudget3 {
        assert!(
            self.spent.checked_add(bound).unwrap() <= self.cap,
            "cumulative production cap"
        );
        self.spent += bound;
        writeln!(
            self.log,
            "RESERVE {label} bound={bound} charged={}",
            self.spent
        )
        .unwrap();
        self.log.flush().unwrap();
        ChannelBudget3::new(bound)
    }
    fn reconcile(&mut self, label: &str, bound: u64, budget: &ChannelBudget3, status: &str) {
        self.spent -= budget.remaining();
        writeln!(
            self.log,
            "RECONCILE {label} bound={bound} actual={} charged={} status={status}",
            bound - budget.remaining(),
            self.spent
        )
        .unwrap();
        self.log.flush().unwrap();
    }
}

#[derive(Debug)]
struct ResultField {
    case: Case,
    u: Vec<f64>,
    p: Vec<f64>,
    uerror: f64,
    perror: f64,
    shear: [f64; 2],
    credits: u64,
    energy: f64,
    initial_energy: f64,
    viscous: f64,
    temporal: f64,
}
fn write_vector(out: &mut impl Write, name: &str, v: &[f64], h: &mut Harness) {
    h.rows(v.len());
    out.write_all(&(name.len() as u64).to_le_bytes()).unwrap();
    out.write_all(name.as_bytes()).unwrap();
    out.write_all(&(v.len() as u64).to_le_bytes()).unwrap();
    for v in v {
        out.write_all(&v.to_bits().to_le_bytes()).unwrap();
    }
}
fn stage_file_limit(g: Grid, s: usize, linear: bool) -> u64 {
    8 * s as u64 * ((3 + 2 * usize::from(linear)) * g.m + 2 * g.n) as u64 + 4096
}
#[test]
#[ignore = "bounded artifact serialization requires an evidence directory"]
fn largest_stage_serialization_fits_and_old_limit_refuses() {
    let root = PathBuf::from(
        std::env::var_os("NAVIER_CHANNEL3_SERIALIZATION_OUTPUT")
            .expect("bounded serialization evidence directory"),
    );
    fs::create_dir(&root).unwrap();
    let mut h = Harness::new(2_000_000, 8_000_000);
    h.exact = exact::Work::new(0);
    let g = Grid {
        shape: [32; 3],
        n: 32_usize.pow(3),
        m: 32 * 32 * 95,
        inv: [1.0; 3],
        rates: [1.0; 3],
        volume: 1.0,
    };
    h.admit(g.m + g.n);
    let u = h.zeros(g.m);
    let p = h.zeros(g.n);
    let s = 2;
    let limit = stage_file_limit(g, s, false);
    let mut out = file(&root.join("largest-stage.bin"), limit);
    for i in 0..s {
        write_vector(&mut out, &format!("stage{i}_u"), &u, &mut h);
        write_vector(&mut out, &format!("stage{i}_p"), &p, &mut h);
    }
    for i in 0..s {
        write_stage_residuals(&mut out, i, &u, &u, &p, true, &mut h);
    }
    out.flush().unwrap();
    let bytes = limit - out.remaining;
    drop(out);
    assert_eq!(
        fs::metadata(root.join("largest-stage.bin")).unwrap().len(),
        bytes
    );
    let payload = 8 * s as u64 * (3 * g.m + 2 * g.n) as u64;
    assert!(bytes >= payload && bytes <= limit);
    let old_limit = 8 * s as u64 * (2 * g.m + 2 * g.n) as u64 + 4096;
    assert!(bytes > old_limit);
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut out = file(&root.join("old-limit-partial.bin"), old_limit);
        for i in 0..s {
            write_vector(&mut out, &format!("stage{i}_u"), &u, &mut h);
            write_vector(&mut out, &format!("stage{i}_p"), &p, &mut h);
        }
        for i in 0..s {
            write_stage_residuals(&mut out, i, &u, &u, &p, false, &mut h);
        }
        out.flush().unwrap();
    }));
    assert!(refused.is_err());
    let partial = fs::metadata(root.join("old-limit-partial.bin"))
        .unwrap()
        .len();
    assert!(partial <= old_limit);
    assert!(bytes + partial <= 16 * 1024 * 1024);
    let c = case(Kind::Spatial, 32, ChannelMethod3::RadauIIA, 64, false);
    let n = g.n as u64;
    let m = g.m as u64;
    assert_eq!(
        c.field_bytes(),
        8 * (m + n) + c.steps as u64 * (8 * (3 * m + n) + payload + 73_728) + 8192
    );
    eprintln!(
        "SERIALIZATION_CONTROL bytes={bytes} partial_bytes={partial} limit={limit} old_limit={old_limit} logical_entries={} dyadic_primitives=0 native=0",
        h.units
    );
}
fn write_stage_residuals(
    out: &mut impl Write,
    i: usize,
    residual: &[f64],
    ordinary: &[f64],
    divergence: &[f64],
    linear: bool,
    h: &mut Harness,
) {
    let name = if linear {
        format!("stage{i}_original_nonlinear_r")
    } else {
        format!("stage{i}_r")
    };
    write_vector(out, &name, residual, h);
    write_vector(out, &format!("stage{i}_ordinary_r"), ordinary, h);
    write_vector(out, &format!("stage{i}_d"), divergence, h);
}
fn write_linear_residuals(
    out: &mut impl Write,
    i: usize,
    linear: &observer::LinearStage,
    h: &mut Harness,
) {
    write_vector(out, &format!("stage{i}_linear_r"), &linear.residual, h);
    write_vector(
        out,
        &format!("stage{i}_ordinary_linear_r"),
        &linear.ordinary_residual,
        h,
    );
}
struct LimitedWriter {
    inner: BufWriter<File>,
    remaining: u64,
}
impl Write for LimitedWriter {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() as u64 > self.remaining {
            return Err(io::Error::other("artifact byte admission"));
        }
        let n = self.inner.write(buf)?;
        self.remaining -= n as u64;
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}
fn file(path: &Path, limit: u64) -> LimitedWriter {
    LimitedWriter {
        inner: BufWriter::new(
            OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(path)
                .unwrap(),
        ),
        remaining: limit,
    }
}
fn forcing(fields: &Fields, c: Case, t: f64, h: &mut Harness) -> Vec<f64> {
    match c.kind {
        Kind::Spatial => fields.continuum_force(t, 0.15, h),
        Kind::Temporal => fields.semidiscrete_force(t, h),
        Kind::Autonomous => h.zeros(fields.g.m),
    }
}
fn l2(a: &[f64], b: &[f64], volume: f64) -> f64 {
    assert_eq!(a.len(), b.len());
    (volume * a.iter().zip(b).map(|(a, b)| (a - b).powi(2)).sum::<f64>()).sqrt()
}

fn run(
    c: Case,
    root: &Path,
    ledger: &mut Ledger,
    h: &mut Harness,
    numeric_io: Option<&resources::NumericalIo>,
) -> ResultField {
    let path = root.join(c.label());
    fs::create_dir(&path).unwrap();
    let mut log = file(&path.join("history.txt"), 65_536 * c.steps as u64 + 4096);
    let op = operator(
        [c.n; 3],
        [2.0 * std::f64::consts::PI, 1.0, 2.0 * std::f64::consts::PI],
        0.15,
    );
    let g = Grid::new(&op);
    let expected_workspace = resources::workspace(g.shape, stages(c.method)).0;
    let fields = Fields::new(g, c.kind == Kind::Autonomous, h);
    let old = if c.kind == Kind::Autonomous {
        fields.autonomous(h)
    } else {
        fields.velocity(0.0, c.kind == Kind::Temporal, h)
    };
    let pressure = if c.kind == Kind::Autonomous {
        h.zeros(g.n)
    } else {
        fields.pressure(0.0, h)
    };
    let initial_energy = 0.5 * g.volume * old.iter().map(|v| v * v).sum::<f64>();
    let mut initial = file(&path.join("initial.bin"), 8 * (g.m + g.n) as u64 + 4096);
    write_vector(&mut initial, "u0", &old, h);
    write_vector(&mut initial, "p0", &pressure, h);
    initial.flush().unwrap();
    let mut state = op.state(old, pressure, 0.0).unwrap();
    let (mut credits, mut viscous, mut temporal) = (0_u64, 0.0, 0.0);
    let mut energy = initial_energy;
    writeln!(log,"case={c:?} dt={:.17e} T={HORIZON:.17e} initial_energy={initial_energy:.17e} production_bound={} harness_bound={} field_bytes_bound={}",c.dt(),c.bound(),c.harness_bound(),c.field_bytes()).unwrap();
    log.flush().unwrap();
    for step in 0..c.steps {
        let dt = c.dt();
        let times = state.stage_times(c.method, dt).unwrap();
        let s = stages(c.method);
        let source = h.copy(state.current().velocity().values());
        let mut forces = Vec::with_capacity(s);
        for &stage_time in &times.stages[..s] {
            forces.push(forcing(&fields, c, stage_time, h));
        }
        let input_path = path.join(format!("input-{step:04}.bin"));
        let mut input = file(&input_path, 8 * ((1 + s) * g.m + g.n) as u64 + 4096);
        write_vector(
            &mut input,
            "times",
            &[times.source, times.stages[0], times.stages[1], dt],
            h,
        );
        write_vector(
            &mut input,
            "source_u",
            state.current().velocity().values(),
            h,
        );
        write_vector(
            &mut input,
            "source_p",
            state.current().pressure().values(),
            h,
        );
        for (i, f) in forces.iter().enumerate() {
            write_vector(&mut input, &format!("force{i}"), f, h);
        }
        input.flush().unwrap();
        drop(input);
        if let Some(io) = numeric_io {
            io.payload(
                fs::metadata(&input_path).unwrap().len(),
                "new history input hash",
            )
            .unwrap();
        }
        let input_hash = Command::new("shasum")
            .args(["-a", "256"])
            .arg(&input_path)
            .output()
            .unwrap();
        assert!(input_hash.status.success());
        log.write_all(&input_hash.stdout).unwrap();
        log.flush().unwrap();
        let mut binary = file(
            &path.join(format!("stage-{step:04}.bin")),
            stage_file_limit(g, s, c.linear),
        );
        let bound = if c.linear {
            resources::linear(g.shape, s as u64)
        } else {
            resources::nonlinear(g.shape, s as u64, 12)
        };
        let label = format!("{}:{step}", c.label());
        let mut budget = ledger.reserve(&label, bound);
        let l = policy(&op, c.momentum());
        if c.linear {
            let prepared = state.prepare_radau(
                op.acceleration(h.copy(&forces[0])).unwrap(),
                op.acceleration(h.copy(&forces[1])).unwrap(),
                dt,
                l.flow,
                &mut budget,
            );
            match prepared {
                Ok(prepared) => {
                    let r = prepared.receipt();
                    assert!(r.workspace_values() <= expected_workspace);
                    let first = r.intermediate().unwrap();
                    let pairs = [
                        (first.velocity().values(), first.pressure().values()),
                        (
                            prepared.candidate().velocity().values(),
                            prepared.candidate().pressure().values(),
                        ),
                    ];
                    let f = [forces[0].as_slice(), forces[1].as_slice()];
                    for (i, (u, p)) in pairs.iter().enumerate() {
                        write_vector(&mut binary, &format!("stage{i}_u"), u, h);
                        write_vector(&mut binary, &format!("stage{i}_p"), p, h);
                    }
                    binary.flush().unwrap();
                    writeln!(log,"PREOBSERVER step={step} times={times:?} linear_work={:?} stage_work={:?} operations={} budget_remaining={} workspace={}",
                        r.diagnostics().work,r.diagnostics().stages().iter().map(|s|s.work).collect::<Vec<_>>(),r.operations(),budget.remaining(),r.workspace_values()).unwrap();
                    log.flush().unwrap();
                    // The linear comparison still records its original nonlinear
                    // residual, while Stokes acceptance uses its linear equations.
                    let own = observer::assess_stokes(g, c.method, &source, &pairs, &f, dt, h);
                    for (i, stage) in own.stages[..pairs.len()].iter().enumerate() {
                        write_stage_residuals(
                            &mut binary,
                            i,
                            &stage.residual,
                            &stage.ordinary_residual,
                            &stage.divergence,
                            true,
                            h,
                        );
                        let linear = stage.linear.as_ref().unwrap();
                        write_linear_residuals(&mut binary, i, linear, h);
                    }
                    binary.flush().unwrap();
                    observer::compare_linear(&own, r.diagnostics(), 1e-11);
                    for (i, stage) in own.stages.iter().enumerate() {
                        writeln!(log,"EXACT_STOKES_OBSERVER stage={i} {} discrepancy={:.17e} nonlinear_diagnostic={}",stage.linear.as_ref().unwrap().exact_momentum.description(),stage.linear.as_ref().unwrap().residual_discrepancy,stage.exact_momentum.description()).unwrap();
                        log.flush().unwrap();
                        assert_eq!(pairs[i].1[0], 0.0);
                        assert!(
                            stage
                                .linear
                                .as_ref()
                                .unwrap()
                                .exact_momentum
                                .within(c.momentum())
                        );
                        assert!(maximum(&stage.divergence) <= 1e-9);
                    }
                    let scalars = r
                        .diagnostics()
                        .stages()
                        .iter()
                        .map(|s| {
                            (
                                s.maximum_momentum(),
                                s.maximum_divergence(),
                                s.work,
                                s.velocity_imaginary,
                                s.pressure_imaginary,
                                s.pressure_gauge,
                                s.reconstruction,
                                s.derivative_rounding,
                            )
                        })
                        .collect::<Vec<_>>();
                    writeln!(log,"step={step} times={times:?} linear_work={:?} linear_stages={scalars:?} nonlinear_observer_work={:?} linear_observer_work={:?} operations={} workspace={}",r.diagnostics().work,own.work,own.linear_work.unwrap(),r.operations(),r.workspace_values()).unwrap();
                    energy = r.diagnostics().work.energy;
                    viscous += r.diagnostics().work.interior_loss + r.diagnostics().work.wall_loss;
                    temporal += r.diagnostics().work.temporal_loss;
                    prepared.commit();
                }
                Err(e) => {
                    ledger.reconcile(&label, bound, &budget, &format!("refused {e:?}"));
                    panic!("{label}: {e:?}");
                }
            }
        } else {
            let first = op.acceleration(h.copy(&forces[0])).unwrap();
            let prepared = if s == 1 {
                state.prepare_centered_backward_euler(first, dt, l, &mut budget)
            } else {
                state.prepare_centered_radau(
                    first,
                    op.acceleration(h.copy(&forces[1])).unwrap(),
                    dt,
                    l,
                    &mut budget,
                )
            };
            match prepared {
                Ok(prepared) => {
                    let r = prepared.receipt();
                    assert!(r.workspace_values() <= expected_workspace);
                    let mut pairs = Vec::with_capacity(s);
                    if let Some(first) = r.intermediate() {
                        pairs.push((first.velocity().values(), first.pressure().values()));
                    }
                    pairs.push((
                        prepared.candidate().velocity().values(),
                        prepared.candidate().pressure().values(),
                    ));
                    let fs = forces.iter().map(Vec::as_slice).collect::<Vec<_>>();
                    for (i, (u, p)) in pairs.iter().enumerate() {
                        write_vector(&mut binary, &format!("stage{i}_u"), u, h);
                        write_vector(&mut binary, &format!("stage{i}_p"), p, h);
                    }
                    binary.flush().unwrap();
                    writeln!(log,"PREOBSERVER step={step} times={times:?} source_cfl={:.17e} initial_residual={:.17e} iterations={:?} work={:?} stage_work={:?} operations={} budget_remaining={} workspace={}",
                        r.source_cfl(),r.initial_residual(),r.iterations(),r.diagnostics().work,
                        r.diagnostics().stages().iter().map(|s|s.work).collect::<Vec<_>>(),r.operations(),budget.remaining(),r.workspace_values()).unwrap();
                    log.flush().unwrap();
                    let own = observer::assess(
                        g,
                        c.method,
                        prepared.source().velocity().values(),
                        &pairs,
                        &fs,
                        dt,
                        h,
                    );
                    for (i, stage) in own.stages[..pairs.len()].iter().enumerate() {
                        write_stage_residuals(
                            &mut binary,
                            i,
                            &stage.residual,
                            &stage.ordinary_residual,
                            &stage.divergence,
                            false,
                            h,
                        );
                    }
                    binary.flush().unwrap();
                    for (i, stage) in own.stages.iter().enumerate() {
                        writeln!(log, "EXACT_OBSERVER stage={i} {} derivative_discrepancy={:.17e} residual_discrepancy={:.17e} exact_pass={}", stage.exact_momentum.description(), stage.derivative_discrepancy, stage.residual_discrepancy, stage.exact_momentum.within(c.momentum())).unwrap();
                    }
                    log.flush().unwrap();
                    observer::compare(&own, r.diagnostics(), 1e-11);
                    for (i, (u, p)) in pairs.iter().enumerate() {
                        assert_eq!(p[0], 0.0);
                        assert!(own.stages[i].exact_momentum.within(c.momentum()));
                        assert!(maximum(&own.stages[i].divergence) <= 1e-9);
                        assert_eq!(r.forcing().at(i).unwrap().values(), forces[i]);
                        close(
                            g.cfl(u, dt, h),
                            r.iterations().last().unwrap().outgoing_cfl[i],
                            1e-12,
                        );
                    }
                    close(
                        g.cfl(prepared.source().velocity().values(), dt, h),
                        r.source_cfl(),
                        1e-12,
                    );
                    let scalars = r
                        .diagnostics()
                        .stages()
                        .iter()
                        .map(|s| {
                            (
                                s.maximum_momentum(),
                                s.maximum_divergence(),
                                s.work,
                                s.divergence_inheritance,
                                s.residual_rounding,
                                s.flow().velocity_imaginary,
                                s.flow().pressure_imaginary,
                                s.flow().pressure_gauge,
                                s.flow().reconstruction,
                                s.flow().derivative_rounding,
                            )
                        })
                        .collect::<Vec<_>>();
                    writeln!(log,"step={step} times={times:?} source_cfl={:.17e} initial_residual={:.17e} iterations={:?} work={:?} stages={:?} observer_work={:?} operations={} workspace={} harness_units={}",
                        r.source_cfl(),r.initial_residual(),r.iterations(),r.diagnostics().work,
                        scalars,own.work,r.operations(),r.workspace_values(),h.units).unwrap();
                    energy = r.diagnostics().work.energy;
                    viscous += r.diagnostics().work.interior_loss + r.diagnostics().work.wall_loss;
                    temporal += r.diagnostics().work.temporal_loss;
                    prepared.commit();
                }
                Err(e) => {
                    ledger.reconcile(&label, bound, &budget, &format!("refused {e:?}"));
                    panic!("{label}: {e:?}");
                }
            }
        }
        credits += bound - budget.remaining();
        ledger.reconcile(&label, bound, &budget, "accepted");
        binary.flush().unwrap();
        log.flush().unwrap();
    }
    let endpoint = c.dt() * c.steps as f64;
    assert_eq!(state.current().time(), endpoint);
    let u = h.copy(state.current().velocity().values());
    let p = h.copy(state.current().pressure().values());
    let (uerror, perror, shear) = if c.kind == Kind::Autonomous {
        (f64::NAN, f64::NAN, [f64::NAN; 2])
    } else {
        (
            l2(
                &u,
                &fields.velocity(endpoint, c.kind == Kind::Temporal, h),
                g.volume,
            ),
            l2(&p, &fields.pressure(endpoint, h), g.volume),
            if c.kind == Kind::Spatial {
                fields.shear_error(&u, endpoint, 0.15, h)
            } else {
                [f64::NAN; 2]
            },
        )
    };
    let result = ResultField {
        case: c,
        u,
        p,
        uerror,
        perror,
        shear,
        credits,
        energy,
        initial_energy,
        viscous,
        temporal,
    };
    writeln!(log,"endpoint u_l2={uerror:.17e} p_l2={perror:.17e} shear={shear:?} credits={credits} energy={energy:.17e} viscous={viscous:.17e} temporal={temporal:.17e}").unwrap();
    log.flush().unwrap();
    result
}

fn positive(x: f64) -> f64 {
    assert!(
        x.is_finite() && x > 0.0,
        "undefined comparison denominator {x}"
    );
    x
}
fn order(a: f64, b: f64, ratio: f64) -> f64 {
    (positive(a) / positive(b)).ln() / ratio.ln()
}
fn differences(a: &ResultField, b: &ResultField) -> [f64; 2] {
    assert_eq!(a.case.n, b.case.n);
    let volume = 4.0 * std::f64::consts::PI.powi(2) / (a.case.n as f64).powi(3);
    [l2(&a.u, &b.u, volume), l2(&a.p, &b.p, volume)]
}
fn validate(results: &[ResultField], root: &Path) {
    use ChannelMethod3::{BackwardEuler as BE, RadauIIA as RK};
    let mut log = file(&root.join("comparisons.txt"), 65_536);
    let get = |kind, n, method, steps, tight, linear| {
        results
            .iter()
            .find(|r| {
                r.case.kind == kind
                    && r.case.n == n
                    && r.case.method == method
                    && r.case.steps == steps
                    && r.case.tight == tight
                    && r.case.linear == linear
            })
            .unwrap()
    };
    let spatial = [
        get(Kind::Spatial, 16, RK, 32, false, false),
        get(Kind::Spatial, 24, RK, 32, false, false),
        get(Kind::Spatial, 32, RK, 32, false, false),
    ];
    for field in 0..2 {
        let err = |r: &ResultField| if field == 0 { r.uerror } else { r.perror };
        let orders = [
            order(err(spatial[0]), err(spatial[1]), 1.5),
            order(err(spatial[1]), err(spatial[2]), 4.0 / 3.0),
        ];
        writeln!(log, "spatial field={field} orders={orders:?}").unwrap();
        log.flush().unwrap();
        assert!(orders[0] >= 1.8 && orders[1] >= 1.9);
    }
    for wall in 0..2 {
        let orders = [
            order(spatial[0].shear[wall], spatial[1].shear[wall], 1.5),
            order(spatial[1].shear[wall], spatial[2].shear[wall], 4.0 / 3.0),
        ];
        writeln!(log, "wall_shear wall={wall} orders={orders:?}").unwrap();
        log.flush().unwrap();
        assert!(orders.iter().all(|&v| v >= 0.9));
    }
    let half = get(Kind::Spatial, 32, RK, 64, false, false);
    let contam = differences(spatial[2], half);
    assert!(contam[0] < 0.02 * positive(spatial[2].uerror));
    assert!(contam[1] < 0.02 * positive(spatial[2].perror));
    writeln!(log, "spatial_dt_field_changes={contam:?}").unwrap();
    for steps in [32, 64] {
        let normal = get(Kind::Spatial, 32, RK, steps, false, false);
        let tight = get(Kind::Spatial, 32, RK, steps, true, false);
        let d = differences(normal, tight);
        assert!(d[0] < 0.01 * positive(normal.uerror));
        assert!(d[1] < 0.01 * positive(normal.perror));
        writeln!(log, "spatial_tighter steps={steps} changes={d:?}").unwrap();
    }
    for method in [BE, RK] {
        for field in 0..2 {
            let err = |r: &ResultField| if field == 0 { r.uerror } else { r.perror };
            let r = [4, 8, 16, 32].map(|s| get(Kind::Temporal, 8, method, s, false, false));
            let orders = std::array::from_fn::<_, 3, _>(|i| order(err(r[i]), err(r[i + 1]), 2.0));
            writeln!(
                log,
                "temporal method={method:?} field={field} orders={orders:?}"
            )
            .unwrap();
            log.flush().unwrap();
            assert!(
                orders
                    .iter()
                    .all(|&o| o >= if method == BE { 0.9 } else { 2.7 })
            );
            if method == RK {
                assert!(orders[2] >= 2.8);
            }
        }
        for steps in [16, 32] {
            let normal = get(Kind::Temporal, 8, method, steps, false, false);
            let tight = get(Kind::Temporal, 8, method, steps, true, false);
            let adjacent = get(Kind::Temporal, 8, method, steps / 2, false, false);
            let changes = differences(normal, tight);
            let scale = differences(normal, adjacent);
            for a in 0..2 {
                assert!(changes[a] < 0.01 * positive(scale[a]));
            }
            writeln!(log,"temporal_tighter method={method:?} steps={steps} changes={changes:?} adjacent={scale:?}").unwrap();
        }
    }
    let reference = get(Kind::Autonomous, 16, RK, 128, false, false);
    let refhalf = get(Kind::Autonomous, 16, RK, 64, false, false);
    let comparison = get(Kind::Autonomous, 16, RK, 8, false, false);
    let be = get(Kind::Autonomous, 16, BE, 32, false, false);
    let gap = differences(refhalf, reference);
    let rkerr = differences(comparison, reference);
    let beerr = differences(be, reference);
    for a in 0..2 {
        assert!(positive(gap[a]) < 0.01 * positive(rkerr[a].min(beerr[a])));
    }
    let stokes = get(Kind::Autonomous, 16, RK, 128, false, true);
    let separation = differences(reference, stokes)[0];
    let volume = 4.0 * std::f64::consts::PI.powi(2) / (16.0_f64).powi(3);
    let initial_rms = (2.0 * reference.initial_energy / (volume * reference.u.len() as f64)).sqrt();
    let separation_rms = separation / (volume * reference.u.len() as f64).sqrt();
    assert!(separation_rms >= 1e-4 * initial_rms);
    assert!(separation >= 100.0 * gap[0]);
    let r128 = get(Kind::Autonomous, 16, RK, 16, false, false);
    let r256 = get(Kind::Autonomous, 16, RK, 32, false, false);
    assert!((r128.energy - r256.energy).abs() < 0.001 * reference.initial_energy);
    assert!((r128.viscous - r256.viscous).abs() < 0.002 * reference.initial_energy);
    for steps in [8, 16, 32, 64, 128] {
        let normal = get(Kind::Autonomous, 16, RK, steps, false, false);
        assert!(normal.temporal / positive(normal.viscous + normal.temporal) < 0.01);
        writeln!(
            log,
            "autonomous_refinement steps={steps} difference={:?} temporal_share={:.17e}",
            differences(normal, reference),
            normal.temporal / (normal.viscous + normal.temporal)
        )
        .unwrap();
    }
    for (method, steps) in [(RK, 8), (RK, 64), (RK, 128), (BE, 32)] {
        let normal = get(Kind::Autonomous, 16, method, steps, false, false);
        let tight = get(Kind::Autonomous, 16, method, steps, true, false);
        let d = differences(normal, tight);
        let scale = if method == RK && steps >= 64 {
            gap
        } else {
            differences(normal, reference)
        };
        for a in 0..2 {
            assert!(d[a] < 0.01 * positive(scale[a]));
        }
        writeln!(
            log,
            "autonomous_tighter method={method:?} steps={steps} changes={d:?} scale={scale:?}"
        )
        .unwrap();
    }
    writeln!(log,"reference_gap={gap:?} Radau64_error={rkerr:?} BE256_error={beerr:?} nonlinear_stokes_separation={separation:.17e} initial_u_rms={initial_rms:.17e} descriptive_error_ratio={:.17e} descriptive_actual_credit_ratio={:.17e}",rkerr[0]/beerr[0],comparison.credits as f64/be.credits as f64).unwrap();
    log.flush().unwrap();
}

fn source_hashes() -> io::Result<String> {
    let mut paths = vec![
        PathBuf::from("Cargo.toml"),
        PathBuf::from("Cargo.lock"),
        PathBuf::from("tests/channel3_transport.rs"),
    ];
    fn visit(path: &Path, paths: &mut Vec<PathBuf>) -> io::Result<()> {
        for entry in fs::read_dir(path)? {
            let path = entry?.path();
            if path.is_dir() {
                visit(&path, paths)?;
            } else if path.extension().is_some_and(|v| v == "rs") {
                paths.push(path);
            }
        }
        Ok(())
    }
    visit(Path::new("src"), &mut paths)?;
    visit(Path::new("tests/channel3_transport"), &mut paths)?;
    paths.sort();
    let output = Command::new("shasum")
        .arg("-a")
        .arg("256")
        .args(paths)
        .output()?;
    if !output.status.success() {
        return Err(io::Error::other(
            String::from_utf8_lossy(&output.stderr).to_string(),
        ));
    }
    String::from_utf8(output.stdout).map_err(io::Error::other)
}
fn artifact_hashes(root: &Path, numeric_io: Option<&resources::NumericalIo>) -> io::Result<()> {
    fn visit(path: &Path, files: &mut Vec<PathBuf>) -> io::Result<()> {
        for entry in fs::read_dir(path)? {
            let p = entry?.path();
            if p.is_dir() {
                visit(&p, files)?;
            } else if p.extension().is_some_and(|s| s == "bin") {
                files.push(p);
            }
        }
        Ok(())
    }
    let mut files = Vec::new();
    visit(root, &mut files)?;
    files.sort();
    let mut out = LimitedWriter {
        inner: BufWriter::new(
            OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(root.join("fields.sha256"))?,
        ),
        remaining: 2 * 1024 * 1024,
    };
    for paths in files.chunks(64) {
        if let Some(io) = numeric_io {
            for path in paths {
                io.payload(fs::metadata(path)?.len(), "new output finalizer hash")?;
            }
        }
        let hash = Command::new("shasum")
            .args(["-a", "256"])
            .args(paths)
            .output()?;
        if !hash.status.success() {
            return Err(io::Error::other(
                String::from_utf8_lossy(&hash.stderr).to_string(),
            ));
        }
        out.write_all(&hash.stdout)?;
    }
    out.flush()
}
struct Provenance {
    root: PathBuf,
    before: String,
    attempted: bool,
    numeric_io: Option<resources::NumericalIo>,
}
impl Provenance {
    fn finish(&mut self) -> io::Result<()> {
        self.attempted = true;
        let fields = artifact_hashes(&self.root, self.numeric_io.as_ref());
        let after = source_hashes()?;
        fs::write(self.root.join("source-after.sha256"), &after)?;
        fs::write(
            self.root.join("source-identity.txt"),
            format!("live_tree_unchanged={}\n", self.before == after),
        )?;
        fields?;
        if self.before != after {
            return Err(io::Error::other(
                "live source changed during execution; captured binary/build identity is separate",
            ));
        }
        Ok(())
    }
}
impl Drop for Provenance {
    fn drop(&mut self) {
        if !self.attempted
            && let Err(error) = self.finish()
        {
            eprintln!("CUSTODY_FAILURE {error}");
            let _ = fs::write(self.root.join("custody-failure.txt"), error.to_string());
        }
    }
}
fn hash_file(path: &Path) -> io::Result<String> {
    let output = Command::new("shasum")
        .args(["-a", "256"])
        .arg(path)
        .output()?;
    if !output.status.success() {
        return Err(io::Error::other("file hash refused"));
    }
    let text = String::from_utf8(output.stdout).map_err(io::Error::other)?;
    text.split_whitespace()
        .next()
        .filter(|s| s.len() == 64)
        .map(str::to_owned)
        .ok_or_else(|| io::Error::other("invalid SHA256 response"))
}
fn same_identity(actual: &str, expected: &str, kind: &str) -> io::Result<()> {
    if actual == expected {
        Ok(())
    } else {
        Err(io::Error::other(format!(
            "{kind} differs from reviewed captured build"
        )))
    }
}
fn verify_build(
    root: &Path,
    bundle: &Path,
    binary: &Path,
    live: &str,
    expected_seal: &str,
) -> io::Result<()> {
    let seal_bytes = requalification::bounded_bytes(&bundle.join("build-seal.txt"), 65536)?;
    same_identity(
        &requalification::digest(&seal_bytes)?,
        expected_seal,
        "reviewed build seal",
    )?;
    let seal = String::from_utf8(seal_bytes).map_err(io::Error::other)?;
    let mut fields = std::collections::BTreeMap::new();
    for line in seal.lines() {
        let (k, v) = line
            .split_once('=')
            .ok_or_else(|| io::Error::other("build seal row"))?;
        if fields.insert(k.trim(), v.trim()).is_some() {
            return Err(io::Error::other("duplicate build seal key"));
        }
    }
    let get = |key: &str| {
        fields
            .get(key)
            .copied()
            .ok_or_else(|| io::Error::other(format!("missing build seal {key}")))
    };
    same_identity(get("build_exit")?, "0", "build status")?;
    same_identity(get("rust_version")?, "1.98.0", "Rust version")?;
    let binary_bytes = get("binary_bytes")?
        .parse::<u64>()
        .map_err(io::Error::other)?;
    if fs::metadata(binary)?.len() != binary_bytes {
        return Err(io::Error::other(
            "executed binary byte count differs from reviewed build",
        ));
    }
    same_identity(
        &hash_file(binary)?,
        get("binary_sha256")?,
        "executed binary",
    )?;
    let mut manifests = std::collections::BTreeMap::new();
    for (name, key, limit) in [
        (
            "build-source.sha256",
            "source_manifest_sha256",
            2 * 1024 * 1024,
        ),
        ("build-source.tar", "source_archive_sha256", 8 * 1024 * 1024),
        (
            "build-before.sha256",
            "build_before_sha256",
            2 * 1024 * 1024,
        ),
        ("build-after.sha256", "build_after_sha256", 2 * 1024 * 1024),
        ("build.log", "build_log_sha256", 1024 * 1024),
    ] {
        let bytes = requalification::bounded_bytes(&bundle.join(name), limit)?;
        same_identity(&requalification::digest(&bytes)?, get(key)?, name)?;
        fs::write(root.join(name), &bytes)?;
        if name.ends_with(".sha256") {
            manifests.insert(name, String::from_utf8(bytes).map_err(io::Error::other)?);
        }
    }
    let captured = &manifests["build-source.sha256"];
    same_identity(
        &manifests["build-before.sha256"],
        captured,
        "before-build source",
    )?;
    same_identity(
        &manifests["build-after.sha256"],
        captured,
        "after-build source",
    )?;
    fs::write(root.join("build-seal.txt"), seal.as_bytes())?;
    same_identity(live, captured, "live source tree")
}
fn historical_artifact_preflight(cases: &[Case], binary_bytes: u64) -> io::Result<u64> {
    let fields = cases.iter().try_fold(0_u64, |sum, c| {
        sum.checked_add(c.field_bytes())
            .ok_or_else(|| io::Error::other("historical artifact overflow"))
    })?;
    let forecast = fields
        .checked_add(
            binary_bytes
                .checked_mul(2)
                .ok_or_else(|| io::Error::other("binary byte overflow"))?,
        )
        .and_then(|v| v.checked_add(48 * 1024 * 1024))
        .ok_or_else(|| io::Error::other("artifact forecast overflow"))?;
    if forecast > 2_200_000_000 {
        return Err(io::Error::other(
            "historical campaign artifact admission exceeded; separate requalification admission required",
        ));
    }
    Ok(forecast)
}
fn execute(cases: Vec<Case>, complete: bool, approval: &str) {
    assert_eq!(
        std::env::var("NAVIER_CHANNEL3_CAMPAIGN_APPROVAL").unwrap(),
        approval
    );
    let executable = std::env::current_exe().unwrap();
    historical_artifact_preflight(&cases, fs::metadata(&executable).unwrap().len())
        .expect("historical artifact preflight before allocation/work");
    let root = PathBuf::from(std::env::var("NAVIER_CHANNEL3_ARTIFACT_DIR").unwrap());
    fs::create_dir(&root).unwrap();
    let prior = std::env::var("NAVIER_CHANNEL3_PRIOR_DEBITS")
        .unwrap()
        .parse::<u64>()
        .unwrap();
    let before = source_hashes().expect("live source identity");
    assert!(before.contains("1f1469e931619908c3c7dd7dca98af084958e166a536b55e88604e17d352c17c  src/cartesian/channel3/advection_layout.rs"));
    fs::write(root.join("source-before.sha256"), &before).unwrap();
    let mut provenance = Provenance {
        root: root.clone(),
        before: before.clone(),
        attempted: false,
        numeric_io: None,
    };
    let bundle = PathBuf::from(
        std::env::var("NAVIER_CHANNEL3_REVIEWED_BUILD")
            .expect("reviewed binary/source build bundle"),
    );
    let expected_seal = std::env::var("NAVIER_CHANNEL3_EXPECTED_BUILD_SEAL_SHA256")
        .expect("reviewed build seal SHA256");
    let executable = std::env::current_exe().unwrap();
    verify_build(&root, &bundle, &executable, &before, &expected_seal)
        .expect("reviewed captured build identity");
    let rust = Command::new("rustc")
        .arg("+1.98.0")
        .arg("--version")
        .output()
        .unwrap();
    assert!(rust.status.success());
    fs::write(root.join("toolchain.txt"), rust.stdout).unwrap();
    let executable = std::env::current_exe().unwrap();
    assert!(
        fs::metadata(&executable).unwrap().len() <= 64 * 1024 * 1024,
        "binary archive byte admission"
    );
    fs::copy(&executable, root.join("qualification-binary")).unwrap();
    let binary_hash = Command::new("shasum")
        .args(["-a", "256"])
        .arg(root.join("qualification-binary"))
        .output()
        .unwrap();
    assert!(binary_hash.status.success());
    fs::write(root.join("binary.sha256"), binary_hash.stdout).unwrap();
    assert!(prior + cases.iter().map(|c| c.bound()).sum::<u64>() <= CAMPAIGN_CAP);
    let harness_bound = cases.iter().map(|c| c.harness_bound()).sum();
    let mut h = Harness::new(harness_bound, 8_000_000);
    h.admit(resources::campaign_live(&cases));
    let mut ledger = Ledger::new(&root, prior);
    let mut results = Vec::new();
    results
        .try_reserve_exact(cases.len())
        .expect("retained endpoint admission");
    for c in cases {
        results.push(run(c, &root, &mut ledger, &mut h, None));
    }
    h.rows(128 * results.iter().map(|r| r.u.len() + r.p.len()).sum::<usize>());
    if complete {
        validate(&results, &root);
    }
    provenance
        .finish()
        .expect("field and source evidence finalization");
    fs::write(root.join("completion.txt"),format!("accepted=true cumulative_production={} harness_units={} harness_bound={} live_slot_bound=8000000\n",ledger.spent,h.units,h.cap)).unwrap();
}
#[test]
#[ignore = "nine selected probes require parent approval of actual native and harness resource bounds"]
fn frozen_centered_channel_probes() {
    execute(probes(), false, PROBE_APPROVAL);
}
#[test]
#[ignore = "full frozen histories require parent approval of actual native and harness resource bounds"]
fn frozen_centered_channel_histories() {
    execute(schedule(), true, APPROVAL);
}

#[test]
fn custody_refuses_stale_builds_and_hashes_partial_failure_records_once() {
    let mut h = Harness::small();
    h.admit(16384);
    h.rows(20_000);
    let root = std::env::var_os("NAVIER_CHANNEL3_SMALL_CUSTODY_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            std::env::temp_dir().join(format!(
                "navier-channel3-custody-{}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos()
            ))
        });
    fs::create_dir(&root).unwrap();
    let before = source_hashes().unwrap();
    let partial = root.join("partial");
    fs::create_dir(&partial).unwrap();
    let refused = std::panic::catch_unwind(|| {
        let _guard = Provenance {
            root: partial.clone(),
            before: before.clone(),
            attempted: false,
            numeric_io: None,
        };
        let mut data = file(&partial.join("candidate.bin"), 128);
        data.write_all(&[3, 1, 4, 1, 5]).unwrap();
        panic!("intentional observer refusal after candidate record");
    });
    assert!(refused.is_err());
    let manifest = fs::read_to_string(partial.join("fields.sha256")).unwrap();
    assert!(manifest.contains(&hash_file(&partial.join("candidate.bin")).unwrap()));
    assert_eq!(manifest.lines().count(), 1);
    assert!(
        fs::read_to_string(partial.join("source-identity.txt"))
            .unwrap()
            .contains("true")
    );
    let normal = root.join("normal");
    fs::create_dir(&normal).unwrap();
    let mut guard = Provenance {
        root: normal.clone(),
        before: before.clone(),
        attempted: false,
        numeric_io: None,
    };
    guard.finish().unwrap();
    drop(guard);
    assert_eq!(fs::metadata(normal.join("fields.sha256")).unwrap().len(), 0);
    let io_failure = root.join("io-failure");
    fs::create_dir(&io_failure).unwrap();
    fs::write(io_failure.join("fields.sha256"), b"occupied").unwrap();
    drop(Provenance {
        root: io_failure.clone(),
        before: before.clone(),
        attempted: false,
        numeric_io: None,
    });
    assert!(io_failure.join("custody-failure.txt").is_file());
    let bundle = root.join("synthetic-negative-build");
    fs::create_dir(&bundle).unwrap();
    for name in [
        "build-source.sha256",
        "build-before.sha256",
        "build-after.sha256",
    ] {
        fs::write(bundle.join(name), &before).unwrap();
    }
    fs::write(
        bundle.join("build-source.tar"),
        b"unit fixture, no build authority",
    )
    .unwrap();
    fs::write(bundle.join("build.log"), b"negative seal control only").unwrap();
    let binary = std::env::current_exe().unwrap();
    let binary_hash = hash_file(&binary).unwrap();
    let seal = |binary_hash: &str| {
        let mut rows = format!(
            "build_exit=0\nrust_version=1.98.0\nbinary_bytes={}\nbinary_sha256={binary_hash}\n",
            fs::metadata(&binary).unwrap().len()
        );
        for (name, key) in [
            ("build-source.sha256", "source_manifest_sha256"),
            ("build-source.tar", "source_archive_sha256"),
            ("build-before.sha256", "build_before_sha256"),
            ("build-after.sha256", "build_after_sha256"),
            ("build.log", "build_log_sha256"),
        ] {
            rows.push_str(&format!(
                "{key}={}\n",
                hash_file(&bundle.join(name)).unwrap()
            ));
        }
        fs::write(bundle.join("build-seal.txt"), &rows).unwrap();
        requalification::digest(rows.as_bytes()).unwrap()
    };
    let expected_seal = seal(&"0".repeat(64));
    let stale_binary = root.join("stale-binary");
    fs::create_dir(&stale_binary).unwrap();
    assert!(
        verify_build(&stale_binary, &bundle, &binary, &before, &expected_seal)
            .unwrap_err()
            .to_string()
            .contains("executed binary")
    );
    let expected_seal = seal(&binary_hash);
    fs::write(bundle.join("build-source.sha256"), b"changed after seal").unwrap();
    let stale_source = root.join("stale-source");
    fs::create_dir(&stale_source).unwrap();
    assert!(
        verify_build(&stale_source, &bundle, &binary, &before, &expected_seal)
            .unwrap_err()
            .to_string()
            .contains("build-source.sha256")
    );
    fs::write(bundle.join("build-source.sha256"), &before).unwrap();
    fs::write(
        bundle.join("build-after.sha256"),
        b"source changed during build",
    )
    .unwrap();
    let expected_seal = seal(&binary_hash);
    let stale_build = root.join("stale-build");
    fs::create_dir(&stale_build).unwrap();
    assert!(
        verify_build(&stale_build, &bundle, &binary, &before, &expected_seal)
            .unwrap_err()
            .to_string()
            .contains("after-build source")
    );
    eprintln!(
        "CUSTODY_CONTROL artifacts={} native_credits=0 entry_allowance=20000",
        root.display()
    );
}

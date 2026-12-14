//! Paired original/effective-force residual diagnostics, without step authority.
use super::*;
use coordinates::Grid;
use resources::{Harness, NumericalIo};
use std::{
    collections::BTreeMap,
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const MOMENTUM: f64 = 1e-12;
const CONTINUITY: f64 = 1e-9;
const DYADIC_CAP: u64 = 32_000_000;
const LOGICAL_CAP: u64 = 10_000_000;
const FIELD_CAP: usize = 709_632;
const OUTPUT_CAP: usize = 6 * 1024 * 1024;
const APPROVAL: &str = "centered-channel3-paired-residuals-phase2";
type Record = BTreeMap<String, Vec<f64>>;

#[path = "refinement_diagnosis.rs"]
mod refinement;

fn refusal(what: &str) -> io::Error {
    io::Error::other(what)
}
fn fresh(path: &Path) -> io::Result<File> {
    OpenOptions::new().write(true).create_new(true).open(path)
}
fn bounded(mut reader: impl Read, expected: usize, cap: usize) -> io::Result<Vec<u8>> {
    if expected > cap {
        return Err(refusal("read admission"));
    }
    let mut data = vec![
        0;
        expected
            .checked_add(1)
            .ok_or_else(|| refusal("read overflow"))?
    ];
    let mut used = 0;
    while used < data.len() {
        let n = reader.read(&mut data[used..])?;
        if n == 0 {
            break;
        }
        used += n;
    }
    if used != expected {
        return Err(refusal("input changed or truncated"));
    }
    data.truncate(expected);
    Ok(data)
}
fn sha(bytes: &[u8]) -> io::Result<String> {
    let mut child = Command::new("/usr/bin/shasum")
        .args(["-a", "256"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let written = child.stdin.take().unwrap().write_all(bytes);
    if let Err(error) = written {
        let _ = child.kill();
        let _ = child.wait();
        return Err(error);
    }
    let result = child.wait_with_output()?;
    if !result.status.success() {
        return Err(refusal("SHA child"));
    }
    let text = String::from_utf8(result.stdout).map_err(io::Error::other)?;
    let value = text.split_whitespace().next().unwrap_or("");
    if value.len() != 64
        || !value
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err(refusal("SHA shape"));
    }
    Ok(value.to_owned())
}
fn verified(bytes: &[u8], expected: &str) -> io::Result<()> {
    if sha(bytes)? != expected {
        return Err(refusal("expected digest"));
    }
    Ok(())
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
        let data = self
            .bytes
            .get(self.offset..end)
            .ok_or_else(|| refusal("truncated record"))?;
        self.offset = end;
        Ok(data)
    }
    fn integer(&mut self) -> io::Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
}
fn decode(bytes: &[u8], schema: &[(&str, usize)], h: &mut Harness) -> io::Result<Record> {
    if bytes.len() > FIELD_CAP {
        return Err(refusal("field size"));
    }
    let mut c = Cursor { bytes, offset: 0 };
    let mut result = BTreeMap::new();
    for &(name, len) in schema {
        if c.integer()? != name.len() as u64
            || c.take(name.len())? != name.as_bytes()
            || c.integer()? != len as u64
        {
            return Err(refusal("field schema"));
        }
        if len > 12_032 {
            return Err(refusal("field word count"));
        }
        let mut values = h.zeros(len);
        for value in &mut values {
            h.rows(1);
            *value = f64::from_bits(c.integer()?);
            if !value.is_finite() {
                return Err(refusal("nonfinite field"));
            }
        }
        if result.insert(name.to_owned(), values).is_some() {
            return Err(refusal("duplicate field"));
        }
    }
    if c.offset != bytes.len() {
        return Err(refusal("unexpected trailing field"));
    }
    Ok(result)
}
fn input_schema(g: Grid) -> Vec<(&'static str, usize)> {
    vec![
        ("times", 4),
        ("source_u", g.m),
        ("source_p", g.n),
        ("force0", g.m),
        ("force1", g.m),
    ]
}
fn trace_schema(g: Grid) -> Vec<(&'static str, usize)> {
    vec![
        ("stage0_u", g.m),
        ("stage0_p", g.n),
        ("stage0_effective_f", g.m),
        ("stage1_u", g.m),
        ("stage1_p", g.n),
        ("stage1_effective_f", g.m),
        ("stage0_native_r", g.m),
        ("stage0_native_d", g.n),
        ("stage1_native_r", g.m),
        ("stage1_native_d", g.n),
    ]
}
fn payload(
    path: &Path,
    bytes: usize,
    expected: &str,
    schema: &[(&str, usize)],
    io: &NumericalIo,
    h: &mut Harness,
) -> io::Result<Record> {
    io.payload(bytes as u64 + 1, "paired residual input plus sentinel")?;
    let data = bounded(File::open(path)?, bytes, FIELD_CAP)?;
    verified(&data, expected)?;
    decode(&data, schema, h)
}
fn metadata(path: &Path, expected: &str) -> io::Result<Vec<u8>> {
    let size = usize::try_from(fs::metadata(path)?.len()).map_err(io::Error::other)?;
    let data = bounded(File::open(path)?, size, 65536)?;
    verified(&data, expected)?;
    Ok(data)
}
fn grid(bytes: &[u8]) -> io::Result<Grid> {
    let text = std::str::from_utf8(bytes).map_err(io::Error::other)?;
    let get = |name: &str| -> io::Result<&str> {
        let mut values = text.lines().filter_map(|line| line.strip_prefix(name));
        let value = values.next().ok_or_else(|| refusal("constructor field"))?;
        if values.next().is_some() {
            return Err(refusal("duplicate constructor field"));
        }
        Ok(value)
    };
    let array = |name: &str| -> io::Result<[u64; 3]> {
        let value = get(name)?;
        let values = value
            .strip_prefix('[')
            .and_then(|v| v.strip_suffix(']'))
            .ok_or_else(|| refusal("constructor array"))?
            .split(',')
            .map(|v| v.trim().parse::<u64>().map_err(io::Error::other))
            .collect::<io::Result<Vec<_>>>()?;
        values.try_into().map_err(|_| refusal("constructor arity"))
    };
    if array("shape=")? != [16; 3] {
        return Err(refusal("constructor shape"));
    }
    let inv = array("inverse_bits=")?.map(f64::from_bits);
    let rates = array("rate_bits=")?.map(f64::from_bits);
    let volume = f64::from_bits(get("volume_bits=")?.parse().map_err(io::Error::other)?);
    if !inv
        .into_iter()
        .chain(rates)
        .chain([volume])
        .all(|v| v.is_finite() && v > 0.0)
    {
        return Err(refusal("constructor coefficients"));
    }
    Ok(Grid {
        shape: [16; 3],
        n: 4096,
        m: 12032,
        inv,
        rates,
        volume,
    })
}

#[derive(Default, Debug)]
struct Rows {
    source_continuity: usize,
    stage_continuity: usize,
    momentum: usize,
}
struct Continuity {
    maximum: exact::Maximum,
    rows: usize,
    native_discrepancy: f64,
    native_cell: usize,
}
fn continuity(g: Grid, u: &[f64], native: Option<&[f64]>, h: &mut Harness) -> Continuity {
    let one = h.exact.word(1.0);
    let mut maximum = exact::Maximum::new(one.copy());
    let mut rows = 0;
    let (mut native_discrepancy, mut native_cell) = (0.0_f64, 0);
    for z in 0..g.shape[2] {
        for y in 0..g.shape[1] {
            for x in 0..g.shape[0] {
                h.rows(1);
                let before = h.exact.counts().0;
                let q = [x, y, z];
                let value = g.exact_divergence(u, q, &h.exact);
                if let Some(native) = native {
                    h.rows(1);
                    let difference = observer::discrepancy(native[g.cell(q)], value.quotient(&one));
                    if difference > native_discrepancy {
                        native_discrepancy = difference;
                        native_cell = g.cell(q);
                    }
                }
                maximum.update(value, g.cell(q));
                assert!(h.exact.counts().0 - before <= 52);
                rows += 1;
            }
        }
    }
    Continuity {
        maximum,
        rows,
        native_discrepancy,
        native_cell,
    }
}
struct StageResiduals {
    nonlinear: exact::Maximum,
    linear: exact::Maximum,
    continuity: Continuity,
    native_discrepancy: f64,
    native_face: usize,
    native_d_at_exact_max: f64,
}
fn paired(
    g: Grid,
    old: &[f64],
    input: &Record,
    trace: &Record,
    dt: f64,
    h: &mut Harness,
    rows: &mut Rows,
) -> Vec<StageResiduals> {
    assert!(dt.is_finite() && dt > 0.0);
    let velocity = [trace["stage0_u"].as_slice(), trace["stage1_u"].as_slice()];
    let denominator = h.exact.word(dt).integer(2);
    let mut result = Vec::with_capacity(2);
    for stage in 0..2 {
        let u = velocity[stage];
        let p = &trace[&format!("stage{stage}_p")];
        assert_eq!(p[0], 0.0);
        let f = &input[&format!("force{stage}")];
        let effective = &trace[&format!("stage{stage}_effective_f")];
        let native = &trace[&format!("stage{stage}_native_r")];
        let mut nonlinear = exact::Maximum::new(denominator.copy());
        let mut linear = exact::Maximum::new(denominator.copy());
        let mut native_discrepancy = 0.0_f64;
        let mut native_face = 0;
        g.each(|k, a, q| {
            h.rows(1);
            let before = h.exact.counts().0;
            let n = observer::exact_numerator(
                ChannelMethod3::RadauIIA,
                old[k],
                &velocity,
                stage,
                k,
                &h.exact,
            );
            let spatial = g.exact_spatial(u, p, a, q, &h.exact, false);
            let nonlinear_h = observer::exact_h(&n, &spatial, f[k], &denominator, &h.exact);
            let linear_spatial = spatial
                .viscous
                .copy()
                .neg()
                .add(&spatial.gradient)
                .sub(&h.exact.word(effective[k]));
            let linear_h = n.add(&denominator.mul(&linear_spatial));
            let difference = observer::discrepancy(native[k], nonlinear_h.quotient(&denominator));
            if difference > native_discrepancy {
                native_discrepancy = difference;
                native_face = k;
            }
            // Rounded readouts never control either exact threshold predicate.
            let _ = linear_h.quotient(&denominator);
            nonlinear.update(nonlinear_h, k);
            linear.update(linear_h, k);
            assert!(h.exact.counts().0 - before <= 608);
            rows.momentum += 1;
        });
        let divergence = continuity(g, u, Some(&trace[&format!("stage{stage}_native_d")]), h);
        rows.stage_continuity += divergence.rows;
        h.rows(1);
        let native_d_at_exact_max =
            trace[&format!("stage{stage}_native_d")][divergence.maximum.face];
        result.push(StageResiduals {
            nonlinear,
            linear,
            continuity: divergence,
            native_discrepancy,
            native_face,
            native_d_at_exact_max,
        });
    }
    result
}
fn report(out: &mut impl Write, iteration: usize, result: &[StageResiduals]) -> io::Result<()> {
    for (stage, value) in result.iter().enumerate() {
        let d = value.continuity.maximum.readout();
        writeln!(
            out,
            "STAGE iteration={iteration} stage={stage} nonlinear={} nonlinear_within={} nonlinear_rne={:.17e} linear={} linear_within={} linear_rne={:.17e} continuity={} continuity_within={} continuity_rne={d:.17e} native_r_discrepancy={:.17e} native_r_face={} native_d_discrepancy={:.17e} native_d_cell={} native_d_at_exact_max={:.17e} native_d_discrepancy_at_exact_max={:.17e}",
            value.nonlinear.description(),
            value.nonlinear.within(MOMENTUM),
            value.nonlinear.readout(),
            value.linear.description(),
            value.linear.within(MOMENTUM),
            value.linear.readout(),
            value.continuity.maximum.description(),
            value.continuity.maximum.within(CONTINUITY),
            value.native_discrepancy,
            value.native_face,
            value.continuity.native_discrepancy,
            value.continuity.native_cell,
            value.native_d_at_exact_max,
            observer::discrepancy(value.native_d_at_exact_max, d)
        )?;
    }
    Ok(())
}
fn configuration(path: &Path, expected: &str) -> io::Result<BTreeMap<String, String>> {
    let bytes = metadata(path, expected)?;
    let text = std::str::from_utf8(&bytes).map_err(io::Error::other)?;
    let mut values = BTreeMap::new();
    for line in text.lines() {
        let (k, v) = line
            .split_once('=')
            .ok_or_else(|| refusal("config syntax"))?;
        if values.insert(k.to_owned(), v.to_owned()).is_some() {
            return Err(refusal("duplicate config"));
        }
    }
    let names = [
        "input_path",
        "input_sha256",
        "input_bytes",
        "trace5_path",
        "trace5_sha256",
        "trace5_bytes",
        "trace6_path",
        "trace6_sha256",
        "trace6_bytes",
        "constructor_path",
        "constructor_sha256",
        "development_logical",
        "development_dyadic",
        "development_numerical_io",
    ];
    if values.len() != names.len() || names.iter().any(|name| !values.contains_key(*name)) {
        return Err(refusal("config fields"));
    }
    Ok(values)
}
fn record_summary(path: &Path, bytes: &[u8]) -> io::Result<()> {
    if bytes.len() > OUTPUT_CAP {
        return Err(refusal("diagnostic output admission"));
    }
    fresh(path)?.write_all(bytes)
}
struct Summary {
    bytes: Vec<u8>,
}
impl Summary {
    fn new() -> Self {
        Self { bytes: Vec::new() }
    }
}
impl Write for Summary {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self
            .bytes
            .len()
            .checked_add(bytes.len())
            .is_none_or(|n| n > 128 * 1024)
        {
            return Err(refusal("summary memory admission"));
        }
        self.bytes
            .try_reserve_exact(bytes.len())
            .map_err(io::Error::other)?;
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[test]
#[ignore = "paired captured fields require separate physical phase2 admission"]
fn classify_two_force_captured_residuals() {
    assert_eq!(
        std::env::var("NAVIER_CHANNEL3_PHASE2_APPROVAL").unwrap(),
        APPROVAL
    );
    let root = PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_PHASE2_OUTPUT").unwrap());
    fs::create_dir(&root).unwrap();
    let config = configuration(
        Path::new(&std::env::var_os("NAVIER_CHANNEL3_PHASE2_CONFIG").unwrap()),
        &std::env::var("NAVIER_CHANNEL3_PHASE2_CONFIG_SHA256").unwrap(),
    )
    .unwrap();
    let number = |name: &str| config[name].parse::<u64>().unwrap();
    let dev_logical = number("development_logical");
    let dev_dyadic = number("development_dyadic");
    let dev_io = number("development_numerical_io");
    assert!(dev_logical <= 200000 && dev_dyadic <= 500000 && dev_io <= 16384);
    for (prefix, path, bytes, digest) in [
        (
            "input",
            "/private/tmp/navier-channel3-requalification-v4-2a7b2449-0991-4d84-bd92-c917f5406157/Autonomous-n16-RadauIIA-s64-d64-tight/input-0001.bin",
            321681,
            "ee4d070dc42596d1866d95b41b2f26162905f95e28d783dfb0ef3ee5775e72b2",
        ),
        (
            "trace5",
            "/private/tmp/navier-channel3-native-capture-L1MpvYtr/physical-step1/iteration-05.bin",
            708896,
            "2e16f30f1b2bc5b87496dfbf9bfa0d3171a972355e195c824c0ad135a6304324",
        ),
        (
            "trace6",
            "/private/tmp/navier-channel3-native-capture-L1MpvYtr/physical-step1/iteration-06.bin",
            708896,
            "f83db369016cbb1408f27178a632d73cd9d38adda094b497a009a21248c24c99",
        ),
    ] {
        assert_eq!(config[&format!("{prefix}_path")], path);
        assert_eq!(number(&format!("{prefix}_bytes")), bytes);
        assert_eq!(config[&format!("{prefix}_sha256")], digest);
    }
    assert_eq!(
        config["constructor_sha256"],
        "87b73647ecd61309a6a9ae9a6c8d497a41ec07b1268e88b4a3813e5fb1ae8bec"
    );
    let mut h = Harness::new(LOGICAL_CAP - dev_logical, 8_000_000);
    h.exact = exact::Work::new(DYADIC_CAP - dev_dyadic);
    h.rows(2048);
    h.debit_path = Some(root.join("harness-debit.txt"));
    h.admit(1_000_000);
    let io = NumericalIo::new(root.join("numerical-io-ledger.txt"), 1_740_948).unwrap();
    let constructor = metadata(
        Path::new(&config["constructor_path"]),
        &config["constructor_sha256"],
    )
    .unwrap();
    let g = grid(&constructor).unwrap();
    let input = payload(
        Path::new(&config["input_path"]),
        number("input_bytes") as usize,
        &config["input_sha256"],
        &input_schema(g),
        &io,
        &mut h,
    )
    .unwrap();
    let times = &input["times"];
    assert_eq!(times[0], 1.0 / 512.0);
    assert_eq!(times[3], 1.0 / 512.0);
    assert_eq!(input["source_p"][0], 0.0);
    let source = continuity(g, &input["source_u"], None, &mut h);
    let mut rows = Rows {
        source_continuity: source.rows,
        ..Rows::default()
    };
    let mut output = Summary::new();
    writeln!(
        output,
        "SOURCE {} continuity_within={} time_bits={:?}",
        source.maximum.description(),
        source.maximum.within(CONTINUITY),
        times.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
    )
    .unwrap();
    for iteration in [5, 6] {
        let prefix = format!("trace{iteration}");
        let trace = payload(
            Path::new(&config[&format!("{prefix}_path")]),
            number(&format!("{prefix}_bytes")) as usize,
            &config[&format!("{prefix}_sha256")],
            &trace_schema(g),
            &io,
            &mut h,
        )
        .unwrap();
        let result = paired(
            g,
            &input["source_u"],
            &input,
            &trace,
            times[3],
            &mut h,
            &mut rows,
        );
        report(&mut output, iteration, &result).unwrap();
    }
    assert_eq!(rows.source_continuity, 4096);
    assert_eq!(rows.stage_continuity, 16384);
    assert_eq!(rows.momentum, 48128);
    writeln!(output,"COMPLETE rows={rows:?} numerical_io={:?} logical={} exact={:?} native=0 accepted_step=false",io.counts(),h.units,h.exact.counts()).unwrap();
    record_summary(&root.join("paired-residuals.txt"), &output.bytes).unwrap();
    fresh(&root.join("diagnostic-complete.txt")).unwrap().write_all(b"complete authenticated residual diagnosis; exact gate results are reported, not required to pass\n").unwrap();
}

fn synthetic_grid(ny: usize) -> Grid {
    Grid {
        shape: [3, ny, 4],
        n: 12 * ny,
        m: 12 * (3 * ny - 1),
        inv: [1.25, 2.0, 0.75],
        rates: [0.125, 0.5, 0.375],
        volume: 0.25,
    }
}
fn synthetic_records(g: Grid, dt: f64, varying: bool, h: &mut Harness) -> (Record, Record) {
    let mut input = Record::new();
    for (name, len) in input_schema(g) {
        input.insert(name.to_owned(), h.zeros(len));
    }
    input
        .get_mut("times")
        .unwrap()
        .copy_from_slice(&[0.0, dt / 3.0, dt, dt]);
    let mut trace = Record::new();
    for (name, len) in trace_schema(g) {
        trace.insert(name.to_owned(), h.zeros(len));
    }
    if varying {
        for (name, values) in input.iter_mut().chain(trace.iter_mut()) {
            if name == "times" || name.ends_with("native_r") || name.ends_with("native_d") {
                continue;
            }
            h.rows(values.len());
            for (k, v) in values.iter_mut().enumerate() {
                *v = (k % 7) as f64 / 64.0 - 3.0 / 64.0;
            }
            if name.ends_with("_p") {
                values[0] = 0.0;
            }
        }
    }
    (input, trace)
}
fn encode(record: &Record, schema: &[(&str, usize)], h: &mut Harness) -> Vec<u8> {
    let mut bytes = Vec::new();
    for &(name, len) in schema {
        let values = &record[name];
        assert_eq!(values.len(), len);
        h.rows(len);
        bytes.extend_from_slice(&(name.len() as u64).to_le_bytes());
        bytes.extend_from_slice(name.as_bytes());
        bytes.extend_from_slice(&(len as u64).to_le_bytes());
        for value in values {
            bytes.extend_from_slice(&value.to_bits().to_le_bytes());
        }
    }
    bytes
}
#[test]
#[ignore = "bounded paired residual synthetic controls require private evidence root"]
fn synthetic_two_force_threshold_parser_and_continuity_once() {
    let root = PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_PHASE2_SYNTHETIC_OUTPUT").unwrap());
    fs::create_dir(&root).unwrap();
    let mut h = Harness::new(
        std::env::var("NAVIER_CHANNEL3_PHASE2_SYNTHETIC_LOGICAL")
            .unwrap()
            .parse()
            .unwrap(),
        8_000_000,
    );
    h.exact = exact::Work::new(
        std::env::var("NAVIER_CHANNEL3_PHASE2_SYNTHETIC_DYADIC")
            .unwrap()
            .parse()
            .unwrap(),
    );
    h.rows(2048);
    h.debit_path = Some(root.join("harness-debit.txt"));
    h.admit(1_000_000);
    let io = NumericalIo::new(
        root.join("numerical-io-ledger.txt"),
        std::env::var("NAVIER_CHANNEL3_PHASE2_SYNTHETIC_IO")
            .unwrap()
            .parse()
            .unwrap(),
    )
    .unwrap();
    let g = synthetic_grid(1);
    let (input, mut trace) = synthetic_records(g, 0.01, false, &mut h);
    trace
        .get_mut("stage0_effective_f")
        .unwrap()
        .fill(2.0 * MOMENTUM);
    trace.get_mut("stage1_effective_f").unwrap().fill(-MOMENTUM);
    let source = continuity(g, &input["source_u"], None, &mut h);
    assert!(source.maximum.within(CONTINUITY));
    let mut rows = Rows {
        source_continuity: source.rows,
        ..Rows::default()
    };
    let first = paired(
        g,
        &input["source_u"],
        &input,
        &trace,
        0.01,
        &mut h,
        &mut rows,
    );
    assert!(first[0].nonlinear.within(MOMENTUM));
    assert!(!first[0].linear.within(MOMENTUM));
    assert!(first[1].linear.within(MOMENTUM));
    trace
        .get_mut("stage1_effective_f")
        .unwrap()
        .fill(-f64::from_bits(MOMENTUM.to_bits() + 1));
    let second = paired(
        g,
        &input["source_u"],
        &input,
        &trace,
        0.01,
        &mut h,
        &mut rows,
    );
    assert!(second[1].nonlinear.within(MOMENTUM));
    assert!(!second[1].linear.within(MOMENTUM));
    assert_eq!(rows.source_continuity, g.n);
    assert_eq!(rows.stage_continuity, 4 * g.n);
    assert_eq!(rows.momentum, 4 * g.m);
    let mut summary = Summary::new();
    report(&mut summary, 5, &first).unwrap();
    report(&mut summary, 6, &second).unwrap();
    for ny in [2, 3, 5] {
        let g = synthetic_grid(ny);
        let (input, trace) = synthetic_records(g, 1.0 / 768.0, true, &mut h);
        let source = continuity(g, &input["source_u"], None, &mut h);
        let mut rows = Rows {
            source_continuity: source.rows,
            ..Rows::default()
        };
        let result = paired(
            g,
            &input["source_u"],
            &input,
            &trace,
            1.0 / 768.0,
            &mut h,
            &mut rows,
        );
        assert_eq!(rows.source_continuity, g.n);
        assert_eq!(rows.stage_continuity, 2 * g.n);
        assert_eq!(rows.momentum, 2 * g.m);
        report(&mut summary, ny, &result).unwrap();
    }
    let input_bytes = encode(&input, &input_schema(g), &mut h);
    let trace_bytes = encode(&trace, &trace_schema(g), &mut h);
    for (label, bytes, schema) in [
        ("input", &input_bytes, input_schema(g)),
        ("trace5", &trace_bytes, trace_schema(g)),
        ("trace6", &trace_bytes, trace_schema(g)),
    ] {
        io.payload(bytes.len() as u64, "synthetic expected-buffer digest")
            .unwrap();
        let expected = sha(bytes).unwrap();
        let path = root.join(format!("{label}.bin"));
        fresh(&path).unwrap().write_all(bytes).unwrap();
        let decoded = payload(&path, bytes.len(), &expected, &schema, &io, &mut h).unwrap();
        for &(name, _) in &schema {
            h.rows(decoded[name].len());
            let original = if label == "input" {
                &input[name]
            } else {
                &trace[name]
            };
            assert!(
                decoded[name]
                    .iter()
                    .zip(original)
                    .all(|(a, b)| a.to_bits() == b.to_bits())
            );
        }
    }
    let mut bad = input_bytes.clone();
    bad.push(0);
    assert!(decode(&bad, &input_schema(g), &mut h).is_err());
    bad = input_bytes.clone();
    bad[8] = b'x';
    assert!(decode(&bad, &input_schema(g), &mut h).is_err());
    bad = input_bytes.clone();
    let word = 8 + "times".len() + 8;
    bad[word..word + 8].copy_from_slice(&f64::NAN.to_bits().to_le_bytes());
    assert!(decode(&bad, &input_schema(g), &mut h).is_err());
    assert!(
        decode(
            &input_bytes[..input_bytes.len() - 1],
            &input_schema(g),
            &mut h
        )
        .is_err()
    );
    io.payload(8, "synthetic stale digest fixture").unwrap();
    assert!(verified(&[0; 8], &"0".repeat(64)).is_err());
    assert!(bounded(&b"abc"[..], 2, 2).is_err());
    assert!(bounded(&b"a"[..], 2, 2).is_err());
    record_summary(&root.join("synthetic-paired.txt"), &summary.bytes).unwrap();
    writeln!(
        fresh(&root.join("synthetic-result.txt")).unwrap(),
        "PASS logical={} exact={:?} numerical_io={:?} native=0 retained_reads=0 sourceD_once=true",
        h.units,
        h.exact.counts(),
        io.counts()
    )
    .unwrap();
    eprintln!(
        "PHASE2_SYNTHETIC logical={} exact={:?} numerical_io={:?} native=0 retained_reads=0",
        h.units,
        h.exact.counts(),
        io.counts()
    );
}

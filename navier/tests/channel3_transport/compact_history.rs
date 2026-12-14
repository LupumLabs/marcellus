//! Compact finite-model histories with complete checks before commit.
use super::*;
use std::collections::BTreeSet;
use std::io::Read;

const RECEIPT_BYTES: u64 = 128 * 1024;
const OUTPUT_BYTES: u64 = 96 * 1024 * 1024;
const NUMERICAL_IO: u64 = 340_000_000;
const DEVELOPMENT_METADATA: u64 = GROUP_CAPS[OutputGroup::Metadata as usize] - 262_144;
const DEVELOPMENT_FAILURE: u64 = 131_072;
const HASH_HEADER_BYTES: usize = 256;
const MAGIC: &[u8; 8] = b"N3CMP001";
const COMPACT_LOGICAL_BASE: u64 = 3_974_507_452;
const CONFIG_PREFIX: u64 = 65_536;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Provenance {
    Retained,
    Repaired,
}

#[derive(Clone, Copy, Debug)]
struct Selected {
    case: Case,
    provenance: Provenance,
}

fn repaired(c: Case) -> bool {
    if c.kind != Kind::Autonomous || c.n != 16 {
        return false;
    }
    match c.method {
        ChannelMethod3::BackwardEuler => c.steps == 32 && !c.linear,
        ChannelMethod3::RadauIIA => {
            matches!(c.steps, 64 | 128) && (!c.linear || (c.steps == 128 && !c.tight))
        }
    }
}

fn selection() -> io::Result<Vec<Selected>> {
    let cases = schedule();
    let keys = cases.iter().map(|c| c.label()).collect::<BTreeSet<_>>();
    let chosen = cases
        .into_iter()
        .map(|case| Selected {
            provenance: if repaired(case) {
                Provenance::Repaired
            } else {
                Provenance::Retained
            },
            case,
        })
        .collect::<Vec<_>>();
    let counts = |p| {
        chosen
            .iter()
            .filter(|c| c.provenance == p)
            .fold([0, 0, 0], |[cases, steps, stages_], c| {
                [
                    cases + 1,
                    steps + c.case.steps,
                    stages_ + stages(c.case.method) * c.case.steps,
                ]
            })
    };
    if chosen.len() != 29
        || keys.len() != 29
        || counts(Provenance::Retained) != [22, 536, 964]
        || counts(Provenance::Repaired) != [7, 576, 1088]
        || chosen.iter().any(|c| {
            c.case.steps != c.case.timestep_steps || c.case.dt() * c.case.steps as f64 != HORIZON
        })
    {
        return Err(io::Error::other("compact case selection"));
    }
    Ok(chosen)
}

#[derive(Clone, Copy, Debug)]
enum Role {
    State = 0,
    OneThird = 1,
}

#[derive(Clone, Copy, Debug)]
struct PairTag {
    case: Case,
    role: Role,
    physical_step: u64,
    actual_time: f64,
}

impl PairTag {
    fn encode(self, u: &[f64], p: &[f64], h: &mut Harness) -> io::Result<Vec<u8>> {
        let key = self.case.label();
        let n = self.case.n;
        if !matches!(n, 8 | 16 | 24 | 32) {
            return Err(io::Error::other("compact grid shape"));
        }
        let cells = n
            .checked_pow(3)
            .ok_or_else(|| io::Error::other("compact cell count"))?;
        let faces = n
            .checked_mul(n)
            .and_then(|v| v.checked_mul(3 * n - 1))
            .ok_or_else(|| io::Error::other("compact face count"))?;
        if key.len() > 128
            || !key.is_ascii()
            || u.len() != faces
            || p.len() != cells
            || !self.actual_time.is_finite()
            || self.actual_time < 0.0
            || self.actual_time > HORIZON
            || self.physical_step > self.case.steps as u64
            || (matches!(self.role, Role::OneThird)
                && (self.case.method != ChannelMethod3::RadauIIA || self.physical_step == 0))
        {
            return Err(io::Error::other("compact pair frame"));
        }
        let header = 8 + 6 * 8 + key.len();
        let capacity = u
            .len()
            .checked_add(p.len())
            .and_then(|v| v.checked_mul(8))
            .and_then(|v| v.checked_add(header))
            .ok_or_else(|| io::Error::other("compact frame size"))?;
        if header > HASH_HEADER_BYTES {
            return Err(io::Error::other("compact header limit"));
        }
        let mut out = Vec::new();
        out.try_reserve_exact(capacity).map_err(io::Error::other)?;
        out.extend_from_slice(MAGIC);
        out.extend_from_slice(&(key.len() as u64).to_le_bytes());
        out.extend_from_slice(key.as_bytes());
        for word in [
            self.role as u64,
            self.physical_step,
            self.actual_time.to_bits(),
            u.len() as u64,
            p.len() as u64,
        ] {
            out.extend_from_slice(&word.to_le_bytes());
        }
        // State and endpoint tags share their physical ordinal/time. A next
        // source hash therefore compares the same framing as its prior endpoint.
        for &value in u.iter().chain(p) {
            h.rows(1);
            if !value.is_finite() {
                return Err(io::Error::other("nonfinite compact pair"));
            }
            out.extend_from_slice(&value.to_bits().to_le_bytes());
        }
        if out.len() != capacity {
            return Err(io::Error::other("compact framing extent"));
        }
        Ok(out)
    }
}

struct ExactChecks {
    divergence: exact::Maximum,
    outgoing_cfl: exact::Maximum,
    native_divergence_discrepancy: f64,
}

// Sign of the exact sum of two finite stored words, without rounding a half
// average to zero or overflowing an intermediate binary64 addition.
fn sum_sign(a: f64, b: f64) -> i8 {
    if a == 0.0 && b == 0.0 {
        0
    } else if a.is_sign_negative() == b.is_sign_negative() || a.abs() > b.abs() {
        if a.is_sign_negative() { -1 } else { 1 }
    } else if b.abs() > a.abs() {
        if b.is_sign_negative() { -1 } else { 1 }
    } else {
        0
    }
}

fn exact_checks(
    g: Grid,
    u: &[f64],
    native_d: Option<&[f64]>,
    dt: f64,
    h: &mut Harness,
) -> ExactChecks {
    assert!(dt.is_finite() && dt > 0.0);
    assert_eq!(u.len(), g.m);
    if let Some(d) = native_d {
        assert_eq!(d.len(), g.n);
    }
    let one = h.exact.word(1.0);
    let mut divergence = exact::Maximum::new(one.copy());
    let mut discrepancy = 0.0_f64;
    for z in 0..g.shape[2] {
        for y in 0..g.shape[1] {
            for x in 0..g.shape[0] {
                h.rows(1);
                let before = h.exact.counts().0;
                let q = [x, y, z];
                let value = g.exact_divergence(u, q, &h.exact);
                if let Some(native) = native_d {
                    discrepancy = discrepancy.max(observer::discrepancy(
                        native[g.cell(q)],
                        value.quotient(&one),
                    ));
                }
                divergence.update(value, g.cell(q));
                assert!(h.exact.counts().0 - before <= 52);
            }
        }
    }
    let mut cfl = exact::Maximum::new(one);
    g.each(|k, a, q| {
        h.rows(1);
        let before = h.exact.counts().0;
        let mut outgoing = h.exact.word(0.0);
        for b in 0..3 {
            for forward in [false, true] {
                let [words, _] = g.boundary_words(u, a, q, b, forward);
                let sign = sum_sign(words[0], words[1]);
                if (forward && sign > 0) || (!forward && sign < 0) {
                    let speed = h
                        .exact
                        .word(words[0])
                        .add(&h.exact.word(words[1]))
                        .scale(-1);
                    let speed = if forward { speed } else { speed.neg() };
                    outgoing = outgoing.add(&speed.mul(&h.exact.word(g.inv[b])));
                }
            }
        }
        let value = outgoing.mul(&h.exact.word(dt));
        cfl.update(value, k);
        assert!(h.exact.counts().0 - before <= 96);
    });
    ExactChecks {
        divergence,
        outgoing_cfl: cfl,
        native_divergence_discrepancy: discrepancy,
    }
}

// The same admitted extent controls allocation and every read, including EOF.
fn admitted_extent(mut input: impl Read, declared: u64) -> io::Result<Vec<u8>> {
    if declared > 8 * 1024 * 1024 {
        return Err(io::Error::other("compact single-buffer admission"));
    }
    let size = usize::try_from(declared).map_err(io::Error::other)?;
    let capacity = size
        .checked_add(1)
        .ok_or_else(|| io::Error::other("compact read capacity"))?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(capacity)
        .map_err(io::Error::other)?;
    bytes.resize(capacity, 0);
    let mut read = 0;
    while read < capacity {
        let n = input.read(&mut bytes[read..])?;
        if n == 0 {
            break;
        }
        read += n;
    }
    if read != size {
        return Err(io::Error::other("compact exact extent changed"));
    }
    bytes.truncate(size);
    Ok(bytes)
}

struct InputPermit<'a> {
    bytes: u64,
    sha: &'a str,
}

struct NumericalLedger {
    read: u64,
    hashed: u64,
    cap: u64,
    events: usize,
    log: OutputFile,
}

impl NumericalLedger {
    fn new(log: OutputFile, cap: u64) -> Self {
        Self {
            read: 0,
            hashed: 0,
            cap,
            events: 0,
            log,
        }
    }
    fn reserve(&mut self, read: u64, hashed: u64, label: &str) -> io::Result<()> {
        if self.events >= 4096 || label.len() > 128 || !label.is_ascii() {
            return Err(io::Error::other("compact I/O record admission"));
        }
        let next_read = self
            .read
            .checked_add(read)
            .ok_or_else(|| io::Error::other("compact read overflow"))?;
        let next_hash = self
            .hashed
            .checked_add(hashed)
            .ok_or_else(|| io::Error::other("compact hash overflow"))?;
        if next_read > self.cap || next_hash > self.cap {
            return Err(io::Error::other("compact numerical I/O admission"));
        }
        // Retain the full allowance even if the durable reservation fails.
        self.read = next_read;
        self.hashed = next_hash;
        self.events += 1;
        writeln!(
            self.log,
            "RESERVE read={read} hashed={hashed} cumulative_read={} cumulative_hashed={} label={label}",
            self.read, self.hashed
        )?;
        self.log.flush()?;
        self.log.checkpoint()
    }
    fn memory_hash(&mut self, bytes: &[u8], label: &str) -> io::Result<String> {
        self.reserve(0, bytes.len() as u64, label)?;
        requalification::digest(bytes)
    }
    fn input_permit<'a>(
        &mut self,
        expected_bytes: u64,
        expected_sha: &'a str,
        cap: u64,
    ) -> io::Result<InputPermit<'a>> {
        if expected_bytes > cap
            || expected_sha.len() != 64
            || !expected_sha
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        {
            return Err(io::Error::other("compact pinned input admission"));
        }
        let allowance = expected_bytes
            .checked_add(1)
            .ok_or_else(|| io::Error::other("compact input allowance"))?;
        self.reserve(allowance, allowance, "authenticated old field input")?;
        Ok(InputPermit {
            bytes: expected_bytes,
            sha: expected_sha,
        })
    }
    fn read_authenticated(
        &mut self,
        input: impl Read,
        measured_bytes: u64,
        permit: InputPermit<'_>,
    ) -> io::Result<Vec<u8>> {
        if measured_bytes != permit.bytes {
            return Err(io::Error::other("compact input extent"));
        }
        let bytes = admitted_extent(input, permit.bytes)?;
        if requalification::digest(&bytes)? != permit.sha {
            return Err(io::Error::other("compact original field identity"));
        }
        Ok(bytes)
    }
    fn authenticated_input(
        &mut self,
        path: &Path,
        expected_bytes: u64,
        expected_sha: &str,
        cap: u64,
    ) -> io::Result<Vec<u8>> {
        let permit = self.input_permit(expected_bytes, expected_sha, cap)?;
        let file = File::open(path)?;
        let metadata = file.metadata()?;
        if !metadata.is_file() {
            return Err(io::Error::other("compact input type"));
        }
        self.read_authenticated(file, metadata.len(), permit)
    }
    fn file_hash(&mut self, path: &Path, cap: u64, label: &str) -> io::Result<String> {
        let file = File::open(path)?;
        let metadata = file.metadata()?;
        let size = metadata.len();
        if size > cap || !metadata.is_file() {
            return Err(io::Error::other("compact file hash admission"));
        }
        let allowance = size
            .checked_add(1)
            .ok_or_else(|| io::Error::other("compact file allowance"))?;
        self.reserve(allowance, allowance, label)?;
        let bytes = admitted_extent(file, size)?;
        if bytes.len() as u64 != size {
            return Err(io::Error::other("compact hash file changed"));
        }
        requalification::digest(&bytes)
    }
}

#[derive(Clone, Copy, Debug)]
#[repr(usize)]
enum OutputGroup {
    Receipts = 0,
    Endpoints = 1,
    Initial = 2,
    Metadata = 3,
    Failure = 4,
}
const GROUP_CAPS: [u64; 5] = [74_186_752, 6_422_528, 262_144, 18_219_008, 1_572_864];

#[derive(Default, Debug)]
struct DiskCounts {
    groups: [u64; 5],
    total: u64,
}

#[derive(Clone)]
struct DiskBudget(std::rc::Rc<std::cell::RefCell<DiskCounts>>);
impl DiskBudget {
    fn new(existing: [u64; 5]) -> io::Result<Self> {
        let mut counts = DiskCounts::default();
        for (i, n) in existing.into_iter().enumerate() {
            if n > GROUP_CAPS[i] {
                return Err(io::Error::other("compact existing group admission"));
            }
            counts.groups[i] = n;
            counts.total = counts
                .total
                .checked_add(n)
                .ok_or_else(|| io::Error::other("compact disk overflow"))?;
        }
        if counts.total > OUTPUT_BYTES {
            return Err(io::Error::other("compact existing disk admission"));
        }
        Ok(Self(std::rc::Rc::new(std::cell::RefCell::new(counts))))
    }
    fn reserve(&self, group: OutputGroup, n: u64) -> io::Result<()> {
        let mut c = self.0.borrow_mut();
        let index = group as usize;
        let next = c.groups[index]
            .checked_add(n)
            .ok_or_else(|| io::Error::other("compact group overflow"))?;
        let total = c
            .total
            .checked_add(n)
            .ok_or_else(|| io::Error::other("compact total overflow"))?;
        if next > GROUP_CAPS[index] || total > OUTPUT_BYTES {
            return Err(io::Error::other("compact output admission"));
        }
        c.groups[index] = next;
        c.total = total;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FilePhase {
    Open,
    Partial,
    Durable,
    HashAttempted,
    Hashed,
}

struct StoredFile {
    path: PathBuf,
    cap: u64,
    phase: std::rc::Rc<std::cell::Cell<FilePhase>>,
    digest: Option<String>,
    numerical: bool,
}

struct OutputFile {
    file: Option<File>,
    remaining: u64,
    disk: DiskBudget,
    group: OutputGroup,
    phase: std::rc::Rc<std::cell::Cell<FilePhase>>,
    refuse_write_for_fixture: bool,
    refuse_sync_for_fixture: bool,
}
impl Write for OutputFile {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let n = bytes.len() as u64;
        if self.phase.get() != FilePhase::Open || n > self.remaining {
            return Err(io::Error::other("compact file byte admission"));
        }
        self.disk.reserve(self.group, n)?;
        self.remaining -= n;
        // A failed write retains the entire reserved chunk. No hidden growth or
        // refund is inferred from an incomplete filesystem operation.
        let result = if self.refuse_write_for_fixture {
            Err(io::Error::other("compact fixture write refusal"))
        } else {
            self.file
                .as_mut()
                .ok_or_else(|| io::Error::other("compact closed output"))?
                .write_all(bytes)
        };
        if let Err(error) = result {
            self.phase.set(FilePhase::Partial);
            drop(self.file.take());
            return Err(error);
        }
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        if self.phase.get() != FilePhase::Open {
            return Err(io::Error::other("compact output is not open"));
        }
        self.file
            .as_mut()
            .ok_or_else(|| io::Error::other("compact closed output"))?
            .flush()
    }
}
impl OutputFile {
    fn checkpoint(&mut self) -> io::Result<()> {
        let result = self.flush().and_then(|()| {
            if self.refuse_sync_for_fixture {
                Err(io::Error::other("compact fixture sync refusal"))
            } else {
                self.file.as_ref().unwrap().sync_data()
            }
        });
        if let Err(error) = result {
            self.phase.set(FilePhase::Partial);
            drop(self.file.take());
            return Err(error);
        }
        Ok(())
    }
    fn close(mut self) -> io::Result<()> {
        self.checkpoint()?;
        drop(self.file.take());
        self.phase.set(FilePhase::Durable);
        Ok(())
    }
}

impl Drop for OutputFile {
    fn drop(&mut self) {
        if self.phase.get() == FilePhase::Open {
            self.phase.set(FilePhase::Partial);
        }
    }
}

struct Outputs {
    root: PathBuf,
    disk: DiskBudget,
    files: Vec<StoredFile>,
}
impl Outputs {
    fn open(
        &mut self,
        relative: &Path,
        group: OutputGroup,
        cap: u64,
        numerical: bool,
    ) -> io::Result<OutputFile> {
        if relative.as_os_str().is_empty()
            || relative.as_os_str().len() > 128
            || relative
                .components()
                .any(|c| !matches!(c, std::path::Component::Normal(_)))
            || self.files.len() >= 2048
        {
            return Err(io::Error::other("compact output path admission"));
        }
        let path = self.root.join(relative);
        let file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)?;
        let phase = std::rc::Rc::new(std::cell::Cell::new(FilePhase::Open));
        self.files.push(StoredFile {
            path,
            cap,
            phase: phase.clone(),
            digest: None,
            numerical,
        });
        Ok(OutputFile {
            file: Some(file),
            remaining: cap,
            disk: self.disk.clone(),
            group,
            phase,
            refuse_write_for_fixture: false,
            refuse_sync_for_fixture: false,
        })
    }
    fn hash_closed(&mut self, index: usize, io: &mut NumericalLedger) -> io::Result<String> {
        let member = self
            .files
            .get_mut(index)
            .ok_or_else(|| io::Error::other("compact output index"))?;
        if !member.numerical
            || !matches!(member.phase.get(), FilePhase::Durable | FilePhase::Partial)
        {
            return Err(io::Error::other("compact output hash state"));
        }
        // This mark survives a failed read/hash. A finalizer must never retry
        // a partially observed pass or regenerate its expected digest.
        member.phase.set(FilePhase::HashAttempted);
        let digest = io.file_hash(&member.path, member.cap, "closed compact artifact")?;
        member.digest = Some(digest.clone());
        member.phase.set(FilePhase::Hashed);
        Ok(digest)
    }
}

struct NativeCall {
    label: String,
    bound: u64,
    budget: ChannelBudget3,
}

struct NativeLedger {
    charged: u64,
    cap: u64,
    new_reserved: u64,
    new_bound: u64,
    log: OutputFile,
}
impl NativeLedger {
    fn reserve(&mut self, label: &str, bound: u64) -> io::Result<NativeCall> {
        let charged = self
            .charged
            .checked_add(bound)
            .ok_or_else(|| io::Error::other("compact native overflow"))?;
        let reserved = self
            .new_reserved
            .checked_add(bound)
            .ok_or_else(|| io::Error::other("compact native reservation overflow"))?;
        if charged > self.cap || reserved > self.new_bound || label.len() > 128 {
            return Err(io::Error::other("compact native admission"));
        }
        self.charged = charged;
        self.new_reserved = reserved;
        writeln!(
            self.log,
            "RESERVE case_step={label} bound={bound} cumulative={charged}"
        )?;
        self.log.checkpoint()?;
        Ok(NativeCall {
            label: label.to_owned(),
            bound,
            budget: ChannelBudget3::new(bound),
        })
    }
    fn settle(&mut self, call: NativeCall, returned: bool) -> io::Result<u64> {
        let NativeCall {
            label,
            bound,
            budget,
        } = call;
        if budget.remaining() > bound {
            return Err(io::Error::other("compact surviving native budget"));
        }
        let actual = bound - budget.remaining();
        self.charged -= budget.remaining();
        writeln!(
            self.log,
            "SETTLE case_step={label} bound={bound} actual={actual} cumulative={} returned={returned}",
            self.charged
        )?;
        self.log.checkpoint()?;
        Ok(actual)
    }
}

struct PendingSource {
    step: u64,
    time: f64,
    u: Vec<f64>,
    p: Vec<f64>,
    digest: String,
}

#[derive(Debug)]
enum CommitPhase {
    Ready,
    Prepared,
    CheckedIntent,
    CommitUnmarked { step: u64, endpoint_digest: String },
    Committed,
    Failed,
}
impl CommitPhase {
    fn failure_description(&self) -> String {
        match self {
            Self::CommitUnmarked {
                step,
                endpoint_digest,
            } => format!(
                "CommitUnmarked expected_step={step} expected_endpoint_digest={endpoint_digest}"
            ),
            _ => format!("{self:?}"),
        }
    }
}

struct CaseProgress {
    case: Case,
    committed_steps: usize,
    energy: f64,
    viscous: f64,
    temporal: f64,
    credits: u64,
    pending: Option<PendingSource>,
    endpoint_digest: Option<String>,
    phase: CommitPhase,
}
impl CaseProgress {
    fn complete(&self, time: f64, step: u64) -> io::Result<()> {
        if self.committed_steps != self.case.steps
            || step != self.case.steps as u64
            || time.to_bits() != HORIZON.to_bits()
            || !matches!(self.phase, CommitPhase::Committed)
            || self.pending.is_some()
            || self.endpoint_digest.is_none()
        {
            return Err(io::Error::other("compact incomplete history"));
        }
        Ok(())
    }
}

const OLD_FIELDS: &str = "/private/tmp/navier-channel3-qualification-bdiKIPxg";
const OLD_REPLAY: &str =
    "/private/tmp/navier-channel3-requalification-v4-2a7b2449-0991-4d84-bd92-c917f5406157";
const OLD_CLOSURE: &str = "/private/tmp/navier-channel3-exact-observer-repair-B06aBd/driver-development/stopped-physical-v4";
const OLD_OBSERVER: &str = "39ea5896fbd1afbc5075dfa5115e94cb1c7ec62c609a3ed523cdbcbd9c1ed348";
const OLD_SOURCE: &str = "170549206c3747aa4266a450904a54b200e5e408c5ac8e16b99454fd9ba83851";
const OLD_INVENTORY: &str = "8bf6b5ee0238ced9bf55c7dca5accaf26f1687fd2fc6a9cd7b45d52f0e2c28a3";
const OLD_RECEIPTS: &str = "725b0392c31b1e4632b99aa314518d98ae7b83c9e8ca257c602f76cc4ac3bb6a";

type Pins = std::collections::BTreeMap<PathBuf, String>;
struct MetadataReads {
    bytes: u64,
    events: usize,
    limit: u64,
}
impl MetadataReads {
    fn new(limit: u64) -> Self {
        assert!(limit <= 16 * 1024 * 1024);
        Self {
            bytes: 0,
            events: 0,
            limit,
        }
    }
    fn pinned(
        &mut self,
        path: &Path,
        expected: &str,
        cap: u64,
        h: &mut Harness,
    ) -> io::Result<String> {
        let file = File::open(path)?;
        let metadata = file.metadata()?;
        if !metadata.is_file() {
            return Err(io::Error::other("compact metadata must be regular"));
        }
        let size = metadata.len();
        let allowance = size
            .checked_add(1)
            .ok_or_else(|| io::Error::other("compact metadata allowance"))?;
        let next = self
            .bytes
            .checked_add(allowance)
            .ok_or_else(|| io::Error::other("compact metadata overflow"))?;
        if next > self.limit || self.events >= 128 || size > cap {
            return Err(io::Error::other("compact metadata admission"));
        }
        self.bytes = next;
        self.events += 1;
        let bytes = admitted_extent(file, size)?;
        if bytes.len() as u64 != size || requalification::digest(&bytes)? != expected {
            return Err(io::Error::other("compact pinned metadata identity"));
        }
        h.rows(bytes.len());
        String::from_utf8(bytes).map_err(io::Error::other)
    }
}

fn pins(text: &str) -> io::Result<Pins> {
    let mut out = Pins::new();
    for line in text.lines() {
        let (sha, name) = line
            .split_once("  ")
            .ok_or_else(|| io::Error::other("compact digest inventory syntax"))?;
        let path = PathBuf::from(name);
        if sha.len() != 64
            || !sha
                .bytes()
                .all(|v| v.is_ascii_hexdigit() && !v.is_ascii_uppercase())
            || !path.is_absolute()
            || name.len() > 512
            || out.len() >= 4096
            || out.insert(path, sha.to_owned()).is_some()
        {
            return Err(io::Error::other("compact digest inventory member"));
        }
    }
    Ok(out)
}
fn token<'a>(rest: &mut &'a str, next: &str) -> io::Result<&'a str> {
    let (value, tail) = rest
        .split_once(next)
        .ok_or_else(|| io::Error::other("compact scalar row shape"))?;
    *rest = tail;
    Ok(value)
}
fn finite(text: &str) -> io::Result<f64> {
    let value = text.parse::<f64>().map_err(io::Error::other)?;
    if !value.is_finite() {
        return Err(io::Error::other("compact nonfinite scalar"));
    }
    Ok(value)
}

struct ScalarRow {
    case: Case,
    credits: u64,
    energy: f64,
    viscous: f64,
    temporal: f64,
    uerror: f64,
    perror: f64,
    shear: [f64; 2],
}
fn measurement_schema(kind: Kind, uerror: f64, perror: f64, shear: [f64; 2]) -> bool {
    let measured = |v: f64| v.is_finite() && v >= 0.0;
    match kind {
        Kind::Spatial => measured(uerror) && measured(perror) && shear.into_iter().all(measured),
        Kind::Temporal => {
            measured(uerror) && measured(perror) && shear.into_iter().all(f64::is_nan)
        }
        Kind::Autonomous => [uerror, perror, shear[0], shear[1]]
            .into_iter()
            .all(f64::is_nan),
    }
}
fn scalar_rows(text: &str) -> io::Result<std::collections::BTreeMap<String, ScalarRow>> {
    let expected = schedule().into_iter().take(26).collect::<Vec<_>>();
    let mut rows = std::collections::BTreeMap::new();
    for line in text.lines() {
        let mut rest = line
            .strip_prefix("RESTORED group=campaign-histories case=")
            .ok_or_else(|| io::Error::other("compact corrected scalar prefix"))?;
        let key = token(&mut rest, " observed_steps=")?;
        let case = *expected
            .iter()
            .find(|c| c.label() == key)
            .ok_or_else(|| io::Error::other("compact unexpected corrected case"))?;
        let steps = token(&mut rest, " endpoint=")?
            .parse::<usize>()
            .map_err(io::Error::other)?;
        let time = finite(token(&mut rest, " fragment=")?)?;
        if token(&mut rest, " credits=")? != "false"
            || steps != case.steps
            || case.steps != case.timestep_steps
            || time.to_bits() != HORIZON.to_bits()
        {
            return Err(io::Error::other("compact partial corrected history"));
        }
        let credits = token(&mut rest, " energy=")?
            .parse::<u64>()
            .map_err(io::Error::other)?;
        let energy = finite(token(&mut rest, " viscous=")?)?;
        let viscous = finite(token(&mut rest, " temporal=")?)?;
        let temporal = finite(token(&mut rest, " uerror=")?)?;
        let uerror = token(&mut rest, " perror=")?
            .parse::<f64>()
            .map_err(io::Error::other)?;
        let perror = token(&mut rest, " shear=[")?
            .parse::<f64>()
            .map_err(io::Error::other)?;
        let (left, right) = rest
            .strip_suffix(']')
            .and_then(|v| v.split_once(','))
            .ok_or_else(|| io::Error::other("compact shear schema"))?;
        let shear = [
            left.trim().parse::<f64>().map_err(io::Error::other)?,
            right.trim().parse::<f64>().map_err(io::Error::other)?,
        ];
        if credits == 0
            || [energy, viscous, temporal].iter().any(|v| *v < 0.0)
            || !measurement_schema(case.kind, uerror, perror, shear)
        {
            return Err(io::Error::other("compact corrected measurement schema"));
        }
        if rows
            .insert(
                key.to_owned(),
                ScalarRow {
                    case,
                    credits,
                    energy,
                    viscous,
                    temporal,
                    uerror,
                    perror,
                    shear,
                },
            )
            .is_some()
        {
            return Err(io::Error::other("compact duplicate corrected case"));
        }
    }
    if rows.len() != 26 {
        return Err(io::Error::other("compact incomplete corrected corpus"));
    }
    Ok(rows)
}

const RETAINED_FRAGMENT: &str = concat!(
    "RESTORED group=campaign-histories case=Autonomous-n16-RadauIIA-s64-d64-tight ",
    "observed_steps=1 endpoint=1.95312500000000000e-3 fragment=true credits=0 ",
    "energy=2.35664634662835315e0 viscous=5.31952177745515023e-2 ",
    "temporal=5.48309435018294224e-9 uerror=NaN perror=NaN shear=[NaN, NaN]"
);

#[derive(Default)]
struct RetainedHistoryRows<'a> {
    complete: BTreeSet<&'a str>,
    fragment: bool,
}
impl<'a> RetainedHistoryRows<'a> {
    fn insert(&mut self, line: &'a str) -> io::Result<()> {
        if line == RETAINED_FRAGMENT {
            if self.fragment {
                return Err(io::Error::other("compact duplicate retained fragment"));
            }
            self.fragment = true;
        } else if !line.starts_with("RESTORED group=campaign-histories ")
            || !line.contains(" fragment=false ")
            || self.complete.len() >= 26
            || !self.complete.insert(line)
        {
            return Err(io::Error::other("compact old restored case set"));
        }
        Ok(())
    }
    fn finish(self) -> io::Result<BTreeSet<&'a str>> {
        if self.complete.len() != 26 || !self.fragment {
            return Err(io::Error::other("compact retained history completeness"));
        }
        Ok(self.complete)
    }
}

struct TerminalInput {
    path: PathBuf,
    size: u64,
    names: Vec<(String, usize)>,
}
fn terminal_input(c: Case) -> io::Result<TerminalInput> {
    let key = c.label();
    let root = Path::new(OLD_FIELDS).join("campaign-histories").join(&key);
    let cells = c.n.pow(3);
    let faces = c.n * c.n * (3 * c.n - 1);
    let count = stages(c.method);
    let names = (0..count)
        .flat_map(|i| {
            [
                (format!("stage{i}_u"), faces),
                (format!("stage{i}_p"), cells),
                (
                    if c.linear {
                        format!("stage{i}_original_nonlinear_r")
                    } else {
                        format!("stage{i}_r")
                    },
                    faces,
                ),
                (format!("stage{i}_d"), cells),
            ]
        })
        .collect::<Vec<_>>();
    let size = names
        .iter()
        .try_fold(0_u64, |sum, (name, len)| {
            sum.checked_add(16 + name.len() as u64 + 8 * *len as u64)
        })
        .ok_or_else(|| io::Error::other("compact terminal size"))?;
    let path = root.join(format!("stage-{:04}.bin", c.steps - 1));
    Ok(TerminalInput { path, size, names })
}

struct RetainedProof {
    fields: Pins,
    receipts: Pins,
    scalars: std::collections::BTreeMap<String, ScalarRow>,
    initial_energy: std::collections::BTreeMap<String, f64>,
}
impl RetainedProof {
    fn load(meta: &mut MetadataReads, h: &mut Harness) -> io::Result<Self> {
        let replay = Path::new(OLD_REPLAY);
        let closure = Path::new(OLD_CLOSURE);
        // This accepted closure binds old model data and the completed replay,
        // not the new producer. Every consumed buffer is checked before parse.
        meta.pinned(
            &closure.join("metadata-manifest.json"),
            "0dafd6f1675705874fcf864757d2efc133599e929be9b10801342bfc9ae19a80",
            65536,
            h,
        )?;
        meta.pinned(
            &closure.join("stopped-ledger.json"),
            "3c8629a01c1c7fd9214e68c581a8293acab1ec4de601da323e47c9ec8e38f15e",
            65536,
            h,
        )?;
        let before = meta.pinned(&replay.join("source-before.sha256"), OLD_SOURCE, 65536, h)?;
        let after = meta.pinned(&replay.join("source-after.sha256"), OLD_SOURCE, 65536, h)?;
        if before != after
            || meta.pinned(
                &replay.join("source-identity.txt"),
                "a332f94a9acffcfaabecaa58c31d6b1e0a019ec1a6cb795ef53c26683c831a96",
                1024,
                h,
            )? != "live_tree_unchanged=true\n"
        {
            return Err(io::Error::other("compact old replay source custody"));
        }
        drop((before, after));
        let seal = meta.pinned(
            &replay.join("build-seal.txt"),
            "575034cc1064bbbcbbe0273f1e284505bc7591c097f269354060fb407f1dad48",
            4096,
            h,
        )?;
        if !seal
            .lines()
            .any(|l| l == format!("binary_sha256={OLD_OBSERVER}"))
            || !seal
                .lines()
                .any(|l| l == format!("source_manifest_sha256={OLD_SOURCE}"))
        {
            return Err(io::Error::other("compact old replay build"));
        }
        drop(seal);
        let phases = meta.pinned(
            &replay.join("phases.txt"),
            "fe317c7af64c3c2471c0198de9399265005db8a230cb59716faf85cb06e5ecd5",
            65536,
            h,
        )?;
        let legacy = phases
            .find("PHASE legacy_begin ")
            .ok_or_else(|| io::Error::other("compact incomplete old replay"))?;
        let new = phases
            .find("CASE new_begin ")
            .ok_or_else(|| io::Error::other("compact incomplete old legacy controls"))?;
        if legacy >= new || phases[..legacy].matches("CASE retained_complete ").count() != 26 {
            return Err(io::Error::other("compact old phase order"));
        }
        drop(phases);
        let corrected = meta.pinned(
            &closure.join("complete-history-scalar-rows.txt"),
            "10a94a4c3dfc5f63ffa5e61ae83e16b763407e5e943957c05e41626137599051",
            65536,
            h,
        )?;
        let scalars = scalar_rows(&corrected)?;
        {
            let summary = meta.pinned(
                &replay.join("retained-reclassification.txt"),
                "d4b6a30136c32920be49d2f33421a81c1de097890bcb54e91e7c160aff0c1558",
                8 * 1024 * 1024,
                h,
            )?;
            let (mut classified, mut restored, mut dense) = (0, 0, 0);
            let mut old_rows = RetainedHistoryRows::default();
            for line in summary.lines() {
                if line.starts_with("RECLASSIFY ") {
                    classified += 1;
                    if classified > 1654
                        || !line.contains(" accepted=true ")
                        || !line.contains(" divergence_pass=true ")
                    {
                        return Err(io::Error::other("compact old classification row"));
                    }
                } else if line.starts_with("RESTORED ") {
                    restored += 1;
                    if restored > 36 {
                        return Err(io::Error::other("compact old restored row count"));
                    }
                    if line.starts_with("RESTORED group=campaign-histories ") {
                        old_rows.insert(line)?;
                    }
                } else if line.starts_with("DENSE ") {
                    dense += 1;
                    if dense > 24 {
                        return Err(io::Error::other("compact old dense row count"));
                    }
                }
            }
            if (classified, restored, dense) != (1654, 36, 24) {
                return Err(io::Error::other("compact old classification completeness"));
            }
            let old_rows = old_rows.finish()?;
            if corrected.lines().any(|line| !old_rows.contains(line)) {
                return Err(io::Error::other("compact corrected scalar lineage"));
            }
        }
        drop(corrected);
        let fields = pins(&meta.pinned(
            &replay.join("pinned-numerical-inputs.sha256"),
            OLD_INVENTORY,
            2 * 1024 * 1024,
            h,
        )?)?;
        let receipts = pins(&meta.pinned(
            &replay.join("pinned-receipt-metadata.sha256"),
            OLD_RECEIPTS,
            2 * 1024 * 1024,
            h,
        )?)?;
        if fields.len() != 1876 || receipts.len() != 47 {
            return Err(io::Error::other("compact old inventory cardinality"));
        }
        Ok(Self {
            fields,
            receipts,
            scalars,
            initial_energy: std::collections::BTreeMap::new(),
        })
    }

    fn initial_pin(&self) -> io::Result<(PathBuf, &'static str)> {
        let path = Path::new(OLD_FIELDS)
            .join("campaign-histories")
            .join("Autonomous-n16-RadauIIA-s64-d64-normal")
            .join("initial.bin");
        let expected = "7a432cf90f57a01a0e3ce8b5c1bea67dcd5825001ea473aa0be29c2c9618319c";
        if self.fields.get(&path).map(String::as_str) != Some(expected) {
            return Err(io::Error::other("compact shared initial provenance"));
        }
        Ok((path, expected))
    }
    fn header(&self, c: Case, meta: &mut MetadataReads, h: &mut Harness) -> io::Result<f64> {
        let key = c.label();
        let root = Path::new(OLD_FIELDS).join("campaign-histories").join(&key);
        let header_path = root.join("history.txt");
        let header_sha = self
            .receipts
            .get(&header_path)
            .ok_or_else(|| io::Error::other("compact missing old header digest"))?;
        let history = meta.pinned(&header_path, header_sha, 4 * 1024 * 1024, h)?;
        let first = history
            .lines()
            .next()
            .ok_or_else(|| io::Error::other("compact old header"))?;
        let prefix = format!(
            "case={c:?} dt={:.17e} T={HORIZON:.17e} initial_energy=",
            c.dt()
        );
        let rest = first
            .strip_prefix(&prefix)
            .ok_or_else(|| io::Error::other("compact original case/time header"))?;
        let (value, _) = rest
            .split_once(" production_bound=")
            .ok_or_else(|| io::Error::other("compact initial energy header"))?;
        let initial_energy = finite(value)?;
        if initial_energy < 0.0
            || self
                .scalars
                .get(&key)
                .is_none_or(|scalar| scalar.case.label() != key)
        {
            return Err(io::Error::other("compact initial energy identity"));
        }
        drop(history);
        Ok(initial_energy)
    }
    fn cache_headers(
        &mut self,
        selected: &[Selected],
        meta: &mut MetadataReads,
        h: &mut Harness,
    ) -> io::Result<()> {
        for selected in selected
            .iter()
            .filter(|c| c.provenance == Provenance::Retained)
        {
            let c = selected.case;
            let energy = self.header(c, meta, h)?;
            let input = terminal_input(c)?;
            let metadata = fs::metadata(&input.path)?;
            h.rows(1);
            if !metadata.is_file()
                || metadata.len() != input.size
                || !self.fields.contains_key(&input.path)
            {
                return Err(io::Error::other("compact selected terminal metadata"));
            }
            if self.initial_energy.insert(c.label(), energy).is_some() {
                return Err(io::Error::other("compact repeated header fact"));
            }
        }
        if self.initial_energy.len() != 22 {
            return Err(io::Error::other("compact incomplete header preflight"));
        }
        let (initial, _) = self.initial_pin()?;
        let metadata = fs::metadata(initial)?;
        h.rows(1);
        if !metadata.is_file() || metadata.len() != 129060 {
            return Err(io::Error::other("compact initial metadata extent"));
        }
        Ok(())
    }

    fn restore(
        &mut self,
        c: Case,
        io: &mut NumericalLedger,
        h: &mut Harness,
    ) -> io::Result<ResultField> {
        let (scalar, initial_energy) = self.take_facts(c)?;
        let TerminalInput { path, size, names } = terminal_input(c)?;
        let count = stages(c.method);
        let digest = self
            .fields
            .get(&path)
            .ok_or_else(|| io::Error::other("compact terminal digest"))?;
        let bytes = io.authenticated_input(&path, size, digest, 4 * 1024 * 1024)?;
        let mut fields = requalification::parse_record(&bytes, h)?;
        if fields.len() != names.len()
            || names
                .iter()
                .any(|(name, len)| fields.get(name).is_none_or(|v| v.len() != *len))
        {
            return Err(io::Error::other("compact terminal schema"));
        }
        let u = fields.remove(&format!("stage{}_u", count - 1)).unwrap();
        let p = fields.remove(&format!("stage{}_p", count - 1)).unwrap();
        if p[0] != 0.0 {
            return Err(io::Error::other("compact retained physical gauge"));
        }
        Ok(ResultField {
            case: c,
            u,
            p,
            uerror: scalar.uerror,
            perror: scalar.perror,
            shear: scalar.shear,
            credits: scalar.credits,
            energy: scalar.energy,
            initial_energy,
            viscous: scalar.viscous,
            temporal: scalar.temporal,
        })
    }
    fn take_facts(&mut self, c: Case) -> io::Result<(ScalarRow, f64)> {
        let key = c.label();
        if repaired(c)
            || c.steps != c.timestep_steps
            || !self.scalars.contains_key(&key)
            || !self.initial_energy.contains_key(&key)
        {
            return Err(io::Error::other(
                "compact missing, repeated or inapplicable retained facts",
            ));
        }
        Ok((
            self.scalars.remove(&key).unwrap(),
            self.initial_energy.remove(&key).unwrap(),
        ))
    }
}

#[test]
#[ignore = "compact synthetic controls require separate bounded admission"]
fn synthetic_reserved_reader_boundaries_once() {
    let parent =
        PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_COMPACT_SYNTHETIC_OUTPUT").unwrap());
    let root = parent.join("reader");
    fs::create_dir(&root).unwrap();
    let mut h = Harness::new(200_000, 8_000_000);
    h.exact = exact::Work::new(0);
    h.debit_path = Some(root.join("harness-debit.txt"));
    let disk = DiskBudget::new([0; 5]).unwrap();
    let mut outputs = Outputs {
        root: root.clone(),
        disk,
        files: Vec::new(),
    };
    let log = outputs
        .open(
            Path::new("numeric-io.txt"),
            OutputGroup::Receipts,
            65536,
            false,
        )
        .unwrap();
    let mut io = NumericalLedger::new(log, 1_048_576);
    let expected = io.memory_hash(b"abc", "fixture expected digest").unwrap();
    for (name, bytes) in [
        ("exact.bin", b"abc".as_slice()),
        ("oversized.bin", &[7_u8; 64][..]),
        ("truncated.bin", b"ab".as_slice()),
    ] {
        let mut file = outputs
            .open(Path::new(name), OutputGroup::Failure, 64, true)
            .unwrap();
        file.write_all(bytes).unwrap();
        file.close().unwrap();
        h.rows(bytes.len());
    }
    assert_eq!(
        io.authenticated_input(&root.join("exact.bin"), 3, &expected, 64)
            .unwrap(),
        b"abc"
    );
    assert!(
        io.authenticated_input(&root.join("oversized.bin"), 3, &expected, 64)
            .is_err()
    );
    assert!(
        io.authenticated_input(&root.join("truncated.bin"), 3, &expected, 64)
            .is_err()
    );
    // An inode replaced after open cannot enlarge the measured handle's read.
    let held = File::open(root.join("exact.bin")).unwrap();
    let mut replacement = outputs
        .open(Path::new("replacement.bin"), OutputGroup::Failure, 64, true)
        .unwrap();
    replacement.write_all(&[9_u8; 64]).unwrap();
    replacement.close().unwrap();
    fs::rename(root.join("exact.bin"), root.join("original.bin")).unwrap();
    let original = outputs
        .files
        .iter_mut()
        .find(|f| f.path == root.join("exact.bin"))
        .unwrap();
    original.path = root.join("original.bin");
    fs::rename(root.join("replacement.bin"), root.join("exact.bin")).unwrap();
    let replacement = outputs
        .files
        .iter_mut()
        .find(|f| f.path == root.join("replacement.bin"))
        .unwrap();
    replacement.path = root.join("exact.bin");
    io.reserve(4, 0, "held inode after replacement").unwrap();
    assert_eq!(admitted_extent(held, 3).unwrap(), b"abc");
    let mut growing = std::io::Cursor::new(vec![1_u8; 64]);
    io.reserve(4, 0, "growing admitted stream").unwrap();
    assert!(admitted_extent(&mut growing, 3).is_err());
    assert_eq!(growing.position(), 4);
    h.rows(growing.position() as usize);
    let mut exact = std::io::Cursor::new(b"abc");
    io.reserve(4, 0, "exact admitted stream").unwrap();
    assert_eq!(admitted_extent(&mut exact, 3).unwrap(), b"abc");
    let mut truncated = std::io::Cursor::new(b"ab");
    io.reserve(4, 0, "truncated admitted stream").unwrap();
    assert!(admitted_extent(&mut truncated, 3).is_err());
    assert_eq!(truncated.position(), 2);
    h.rows(exact.position() as usize + truncated.position() as usize);
    assert_eq!((io.read, io.hashed), (28, 15));
    // Exercise the counted caller, not only its eventual refusal. Replacing
    // permit.bytes with a broad cap would consume64 bytes and fail this check.
    let mut caller_grew = std::io::Cursor::new(vec![7_u8; 64]);
    let permit = io.input_permit(3, &expected, 64).unwrap();
    assert!(io.read_authenticated(&mut caller_grew, 3, permit).is_err());
    assert_eq!(caller_grew.position(), 4);
    h.rows(caller_grew.position() as usize);
    assert_eq!((io.read, io.hashed), (32, 19));
    outputs.finalize_numeric(&mut io).unwrap();
    assert_eq!((io.read, io.hashed), (169, 156));
    io.log.close().unwrap();
    outputs.identity_manifest().unwrap();
    eprintln!(
        "COMPACT_READER_CONTROL logical={} read_reserve=169 hash_reserve=156 native=0 dyadic=0 retained=0",
        h.units
    );
}

fn target_operator() -> io::Result<ChannelStokes3> {
    let op = operator(
        [16; 3],
        [2.0 * std::f64::consts::PI, 1.0, 2.0 * std::f64::consts::PI],
        0.15,
    );
    // Accepted original constructor words, not identities inferred from h or nu.
    if op.shape() != [16; 3]
        || op.lengths().map(f64::to_bits)
            != [
                4618760256179416344,
                4607182418800017408,
                4618760256179416344,
            ]
        || op.spacing().map(f64::to_bits)
            != [
                4600745857669934360,
                4589168020290535424,
                4600745857669934360,
            ]
        || op.inverse_spacing().map(f64::to_bits)
            != [
                4612916579939240067,
                4625196817309499392,
                4612916579939240067,
            ]
        || op.rates().map(f64::to_bits)
            != [
                4606936372407286720,
                4630601136862343987,
                4606936372407286720,
            ]
        || op.volume().to_bits() != 4576709715118933470
        || op.viscosity().to_bits() != 4594572339843380019
    {
        return Err(io::Error::other("compact original physical target words"));
    }
    Ok(op)
}

struct Initial {
    u: Vec<f64>,
    p: Vec<f64>,
    energy: f64,
}
fn initial(
    op: &ChannelStokes3,
    proof: &RetainedProof,
    outputs: &mut Outputs,
    io: &mut NumericalLedger,
    h: &mut Harness,
) -> io::Result<Initial> {
    let (path, expected) = proof.initial_pin()?;
    let bytes = io.authenticated_input(&path, 129060, expected, 133120)?;
    let mut record = requalification::parse_record(&bytes, h)?;
    if record.len() != 2
        || record.get("u0").is_none_or(|u| u.len() != op.face_count())
        || record
            .get("p0")
            .is_none_or(|p| p.len() != op.cells() || p.iter().any(|p| p.to_bits() != 0))
    {
        return Err(io::Error::other("compact shared initial schema"));
    }
    let index = outputs.files.len();
    let mut file = outputs.open(Path::new("initial.bin"), OutputGroup::Initial, 133120, true)?;
    file.write_all(&bytes)?;
    file.close()?;
    if outputs.hash_closed(index, io)? != expected {
        return Err(io::Error::other("compact retained initial bytes"));
    }
    let u = record.remove("u0").unwrap();
    let p = record.remove("p0").unwrap();
    h.rows(u.len());
    let energy = 0.5 * op.volume() * u.iter().map(|v| v * v).sum::<f64>();
    Ok(Initial { u, p, energy })
}

#[expect(
    clippy::large_enum_variant,
    reason = "Keep prepared receipts inline without an additional allocation"
)]
enum Prepared<'s, 'a> {
    Transport(PreparedChannelTransport3<'s, 'a>),
    Stokes(PreparedChannel3<'s, 'a>),
}
impl<'s, 'a> Prepared<'s, 'a> {
    fn candidate(&self) -> &ChannelFrame3<'a> {
        match self {
            Self::Transport(p) => p.candidate(),
            Self::Stokes(p) => p.candidate(),
        }
    }
    fn intermediate(&self) -> Option<&ChannelPair3<'a>> {
        match self {
            Self::Transport(p) => p.receipt().intermediate(),
            Self::Stokes(p) => p.receipt().intermediate(),
        }
    }
    fn forcing(&self) -> &ChannelForcing3<'a> {
        match self {
            Self::Transport(p) => p.receipt().forcing(),
            Self::Stokes(p) => p.receipt().forcing(),
        }
    }
    fn times(&self) -> ChannelTimes3 {
        match self {
            Self::Transport(p) => p.receipt().times(),
            Self::Stokes(p) => p.receipt().times(),
        }
    }
    fn timestep(&self) -> f64 {
        match self {
            Self::Transport(p) => p.receipt().timestep(),
            Self::Stokes(p) => p.receipt().timestep(),
        }
    }
    fn operations(&self) -> u64 {
        match self {
            Self::Transport(p) => p.receipt().operations(),
            Self::Stokes(p) => p.receipt().operations(),
        }
    }
    fn workspace(&self) -> usize {
        match self {
            Self::Transport(p) => p.receipt().workspace_values(),
            Self::Stokes(p) => p.receipt().workspace_values(),
        }
    }
    fn pairs(&self) -> Vec<(&[f64], &[f64])> {
        let mut pairs = Vec::with_capacity(2);
        if let Some(p) = self.intermediate() {
            pairs.push((p.velocity().values(), p.pressure().values()));
        }
        pairs.push((
            self.candidate().velocity().values(),
            self.candidate().pressure().values(),
        ));
        pairs
    }
    fn compare(&self, own: &observer::Observation) {
        match self {
            Self::Transport(p) => observer::compare(own, p.receipt().diagnostics(), 1e-11),
            Self::Stokes(p) => observer::compare_linear(own, p.receipt().diagnostics(), 1e-11),
        }
    }
    fn native_divergence(&self, stage: usize) -> &[f64] {
        match self {
            Self::Transport(p) => p.receipt().diagnostics().stages()[stage].divergence(),
            Self::Stokes(p) => p.receipt().diagnostics().stages()[stage].divergence(),
        }
    }
    fn native_scalar_block(&self) -> String {
        match self {
            Self::Transport(p) => {
                let r = p.receipt();
                let stages = r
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
                format!(
                    "NATIVE_TRANSPORT operations={} workspace_values={} source_cfl={:.17e} initial_residual={:.17e} iterations={:?} refinement={:?} total_work={:?} stages={stages:?}\n",
                    r.operations(),
                    r.workspace_values(),
                    r.source_cfl(),
                    r.initial_residual(),
                    r.iterations(),
                    r.refinement(),
                    r.diagnostics().work
                )
            }
            Self::Stokes(p) => {
                let r = p.receipt();
                let stages = r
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
                format!(
                    "NATIVE_STOKES operations={} workspace_values={} linear_total_work={:?} stages={stages:?}\n",
                    r.operations(),
                    r.workspace_values(),
                    r.diagnostics().work
                )
            }
        }
    }
    fn commit(self) {
        match self {
            Self::Transport(p) => drop(p.commit()),
            Self::Stokes(p) => drop(p.commit()),
        }
    }
}
fn prepare<'s, 'a>(
    state: &'s mut ChannelState3<'a>,
    op: &'a ChannelStokes3,
    c: Case,
    budget: &mut ChannelBudget3,
    h: &mut Harness,
) -> Result<Prepared<'s, 'a>, String> {
    let first = op
        .acceleration(h.zeros(op.face_count()))
        .map_err(|e| format!("original forcing: {e:?}"))?;
    if c.linear {
        let second = op
            .acceleration(h.zeros(op.face_count()))
            .map_err(|e| format!("original forcing: {e:?}"))?;
        state
            .prepare_radau(first, second, c.dt(), policy(op, c.momentum()).flow, budget)
            .map(Prepared::Stokes)
            .map_err(|e| format!("native Stokes refusal: {e:?}"))
    } else if c.method == ChannelMethod3::BackwardEuler {
        state
            .prepare_centered_backward_euler(first, c.dt(), policy(op, c.momentum()), budget)
            .map(Prepared::Transport)
            .map_err(|e| format!("native transport refusal: {e:?}"))
    } else {
        let second = op
            .acceleration(h.zeros(op.face_count()))
            .map_err(|e| format!("original forcing: {e:?}"))?;
        state
            .prepare_centered_radau(first, second, c.dt(), policy(op, c.momentum()), budget)
            .map(Prepared::Transport)
            .map_err(|e| format!("native transport refusal: {e:?}"))
    }
}

struct Receipt {
    file: OutputFile,
    header_bytes: usize,
    scalar_bytes: usize,
    exact_bytes: usize,
}
impl Receipt {
    fn header(&mut self, text: &str) -> io::Result<()> {
        self.header_bytes = self
            .header_bytes
            .checked_add(text.len())
            .ok_or_else(|| io::Error::other("receipt header overflow"))?;
        if self.header_bytes > 8 * 1024 {
            return Err(io::Error::other("receipt header quota"));
        }
        self.file.write_all(text.as_bytes())
    }
    fn scalar(&mut self, text: &str) -> io::Result<()> {
        self.scalar_bytes = self
            .scalar_bytes
            .checked_add(text.len())
            .ok_or_else(|| io::Error::other("receipt scalar overflow"))?;
        if self.scalar_bytes > 48 * 1024 {
            return Err(io::Error::other("receipt scalar quota"));
        }
        self.file.write_all(text.as_bytes())
    }
    fn exact(&mut self, text: &str) -> io::Result<()> {
        self.exact_bytes = self
            .exact_bytes
            .checked_add(text.len())
            .ok_or_else(|| io::Error::other("receipt exact overflow"))?;
        if self.exact_bytes > 64 * 1024 {
            return Err(io::Error::other("receipt exact quota"));
        }
        self.file.write_all(text.as_bytes())
    }
    fn checkpoint(&mut self) -> io::Result<()> {
        self.file.checkpoint()
    }
    fn close(self) -> io::Result<()> {
        self.file.close()
    }
}

struct StepEvidence {
    endpoint_frame: Vec<u8>,
    endpoint_digest: String,
    energy: f64,
    viscous: f64,
    temporal: f64,
}
fn same_words(a: &[f64], b: &[f64], h: &mut Harness) -> io::Result<()> {
    h.rows(2 * a.len());
    if a.len() != b.len() || a.iter().zip(b).any(|(a, b)| a.to_bits() != b.to_bits()) {
        return Err(io::Error::other("compact physical source word mismatch"));
    }
    Ok(())
}
fn original_zero(f: &[f64], m: usize, h: &mut Harness) -> io::Result<()> {
    h.rows(f.len());
    if f.len() != m || f.iter().any(|x| x.to_bits() != 0) {
        return Err(io::Error::other("compact original force must be +0"));
    }
    Ok(())
}
fn momentum_equation(stage: &observer::Stage, linear: bool) -> &exact::Maximum {
    if linear {
        &stage
            .linear
            .as_ref()
            .expect("original Stokes observation")
            .exact_momentum
    } else {
        &stage.exact_momentum
    }
}
fn physical_gauge(p: &[f64]) -> bool {
    p.first().is_some_and(|p| *p == 0.0)
}
#[expect(
    clippy::too_many_arguments,
    reason = "Keep physical inputs and accounting capabilities explicit"
)]
fn check_prepared(
    prepared: &Prepared<'_, '_>,
    pending: &PendingSource,
    c: Case,
    g: Grid,
    times: ChannelTimes3,
    receipt: &mut Receipt,
    io: &mut NumericalLedger,
    h: &mut Harness,
) -> io::Result<StepEvidence> {
    let pairs = prepared.pairs();
    let count = stages(c.method);
    if pairs.len() != count || prepared.workspace() > 442368 {
        return Err(io::Error::other("compact native candidate admission"));
    }
    // Preserve actual stage words before observer assertions. No intermediate
    // array replay is promised once this Prepared value leaves the scope.
    let mut endpoint_frame = Vec::new();
    let mut endpoint_digest = String::new();
    for (i, (u, p)) in pairs.iter().enumerate() {
        let actual_time = if i + 1 == count {
            prepared.candidate().time()
        } else {
            prepared.intermediate().unwrap().time()
        };
        let tag = PairTag {
            case: c,
            role: if i + 1 == count {
                Role::State
            } else {
                Role::OneThird
            },
            physical_step: pending.step + 1,
            actual_time,
        };
        let frame = tag.encode(u, p, h)?;
        let digest = io.memory_hash(&frame, "actual physical stage frame")?;
        receipt.header(&format!(
            "STAGE_FRAME stage={i} step={} time_bits={} digest={digest}\n",
            pending.step + 1,
            actual_time.to_bits()
        ))?;
        if i + 1 == count {
            endpoint_frame = frame;
            endpoint_digest = digest;
        }
    }
    let observed = prepared.times();
    if observed.source.to_bits() != times.source.to_bits()
        || observed.stages.map(f64::to_bits) != times.stages.map(f64::to_bits)
        || prepared.timestep().to_bits() != c.dt().to_bits()
        || times.source.to_bits() != pending.time.to_bits()
        || prepared.candidate().step() != pending.step + 1
        || prepared.candidate().time().to_bits() != times.stages[count - 1].to_bits()
        || (count == 2
            && prepared.intermediate().unwrap().time().to_bits() != times.stages[0].to_bits())
    {
        return Err(io::Error::other("compact actual source/stage clock"));
    }
    if let Prepared::Transport(p) = prepared {
        same_words(p.source().velocity().values(), &pending.u, h)?;
        same_words(p.source().pressure().values(), &pending.p, h)?;
    }
    let mut forcing = Vec::with_capacity(count);
    for i in 0..count {
        let f = prepared
            .forcing()
            .at(i)
            .ok_or_else(|| io::Error::other("compact actual original forcing"))?
            .values();
        original_zero(f, g.m, h)?;
        forcing.push(f);
    }
    let before = h.exact.counts().0;
    let own = if c.linear {
        observer::assess_stokes(g, c.method, &pending.u, &pairs, &forcing, c.dt(), h)
    } else {
        observer::assess(g, c.method, &pending.u, &pairs, &forcing, c.dt(), h)
    };
    let row_allowance = 304 * count as u64 * g.m as u64 * if c.linear { 2 } else { 1 } + 1024;
    assert!(
        h.exact.counts().0 - before <= row_allowance,
        "compact original H row primitive bound"
    );
    // Account both compared words; native scalar/readout agreements do not
    // decide any exact momentum, continuity or CFL gate.
    h.rows(2 * count * (g.m + g.n) + 4096);
    receipt.scalar(&format!(
        "INDEPENDENT nonlinear_work={:?} linear_work={:?}\n",
        own.work, own.linear_work
    ))?;
    let mut all_pass = true;
    for (i, ((u, p), stage)) in pairs.iter().zip(&own.stages).enumerate() {
        let checks = exact_checks(g, u, Some(prepared.native_divergence(i)), c.dt(), h);
        let equation = momentum_equation(stage, c.linear);
        let momentum_pass = equation.within(c.momentum());
        let divergence_pass = checks.divergence.within(1e-9);
        let cfl_pass = checks.outgoing_cfl.within(0.25);
        let gauge_pass = physical_gauge(p);
        all_pass &= momentum_pass && divergence_pass && cfl_pass && gauge_pass;
        receipt.exact(&format!("EXACT_STAGE stage={i} equation={} {} momentum_pass={momentum_pass} limit_bits={} divergence={} divergence_pass={divergence_pass} outgoing_cfl={} cfl_pass={cfl_pass} gauge_bits={} gauge_pass={gauge_pass}\n",
            if c.linear {"original_Stokes"} else {"original_centered"},equation.description(),c.momentum().to_bits(),checks.divergence.description(),checks.outgoing_cfl.description(),p[0].to_bits()))?;
        if c.linear {
            receipt.exact(&format!(
                "NONLINEAR_DIAGNOSTIC stage={i} {} acceptance=false\n",
                stage.exact_momentum.description()
            ))?;
        }
        receipt.scalar(&format!("INDEPENDENT_STAGE stage={i} nonlinear_work={:?} linear_work={:?} derivative_discrepancy={:.17e} residual_discrepancy={:.17e} native_exact_D_discrepancy={:.17e} inheritance={:.17e} reconstruction={:.17e}\n",
            stage.work,stage.linear.as_ref().map(|s|s.work),stage.derivative_discrepancy,stage.residual_discrepancy,checks.native_divergence_discrepancy,stage.inheritance,stage.reconstruction))?;
        let ordinary_cfl = g.cfl(u, c.dt(), h);
        receipt.scalar(&format!("CFL_READOUT stage={i} ordinary={ordinary_cfl:.17e} exact_rne={:.17e} diagnostic_only=true\n",checks.outgoing_cfl.readout()))?;
    }
    receipt.checkpoint()?;
    prepared.compare(&own);
    if !all_pass {
        return Err(io::Error::other("compact exact stage gates"));
    }
    let (energy, viscous, temporal) = if c.linear {
        let work = own.linear_work.unwrap();
        (
            work.energy,
            work.interior_loss + work.wall_loss,
            work.temporal_loss,
        )
    } else {
        (
            own.work.energy,
            own.work.interior_loss + own.work.wall_loss,
            own.work.temporal_loss,
        )
    };
    Ok(StepEvidence {
        endpoint_frame,
        endpoint_digest,
        energy,
        viscous,
        temporal,
    })
}

struct Active<'a> {
    outputs: &'a mut Outputs,
    numbers: &'a mut NumericalLedger,
    native: &'a mut NativeLedger,
    h: &'a mut Harness,
    producer: &'a str,
    observer: &'a str,
}
fn frame_words_match(
    frame: &[u8],
    c: Case,
    u: &[f64],
    p: &[f64],
    h: &mut Harness,
) -> io::Result<()> {
    let start = 8 + 6 * 8 + c.label().len();
    let bytes = frame
        .get(start..)
        .ok_or_else(|| io::Error::other("compact saved endpoint extent"))?;
    h.rows(2 * (u.len() + p.len()));
    if bytes.len() != 8 * (u.len() + p.len())
        || u.iter()
            .chain(p)
            .zip(bytes.as_chunks::<8>().0)
            .any(|(v, b)| v.to_bits() != u64::from_le_bytes(*b))
    {
        return Err(io::Error::other("compact committed endpoint word link"));
    }
    Ok(())
}
fn forensic_pair(
    out: &mut OutputFile,
    label: &str,
    step: u64,
    time: f64,
    u: &[f64],
    p: &[f64],
    h: &mut Harness,
) -> io::Result<()> {
    out.write_all(&(label.len() as u64).to_le_bytes())?;
    out.write_all(label.as_bytes())?;
    for word in [step, time.to_bits(), u.len() as u64, p.len() as u64] {
        out.write_all(&word.to_le_bytes())?;
    }
    // Failure-only words are preserved even when a clock/gauge/finite check
    // failed. They are never parsed or promoted as accepted PairFrames.
    for v in u.iter().chain(p) {
        h.rows(1);
        out.write_all(&v.to_bits().to_le_bytes())?;
    }
    Ok(())
}
struct FailurePair<'a> {
    label: &'a str,
    step: u64,
    time: f64,
    u: &'a [f64],
    p: &'a [f64],
    forcing: Option<&'a [f64]>,
}
fn failure_fields(
    c: Case,
    pending: &PendingSource,
    available: &[FailurePair<'_>],
    active: &mut Active<'_>,
) -> io::Result<()> {
    let relative = PathBuf::from(c.label()).join(format!("failure-{:04}.bin", pending.step));
    let mut out = active
        .outputs
        .open(&relative, OutputGroup::Failure, 1024 * 1024, true)?;
    out.write_all(b"N3FAIL01")?;
    forensic_pair(
        &mut out,
        "original-source",
        pending.step,
        pending.time,
        &pending.u,
        &pending.p,
        active.h,
    )?;
    for pair in available {
        forensic_pair(
            &mut out, pair.label, pair.step, pair.time, pair.u, pair.p, active.h,
        )?;
        if let Some(f) = pair.forcing {
            out.write_all(&(f.len() as u64).to_le_bytes())?;
            for v in f {
                active.h.rows(1);
                out.write_all(&v.to_bits().to_le_bytes())?;
            }
        }
    }
    out.close()
}
fn panic_reason(payload: &(dyn std::any::Any + Send)) -> String {
    let reason = payload
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("non-text panic");
    reason.chars().take(2048).collect()
}
fn phase_attempt<T>(action: impl FnOnce() -> io::Result<T>) -> Result<T, String> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(action)) {
        Ok(Ok(value)) => Ok(value),
        Ok(Err(error)) => Err(format!("{error:?}")),
        Err(payload) => Err(panic_reason(payload.as_ref())),
    }
}
fn failed_fields(
    c: Case,
    pending: &PendingSource,
    phase: &str,
    primary: String,
    available: &[FailurePair<'_>],
    actual_clock: Option<(u64, u64)>,
    active: &mut Active<'_>,
) -> io::Error {
    let captured = phase_attempt(|| failure_fields(c, pending, available, active));
    let cleanup = match captured {
        Ok(()) => "available fields durable".to_owned(),
        Err(e) => format!("field cleanup error: {e}"),
    };
    let note = phase_attempt(|| -> io::Result<()> {
        let name = PathBuf::from(c.label()).join(format!("failure-{:04}.txt", pending.step));
        let mut out = active
            .outputs
            .open(&name, OutputGroup::Failure, 8192, true)?;
        writeln!(
            out,
            "FAILED phase={phase} source_step={} primary={primary:?} cleanup={cleanup:?} actual_clock={actual_clock:?} history_complete=false",
            pending.step
        )?;
        out.close()
    });
    io::Error::other(format!(
        "{phase}: {primary}; {cleanup}; failure_note={note:?}"
    ))
}
fn failed_step(
    c: Case,
    pending: &PendingSource,
    phase: &str,
    primary: String,
    prepared: Option<&Prepared<'_, '_>>,
    state: Option<&ChannelState3<'_>>,
    active: &mut Active<'_>,
) -> io::Error {
    let mut available = Vec::with_capacity(3);
    if let Some(prepared) = prepared {
        let pairs = prepared.pairs();
        for (i, (u, p)) in pairs.iter().copied().enumerate() {
            let time = if i + 1 == pairs.len() {
                prepared.candidate().time()
            } else {
                prepared.intermediate().unwrap().time()
            };
            available.push(FailurePair {
                label: if i == 0 {
                    "available-stage-0"
                } else {
                    "available-stage-1"
                },
                step: pending.step + 1,
                time,
                u,
                p,
                forcing: prepared.forcing().at(i).map(|f| f.values()),
            });
        }
    }
    if let Some(state) = state {
        let current = state.current();
        available.push(FailurePair {
            label: "actual-after-commit",
            step: current.step(),
            time: current.time(),
            u: current.velocity().values(),
            p: current.pressure().values(),
            forcing: None,
        });
        if let Some(previous) = state.previous() {
            available.push(FailurePair {
                label: "actual-previous",
                step: previous.step(),
                time: previous.time(),
                u: previous.velocity().values(),
                p: previous.pressure().values(),
                forcing: None,
            });
        }
    }
    failed_fields(
        c,
        pending,
        phase,
        primary,
        &available,
        state.map(|s| (s.current().step(), s.current().time().to_bits())),
        active,
    )
}
fn committed_record(
    journal: &mut OutputFile,
    step: u64,
    time: f64,
    digest: &str,
) -> io::Result<()> {
    writeln!(
        journal,
        "COMMITTED step={step} time_bits={} endpoint_digest={digest}",
        time.to_bits()
    )?;
    journal.checkpoint()
}

fn run_case(
    c: Case,
    op: &ChannelStokes3,
    initial: &Initial,
    active: &mut Active<'_>,
) -> io::Result<ResultField> {
    if !repaired(c) {
        return Err(io::Error::other("compact live case selection"));
    }
    let g = Grid::new(op);
    let case_dir = PathBuf::from(c.label());
    fs::create_dir(active.outputs.root.join(&case_dir))?;
    let journal_index = active.outputs.files.len();
    let mut journal = active.outputs.open(
        &case_dir.join("commits.txt"),
        OutputGroup::Receipts,
        65536,
        true,
    )?;
    writeln!(
        journal,
        "CASE {c:?} producer={} observer={} original_initial_sha=7a432cf90f57a01a0e3ce8b5c1bea67dcd5825001ea473aa0be29c2c9618319c",
        active.producer, active.observer
    )?;
    journal.checkpoint()?;
    let mut state = op
        .state(active.h.copy(&initial.u), active.h.copy(&initial.p), 0.0)
        .map_err(|e| io::Error::other(format!("compact original state: {e:?}")))?;
    let mut progress = CaseProgress {
        case: c,
        committed_steps: 0,
        energy: initial.energy,
        viscous: 0.0,
        temporal: 0.0,
        credits: 0,
        pending: None,
        endpoint_digest: None,
        phase: CommitPhase::Ready,
    };
    let bound = if c.linear {
        op.cost(c.method)
            .map_err(|e| io::Error::other(format!("Stokes cost: {e:?}")))?
            .worst_case_operations
    } else {
        op.transport_cost(c.method, 12)
            .map_err(|e| io::Error::other(format!("transport cost: {e:?}")))?
            .worst_case_operations
    };
    for step in 0..c.steps {
        let source = state.current();
        if source.step() != step as u64
            || source.time().to_bits() != (c.dt() * step as f64).to_bits()
        {
            return Err(io::Error::other("compact actual source clock or ordinal"));
        }
        let pending = PendingSource {
            step: source.step(),
            time: source.time(),
            u: active.h.copy(source.velocity().values()),
            p: active.h.copy(source.pressure().values()),
            digest: String::new(),
        };
        progress.pending = Some(pending);
        let pending = progress.pending.as_mut().unwrap();
        let source_frame = PairTag {
            case: c,
            role: Role::State,
            physical_step: pending.step,
            actual_time: pending.time,
        }
        .encode(&pending.u, &pending.p, active.h)?;
        pending.digest = active
            .numbers
            .memory_hash(&source_frame, "actual original source frame")?;
        drop(source_frame);
        if progress
            .endpoint_digest
            .as_ref()
            .is_some_and(|d| d != &pending.digest)
        {
            progress.phase = CommitPhase::Failed;
            return Err(failed_step(
                c,
                pending,
                "source-chain",
                "compact source-endpoint chain".to_owned(),
                None,
                None,
                active,
            ));
        }
        let times = state
            .stage_times(c.method, c.dt())
            .map_err(|e| io::Error::other(format!("compact actual stage clock: {e:?}")))?;
        let receipt_index = active.outputs.files.len();
        let file = active.outputs.open(
            &case_dir.join(format!("step-{step:04}.txt")),
            OutputGroup::Receipts,
            RECEIPT_BYTES,
            true,
        )?;
        let mut receipt = Receipt {
            file,
            header_bytes: 0,
            scalar_bytes: 0,
            exact_bytes: 0,
        };
        receipt.header(&format!("BEGIN case={} step={step} source_step={} source_time_bits={} source_digest={} times={times:?} dt_bits={} producer={} observer={} original_forcing_contract=all_+0 native_bound={bound}\n",
            c.label(),pending.step,pending.time.to_bits(),pending.digest,c.dt().to_bits(),active.producer,active.observer))?;
        let checks = exact_checks(g, &pending.u, None, c.dt(), active.h);
        let source_pass = checks.divergence.within(1e-9) && checks.outgoing_cfl.within(0.25);
        receipt.exact(&format!(
            "EXACT_SOURCE divergence={} outgoing_cfl={} accepted={source_pass}\n",
            checks.divergence.description(),
            checks.outgoing_cfl.description()
        ))?;
        receipt.checkpoint()?;
        if !source_pass {
            return Err(failed_step(
                c,
                pending,
                "source-gates",
                "compact exact source gates".to_owned(),
                None,
                None,
                active,
            ));
        }
        drop(checks);
        let label = format!("{}:{step}", c.label());
        let mut call = active.native.reserve(&label, bound)?;
        let returned = prepare(&mut state, op, c, &mut call.budget, active.h);
        let prepared = match returned {
            Ok(p) => p,
            Err(primary) => {
                let refused = phase_attempt(|| {
                    let operations = active.native.settle(call, false)?;
                    progress.credits = progress
                        .credits
                        .checked_add(operations)
                        .ok_or_else(|| io::Error::other("compact case credits"))?;
                    receipt.scalar(&format!(
                        "NATIVE_REFUSED error={primary:?} operations={operations} commit=false\n"
                    ))?;
                    receipt.checkpoint()
                });
                return Err(failed_step(
                    c,
                    pending,
                    "native-refusal",
                    format!("{primary}; refusal_metadata={refused:?}"),
                    None,
                    None,
                    active,
                ));
            }
        };
        progress.phase = CommitPhase::Prepared;
        // Settlement can fail after native success. Keep Prepared available for
        // every subsequent precommit exit, including that ledger failure.
        let precommit = phase_attempt(|| -> io::Result<StepEvidence> {
            receipt.scalar(&format!(
                "PREPARED operations={} workspace_values={}\n",
                prepared.operations(),
                prepared.workspace()
            ))?;
            receipt.checkpoint()?;
            active.h.rows(stages(c.method) * (g.m + g.n) + 8192);
            receipt.scalar(&prepared.native_scalar_block())?;
            receipt.checkpoint()?;
            let operations = active.native.settle(call, true)?;
            progress.credits = progress
                .credits
                .checked_add(operations)
                .ok_or_else(|| io::Error::other("compact case credits"))?;
            if prepared.operations() != operations {
                return Err(io::Error::other("compact actual native receipt debit"));
            }
            let evidence = check_prepared(
                &prepared,
                pending,
                c,
                g,
                times,
                &mut receipt,
                active.numbers,
                active.h,
            )?;
            receipt.header(&format!("CHECKED_INTENT case={} step={step} endpoint_digest={} operations={operations} commit_not_yet=true\n",c.label(),evidence.endpoint_digest))?;
            progress.phase = CommitPhase::CheckedIntent;
            receipt.close()?;
            let receipt_digest = active.outputs.hash_closed(receipt_index, active.numbers)?;
            if step + 1 == c.steps {
                let index = active.outputs.files.len();
                let mut endpoint = active.outputs.open(
                    &endpoint_path(c),
                    OutputGroup::Endpoints,
                    2 * 1024 * 1024,
                    true,
                )?;
                endpoint.write_all(&evidence.endpoint_frame)?;
                endpoint.close()?;
                if active.outputs.hash_closed(index, active.numbers)? != evidence.endpoint_digest {
                    return Err(io::Error::other("compact final endpoint bytes"));
                }
            }
            writeln!(
                journal,
                "INTENT step={step} receipt_sha={receipt_digest} endpoint_digest={} operations={operations}",
                evidence.endpoint_digest
            )?;
            journal.checkpoint()?;
            Ok(evidence)
        });
        let evidence = match precommit {
            Ok(e) => e,
            Err(primary) => {
                let error = failed_step(
                    c,
                    pending,
                    "precommit",
                    primary,
                    Some(&prepared),
                    None,
                    active,
                );
                drop(prepared);
                return Err(error);
            }
        };
        // From here onward a failure may have advanced state. Completion stays
        // blocked until every actual field/history check and COMMITTED sync.
        progress.phase = CommitPhase::CommitUnmarked {
            step: step as u64 + 1,
            endpoint_digest: evidence.endpoint_digest.clone(),
        };
        let committed = phase_attempt(|| -> io::Result<()> {
            prepared.commit();
            Ok(())
        });
        // Release Prepared's state borrow before capturing actual state. Both
        // attempts still feed the single CommitUnmarked failure handler.
        let postcommit = committed.and_then(|()| {
            phase_attempt(|| -> io::Result<()> {
                let current = state.current();
                if current.step() != step as u64 + 1
                    || current.time().to_bits() != times.stages[stages(c.method) - 1].to_bits()
                {
                    return Err(io::Error::other("compact committed clock"));
                }
                frame_words_match(
                    &evidence.endpoint_frame,
                    c,
                    current.velocity().values(),
                    current.pressure().values(),
                    active.h,
                )?;
                let previous = state
                    .previous()
                    .ok_or_else(|| io::Error::other("compact committed source history"))?;
                if previous.step() != pending.step
                    || previous.time().to_bits() != pending.time.to_bits()
                {
                    return Err(io::Error::other("compact previous source clock"));
                }
                same_words(previous.velocity().values(), &pending.u, active.h)?;
                same_words(previous.pressure().values(), &pending.p, active.h)?;
                committed_record(
                    &mut journal,
                    current.step(),
                    current.time(),
                    &evidence.endpoint_digest,
                )
            })
        });
        if let Err(primary) = postcommit {
            return Err(failed_step(
                c,
                pending,
                &progress.phase.failure_description(),
                primary,
                None,
                Some(&state),
                active,
            ));
        }
        progress.committed_steps += 1;
        progress.energy = evidence.energy;
        progress.viscous += evidence.viscous;
        progress.temporal += evidence.temporal;
        progress.endpoint_digest = Some(evidence.endpoint_digest);
        progress.pending = None;
        progress.phase = CommitPhase::Committed;
    }
    progress.complete(state.current().time(), state.current().step())?;
    journal.close()?;
    let journal_digest = active.outputs.hash_closed(journal_index, active.numbers)?;
    let result = ResultField {
        case: c,
        u: active.h.copy(state.current().velocity().values()),
        p: active.h.copy(state.current().pressure().values()),
        uerror: f64::NAN,
        perror: f64::NAN,
        shear: [f64::NAN; 2],
        credits: progress.credits,
        energy: progress.energy,
        initial_energy: initial.energy,
        viscous: progress.viscous,
        temporal: progress.temporal,
    };
    let mut complete = active.outputs.open(
        &case_dir.join("complete.txt"),
        OutputGroup::Receipts,
        4096,
        true,
    )?;
    writeln!(
        complete,
        "COMPLETE case={} producer={} observer={} steps={} actual_time_bits={} endpoint_digest={} energy={:.17e} initial_energy={:.17e} viscous={:.17e} temporal={:.17e} credits={}",
        c.label(),
        active.producer,
        active.observer,
        c.steps,
        state.current().time().to_bits(),
        progress.endpoint_digest.unwrap(),
        result.energy,
        result.initial_energy,
        result.viscous,
        result.temporal,
        result.credits
    )?;
    writeln!(complete, "COMMITTED_JOURNAL sha={journal_digest}")?;
    complete.close()?;
    Ok(result)
}

impl Outputs {
    fn external(&mut self, relative: &Path, group: OutputGroup, cap: u64) -> io::Result<usize> {
        if relative
            .components()
            .any(|c| !matches!(c, std::path::Component::Normal(_)))
            || relative.as_os_str().len() > 128
            || self.files.len() >= 2048
        {
            return Err(io::Error::other("compact external output admission"));
        }
        self.disk.reserve(group, cap)?;
        let index = self.files.len();
        self.files.push(StoredFile {
            path: self.root.join(relative),
            cap,
            phase: std::rc::Rc::new(std::cell::Cell::new(FilePhase::Open)),
            digest: None,
            numerical: true,
        });
        Ok(index)
    }
    fn seal_case(&mut self, c: Case, io: &mut NumericalLedger) -> io::Result<()> {
        let prefix = self.root.join(c.label());
        for i in 0..self.files.len() {
            if self.files[i].path.starts_with(&prefix)
                && self.files[i].numerical
                && self.files[i].phase.get() == FilePhase::Durable
            {
                self.hash_closed(i, io)?;
            }
        }
        Ok(())
    }
    fn finalize_numeric(&mut self, io: &mut NumericalLedger) -> io::Result<()> {
        for i in 0..self.files.len() {
            if self.files[i].numerical
                && matches!(
                    self.files[i].phase.get(),
                    FilePhase::Durable | FilePhase::Partial
                )
            {
                self.hash_closed(i, io)?;
            }
        }
        Ok(())
    }
    fn identity_manifest(&mut self) -> io::Result<()> {
        let mut text = String::new();
        for member in &self.files {
            let relative = member
                .path
                .strip_prefix(&self.root)
                .map_err(io::Error::other)?;
            use std::fmt::Write as _;
            writeln!(
                text,
                "{}  {} phase={:?} numerical={} cap={}",
                member.digest.as_deref().unwrap_or("unsealed"),
                relative.display(),
                member.phase.get(),
                member.numerical,
                member.cap
            )
            .map_err(io::Error::other)?;
            if text.len() > 512 * 1024 {
                return Err(io::Error::other("compact manifest admission"));
            }
        }
        let mut manifest = self.open(
            Path::new("artifacts.txt"),
            OutputGroup::Receipts,
            512 * 1024,
            false,
        )?;
        manifest.write_all(text.as_bytes())?;
        manifest.close()
    }
}
fn finish_run(
    outputs: &mut Outputs,
    mut numbers: NumericalLedger,
    native: NativeLedger,
    model_status: &str,
    model_detail: &str,
    h: &Harness,
    meta: &MetadataReads,
) -> io::Result<()> {
    let numeric = phase_attempt(|| outputs.finalize_numeric(&mut numbers));
    let numeric_sealed = numeric.is_ok()
        && outputs
            .files
            .iter()
            .all(|f| !f.numerical || f.phase.get() == FilePhase::Hashed);
    let read = numbers.read;
    let hashed = numbers.hashed;
    let events = numbers.events;
    // No numerical read/hash occurs after the ledgers close.
    let native_closed = phase_attempt(|| native.log.close());
    let io_closed = phase_attempt(|| numbers.log.close());
    let counters = phase_attempt(|| {
        let mut out = outputs.open(
            Path::new("compact-debits.txt"),
            OutputGroup::Receipts,
            8192,
            false,
        )?;
        writeln!(
            out,
            "model_status={model_status} numeric_sealed={numeric_sealed} aggregate_complete=false native_charged={} logical={} dyadic={:?} read={read} hashed={hashed} io_events={events} metadata_read_bytes={} metadata_events={} exact_storage_cap={} width_cap={} slots={}",
            native.charged,
            h.units,
            h.exact.counts(),
            meta.bytes,
            meta.events,
            exact::STORAGE_CAP,
            exact::INTEGER_BITS,
            h.peak_slots
        )?;
        writeln!(
            out,
            "FINALIZATION numeric={numeric:?} native_log={native_closed:?} numerical_log={io_closed:?}"
        )?;
        writeln!(out, "MODEL_OUTCOME detail={model_detail:?}")?;
        out.close()
    });
    let manifest = phase_attempt(|| outputs.identity_manifest());
    if !numeric_sealed
        || native_closed.is_err()
        || io_closed.is_err()
        || counters.is_err()
        || manifest.is_err()
    {
        let primary = format!(
            "numeric={numeric:?} numeric_sealed={numeric_sealed} native_log={native_closed:?} numerical_log={io_closed:?} counters={counters:?} manifest={manifest:?}"
        );
        let recorded = phase_attempt(|| {
            let mut out = outputs.open(
                Path::new("finalization-failed.txt"),
                OutputGroup::Failure,
                16384,
                false,
            )?;
            writeln!(
                out,
                "FinalizationFailed model_status={model_status} aggregate_complete=false {primary}"
            )?;
            out.close()
        });
        return Err(io::Error::other(format!(
            "compact finalization: {primary}; failure_note={recorded:?}"
        )));
    }
    if model_status == "predicates_passed" {
        let completed = phase_attempt(|| {
            let mut out = outputs.open(
                Path::new("complete.txt"),
                OutputGroup::Receipts,
                4096,
                false,
            )?;
            writeln!(
                out,
                "COMPLETE cases=29 steps=1112 stages=2052 numerical_predicates=true numeric_sealed=true metadata_logs_closed=true manifest_durable=true root=false trajectory=false"
            )?;
            out.close()
        });
        if let Err(primary) = completed {
            let recorded = phase_attempt(|| {
                let mut out = outputs.open(
                    Path::new("completion-marker-failed.txt"),
                    OutputGroup::Failure,
                    8192,
                    false,
                )?;
                writeln!(
                    out,
                    "FinalizationFailed phase=completion_marker aggregate_complete=false primary={primary:?}"
                )?;
                out.close()
            });
            return Err(io::Error::other(format!(
                "compact completion marker: {primary}; failure_note={recorded:?}"
            )));
        }
    }
    Ok(())
}
fn endpoint_path(c: Case) -> PathBuf {
    PathBuf::from("endpoints").join(format!("{}.bin", c.label()))
}
fn retained_endpoint(
    result: &ResultField,
    outputs: &mut Outputs,
    io: &mut NumericalLedger,
    h: &mut Harness,
) -> io::Result<String> {
    let frame = PairTag {
        case: result.case,
        role: Role::State,
        physical_step: result.case.steps as u64,
        actual_time: HORIZON,
    }
    .encode(&result.u, &result.p, h)?;
    let index = outputs.files.len();
    let mut out = outputs.open(
        &endpoint_path(result.case),
        OutputGroup::Endpoints,
        2 * 1024 * 1024,
        true,
    )?;
    out.write_all(&frame)?;
    out.close()?;
    outputs.hash_closed(index, io)
}
fn endpoint_digest(result: &ResultField, outputs: &Outputs) -> io::Result<String> {
    let path = outputs.root.join(endpoint_path(result.case));
    outputs
        .files
        .iter()
        .find(|f| f.path == path && f.phase.get() == FilePhase::Hashed)
        .and_then(|f| f.digest.clone())
        .ok_or_else(|| io::Error::other("compact unsealed endpoint"))
}
fn handoff_line(result: &ResultField, provenance: Provenance, digest: &str) -> String {
    format!(
        "ENDPOINT case={} producer={provenance:?} steps={} physical_time_bits={} digest={digest} u_words={} p_words={} uerror={:.17e} perror={:.17e} shear={:?} credits={} energy={:.17e} initial_energy={:.17e} viscous={:.17e} temporal={:.17e}\n",
        result.case.label(),
        result.case.steps,
        HORIZON.to_bits(),
        result.u.len(),
        result.p.len(),
        result.uerror,
        result.perror,
        result.shear,
        result.credits,
        result.energy,
        result.initial_energy,
        result.viscous,
        result.temporal
    )
}
fn completed_cases(cases: &[Case]) -> io::Result<()> {
    let expected = selection()?;
    let keys = cases.iter().map(|c| c.label()).collect::<BTreeSet<_>>();
    if cases.len() != 29
        || keys.len() != 29
        || keys != expected.iter().map(|c| c.case.label()).collect()
        || cases
            .iter()
            .any(|c| c.steps != c.timestep_steps || c.dt() * c.steps as f64 != HORIZON)
    {
        return Err(io::Error::other("compact final29 identities or horizons"));
    }
    Ok(())
}
fn completed(results: &[ResultField]) -> io::Result<()> {
    completed_cases(&results.iter().map(|r| r.case).collect::<Vec<_>>())?;
    if results.iter().any(|r| {
        r.u.len() != r.case.n * r.case.n * (3 * r.case.n - 1)
            || r.p.len() != r.case.n.pow(3)
            || r.p[0] != 0.0
    }) {
        return Err(io::Error::other("compact endpoint shape or gauge"));
    }
    Ok(())
}

struct CompactConfig {
    root: PathBuf,
    producer: String,
    source: String,
    prior_native: u64,
    prior_logical: u64,
    prior_dyadic: u64,
    prior_read: u64,
    prior_hash: u64,
    dev_logical: u64,
    dev_dyadic: u64,
    dev_read: u64,
    dev_hash: u64,
    spent_qualification_logical: u64,
    prior_failure_bytes: u64,
    development_metadata: u64,
    development_failure: u64,
}
fn logical_allowance(prior: u64, development: u64, qualification: u64) -> io::Result<u64> {
    let spent = prior
        .checked_sub(COMPACT_LOGICAL_BASE)
        .ok_or_else(|| io::Error::other("compact logical rollback"))?;
    let split = development
        .checked_add(qualification)
        .ok_or_else(|| io::Error::other("compact logical split overflow"))?;
    let remaining = 1_200_000_000_u64
        .checked_sub(spent)
        .ok_or_else(|| io::Error::other("compact logical exhaustion"))?;
    if prior < 3_979_702_162
        || !(342_425..=2_000_000).contains(&development)
        || qualification < 4_852_285
        || split != spent
        || remaining < CONFIG_PREFIX
    {
        return Err(io::Error::other("compact logical split/prefix admission"));
    }
    Ok(remaining)
}

#[test]
fn compact_sign_matches_exact_sums_at_extreme_word_boundaries() {
    let tiny = f64::from_bits(1);
    let words = [
        0.0,
        -0.0,
        tiny,
        -tiny,
        2.0 * tiny,
        -2.0 * tiny,
        f64::MIN_POSITIVE,
        -f64::MIN_POSITIVE,
        0.5,
        -0.5,
        1.0,
        -1.0,
        f64::MAX,
        -f64::MAX,
    ];
    let zero = num_rational::BigRational::from_integer(0.into());
    for a in words {
        for b in words {
            let exact = num_rational::BigRational::from_float(a).unwrap()
                + num_rational::BigRational::from_float(b).unwrap();
            assert_eq!(sum_sign(a, b).cmp(&0), exact.cmp(&zero), "{a:e} + {b:e}");
        }
    }
}

#[test]
fn compact_development_range_preserves_admission_and_remaining_budget() {
    for (development, admitted) in [
        (342_424, false),
        (342_425, true),
        (342_426, true),
        (1_999_999, true),
        (2_000_000, true),
        (2_000_001, false),
    ] {
        let qualification = 10_000_000;
        let prior = COMPACT_LOGICAL_BASE + development + qualification;
        let result = logical_allowance(prior, development, qualification);
        assert_eq!(result.is_ok(), admitted, "development={development}");
        if let Ok(remaining) = result {
            assert_eq!(remaining + development + qualification, 1_200_000_000);
        }
    }
}

impl CompactConfig {
    fn parse(text: &str) -> io::Result<Self> {
        let mut fields = std::collections::BTreeMap::new();
        for line in text.lines() {
            let (key, value) = line
                .split_once('=')
                .ok_or_else(|| io::Error::other("compact config syntax"))?;
            if value.is_empty() || fields.insert(key, value).is_some() {
                return Err(io::Error::other("compact config duplicate"));
            }
        }
        let names = [
            "version",
            "output_root",
            "producer_sha256",
            "source_sha256",
            "prior_native",
            "prior_logical",
            "prior_dyadic",
            "prior_read",
            "prior_hashed",
            "dev_logical",
            "dev_dyadic",
            "dev_read",
            "dev_hashed",
            "spent_qualification_logical",
            "prior_failure_bytes",
            "development_metadata",
            "development_failure",
        ];
        if fields.len() != names.len()
            || names.iter().any(|k| !fields.contains_key(k))
            || fields["version"] != "compact-matched29-v2"
        {
            return Err(io::Error::other("compact config fields"));
        }
        let value = |key| fields[key].parse::<u64>().map_err(io::Error::other);
        let out = Self {
            root: PathBuf::from(fields["output_root"]),
            producer: fields["producer_sha256"].to_owned(),
            source: fields["source_sha256"].to_owned(),
            prior_native: value("prior_native")?,
            prior_logical: value("prior_logical")?,
            prior_dyadic: value("prior_dyadic")?,
            prior_read: value("prior_read")?,
            prior_hash: value("prior_hashed")?,
            dev_logical: value("dev_logical")?,
            dev_dyadic: value("dev_dyadic")?,
            dev_read: value("dev_read")?,
            dev_hash: value("dev_hashed")?,
            spent_qualification_logical: value("spent_qualification_logical")?,
            prior_failure_bytes: value("prior_failure_bytes")?,
            development_metadata: value("development_metadata")?,
            development_failure: value("development_failure")?,
        };
        let digest = |s: &str| {
            s.len() == 64
                && s.bytes()
                    .all(|v| v.is_ascii_hexdigit() && !v.is_ascii_uppercase())
        };
        let remaining_logical = logical_allowance(
            out.prior_logical,
            out.dev_logical,
            out.spent_qualification_logical,
        )?;
        if !out.root.is_absolute()
            || out.root.exists()
            || !digest(&out.producer)
            || !digest(&out.source)
            || out.dev_logical > 2_000_000
            || out.dev_dyadic > 1_000_000
            || out.dev_read > 1_048_576
            || out.dev_hash > 1_048_576
            || out.development_metadata > DEVELOPMENT_METADATA
            || out.development_failure > DEVELOPMENT_FAILURE
            || out.development_metadata + out.development_failure > 18_219_008
            || out.prior_failure_bytes < 628
            || out.prior_failure_bytes
                > GROUP_CAPS[OutputGroup::Failure as usize] - out.development_failure
            || out.prior_native < 56_970_351_838
            || out.prior_dyadic < 12_620_595_952 + out.dev_dyadic
            || out.prior_read < 4_316_219_999 + out.dev_read
            || out.prior_hash < 4_316_219_999 + out.dev_hash
            || out
                .prior_native
                .checked_add(48_623_163_136)
                .is_none_or(|n| n > 300_000_000_000)
            || out
                .prior_logical
                .checked_add(remaining_logical)
                .is_none_or(|n| n > 7_000_000_000)
            || out
                .prior_dyadic
                .checked_add(7_250_000_000 - out.dev_dyadic)
                .is_none_or(|n| n > 20_000_000_000)
            || out
                .prior_read
                .checked_add(NUMERICAL_IO - out.dev_read)
                .is_none_or(|n| n > 4_700_000_000)
            || out
                .prior_hash
                .checked_add(NUMERICAL_IO - out.dev_hash)
                .is_none_or(|n| n > 4_700_000_000)
        {
            return Err(io::Error::other("compact cumulative admission"));
        }
        let parent = out
            .root
            .parent()
            .ok_or_else(|| io::Error::other("compact output parent"))?;
        if fs::canonicalize(parent)? != parent {
            return Err(io::Error::other("compact canonical output parent"));
        }
        Ok(out)
    }
}

struct MetadataReady {
    selected: Vec<Selected>,
    op: ChannelStokes3,
    proof: RetainedProof,
}
fn metadata_preflight(meta: &mut MetadataReads, h: &mut Harness) -> io::Result<MetadataReady> {
    let selected = selection()?;
    let op = target_operator()?;
    let mut expected_native = 0_u64;
    for c in selected
        .iter()
        .filter(|c| c.provenance == Provenance::Repaired)
    {
        let cost = if c.case.linear {
            op.cost(c.case.method)
                .map_err(|e| io::Error::other(format!("current Stokes cost: {e:?}")))?
                .worst_case_operations
        } else {
            op.transport_cost(c.case.method, 12)
                .map_err(|e| io::Error::other(format!("current centered cost: {e:?}")))?
                .worst_case_operations
        };
        expected_native = expected_native
            .checked_add(cost * c.case.steps as u64)
            .ok_or_else(|| io::Error::other("compact native schedule overflow"))?;
    }
    if expected_native != 48_623_163_136 {
        return Err(io::Error::other("compact current native schedule"));
    }
    let mut proof = RetainedProof::load(meta, h)?;
    proof.cache_headers(&selected, meta, h)?;
    Ok(MetadataReady {
        selected,
        op,
        proof,
    })
}

fn run_all(
    config: &CompactConfig,
    active: &mut Active<'_>,
    meta: &mut MetadataReads,
) -> io::Result<()> {
    let MetadataReady {
        selected,
        op,
        mut proof,
    } = metadata_preflight(meta, active.h)?;
    fs::create_dir(active.outputs.root.join("endpoints"))?;
    let initial = initial(&op, &proof, active.outputs, active.numbers, active.h)?;
    let mut results = Vec::with_capacity(29);
    let retained_index = active.outputs.files.len();
    let mut old_handoff = active.outputs.open(
        Path::new("retained-endpoints.txt"),
        OutputGroup::Receipts,
        65536,
        true,
    )?;
    writeln!(
        old_handoff,
        "RETAINED22 observer={OLD_OBSERVER} source={OLD_SOURCE} field_inventory={OLD_INVENTORY} original_producer=725f8ca5f94bdfa8351d2a66667e696c3ae4c0431ab04ffb964c6e127c91882e no_new_producer_claim=true"
    )?;
    for selected in selected
        .iter()
        .filter(|c| c.provenance == Provenance::Retained)
    {
        let result = proof.restore(selected.case, active.numbers, active.h)?;
        let digest = retained_endpoint(&result, active.outputs, active.numbers, active.h)?;
        old_handoff.write_all(handoff_line(&result, Provenance::Retained, &digest).as_bytes())?;
        old_handoff.checkpoint()?;
        results.push(result);
    }
    if results.len() != 22
        || !proof.initial_energy.is_empty()
        || proof.scalars.len() != 4
        || proof.scalars.values().any(|r| !repaired(r.case))
    {
        return Err(io::Error::other("compact old provenance selection"));
    }
    old_handoff.close()?;
    active.outputs.hash_closed(retained_index, active.numbers)?;
    drop(proof);
    let mut handoff = active.outputs.open(
        Path::new("matched-endpoints.txt"),
        OutputGroup::Receipts,
        65536,
        true,
    )?;
    writeln!(
        handoff,
        "MATCHED7 producer={} observer={} source={} initial_sha=7a432cf90f57a01a0e3ce8b5c1bea67dcd5825001ea473aa0be29c2c9618319c",
        config.producer, config.producer, config.source
    )?;
    handoff.checkpoint()?;
    for selected in selected
        .iter()
        .filter(|c| c.provenance == Provenance::Repaired)
    {
        let result = run_case(selected.case, &op, &initial, active)?;
        active.outputs.seal_case(selected.case, active.numbers)?;
        let digest = endpoint_digest(&result, active.outputs)?;
        handoff.write_all(handoff_line(&result, Provenance::Repaired, &digest).as_bytes())?;
        handoff.checkpoint()?;
        results.push(result);
    }
    handoff.close()?;
    completed(&results)?;
    // The unchanged predicate body uses actual full endpoint arrays. This is a
    // bounded visit allowance, not a replacement by scalar endpoint norms.
    active
        .h
        .rows(128 * results.iter().map(|r| r.u.len() + r.p.len()).sum::<usize>());
    let comparison =
        active
            .outputs
            .external(Path::new("comparisons.txt"), OutputGroup::Receipts, 65536)?;
    let validation = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        validate(&results, &active.outputs.root)
    }));
    match validation {
        Ok(()) => {
            File::options()
                .write(true)
                .open(active.outputs.root.join("comparisons.txt"))?
                .sync_data()?;
            active.outputs.files[comparison]
                .phase
                .set(FilePhase::Durable);
        }
        Err(_) => {
            active.outputs.files[comparison]
                .phase
                .set(FilePhase::Partial);
            return Err(io::Error::other("compact unchanged29 predicates refused"));
        }
    }
    let mut marker = active.outputs.open(
        Path::new("predicates-passed.txt"),
        OutputGroup::Receipts,
        4096,
        false,
    )?;
    writeln!(
        marker,
        "PREDICATES_PASS cases=29 steps=1112 physical_stages=2052 retained=22 matched=7 horizon_bits={} custody_pending=true predicates=unchanged finite_model_only=true root=false trajectory=false",
        HORIZON.to_bits()
    )?;
    marker.close()
}

#[test]
#[ignore = "compact matched histories require separate frozen physical admission"]
fn compact_matched_histories_once() {
    assert_eq!(
        std::env::var("NAVIER_CHANNEL3_COMPACT_APPROVAL").unwrap(),
        "centered-channel3-compact-matched29-v2"
    );
    let mut h = Harness::new(1_200_000_000, 8_000_000);
    h.exact = exact::Work::new(7_250_000_000);
    h.admit(4_000_000);
    let mut meta = MetadataReads::new(16 * 1024 * 1024);
    let config_path = PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_COMPACT_CONFIG").unwrap());
    let config_sha = std::env::var("NAVIER_CHANNEL3_COMPACT_CONFIG_SHA256").unwrap();
    let text = meta
        .pinned(&config_path, &config_sha, 65536, &mut h)
        .unwrap();
    let config = CompactConfig::parse(&text).unwrap();
    h.cap = logical_allowance(
        config.prior_logical,
        config.dev_logical,
        config.spent_qualification_logical,
    )
    .unwrap();
    h.exact = exact::Work::new(7_250_000_000 - config.dev_dyadic);
    let executable =
        requalification::bounded_bytes(&std::env::current_exe().unwrap(), 4 * 1024 * 1024).unwrap();
    assert_eq!(
        requalification::digest(&executable).unwrap(),
        config.producer
    );
    drop(executable);
    fs::create_dir(&config.root).unwrap();
    let disk = DiskBudget::new([
        0,
        0,
        0,
        config.development_metadata,
        config.development_failure + config.prior_failure_bytes,
    ])
    .unwrap();
    let mut outputs = Outputs {
        root: config.root.clone(),
        disk,
        files: Vec::new(),
    };
    let log = outputs
        .open(
            Path::new("numerical-io.txt"),
            OutputGroup::Receipts,
            1024 * 1024,
            false,
        )
        .unwrap();
    let mut numbers =
        NumericalLedger::new(log, NUMERICAL_IO - config.dev_read.max(config.dev_hash));
    let log = outputs
        .open(
            Path::new("native-debits.txt"),
            OutputGroup::Receipts,
            1024 * 1024,
            false,
        )
        .unwrap();
    let mut native = NativeLedger {
        charged: config.prior_native,
        cap: 300_000_000_000,
        new_reserved: 0,
        new_bound: 48_623_163_136,
        log,
    };
    let outcome = {
        let mut active = Active {
            outputs: &mut outputs,
            numbers: &mut numbers,
            native: &mut native,
            h: &mut h,
            producer: &config.producer,
            observer: &config.producer,
        };
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            run_all(&config, &mut active, &mut meta)
        }))
    };
    let status = match &outcome {
        Ok(Ok(())) => "predicates_passed",
        Ok(Err(_)) => "refused",
        Err(_) => "panic",
    };
    let detail = match &outcome {
        Ok(Ok(())) => "all unchanged predicates passed".to_owned(),
        Ok(Err(error)) => format!("{error:?}"),
        Err(payload) => panic_reason(payload.as_ref()),
    };
    let detail = detail.chars().take(2048).collect::<String>();
    finish_run(&mut outputs, numbers, native, status, &detail, &h, &meta).unwrap();
    match outcome {
        Ok(Ok(())) => (),
        Ok(Err(error)) => panic!("compact stopped: {error}"),
        Err(payload) => std::panic::resume_unwind(payload),
    }
}

#[test]
#[ignore = "compact synthetic controls require separate bounded admission"]
fn synthetic_exact_framing_and_selection_once() {
    let parent =
        PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_COMPACT_SYNTHETIC_OUTPUT").unwrap());
    let root = parent.join("exact-framing");
    fs::create_dir(&root).unwrap();
    let mut h = Harness::new(300_000, 8_000_000);
    h.exact = exact::Work::new(250_000);
    h.debit_path = Some(root.join("harness-debit.txt"));
    h.admit(200_000);
    h.rows(20_000); // Bounded metadata parsing, comparisons and fixture setup.
    let selected = selection().unwrap();
    let all = selected.iter().map(|s| s.case).collect::<Vec<_>>();
    completed_cases(&all).unwrap();
    assert_eq!(
        selected
            .iter()
            .filter(|s| s.provenance == Provenance::Repaired)
            .count(),
        7
    );
    assert!(completed_cases(&all[..28]).is_err());
    let mut duplicate = all.clone();
    duplicate[28] = duplicate[0];
    assert!(completed_cases(&duplicate).is_err());
    let mut partial = all.clone();
    partial[28].steps -= 1;
    assert!(completed_cases(&partial).is_err());
    let mut scalar_text = String::new();
    for c in schedule().into_iter().take(26) {
        use std::fmt::Write as _;
        let error = if c.kind == Kind::Autonomous {
            f64::NAN
        } else {
            0.0
        };
        let shear = if c.kind == Kind::Spatial {
            0.0
        } else {
            f64::NAN
        };
        writeln!(scalar_text,"RESTORED group=campaign-histories case={} observed_steps={} endpoint={HORIZON:.17e} fragment=false credits=1 energy=1 viscous=0.2 temporal=0.1 uerror={error} perror={error} shear=[{shear}, {shear}]",c.label(),c.steps).unwrap();
    }
    assert_eq!(scalar_rows(&scalar_text).unwrap().len(), 26);
    assert!(
        scalar_rows(&(scalar_text.clone() + scalar_text.lines().next().unwrap() + "\n")).is_err()
    );
    assert!(scalar_rows(&scalar_text.replace("fragment=false", "fragment=true")).is_err());
    h.rows(100_000); // Bounded fragment fixture construction and refusal checks.
    let mut classified = RetainedHistoryRows::default();
    for line in scalar_text.lines() {
        h.rows(line.len());
        classified.insert(line).unwrap();
    }
    h.rows(3 * RETAINED_FRAGMENT.len());
    classified.insert(RETAINED_FRAGMENT).unwrap();
    assert!(classified.insert(RETAINED_FRAGMENT).is_err());
    let complete = classified.finish().unwrap();
    assert_eq!(complete.len(), 26);
    assert!(!complete.contains(RETAINED_FRAGMENT));
    assert!(scalar_rows(RETAINED_FRAGMENT).is_err());
    let mut missing = RetainedHistoryRows::default();
    for line in scalar_text.lines() {
        h.rows(line.len());
        missing.insert(line).unwrap();
    }
    assert!(missing.finish().is_err());
    for changed in [
        RETAINED_FRAGMENT.replace("s64-d64-tight", "s128-d128-tight"),
        RETAINED_FRAGMENT.replace("observed_steps=1", "observed_steps=2"),
        RETAINED_FRAGMENT.replace("1.95312500000000000e-3", "3.90625000000000000e-3"),
        RETAINED_FRAGMENT.replace("credits=0", "credits=1"),
        RETAINED_FRAGMENT.replace("fragment=true", "fragment=false"),
    ] {
        let mut invalid = RetainedHistoryRows::default();
        for line in scalar_text.lines() {
            h.rows(line.len());
            invalid.insert(line).unwrap();
        }
        h.rows(changed.len());
        assert!(invalid.insert(&changed).is_err());
    }
    let digest = "a".repeat(64);
    assert_eq!(pins(&format!("{digest}  /synthetic/a\n")).unwrap().len(), 1);
    assert!(pins(&format!("{digest}  /synthetic/a\n{digest}  /synthetic/a\n")).is_err());
    assert!(pins(&format!("{}  /synthetic/a\n", digest.to_uppercase())).is_err());
    let mut nonlinear = exact::Maximum::new(h.exact.word(1.0));
    nonlinear.update(h.exact.word(1e-3), 0);
    let mut linear = exact::Maximum::new(h.exact.word(1.0));
    linear.update(h.exact.word(1e-13), 0);
    let synthetic_stage = observer::Stage {
        residual: vec![1e-3],
        ordinary_residual: vec![1e-3],
        exact_momentum: nonlinear,
        derivative_discrepancy: 0.0,
        residual_discrepancy: 0.0,
        divergence: vec![0.0],
        work: ChannelTransportStageWork3::default(),
        inheritance: 0.0,
        reconstruction: 0.0,
        linear: Some(observer::LinearStage {
            residual: vec![1e-13],
            ordinary_residual: vec![1e-13],
            exact_momentum: linear,
            work: ChannelStageWork3::default(),
            residual_discrepancy: 0.0,
        }),
    };
    assert!(momentum_equation(&synthetic_stage, true).within(1e-12));
    assert!(!momentum_equation(&synthetic_stage, false).within(1e-12));
    assert!(physical_gauge(&[0.0]));
    assert!(physical_gauge(&[-0.0]));
    assert!(!physical_gauge(&[f64::from_bits(1)]));
    assert!(!physical_gauge(&[]));
    drop(synthetic_stage);
    for (a, b, sign) in [
        (0.0, -0.0, 0),
        (f64::MAX, f64::MAX, 1),
        (-f64::MAX, -f64::MAX, -1),
        (f64::from_bits(1), 0.0, 1),
        (-f64::from_bits(1), f64::from_bits(2), 1),
        (1.0, -1.0, 0),
    ] {
        assert_eq!(sum_sign(a, b), sign);
    }
    for ny in [1, 2, 3, 5] {
        let op = operator([3, ny, 4], [2.0, 1.0, 3.0], 0.15);
        let g = Grid::new(&op);
        let mut u = h.zeros(g.m);
        h.rows(g.m);
        g.each(|k, a, _| {
            if a == 0 {
                u[k] = 0.125;
            }
        });
        let checks = exact_checks(g, &u, None, 0.01, &mut h);
        assert!(checks.divergence.within(0.0));
        assert!(checks.outgoing_cfl.within(0.25));
        assert!(!checks.outgoing_cfl.within(0.0));
        drop(checks);
        u[0] = 1e8;
        let checks = exact_checks(g, &u, None, 0.01, &mut h);
        assert!(!checks.divergence.within(1e-9));
        assert!(!checks.outgoing_cfl.within(0.25));
    }
    let op = operator([3, 1, 4], [2.0, 1.0, 3.0], 0.15);
    let g = Grid::new(&op);
    let mut subnormal = h.zeros(g.m);
    subnormal[0] = f64::from_bits(1);
    let checks = exact_checks(g, &subnormal, None, 1.0, &mut h);
    assert!(
        !checks.outgoing_cfl.within(0.0),
        "exact half-average may not underflow to zero"
    );
    drop(checks);
    original_zero(&[0.0, 0.0], 2, &mut h).unwrap();
    assert!(original_zero(&[-0.0, 0.0], 2, &mut h).is_err());
    assert!(original_zero(&[f64::from_bits(1), 0.0], 2, &mut h).is_err());
    let c = case(Kind::Temporal, 8, ChannelMethod3::RadauIIA, 4, false);
    let (m, n) = (8 * 8 * 23, 8_usize.pow(3));
    let mut u = h.zeros(m);
    let p = h.zeros(n);
    u[0] = -0.0;
    let tag = PairTag {
        case: c,
        role: Role::State,
        physical_step: 1,
        actual_time: c.dt(),
    };
    let frame = tag.encode(&u, &p, &mut h).unwrap();
    frame_words_match(&frame, c, &u, &p, &mut h).unwrap();
    let next_source = tag.encode(&u, &p, &mut h).unwrap();
    h.rows(2 * frame.len());
    assert_eq!(frame, next_source);
    u[0] = 0.0;
    assert!(frame_words_match(&frame, c, &u, &p, &mut h).is_err());
    let intermediate = PairTag {
        role: Role::OneThird,
        ..tag
    }
    .encode(&u, &p, &mut h)
    .unwrap();
    h.rows(frame.len() + intermediate.len());
    assert_ne!(frame, intermediate);
    assert!(
        PairTag {
            physical_step: 0,
            role: Role::OneThird,
            ..tag
        }
        .encode(&u, &p, &mut h)
        .is_err()
    );
    eprintln!(
        "COMPACT_EXACT_CONTROL logical={} dyadic={} native=0 retained=0 numeric_read=0 numeric_hash=0 field_writes=0",
        h.units,
        h.exact.counts().0
    );
}

#[test]
#[ignore = "compact synthetic controls require separate bounded admission"]
fn synthetic_commit_failure_fields_once() {
    let parent =
        PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_COMPACT_SYNTHETIC_OUTPUT").unwrap());
    let root = parent.join("commit-failures");
    fs::create_dir(&root).unwrap();
    let mut h = Harness::new(300_000, 8_000_000);
    h.exact = exact::Work::new(0);
    h.debit_path = Some(root.join("harness-debit.txt"));
    h.admit(200_000);
    h.rows(20_000);
    let c = selection()
        .unwrap()
        .into_iter()
        .find(|c| c.provenance == Provenance::Repaired)
        .unwrap()
        .case;
    let pending = PendingSource {
        step: 0,
        time: 0.0,
        u: vec![0.25, -0.0],
        p: vec![0.0],
        digest: "a".repeat(64),
    };
    let (u, p, f) = ([0.5, -0.25], [0.0], [0.0, 0.0]);
    let mut cumulative = [0_u64; 2];
    for fault in ["precommit", "settlement", "CommitUnmarked", "checkpoint"] {
        let here = root.join(fault);
        fs::create_dir(&here).unwrap();
        fs::create_dir(here.join(c.label())).unwrap();
        let disk = DiskBudget::new([0; 5]).unwrap();
        let mut outputs = Outputs {
            root: here.clone(),
            disk,
            files: Vec::new(),
        };
        let log = outputs
            .open(
                Path::new("numerical-io.txt"),
                OutputGroup::Receipts,
                65536,
                false,
            )
            .unwrap();
        let mut numbers = NumericalLedger::new(log, 65536);
        let log = outputs
            .open(
                Path::new("native-debits.txt"),
                OutputGroup::Receipts,
                65536,
                false,
            )
            .unwrap();
        let mut native = NativeLedger {
            charged: 0,
            cap: 0,
            new_reserved: 0,
            new_bound: 0,
            log,
        };
        let mut journal = outputs
            .open(Path::new("commits.txt"), OutputGroup::Receipts, 4096, true)
            .unwrap();
        let phase = if fault == "CommitUnmarked" {
            CommitPhase::CommitUnmarked {
                step: 1,
                endpoint_digest: "b".repeat(64),
            }
        } else {
            CommitPhase::Prepared
        };
        let failed = match fault {
            "precommit" => {
                let mut receipt = Receipt {
                    file: outputs
                        .open(Path::new("receipt.txt"), OutputGroup::Receipts, 4096, true)
                        .unwrap(),
                    header_bytes: 0,
                    scalar_bytes: 0,
                    exact_bytes: 0,
                };
                receipt.file.refuse_write_for_fixture = true;
                phase_attempt(|| receipt.header("CHECKED_INTENT fixture\n"))
            }
            "settlement" => {
                let call = native.reserve("fixture", 0).unwrap();
                native.log.refuse_write_for_fixture = true;
                phase_attempt(|| native.settle(call, true).map(|_| ()))
            }
            "CommitUnmarked" => {
                journal.refuse_write_for_fixture = true;
                phase_attempt(|| committed_record(&mut journal, 1, c.dt(), "fixture-digest"))
            }
            "checkpoint" => {
                journal.write_all(b"INTENT fixture\n").unwrap();
                journal.refuse_sync_for_fixture = true;
                phase_attempt(|| journal.checkpoint())
            }
            _ => unreachable!(),
        };
        let primary = failed.unwrap_err();
        assert!(primary.contains("fixture"));
        let mut available = vec![FailurePair {
            label: if fault == "CommitUnmarked" {
                "actual-after-commit"
            } else {
                "available-stage-0"
            },
            step: 1,
            time: c.dt(),
            u: &u,
            p: &p,
            forcing: Some(&f),
        }];
        if fault == "CommitUnmarked" {
            available.push(FailurePair {
                label: "actual-previous",
                step: 0,
                time: 0.0,
                u: &pending.u,
                p: &pending.p,
                forcing: None,
            });
        }
        // Spell the fixture words independently of forensic_pair. The sole
        // final file hash must bind every available pair and original force.
        let mut expected = b"N3FAIL01".to_vec();
        let mut records = vec![
            (
                "original-source",
                vec![0, 0, 2, 1, 0.25_f64.to_bits(), (-0.0_f64).to_bits(), 0],
            ),
            (
                if fault == "CommitUnmarked" {
                    "actual-after-commit"
                } else {
                    "available-stage-0"
                },
                vec![
                    1,
                    c.dt().to_bits(),
                    2,
                    1,
                    0.5_f64.to_bits(),
                    (-0.25_f64).to_bits(),
                    0,
                    2,
                    0,
                    0,
                ],
            ),
        ];
        if fault == "CommitUnmarked" {
            records.push((
                "actual-previous",
                vec![0, 0, 2, 1, 0.25_f64.to_bits(), (-0.0_f64).to_bits(), 0],
            ));
        }
        for (label, words) in records {
            expected.extend_from_slice(&(label.len() as u64).to_le_bytes());
            expected.extend_from_slice(label.as_bytes());
            for word in words {
                expected.extend_from_slice(&word.to_le_bytes());
            }
        }
        h.rows(expected.len());
        let expected_digest = numbers
            .memory_hash(&expected, "expected failure fixture words")
            .unwrap();
        let mut active = Active {
            outputs: &mut outputs,
            numbers: &mut numbers,
            native: &mut native,
            h: &mut h,
            producer: "fixture",
            observer: "fixture",
        };
        let description = if fault == "CommitUnmarked" {
            phase.failure_description()
        } else {
            fault.to_owned()
        };
        let error = failed_fields(
            c,
            &pending,
            &description,
            primary,
            &available,
            if fault == "CommitUnmarked" {
                Some((1, c.dt().to_bits()))
            } else {
                None
            },
            &mut active,
        );
        assert!(error.to_string().contains("available fields durable"));
        assert!(error.to_string().contains("fixture"));
        if fault == "CommitUnmarked" {
            assert!(
                error
                    .to_string()
                    .contains(&format!("expected_endpoint_digest={}", "b".repeat(64)))
            );
            assert!(matches!(phase, CommitPhase::CommitUnmarked { step: 1, .. }));
        } else {
            assert!(matches!(phase, CommitPhase::Prepared));
        }
        drop(journal);
        let fields = outputs
            .files
            .iter()
            .find(|f| f.path.ends_with("failure-0000.bin"))
            .unwrap();
        assert_eq!(fields.phase.get(), FilePhase::Durable);
        assert_eq!(
            fs::metadata(&fields.path).unwrap().len(),
            expected.len() as u64
        );
        let finalization = finish_run(
            &mut outputs,
            numbers,
            native,
            "refused",
            "fixture primary failure",
            &h,
            &MetadataReads::new(16 * 1024 * 1024),
        );
        assert_eq!(finalization.is_err(), fault == "settlement");
        let fields = outputs
            .files
            .iter()
            .find(|f| f.path.ends_with("failure-0000.bin"))
            .unwrap();
        assert_eq!(fields.digest.as_deref(), Some(expected_digest.as_str()));
        assert!(!here.join("complete.txt").exists());
        // Ledger text is metadata. Its numerical reservations were exhausted
        // before the finalizer closed it; no field is read again for assertions.
        let counters = fs::read_to_string(here.join("compact-debits.txt")).unwrap();
        h.rows(counters.len());
        for (i, key) in ["read=", "hashed="].into_iter().enumerate() {
            cumulative[i] += counters
                .split_whitespace()
                .find_map(|v| v.strip_prefix(key))
                .unwrap()
                .parse::<u64>()
                .unwrap();
        }
        assert!(!counters.contains("aggregate_complete=true"));
    }
    assert!(cumulative.iter().all(|n| *n <= 16384));
    eprintln!(
        "COMPACT_FAILURE_CONTROL logical={} read_reserve={} hash_reserve={} native=0 dyadic=0 retained=0",
        h.units, cumulative[0], cumulative[1]
    );
}

#[test]
#[ignore = "compact synthetic controls require separate bounded admission"]
fn synthetic_final_hash_completion_once() {
    let parent =
        PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_COMPACT_SYNTHETIC_OUTPUT").unwrap());
    let root = parent.join("finalization");
    fs::create_dir(&root).unwrap();
    let mut h = Harness::new(200_000, 8_000_000);
    h.exact = exact::Work::new(0);
    h.debit_path = Some(root.join("harness-debit.txt"));
    h.admit(200_000);
    h.rows(20_000);
    for fault in [false, true] {
        let here = root.join(if fault { "hash-refused" } else { "success" });
        fs::create_dir(&here).unwrap();
        let disk = DiskBudget::new([0; 5]).unwrap();
        let mut outputs = Outputs {
            root: here.clone(),
            disk,
            files: Vec::new(),
        };
        let log = outputs
            .open(
                Path::new("numerical-io.txt"),
                OutputGroup::Receipts,
                65536,
                false,
            )
            .unwrap();
        let mut numbers = NumericalLedger::new(log, 1024);
        let log = outputs
            .open(
                Path::new("native-debits.txt"),
                OutputGroup::Receipts,
                65536,
                false,
            )
            .unwrap();
        let native = NativeLedger {
            charged: 0,
            cap: 0,
            new_reserved: 0,
            new_bound: 0,
            log,
        };
        let index = outputs.files.len();
        let mut field = outputs
            .open(Path::new("field.bin"), OutputGroup::Failure, 3, true)
            .unwrap();
        field.write_all(b"abc").unwrap();
        field.close().unwrap();
        numbers.log.refuse_sync_for_fixture = fault;
        let result = finish_run(
            &mut outputs,
            numbers,
            native,
            "predicates_passed",
            "fixture predicates passed",
            &h,
            &MetadataReads::new(16 * 1024 * 1024),
        );
        assert_eq!(result.is_err(), fault);
        assert_eq!(here.join("complete.txt").exists(), !fault);
        let counters = fs::read_to_string(here.join("compact-debits.txt")).unwrap();
        h.rows(counters.len());
        assert!(counters.contains("read=4 hashed=4"));
        assert!(!counters.contains("model_status=completed"));
        if fault {
            assert_eq!(outputs.files[index].phase.get(), FilePhase::HashAttempted);
            assert!(here.join("finalization-failed.txt").exists());
            let log = outputs
                .open(
                    Path::new("no-retry-io.txt"),
                    OutputGroup::Receipts,
                    4096,
                    false,
                )
                .unwrap();
            let mut retry = NumericalLedger::new(log, 1024);
            assert!(outputs.hash_closed(index, &mut retry).is_err());
            assert_eq!((retry.read, retry.hashed), (0, 0));
            retry.log.close().unwrap();
        } else {
            assert_eq!(outputs.files[index].phase.get(), FilePhase::Hashed);
            assert!(
                outputs
                    .files
                    .iter()
                    .filter(|f| !f.numerical)
                    .all(|f| f.phase.get() == FilePhase::Durable)
            );
        }
    }
    eprintln!(
        "COMPACT_FINALIZATION_CONTROL logical={} read_reserve=8 hash_reserve=8 native=0 dyadic=0 retained=0",
        h.units
    );
}

#[test]
#[ignore = "actual metadata qualification and affected controls require bounded admission"]
fn synthetic_metadata_repair_once() {
    let parent =
        PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_COMPACT_SYNTHETIC_OUTPUT").unwrap());
    let root = parent.join("metadata-preflight");
    fs::create_dir(&root).unwrap();
    let mut h = Harness::new(13_000_000, 8_000_000);
    h.exact = exact::Work::new(0);
    h.admit(4_000_000);
    h.debit_path = Some(root.join("qualification-debit.txt"));
    let metadata_fixture = root.join("metadata-limit.txt");
    fs::write(&metadata_fixture, b"abc").unwrap();
    let expected = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    h.rows(3);
    let mut exhausted = MetadataReads::new(3);
    assert!(
        exhausted
            .pinned(&metadata_fixture, expected, 64, &mut h)
            .is_err()
    );
    assert_eq!((exhausted.bytes, exhausted.events), (0, 0));
    let mut exact_fit = MetadataReads::new(4);
    assert_eq!(
        exact_fit
            .pinned(&metadata_fixture, expected, 64, &mut h)
            .unwrap(),
        "abc"
    );
    assert_eq!((exact_fit.bytes, exact_fit.events), (4, 1));
    let mut meta = MetadataReads::new(12_000_000 - exact_fit.bytes);
    let MetadataReady {
        selected,
        op: _,
        mut proof,
    } = metadata_preflight(&mut meta, &mut h).unwrap();
    assert_eq!((proof.scalars.len(), proof.initial_energy.len()), (26, 22));
    for row in proof.scalars.values() {
        h.rows(4);
        assert!(measurement_schema(
            row.case.kind,
            row.uerror,
            row.perror,
            row.shear
        ));
    }
    for (kind, values) in [
        (Kind::Spatial, [1.0, 2.0, 3.0, 4.0]),
        (Kind::Temporal, [1.0, 2.0, f64::NAN, f64::NAN]),
        (Kind::Autonomous, [f64::NAN; 4]),
    ] {
        for index in 0..4 {
            let mut invalid = values;
            invalid[index] = if values[index].is_nan() {
                0.0
            } else {
                f64::NAN
            };
            h.rows(4);
            assert!(!measurement_schema(
                kind,
                invalid[0],
                invalid[1],
                [invalid[2], invalid[3]]
            ));
        }
    }
    let retained = selected
        .iter()
        .filter(|s| s.provenance == Provenance::Retained)
        .map(|s| s.case)
        .collect::<Vec<_>>();
    for c in &retained {
        let (row, energy) = proof.take_facts(*c).unwrap();
        h.rows(1);
        assert_eq!(row.case.label(), c.label());
        assert!(energy.is_finite() && energy >= 0.0);
    }
    assert!(proof.initial_energy.is_empty());
    assert_eq!(proof.scalars.len(), 4);
    assert!(proof.take_facts(retained[0]).is_err());
    assert!(proof.scalars.values().all(|row| repaired(row.case)));
    let config = format!(
        "version=compact-matched29-v2\noutput_root={}\nproducer_sha256={}\nsource_sha256={}\nprior_native=56970351838\nprior_logical=3979702162\nprior_dyadic=12620619175\nprior_read=4316221837\nprior_hashed=4316222673\ndev_logical=342425\ndev_dyadic=23223\ndev_read=1838\ndev_hashed=2674\nspent_qualification_logical=4852285\nprior_failure_bytes=628\ndevelopment_metadata=17956864\ndevelopment_failure=131072\n",
        root.join("unused-output").display(),
        "a".repeat(64),
        "b".repeat(64)
    );
    h.rows(4 * config.len());
    let admitted = CompactConfig::parse(&config).unwrap();
    assert_eq!(
        logical_allowance(
            admitted.prior_logical,
            admitted.dev_logical,
            admitted.spent_qualification_logical
        )
        .unwrap(),
        1_194_805_290
    );
    assert!(
        CompactConfig::parse(
            &config.replace("prior_logical=3979702162", "prior_logical=3974914010")
        )
        .is_err()
    );
    assert!(
        CompactConfig::parse(&config.replace(
            "spent_qualification_logical=4852285",
            "spent_qualification_logical=1200000000"
        ))
        .is_err()
    );
    assert!(
        CompactConfig::parse(
            &config.replace("prior_failure_bytes=628", "prior_failure_bytes=7340032")
        )
        .is_err()
    );
    assert!(
        CompactConfig::parse(&config.replace("prior_failure_bytes=628", "prior_failure_bytes=0"))
            .is_err()
    );
    assert_eq!(
        logical_allowance(3_993_302_162, 942_425, 17_852_285).unwrap(),
        1_181_205_290
    );
    assert!(logical_allowance(3_993_302_162, 942_424, 17_852_285).is_err());
    assert!(logical_allowance(3_993_302_162, 942_425, 17_852_284).is_err());
    assert!(logical_allowance(3_993_302_161, 942_425, 17_852_285).is_err());
    assert!(
        logical_allowance(
            COMPACT_LOGICAL_BASE + 1_200_000_000,
            942_425,
            1_200_000_000 - 942_425
        )
        .is_err()
    );
    assert!(
        logical_allowance(
            COMPACT_LOGICAL_BASE + 1_200_000_000 - CONFIG_PREFIX + 1,
            942_425,
            1_200_000_000 - CONFIG_PREFIX + 1 - 942_425
        )
        .is_err()
    );
    assert_eq!(
        logical_allowance(
            COMPACT_LOGICAL_BASE + 1_200_000_000 - CONFIG_PREFIX,
            942_425,
            1_200_000_000 - CONFIG_PREFIX - 942_425
        )
        .unwrap(),
        CONFIG_PREFIX
    );
    assert!(meta.bytes + exact_fit.bytes <= 12_000_000);
    eprintln!(
        "QUALIFICATION_METADATA_DEBIT logical={} metadata_bytes={} metadata_events={} scalar_rows=26 cached_headers=22 native=0 dyadic=0 numerical_read=0 numerical_hash=0",
        h.units,
        meta.bytes + exact_fit.bytes,
        meta.events + exact_fit.events
    );
    drop(proof);
    drop(h);
    // These are the two affected controls. Reader/final-hash controls stay
    // unchanged and are not replayed by this entry.
    synthetic_exact_framing_and_selection_once();
    synthetic_commit_failure_fields_once();
}

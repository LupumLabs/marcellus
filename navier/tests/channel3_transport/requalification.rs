use super::*;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Read,
    process::Stdio,
};

const ORIGINAL: &str = "/private/tmp/navier-channel3-qualification-bdiKIPxg";
const INVENTORY_SHA: &str = "8bf6b5ee0238ced9bf55c7dca5accaf26f1687fd2fc6a9cd7b45d52f0e2c28a3";
const RECEIPTS_SHA: &str = "725b0392c31b1e4632b99aa314518d98ae7b83c9e8ca257c602f76cc4ac3bb6a";
const PRIOR_NATIVE: u64 = 56_837_327_252;
const PRIOR_LOGICAL: u64 = 1_947_994_494;
const PRIOR_HASH: u64 = 2_489_585_964;
const LOGICAL_ENVELOPE: u64 = 5_000_000_000;
const DYADIC_ENVELOPE: u64 = 20_000_000_000;
const ARTIFACT_ENVELOPE: u64 = 350_000_000;
const RETAINED_BYTES: u64 = 1_799_903_422;
const APPROVAL: &str = "one-pinned-retained-corpus-then-three-complete-histories";

fn refusal(message: &str) -> io::Error {
    io::Error::other(message)
}
pub(super) fn digest(bytes: &[u8]) -> io::Result<String> {
    let mut child = Command::new("shasum")
        .args(["-a", "256"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let wrote = child.stdin.take().unwrap().write_all(bytes);
    if let Err(error) = wrote {
        let _ = child.kill();
        let _ = child.wait();
        return Err(error);
    }
    let out = child.wait_with_output()?;
    if !out.status.success() {
        return Err(refusal("stream digest refused"));
    }
    let value = String::from_utf8(out.stdout).map_err(io::Error::other)?;
    let value = value
        .split_whitespace()
        .next()
        .ok_or_else(|| refusal("empty stream digest"))?;
    if value.len() != 64
        || !value
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err(refusal("stream digest syntax"));
    }
    Ok(value.to_owned())
}
fn bounded_reader(reader: &mut impl Read, declared: u64, limit: u64) -> io::Result<Vec<u8>> {
    if declared > limit {
        return Err(refusal("metadata byte admission"));
    }
    let size = usize::try_from(declared).map_err(io::Error::other)?;
    let capacity = size
        .checked_add(1)
        .ok_or_else(|| refusal("metadata capacity overflow"))?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(capacity)
        .map_err(io::Error::other)?;
    bytes.resize(capacity, 0);
    reader.read_exact(&mut bytes[..size])?;
    if reader.read(&mut bytes[size..])? != 0 {
        return Err(refusal("metadata grew during read"));
    }
    bytes.truncate(size);
    Ok(bytes)
}
pub(super) fn bounded_bytes(path: &Path, limit: u64) -> io::Result<Vec<u8>> {
    let size = fs::metadata(path)?.len();
    bounded_reader(&mut File::open(path)?, size, limit)
}
fn pinned_text(path: &Path, limit: u64, expected: &str) -> io::Result<String> {
    let bytes = bounded_bytes(path, limit)?;
    if digest(&bytes)? != expected {
        return Err(refusal("pinned metadata digest mismatch"));
    }
    String::from_utf8(bytes).map_err(io::Error::other)
}

type Record = BTreeMap<String, Vec<f64>>;
pub(super) fn parse_record(bytes: &[u8], h: &mut Harness) -> io::Result<Record> {
    fn number(bytes: &[u8], at: &mut usize) -> io::Result<usize> {
        let end = at
            .checked_add(8)
            .ok_or_else(|| refusal("record offset overflow"))?;
        let word = bytes
            .get(*at..end)
            .ok_or_else(|| refusal("truncated record integer"))?;
        *at = end;
        usize::try_from(u64::from_le_bytes(word.try_into().unwrap())).map_err(io::Error::other)
    }
    let mut at = 0;
    let mut fields = BTreeMap::new();
    while at < bytes.len() {
        let len = number(bytes, &mut at)?;
        if len == 0 || len > 64 || fields.len() >= 32 {
            return Err(refusal("record header admission"));
        }
        let end = at
            .checked_add(len)
            .ok_or_else(|| refusal("record name overflow"))?;
        let name = std::str::from_utf8(
            bytes
                .get(at..end)
                .ok_or_else(|| refusal("truncated record name"))?,
        )
        .map_err(io::Error::other)?
        .to_owned();
        at = end;
        let n = number(bytes, &mut at)?;
        let end = at
            .checked_add(
                n.checked_mul(8)
                    .ok_or_else(|| refusal("record length overflow"))?,
            )
            .ok_or_else(|| refusal("record extent overflow"))?;
        let data = bytes
            .get(at..end)
            .ok_or_else(|| refusal("truncated numerical record"))?;
        if fields.contains_key(&name) {
            return Err(refusal("duplicate record field"));
        }
        let mut values = h.zeros(n);
        for (out, word) in values.iter_mut().zip(data.as_chunks::<8>().0) {
            h.rows(1);
            *out = f64::from_bits(u64::from_le_bytes(*word));
            if !out.is_finite() {
                return Err(refusal("nonfinite stored field"));
            }
        }
        fields.insert(name, values);
        at = end;
    }
    Ok(fields)
}
fn schema(fields: &Record, expected: &[(&str, usize)]) -> io::Result<()> {
    if fields.len() != expected.len()
        || expected
            .iter()
            .any(|(name, n)| fields.get(*name).is_none_or(|v| v.len() != *n))
    {
        return Err(refusal("record schema mismatch"));
    }
    Ok(())
}
fn same_words(a: &[f64], b: &[f64], h: &mut Harness) -> io::Result<()> {
    if a.len() != b.len() {
        return Err(refusal("word comparison length"));
    }
    for (a, b) in a.iter().zip(b) {
        h.rows(1);
        if a.to_bits() != b.to_bits() {
            return Err(refusal("original field word mismatch"));
        }
    }
    Ok(())
}

struct Pinned {
    entries: BTreeMap<PathBuf, String>,
    seen: BTreeSet<PathBuf>,
    body_bytes: u64,
}
impl Pinned {
    fn parse(text: &str, expected: &BTreeSet<PathBuf>) -> io::Result<Self> {
        if text.len() > 2 * 1024 * 1024 {
            return Err(refusal("digest inventory admission"));
        }
        let mut entries = BTreeMap::new();
        for line in text.lines() {
            let (hash, path) = line
                .split_once("  ")
                .ok_or_else(|| refusal("digest inventory syntax"))?;
            if hash.len() != 64
                || !hash
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            {
                return Err(refusal("digest inventory hash"));
            }
            let path = PathBuf::from(path);
            if !path.is_absolute()
                || !expected.contains(&path)
                || entries.insert(path, hash.to_owned()).is_some()
            {
                return Err(refusal("unexpected or duplicate digest path"));
            }
        }
        if entries.len() != expected.len() {
            return Err(refusal("incomplete digest inventory"));
        }
        Ok(Self {
            entries,
            seen: BTreeSet::new(),
            body_bytes: 0,
        })
    }
    fn read(
        &mut self,
        path: &Path,
        cap: u64,
        io_budget: &resources::NumericalIo,
        h: &mut Harness,
    ) -> io::Result<Record> {
        let hash = self
            .entries
            .get(path)
            .ok_or_else(|| refusal("unlisted numerical path"))?;
        if self.seen.contains(path) {
            return Err(refusal("second numerical input pass"));
        }
        let size = fs::metadata(path)?.len();
        if size > cap
            || self
                .body_bytes
                .checked_add(size)
                .is_none_or(|n| n > RETAINED_BYTES)
        {
            return Err(refusal("retained read admission"));
        }
        self.seen.insert(path.to_owned());
        self.body_bytes += size;
        // A possible growth sentinel is conservatively charged before the one read.
        io_budget.payload(size + 1, "pinned record plus growth sentinel")?;
        let mut data = Vec::new();
        data.try_reserve_exact(usize::try_from(size + 1).map_err(io::Error::other)?)
            .map_err(io::Error::other)?;
        File::open(path)?.take(size + 1).read_to_end(&mut data)?;
        if data.len() as u64 != size {
            return Err(refusal("record changed size during read"));
        }
        if digest(&data)? != *hash {
            return Err(refusal("pinned numerical digest mismatch"));
        }
        parse_record(&data, h)
    }
    fn complete(&self) -> io::Result<()> {
        if self.seen.len() != self.entries.len() || self.body_bytes != RETAINED_BYTES {
            return Err(refusal("retained inventory not exhausted"));
        }
        Ok(())
    }
}

#[derive(Debug)]
enum Tree {
    Number(f64),
    Array(Vec<Tree>),
    Fields(String, BTreeMap<String, Tree>),
}
struct DebugReader<'a> {
    text: &'a str,
    at: usize,
    nodes: usize,
}
impl<'a> DebugReader<'a> {
    fn whitespace(&mut self) {
        while self
            .text
            .as_bytes()
            .get(self.at)
            .is_some_and(u8::is_ascii_whitespace)
        {
            self.at += 1;
        }
    }
    fn token(&mut self) -> io::Result<String> {
        self.whitespace();
        let start = self.at;
        while self
            .text
            .as_bytes()
            .get(self.at)
            .is_some_and(|c| c.is_ascii_alphanumeric() || b"_.+-".contains(c))
        {
            self.at += 1;
        }
        if self.at == start {
            return Err(refusal("empty debug token"));
        }
        Ok(self.text[start..self.at].to_owned())
    }
    fn eat(&mut self, c: u8) -> io::Result<()> {
        self.whitespace();
        if self.text.as_bytes().get(self.at) != Some(&c) {
            return Err(refusal("debug delimiter"));
        }
        self.at += 1;
        Ok(())
    }
    fn value(&mut self, depth: usize, h: &mut Harness) -> io::Result<Tree> {
        self.whitespace();
        self.nodes += 1;
        h.rows(1);
        if depth > 12 || self.nodes > 8192 {
            return Err(refusal("debug tree admission"));
        }
        if matches!(self.text.as_bytes().get(self.at), Some(b'[' | b'(')) {
            let close = if self.text.as_bytes()[self.at] == b'[' {
                b']'
            } else {
                b')'
            };
            self.at += 1;
            let mut a = Vec::new();
            loop {
                self.whitespace();
                if self.text.as_bytes().get(self.at) == Some(&close) {
                    self.at += 1;
                    return Ok(Tree::Array(a));
                }
                a.push(self.value(depth + 1, h)?);
                self.whitespace();
                if self.text.as_bytes().get(self.at) == Some(&b',') {
                    self.at += 1;
                } else {
                    self.eat(close)?;
                    return Ok(Tree::Array(a));
                }
            }
        }
        let token = self.token()?;
        if let Ok(x) = token.parse::<f64>() {
            if !x.is_finite() {
                return Err(refusal("nonfinite receipt number"));
            }
            return Ok(Tree::Number(x));
        }
        self.eat(b'{')?;
        let mut fields = BTreeMap::new();
        loop {
            self.whitespace();
            if self.text.as_bytes().get(self.at) == Some(&b'}') {
                self.at += 1;
                return Ok(Tree::Fields(token, fields));
            }
            let name = self.token()?;
            self.eat(b':')?;
            let value = self.value(depth + 1, h)?;
            if fields.insert(name, value).is_some() {
                return Err(refusal("duplicate receipt field"));
            }
            self.whitespace();
            if self.text.as_bytes().get(self.at) == Some(&b',') {
                self.at += 1;
            } else {
                self.eat(b'}')?;
                return Ok(Tree::Fields(token, fields));
            }
        }
    }
}
fn debug_value(text: &str, h: &mut Harness) -> io::Result<Tree> {
    let mut p = DebugReader {
        text,
        at: 0,
        nodes: 0,
    };
    let v = p.value(0, h)?;
    p.whitespace();
    if p.at != text.len() {
        return Err(refusal("trailing receipt value"));
    }
    Ok(v)
}
fn field_value(line: &str, key: &str, h: &mut Harness) -> io::Result<Tree> {
    let marker = format!(" {key}=");
    let text = if let Some(text) = line.strip_prefix(&format!("{key}=")) {
        text
    } else {
        let at = line
            .find(&marker)
            .ok_or_else(|| refusal("missing receipt value"))?;
        if line[at + marker.len()..].contains(&marker) {
            return Err(refusal("duplicate receipt value"));
        }
        &line[at + marker.len()..]
    };
    DebugReader {
        text,
        at: 0,
        nodes: 0,
    }
    .value(0, h)
}
fn compare_tree(a: &Tree, b: &Tree, h: &mut Harness) -> io::Result<()> {
    h.rows(1);
    match (a, b) {
        (Tree::Number(a), Tree::Number(b)) => {
            if (a - b).abs() > 1e-11 * (1.0 + b.abs()) {
                return Err(refusal("signed work/receipt mismatch"));
            }
        }
        (Tree::Array(a), Tree::Array(b)) if a.len() == b.len() => {
            for (a, b) in a.iter().zip(b) {
                compare_tree(a, b, h)?;
            }
        }
        (Tree::Fields(a, x), Tree::Fields(b, y)) if a == b && x.len() == y.len() => {
            for ((ka, a), (kb, b)) in x.iter().zip(y) {
                if ka != kb {
                    return Err(refusal("receipt field identity"));
                }
                compare_tree(a, b, h)?;
            }
        }
        _ => return Err(refusal("receipt structure mismatch")),
    }
    Ok(())
}
fn scalar(line: &str, key: &str) -> io::Result<f64> {
    let marker = format!("{key}=");
    let start = line
        .find(&marker)
        .ok_or_else(|| refusal("missing scalar"))?
        + marker.len();
    let token = line[start..]
        .split_whitespace()
        .next()
        .ok_or_else(|| refusal("empty scalar"))?;
    let x = token.parse::<f64>().map_err(io::Error::other)?;
    if !x.is_finite() {
        return Err(refusal("nonfinite scalar"));
    }
    Ok(x)
}
fn integer(line: &str, key: &str) -> io::Result<u64> {
    let marker = format!("{key}=");
    let start = line
        .find(&marker)
        .ok_or_else(|| refusal("missing integer"))?
        + marker.len();
    line[start..]
        .split_whitespace()
        .next()
        .ok_or_else(|| refusal("empty integer"))?
        .parse()
        .map_err(io::Error::other)
}

fn completed_identity(cases: &[Case]) -> io::Result<()> {
    let expected = schedule()
        .iter()
        .map(|c| c.label())
        .collect::<BTreeSet<_>>();
    let actual = cases.iter().map(|c| c.label()).collect::<BTreeSet<_>>();
    if cases.len() != 29
        || actual.len() != 29
        || actual != expected
        || cases
            .iter()
            .any(|c| c.steps != c.timestep_steps || c.dt() * c.steps as f64 != HORIZON)
    {
        return Err(refusal("incomplete or duplicate history identities"));
    }
    Ok(())
}
fn expected_paths() -> BTreeSet<PathBuf> {
    let mut paths = BTreeSet::new();
    let cases = schedule();
    for (group, cases) in [
        ("campaign-histories", cases[..26].to_vec()),
        ("campaign-probes", probes()),
    ] {
        for c in cases {
            let root = Path::new(ORIGINAL).join(group).join(c.label());
            paths.insert(root.join("initial.bin"));
            for k in 0..c.steps {
                paths.insert(root.join(format!("input-{k:04}.bin")));
                paths.insert(root.join(format!("stage-{k:04}.bin")));
            }
        }
    }
    let root = Path::new(ORIGINAL)
        .join("campaign-histories")
        .join(cases[26].label());
    for name in ["initial.bin", "input-0000.bin", "stage-0000.bin"] {
        paths.insert(root.join(name));
    }
    for ny in [1, 2, 3, 5] {
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            let root = Path::new(ORIGINAL)
                .join("release-fields")
                .join(format!("ny{ny}-{method:?}"));
            paths.insert(root.join("input.bin"));
            for i in 0..stages(method) {
                for prefix in ["native", "oracle", "observer"] {
                    paths.insert(root.join(format!("{prefix}-{i}.bin")));
                }
            }
        }
    }
    paths
}

struct Metadata {
    entries: BTreeMap<PathBuf, String>,
    seen: BTreeSet<PathBuf>,
    bytes: u64,
    inventory: String,
}
impl Metadata {
    fn load(path: &Path) -> io::Result<Self> {
        let text = pinned_text(path, 2 * 1024 * 1024, RECEIPTS_SHA)?;
        let mut entries = BTreeMap::new();
        for line in text.lines() {
            let (hash, path) = line
                .split_once("  ")
                .ok_or_else(|| refusal("receipt inventory syntax"))?;
            let path = PathBuf::from(path);
            if !path.starts_with(ORIGINAL)
                || hash.len() != 64
                || entries.insert(path, hash.to_owned()).is_some()
            {
                return Err(refusal("receipt inventory entry"));
            }
        }
        if entries.len() != 47 {
            return Err(refusal("receipt inventory count"));
        }
        Ok(Self {
            entries,
            seen: BTreeSet::new(),
            bytes: 0,
            inventory: text,
        })
    }
    fn read(&mut self, path: &Path) -> io::Result<String> {
        let hash = self
            .entries
            .get(path)
            .ok_or_else(|| refusal("unlisted receipt path"))?;
        if !self.seen.insert(path.to_owned()) {
            return Err(refusal("second receipt pass"));
        }
        let n = fs::metadata(path)?.len();
        self.bytes = self
            .bytes
            .checked_add(n)
            .ok_or_else(|| refusal("receipt byte overflow"))?;
        if n > 4 * 1024 * 1024 || self.bytes > 16 * 1024 * 1024 {
            return Err(refusal("receipt byte admission"));
        }
        let bytes = bounded_reader(&mut File::open(path)?, n, 4 * 1024 * 1024)?;
        if digest(&bytes)? != *hash {
            return Err(refusal("receipt digest mismatch"));
        }
        String::from_utf8(bytes).map_err(io::Error::other)
    }
}
struct OriginalCredits {
    accepted: BTreeMap<String, (u64, u64)>,
}
impl OriginalCredits {
    fn load(metadata: &mut Metadata, h: &mut Harness) -> io::Result<Self> {
        let mut accepted = BTreeMap::new();
        for group in ["campaign-histories", "campaign-probes"] {
            let text = metadata.read(
                &Path::new(ORIGINAL)
                    .join(group)
                    .join("production-ledger.txt"),
            )?;
            for line in text.lines().filter(|l| l.starts_with("RECONCILE ")) {
                h.rows(1);
                if !line.ends_with("status=accepted") {
                    return Err(refusal("unexpected retained refusal"));
                }
                let label = line
                    .split_whitespace()
                    .nth(1)
                    .ok_or_else(|| refusal("missing retained credit label"))?;
                let value = (integer(line, "bound")?, integer(line, "actual")?);
                if value.1 > value.0 || accepted.insert(format!("{group}/{label}"), value).is_some()
                {
                    return Err(refusal("retained credit identity"));
                }
            }
        }
        if accepted.len() != 897 {
            return Err(refusal("retained accepted credit count"));
        }
        Ok(Self { accepted })
    }
    fn step(
        &self,
        group: &str,
        c: Case,
        step: usize,
        operations: u64,
        fragment: bool,
    ) -> io::Result<u64> {
        let key = format!("{group}/{}:{step}", c.label());
        if fragment {
            if self.accepted.contains_key(&key) {
                return Err(refusal("fragment marked accepted"));
            }
            return Ok(0);
        }
        let &(bound, actual) = self
            .accepted
            .get(&key)
            .ok_or_else(|| refusal("missing retained accepted debit"))?;
        let expected = if c.linear {
            resources::linear([c.n; 3], 2)
        } else {
            resources::historical_nonlinear([c.n; 3], stages(c.method) as u64, 12)
        };
        if bound != expected || actual != operations {
            return Err(refusal("retained operations/debit mismatch"));
        }
        Ok(actual)
    }
}
struct CaseLines<'a> {
    before: Vec<&'a str>,
    after: Vec<&'a str>,
    endpoint: Option<&'a str>,
}
impl<'a> CaseLines<'a> {
    fn parse(text: &'a str, steps: usize, fragment: bool, h: &mut Harness) -> io::Result<Self> {
        if steps == 0 || steps > 128 {
            return Err(refusal("case step admission"));
        }
        let mut before = vec![None; steps];
        let mut after = vec![None; steps];
        let mut endpoint = None;
        for line in text.lines() {
            h.rows(1);
            let target = if let Some(rest) = line.strip_prefix("PREOBSERVER step=") {
                Some((&mut before, rest))
            } else {
                line.strip_prefix("step=").map(|rest| (&mut after, rest))
            };
            if let Some((target, rest)) = target {
                let i = rest
                    .split_whitespace()
                    .next()
                    .ok_or_else(|| refusal("missing case step"))?
                    .parse::<usize>()
                    .map_err(io::Error::other)?;
                if i >= steps || target[i].replace(line).is_some() {
                    return Err(refusal("unexpected or duplicate case step"));
                }
            }
            if line.starts_with("endpoint ") && endpoint.replace(line).is_some() {
                return Err(refusal("duplicate endpoint receipt"));
            }
        }
        if before.iter().any(Option::is_none)
            || (!fragment && (after.iter().any(Option::is_none) || endpoint.is_none()))
            || (fragment && (after.iter().any(Option::is_some) || endpoint.is_some()))
        {
            return Err(refusal("incomplete or promoted case receipt"));
        }
        Ok(Self {
            before: before.into_iter().map(Option::unwrap).collect(),
            after: after.into_iter().flatten().collect(),
            endpoint,
        })
    }
}
fn exact_continuity(g: Grid, u: &[f64], h: &mut Harness) -> exact::Maximum {
    let mut max = exact::Maximum::new(h.exact.word(1.0));
    for z in 0..g.shape[2] {
        for y in 0..g.shape[1] {
            for x in 0..g.shape[0] {
                h.rows(1);
                let q = [x, y, z];
                max.update(g.exact_divergence(u, q, &h.exact), g.cell(q));
            }
        }
    }
    max
}
fn replay_slots(c: Case, retained: usize) -> usize {
    let n = c.n.pow(3);
    let m = c.n * c.n * (3 * c.n - 1);
    let s = stages(c.method);
    (8 + (11 + 2 * usize::from(c.linear)) * s) * m
        + (3 + 4 * s) * n
        + (2 + 5 * s) * m
        + (2 + 4 * s) * n
        + (7 * m + n)
        + (2 * m + n)
        + m
        + retained
        + 24_576
}
fn iteration_controls(
    line: &str,
    spec: (ChannelMethod3, f64, f64, bool),
    g: Grid,
    source: &[f64],
    pairs: &[(&[f64], &[f64])],
    h: &mut Harness,
) -> io::Result<()> {
    let (method, dt, limit, linear) = spec;
    if linear {
        if g.cfl(source, dt, h) > 0.25 || pairs.iter().any(|(u, _)| g.cfl(u, dt, h) > 0.25) {
            return Err(refusal("retained Stokes CFL"));
        }
        return Ok(());
    }
    let source_cfl = scalar(line, "source_cfl")?;
    if source_cfl < 0.0 || source_cfl > 0.25 {
        return Err(refusal("retained source CFL"));
    }
    close(g.cfl(source, dt, h), source_cfl, 1e-12);
    let initial = scalar(line, "initial_residual")?;
    if initial < 0.0 {
        return Err(refusal("negative initial residual"));
    }
    let Tree::Array(iterations) = field_value(line, "iterations", h)? else {
        return Err(refusal("retained iteration shape"));
    };
    if iterations.is_empty() || iterations.len() > 12 {
        return Err(refusal("retained iteration count"));
    }
    let mut previous = initial;
    for (i, iteration) in iterations.iter().enumerate() {
        let Tree::Fields(name, fields) = iteration else {
            return Err(refusal("retained iteration record"));
        };
        if name != "ChannelTransportIteration3" || fields.len() != 4 {
            return Err(refusal("retained iteration fields"));
        }
        let Some(Tree::Number(number)) = fields.get("iteration") else {
            return Err(refusal("iteration index"));
        };
        if *number != (i + 1) as f64 {
            return Err(refusal("iteration order"));
        }
        let Some(Tree::Number(operations)) = fields.get("operations") else {
            return Err(refusal("iteration operations"));
        };
        if *operations < 0.0
            || operations.fract() != 0.0
            || *operations > integer(line, "operations")? as f64
        {
            return Err(refusal("iteration operation bound"));
        }
        let Some(Tree::Array(residual)) = fields.get("residual") else {
            return Err(refusal("iteration residual"));
        };
        let Some(Tree::Array(cfl)) = fields.get("outgoing_cfl") else {
            return Err(refusal("iteration CFL"));
        };
        if residual.len() != 2 || cfl.len() != 2 {
            return Err(refusal("iteration stage count"));
        }
        let mut maximum = 0.0_f64;
        for j in 0..stages(method) {
            let (Tree::Number(r), Tree::Number(theta)) = (&residual[j], &cfl[j]) else {
                return Err(refusal("iteration scalar"));
            };
            if *r < 0.0 || *theta < 0.0 || *theta > 0.25 {
                return Err(refusal("iteration diagnostic bound"));
            }
            maximum = maximum.max(*r);
            if i + 1 == iterations.len() {
                close(g.cfl(pairs[j].0, dt, h), *theta, 1e-12);
            }
        }
        if maximum > limit && maximum > 0.5 * previous {
            return Err(refusal("retained contraction control"));
        }
        previous = maximum;
    }
    if previous > limit {
        return Err(refusal("retained native final momentum"));
    }
    Ok(())
}
fn same_structure(a: &Tree, b: &Tree, h: &mut Harness) -> io::Result<()> {
    h.rows(1);
    match (a, b) {
        (Tree::Number(_), Tree::Number(_)) => {}
        (Tree::Array(a), Tree::Array(b)) if a.len() == b.len() => {
            for (a, b) in a.iter().zip(b) {
                same_structure(a, b, h)?;
            }
        }
        (Tree::Fields(a, x), Tree::Fields(b, y)) if a == b && x.len() == y.len() => {
            for ((ka, a), (kb, b)) in x.iter().zip(y) {
                if ka != kb {
                    return Err(refusal("diagnostic work field identity"));
                }
                same_structure(a, b, h)?;
            }
        }
        _ => return Err(refusal("diagnostic work schema")),
    }
    Ok(())
}
struct NativeStageReading<'a> {
    momentum: f64,
    divergence: f64,
    work: &'a Tree,
    velocity_imaginary: f64,
    pressure_imaginary: f64,
    gauge: f64,
    reconstruction: f64,
    derivative_rounding: f64,
    inheritance: f64,
    residual_rounding: f64,
}
fn recorded_stage_controls(line: &str, c: Case, h: &mut Harness) -> io::Result<()> {
    let Tree::Array(stages) =
        field_value(line, if c.linear { "linear_stages" } else { "stages" }, h)?
    else {
        return Err(refusal("recorded native stages"));
    };
    if stages.len() != super::stages(c.method) {
        return Err(refusal("recorded native stage count"));
    }
    let expected_work = if c.linear {
        debug_value(&format!("{:?}", ChannelStageWork3::default()), h)?
    } else {
        debug_value(&format!("{:?}", ChannelTransportStageWork3::default()), h)?
    };
    for stage in stages {
        let Tree::Array(values) = stage else {
            return Err(refusal("recorded diagnostic tuple"));
        };
        let reading = match (values.as_slice(), c.linear) {
            (
                [
                    Tree::Number(momentum),
                    Tree::Number(divergence),
                    work,
                    Tree::Number(velocity_imaginary),
                    Tree::Number(pressure_imaginary),
                    Tree::Number(gauge),
                    Tree::Number(reconstruction),
                    Tree::Number(derivative_rounding),
                ],
                true,
            ) => NativeStageReading {
                momentum: *momentum,
                divergence: *divergence,
                work,
                velocity_imaginary: *velocity_imaginary,
                pressure_imaginary: *pressure_imaginary,
                gauge: *gauge,
                reconstruction: *reconstruction,
                derivative_rounding: *derivative_rounding,
                inheritance: 0.0,
                residual_rounding: 0.0,
            },
            (
                [
                    Tree::Number(momentum),
                    Tree::Number(divergence),
                    work,
                    Tree::Number(inheritance),
                    Tree::Number(residual_rounding),
                    Tree::Number(velocity_imaginary),
                    Tree::Number(pressure_imaginary),
                    Tree::Number(gauge),
                    Tree::Number(reconstruction),
                    Tree::Number(derivative_rounding),
                ],
                false,
            ) => NativeStageReading {
                momentum: *momentum,
                divergence: *divergence,
                work,
                velocity_imaginary: *velocity_imaginary,
                pressure_imaginary: *pressure_imaginary,
                gauge: *gauge,
                reconstruction: *reconstruction,
                derivative_rounding: *derivative_rounding,
                inheritance: *inheritance,
                residual_rounding: *residual_rounding,
            },
            _ => return Err(refusal("recorded diagnostic field type/length")),
        };
        same_structure(reading.work, &expected_work, h)?;
        for (name, value, limit) in [
            ("momentum", reading.momentum, c.momentum()),
            ("divergence", reading.divergence, 1e-9),
            ("velocity imaginary", reading.velocity_imaginary, 1e-9),
            ("pressure imaginary", reading.pressure_imaginary, 1e-8),
            ("gauge", reading.gauge, 0.0),
            ("reconstruction", reading.reconstruction, 1e-10),
            ("derivative rounding", reading.derivative_rounding, 1e-9),
            ("inheritance", reading.inheritance, 1e-11),
            ("residual rounding", reading.residual_rounding, 1e-9),
        ] {
            if value < 0.0 || value > limit {
                return Err(io::Error::other(format!("recorded native {name} limit")));
            }
        }
    }
    Ok(())
}

struct Restored {
    case: Case,
    observed_steps: usize,
    u: Vec<f64>,
    p: Vec<f64>,
    energy: f64,
    initial_energy: f64,
    viscous: f64,
    temporal: f64,
    credits: u64,
    uerror: f64,
    perror: f64,
    shear: [f64; 2],
}
impl Restored {
    fn complete(self) -> io::Result<ResultField> {
        if self.observed_steps != self.case.steps
            || self.case.steps != self.case.timestep_steps
            || self.case.dt() * self.observed_steps as f64 != HORIZON
        {
            return Err(refusal("partial history cannot become endpoint"));
        }
        Ok(ResultField {
            case: self.case,
            u: self.u,
            p: self.p,
            uerror: self.uerror,
            perror: self.perror,
            shear: self.shear,
            credits: self.credits,
            energy: self.energy,
            initial_energy: self.initial_energy,
            viscous: self.viscous,
            temporal: self.temporal,
        })
    }
}

struct Replay<'a> {
    pinned: &'a mut Pinned,
    metadata: &'a mut Metadata,
    credits: &'a OriginalCredits,
    io_budget: &'a resources::NumericalIo,
    h: &'a mut Harness,
    summary: &'a mut LimitedWriter,
}
fn replay_case(
    c: Case,
    steps: usize,
    group: &str,
    fragment: bool,
    replay: &mut Replay<'_>,
) -> io::Result<Restored> {
    let Replay {
        pinned,
        metadata,
        credits,
        io_budget,
        h,
        summary,
    } = replay;
    let op = operator(
        [c.n; 3],
        [2.0 * std::f64::consts::PI, 1.0, 2.0 * std::f64::consts::PI],
        0.15,
    );
    let g = Grid::new(&op);
    let s = stages(c.method);
    let root = Path::new(ORIGINAL).join(group).join(c.label());
    let log = metadata.read(&root.join("history.txt"))?;
    let lines = CaseLines::parse(&log, steps, fragment, h)?;
    let fields = Fields::new(g, c.kind == Kind::Autonomous, h);
    let initial = pinned.read(
        &root.join("initial.bin"),
        8 * (g.m + g.n) as u64 + 4096,
        io_budget,
        h,
    )?;
    schema(&initial, &[("u0", g.m), ("p0", g.n)])?;
    let expected = if c.kind == Kind::Autonomous {
        fields.autonomous(h)
    } else {
        fields.velocity(0.0, c.kind == Kind::Temporal, h)
    };
    same_words(&initial["u0"], &expected, h)?;
    let expected_p = if c.kind == Kind::Autonomous {
        h.zeros(g.n)
    } else {
        fields.pressure(0.0, h)
    };
    same_words(&initial["p0"], &expected_p, h)?;
    let initial_energy = 0.5 * g.volume * initial["u0"].iter().map(|v| v * v).sum::<f64>();
    let mut previous_u = h.copy(&initial["u0"]);
    let mut previous_p = h.copy(&initial["p0"]);
    drop(initial);
    let (mut energy, mut viscous, mut temporal, mut actual_credits) =
        (initial_energy, 0.0, 0.0, 0_u64);
    for step in 0..steps {
        let input = pinned.read(
            &root.join(format!("input-{step:04}.bin")),
            8 * ((1 + s) * g.m + g.n) as u64 + 4096,
            io_budget,
            h,
        )?;
        let mut expected = vec![
            ("times", 4),
            ("source_u", g.m),
            ("source_p", g.n),
            ("force0", g.m),
        ];
        if s == 2 {
            expected.push(("force1", g.m));
        }
        schema(&input, &expected)?;
        same_words(&input["source_u"], &previous_u, h)?;
        same_words(&input["source_p"], &previous_p, h)?;
        let times = &input["times"];
        if times[0] != (step as f64) * c.dt() || times[3].to_bits() != c.dt().to_bits() {
            return Err(refusal("retained source clock"));
        }
        let endpoint = times[if s == 1 { 1 } else { 2 }];
        if endpoint != (step + 1) as f64 * c.dt() {
            return Err(refusal("retained endpoint clock"));
        }
        if s == 2 && (times[1] - (times[0] + c.dt() / 3.0)).abs() > 1e-14 {
            return Err(refusal("retained first-stage clock"));
        }
        let stage = pinned.read(
            &root.join(format!("stage-{step:04}.bin")),
            8 * s as u64 * (2 * g.m + 2 * g.n) as u64 + 4096,
            io_budget,
            h,
        )?;
        let names = (0..s)
            .flat_map(|i| {
                [
                    format!("stage{i}_u"),
                    format!("stage{i}_p"),
                    if c.linear {
                        format!("stage{i}_original_nonlinear_r")
                    } else {
                        format!("stage{i}_r")
                    },
                    format!("stage{i}_d"),
                ]
            })
            .collect::<Vec<_>>();
        let expected = names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                (
                    name.as_str(),
                    if i % 4 == 1 || i % 4 == 3 { g.n } else { g.m },
                )
            })
            .collect::<Vec<_>>();
        schema(&stage, &expected)?;
        let pairs = (0..s)
            .map(|i| {
                (
                    &stage[&format!("stage{i}_u")][..],
                    &stage[&format!("stage{i}_p")][..],
                )
            })
            .collect::<Vec<_>>();
        let forces = (0..s)
            .map(|i| &input[&format!("force{i}")][..])
            .collect::<Vec<_>>();
        for i in 0..s {
            if pairs[i].1[0] != 0.0 {
                return Err(refusal("retained stage gauge"));
            }
            let expected = forcing(&fields, c, times[i + 1], h);
            same_words(forces[i], &expected, h)?;
        }
        let source_div = exact_continuity(g, &input["source_u"], h);
        if !source_div.within(1e-9) {
            return Err(refusal("exact retained source continuity"));
        }
        let own = if c.linear {
            observer::assess_stokes(g, c.method, &input["source_u"], &pairs, &forces, c.dt(), h)
        } else {
            observer::assess(g, c.method, &input["source_u"], &pairs, &forces, c.dt(), h)
        };
        let receipt = lines.before[step];
        if !fragment {
            recorded_stage_controls(lines.after[step], c, h)?;
        }
        iteration_controls(
            receipt,
            (c.method, c.dt(), c.momentum(), c.linear),
            g,
            &input["source_u"],
            &pairs,
            h,
        )?;
        let work = if c.linear {
            debug_value(&format!("{:?}", own.linear_work.unwrap()), h)?
        } else {
            debug_value(&format!("{:?}", own.work), h)?
        };
        compare_tree(
            &work,
            &field_value(receipt, if c.linear { "linear_work" } else { "work" }, h)?,
            h,
        )?;
        let Tree::Array(native_stages) = field_value(receipt, "stage_work", h)? else {
            return Err(refusal("retained stage work list"));
        };
        if native_stages.len() != s {
            return Err(refusal("retained stage work count"));
        }
        for i in 0..s {
            let stage_own = &own.stages[i];
            let accepted = if c.linear {
                &stage_own.linear.as_ref().unwrap().exact_momentum
            } else {
                &stage_own.exact_momentum
            };
            let div = exact_continuity(g, pairs[i].0, h);
            let old_r = &stage[&names[4 * i + 2]];
            let old_d = &stage[&names[4 * i + 3]];
            for (&a, &b) in stage_own.ordinary_residual.iter().zip(old_r) {
                h.rows(1);
                close(a, b, 1e-11);
            }
            for (&a, &b) in stage_own.divergence.iter().zip(old_d) {
                h.rows(1);
                close(a, b, 1e-11);
            }
            let own_work = if c.linear {
                debug_value(&format!("{:?}", stage_own.linear.as_ref().unwrap().work), h)?
            } else {
                debug_value(&format!("{:?}", stage_own.work), h)?
            };
            compare_tree(&own_work, &native_stages[i], h)?;
            writeln!(
                summary,
                "RECLASSIFY group={group} case={} step={step} stage={i} linear={} exact={} accepted={} divergence={} divergence_pass={} ordinary_max={:.17e} derivative_discrepancy={:.17e} residual_discrepancy={:.17e} work={own_work:?}",
                c.label(),
                c.linear,
                accepted.description(),
                accepted.within(c.momentum()),
                div.description(),
                div.within(1e-9),
                maximum(old_r),
                stage_own.derivative_discrepancy,
                stage_own.residual_discrepancy
            )?;
            summary.flush()?;
            if !accepted.within(c.momentum()) || !div.within(1e-9) {
                return Err(refusal("exact retained stage refused"));
            }
        }
        let operations = integer(receipt, "operations")?;
        actual_credits += credits.step(group, c, step, operations, fragment)?;
        if c.linear {
            let w = own.linear_work.unwrap();
            energy = w.energy;
            viscous += w.interior_loss + w.wall_loss;
            temporal += w.temporal_loss;
        } else {
            energy = own.work.energy;
            viscous += own.work.interior_loss + own.work.wall_loss;
            temporal += own.work.temporal_loss;
        }
        previous_u = h.copy(pairs[s - 1].0);
        previous_p = h.copy(pairs[s - 1].1);
    }
    let t = c.dt() * steps as f64;
    let (uerror, perror, shear) = if c.kind == Kind::Autonomous {
        (f64::NAN, f64::NAN, [f64::NAN; 2])
    } else {
        (
            l2(
                &previous_u,
                &fields.velocity(t, c.kind == Kind::Temporal, h),
                g.volume,
            ),
            l2(&previous_p, &fields.pressure(t, h), g.volume),
            if c.kind == Kind::Spatial {
                fields.shear_error(&previous_u, t, 0.15, h)
            } else {
                [f64::NAN; 2]
            },
        )
    };
    if !fragment {
        let endpoint = lines.endpoint.unwrap();
        if integer(endpoint, "credits")? != actual_credits {
            return Err(refusal("retained endpoint credits"));
        }
        close(energy, scalar(endpoint, "energy")?, 1e-11);
    }
    writeln!(
        summary,
        "RESTORED group={group} case={} observed_steps={steps} endpoint={t:.17e} fragment={fragment} credits={actual_credits} energy={energy:.17e} viscous={viscous:.17e} temporal={temporal:.17e} uerror={uerror:.17e} perror={perror:.17e} shear={shear:?}",
        c.label()
    )?;
    summary.flush()?;
    Ok(Restored {
        case: c,
        observed_steps: steps,
        u: previous_u,
        p: previous_p,
        energy,
        initial_energy,
        viscous,
        temporal,
        credits: actual_credits,
        uerror,
        perror,
        shear,
    })
}

fn replay_dense(replay: &mut Replay<'_>) -> io::Result<()> {
    let Replay {
        pinned,
        metadata,
        io_budget,
        h,
        summary,
        ..
    } = replay;
    for ny in [1, 2, 3, 5] {
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            let root = Path::new(ORIGINAL)
                .join("release-fields")
                .join(format!("ny{ny}-{method:?}"));
            let input = pinned.read(&root.join("input.bin"), 1_000_000, io_budget, h)?;
            let s = stages(method);
            let n = 12 * ny;
            let m = 12 * (3 * ny - 1);
            let mut expected = vec![
                ("geometry_dt_source_time", 13),
                ("source_u", m),
                ("source_p", n),
                ("force0", m),
            ];
            if s == 2 {
                expected.push(("force1", m));
            }
            schema(&input, &expected)?;
            let meta = &input["geometry_dt_source_time"];
            if meta[..6] != [3.0, ny as f64, 4.0, 1.0 / 128.0, 0.0, 0.25] {
                return Err(refusal("dense original geometry/time"));
            }
            let g = Grid {
                shape: [3, ny, 4],
                n,
                m,
                volume: meta[6],
                inv: meta[7..10].try_into().unwrap(),
                rates: meta[10..13].try_into().unwrap(),
            };
            if g.volume <= 0.0
                || g.inv.into_iter().chain(g.rates).any(|v| v <= 0.0)
                || input["source_p"][0] != 0.0
            {
                return Err(refusal("dense coefficient/gauge"));
            }
            let source_div = exact_continuity(g, &input["source_u"], h);
            if !source_div.within(1e-14) {
                return Err(refusal("dense exact source continuity"));
            }
            let mut native = Vec::new();
            let mut oracle = Vec::new();
            let mut ordinary = Vec::new();
            for i in 0..s {
                let field = pinned.read(
                    &root.join(format!("native-{i}.bin")),
                    1_000_000,
                    io_budget,
                    h,
                )?;
                schema(&field, &[("u", m), ("p", n), ("R", m), ("D", n)])?;
                native.push(field);
                let field = pinned.read(
                    &root.join(format!("oracle-{i}.bin")),
                    1_000_000,
                    io_budget,
                    h,
                )?;
                schema(&field, &[("u", m), ("p", n)])?;
                oracle.push(field);
                let field = pinned.read(
                    &root.join(format!("observer-{i}.bin")),
                    1_000_000,
                    io_budget,
                    h,
                )?;
                schema(&field, &[("R", m), ("D", n)])?;
                ordinary.push(field);
            }
            let receipt = metadata.read(&root.join("receipt.txt"))?;
            let forces = (0..s)
                .map(|i| &input[&format!("force{i}")][..])
                .collect::<Vec<_>>();
            for (kind, fields) in [("native", &native), ("oracle", &oracle)] {
                let pairs = fields
                    .iter()
                    .map(|v| (&v["u"][..], &v["p"][..]))
                    .collect::<Vec<_>>();
                let own =
                    observer::assess(g, method, &input["source_u"], &pairs, &forces, meta[3], h);
                if kind == "native" {
                    let combined = receipt.lines().collect::<Vec<_>>().join(" ");
                    iteration_controls(
                        &combined,
                        (method, meta[3], 1e-11, false),
                        g,
                        &input["source_u"],
                        &pairs,
                        h,
                    )?;
                    compare_tree(
                        &debug_value(&format!("{:?}", own.work), h)?,
                        &field_value(&combined, "work", h)?,
                        h,
                    )?;
                }
                for i in 0..s {
                    let div = exact_continuity(g, pairs[i].0, h);
                    let r = &own.stages[i].exact_momentum;
                    writeln!(
                        summary,
                        "DENSE ny={ny} method={method:?} kind={kind} stage={i} {} continuity={} accepted={}",
                        r.description(),
                        div.description(),
                        r.within(1e-11)
                            && r.readout().abs() < 1e-11
                            && div.within(2e-11)
                            && div.readout().abs() < 2e-11
                    )?;
                    summary.flush()?;
                    if pairs[i].1[0] != 0.0
                        || !r.within(1e-11)
                        || r.readout().abs() >= 1e-11
                        || !div.within(2e-11)
                        || div.readout().abs() >= 2e-11
                    {
                        return Err(refusal("dense exact original classification"));
                    }
                    if kind == "native" {
                        for k in 0..m {
                            h.rows(1);
                            close(native[i]["u"][k], oracle[i]["u"][k], 2e-11);
                            close(own.stages[i].residual[k], native[i]["R"][k], 1e-11);
                            close(
                                own.stages[i].ordinary_residual[k],
                                ordinary[i]["R"][k],
                                1e-11,
                            );
                        }
                        for k in 0..n {
                            h.rows(1);
                            close(native[i]["p"][k], oracle[i]["p"][k], 2e-10);
                            close(own.stages[i].divergence[k], native[i]["D"][k], 1e-11);
                            close(own.stages[i].divergence[k], ordinary[i]["D"][k], 1e-11);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn capture_legacy(
    root: &Path,
    fixture: crate::lifecycle::ResidualFixture<'_>,
    h: &mut Harness,
) -> io::Result<()> {
    let path = root.join(format!("{}.bin", fixture.label));
    let mut out = file(&path, 16 * 1024);
    let g = fixture.grid;
    write_vector(
        &mut out,
        "geometry_dt",
        &[
            g.shape[0] as f64,
            g.shape[1] as f64,
            g.shape[2] as f64,
            fixture.dt,
            g.volume,
            g.inv[0],
            g.inv[1],
            g.inv[2],
            g.rates[0],
            g.rates[1],
            g.rates[2],
            stages(fixture.method) as f64,
        ],
        h,
    );
    write_vector(&mut out, "source_u", fixture.source, h);
    for (i, force) in fixture.forces.iter().enumerate() {
        write_vector(&mut out, &format!("force{i}"), force, h);
    }
    for (i, (u, p)) in fixture.pairs.iter().enumerate() {
        write_vector(&mut out, &format!("stage{i}_u"), u, h);
        write_vector(&mut out, &format!("stage{i}_p"), p, h);
    }
    out.flush()?;
    if let Some(receipt) = &fixture.native_summary {
        let mut receipt_file = file(
            &root.join(format!("{}.receipt.txt", fixture.label)),
            32 * 1024,
        );
        receipt_file.write_all(receipt.as_bytes())?;
        receipt_file.flush()?;
    }
    if fixture.exact_observer {
        let source = exact_continuity(g, fixture.source, h);
        if !source.within(1e-9) {
            return Err(refusal("legacy exact source continuity"));
        }
        for (u, _) in fixture.pairs {
            if !exact_continuity(g, u, h).within(1e-9) {
                return Err(refusal("legacy exact stage continuity"));
            }
        }
    }
    Ok(())
}

struct Admission {
    inventory: PathBuf,
    receipts: PathBuf,
    dev_logical: u64,
    dev_dyadic: u64,
    dev_bytes: u64,
    dev_hash: u64,
}
impl Admission {
    fn load(root: &Path) -> io::Result<Self> {
        let path = PathBuf::from(
            std::env::var_os("NAVIER_CHANNEL3_REQUALIFICATION_SEAL")
                .ok_or_else(|| refusal("missing requalification seal"))?,
        );
        let expected = std::env::var("NAVIER_CHANNEL3_EXPECTED_REQUALIFICATION_SEAL_SHA256")
            .map_err(io::Error::other)?;
        let text = pinned_text(&path, 16 * 1024, &expected)?;
        let mut entries = BTreeMap::new();
        for line in text.lines() {
            let (key, value) = line
                .split_once('=')
                .ok_or_else(|| refusal("admission syntax"))?;
            if entries.insert(key, value).is_some() {
                return Err(refusal("duplicate admission key"));
            }
        }
        let get = |key| {
            entries
                .get(key)
                .copied()
                .ok_or_else(|| refusal("missing admission key"))
        };
        if entries.len() != 8
            || get("inventory_sha256")? != INVENTORY_SHA
            || get("receipts_sha256")? != RECEIPTS_SHA
        {
            return Err(refusal("admission schema/inventory"));
        }
        let inventory = PathBuf::from(get("inventory_path")?);
        let receipts = PathBuf::from(get("receipts_path")?);
        let dev_logical = get("development_logical")?
            .parse::<u64>()
            .map_err(io::Error::other)?;
        let dev_dyadic = get("development_dyadic")?
            .parse::<u64>()
            .map_err(io::Error::other)?;
        let dev_bytes = get("development_artifacts")?
            .parse::<u64>()
            .map_err(io::Error::other)?;
        let dev_hash = get("development_numeric_hash")?
            .parse::<u64>()
            .map_err(io::Error::other)?;
        if dev_logical > 1_000_000
            || dev_dyadic > 4_000_000
            || dev_bytes > 32 * 1024 * 1024
            || dev_hash > 1024 * 1024
        {
            return Err(refusal("development allowance"));
        }
        fs::write(root.join("requalification-seal.txt"), text)?;
        Ok(Self {
            inventory,
            receipts,
            dev_logical,
            dev_dyadic,
            dev_bytes,
            dev_hash,
        })
    }
}
fn checked_custody(root: &Path, numeric_io: resources::NumericalIo) -> io::Result<Provenance> {
    let before = source_hashes()?;
    fs::write(root.join("source-before.sha256"), &before)?;
    let bundle = PathBuf::from(
        std::env::var_os("NAVIER_CHANNEL3_REVIEWED_BUILD")
            .ok_or_else(|| refusal("reviewed requalification build"))?,
    );
    let expected =
        std::env::var("NAVIER_CHANNEL3_EXPECTED_BUILD_SEAL_SHA256").map_err(io::Error::other)?;
    let executable = std::env::current_exe()?;
    let mut copied_bytes =
        fs::metadata(&executable)?.len() + 2 * before.len() as u64 + 6 * 1024 * 1024;
    if fs::metadata(&executable)?.len() > 8 * 1024 * 1024 {
        return Err(refusal("requalification binary byte bound"));
    }
    for (name, limit) in [
        ("build-source.tar", 8 * 1024 * 1024),
        ("build-source.sha256", 2 * 1024 * 1024),
        ("build-before.sha256", 2 * 1024 * 1024),
        ("build-after.sha256", 2 * 1024 * 1024),
        ("build.log", 1024 * 1024),
    ] {
        if fs::metadata(bundle.join(name))?.len() > limit {
            return Err(refusal("requalification build artifact bound"));
        }
        copied_bytes += fs::metadata(bundle.join(name))?.len();
    }
    if copied_bytes > 32 * 1024 * 1024 {
        return Err(refusal("shared metadata/build artifact pool"));
    }
    let guard = Provenance {
        root: root.to_owned(),
        before: before.clone(),
        attempted: false,
        numeric_io: Some(numeric_io),
    };
    verify_build(root, &bundle, &executable, &before, &expected)?;
    fs::copy(&executable, root.join("qualification-binary"))?;
    fs::write(root.join("binary.sha256"), hash_file(&executable)?)?;
    Ok(guard)
}
#[test]
#[ignore = "retained payload/native phases require explicit parent admission of the frozen driver"]
fn requalify_retained_then_complete_fixed_histories() {
    assert_eq!(
        std::env::var("NAVIER_CHANNEL3_REQUALIFICATION_APPROVAL").unwrap(),
        APPROVAL
    );
    let root =
        PathBuf::from(std::env::var_os("NAVIER_CHANNEL3_REQUALIFICATION_ARTIFACT_DIR").unwrap());
    assert!(root.starts_with("/private/tmp") && !root.starts_with(ORIGINAL));
    fs::create_dir(&root).unwrap();
    let admission = Admission::load(&root).unwrap();
    fs::write(root.join("prior-debits.txt"),format!("native={PRIOR_NATIVE} logical={PRIOR_LOGICAL} numeric_hash={PRIOR_HASH} development_logical={} development_dyadic={} development_numeric_hash={} development_artifact_bytes={} failed_allowance_retained=109490560\n",admission.dev_logical,admission.dev_dyadic,admission.dev_hash,admission.dev_bytes)).unwrap();
    fs::write(
        root.join("run-identity.txt"),
        format!(
            "pid={} entry=requalify_retained_then_complete_fixed_histories\n",
            std::process::id()
        ),
    )
    .unwrap();
    let numeric_io = resources::NumericalIo::new(
        root.join("numeric-io-ledger.txt"),
        4_700_000_000 - PRIOR_HASH - admission.dev_hash,
    )
    .unwrap();
    let mut provenance = checked_custody(&root, numeric_io.clone()).unwrap();
    let mut h = Harness::new(LOGICAL_ENVELOPE - admission.dev_logical, 8_000_000);
    h.exact = exact::Work::new(DYADIC_ENVELOPE - admission.dev_dyadic);
    h.debit_path = Some(root.join("harness-debit.txt"));
    let cases = schedule();
    let retained = cases
        .iter()
        .map(|c| c.n * c.n * (4 * c.n - 1))
        .sum::<usize>();
    for c in &cases {
        h.admit(replay_slots(*c, retained) + 1_000_000);
    }
    h.admit(resources::campaign_live(&cases));
    let new_fields = cases[26..].iter().map(|c| c.field_bytes()).sum::<u64>();
    assert!(new_fields + 64 * 1024 * 1024 + 32 * 1024 * 1024 + 1024 * 1024 <= ARTIFACT_ENVELOPE);
    let text = pinned_text(&admission.inventory, 2 * 1024 * 1024, INVENTORY_SHA).unwrap();
    fs::write(root.join("pinned-numerical-inputs.sha256"), text.as_bytes()).unwrap();
    let mut pinned = Pinned::parse(&text, &expected_paths()).unwrap();
    drop(text);
    assert_eq!(pinned.entries.len(), 1876);
    let mut metadata = Metadata::load(&admission.receipts).unwrap();
    fs::write(
        root.join("pinned-receipt-metadata.sha256"),
        metadata.inventory.as_bytes(),
    )
    .unwrap();
    let progress = metadata
        .read(&Path::new(ORIGINAL).join("campaign-case-progress.jsonl"))
        .unwrap();
    assert_eq!(progress.lines().count(), 26);
    for c in &cases[..26] {
        assert_eq!(
            progress
                .matches(&format!("\"case\":\"{}\"", c.label()))
                .count(),
            1
        );
    }
    drop(progress);
    let credits = OriginalCredits::load(&mut metadata, &mut h).unwrap();
    let mut summary = file(
        &root.join("retained-reclassification.txt"),
        64 * 1024 * 1024 - admission.dev_bytes,
    );
    let mut phases = file(&root.join("phases.txt"), 1024 * 1024);
    writeln!(
        phases,
        "PHASE retained_begin logical={} dyadic={} numeric_io={:?}",
        h.units,
        h.exact.counts().0,
        numeric_io.counts()
    )
    .unwrap();
    phases.flush().unwrap();
    let mut results = Vec::with_capacity(29);
    {
        let mut replay = Replay {
            pinned: &mut pinned,
            metadata: &mut metadata,
            credits: &credits,
            io_budget: &numeric_io,
            h: &mut h,
            summary: &mut summary,
        };
        for c in &cases[..26] {
            let restored =
                replay_case(*c, c.steps, "campaign-histories", false, &mut replay).unwrap();
            results.push(restored.complete().unwrap());
            writeln!(
                phases,
                "CASE retained_complete label={} logical={} dyadic={} numeric_io={:?}",
                c.label(),
                replay.h.units,
                replay.h.exact.counts().0,
                numeric_io.counts()
            )
            .unwrap();
            phases.flush().unwrap();
        }
        for c in probes() {
            let _probe = replay_case(c, 1, "campaign-probes", false, &mut replay).unwrap();
        }
        let fragment = replay_case(cases[26], 1, "campaign-histories", true, &mut replay).unwrap();
        assert!(fragment.complete().is_err());
        replay_dense(&mut replay).unwrap();
    }
    pinned.complete().unwrap();
    assert_eq!(metadata.seen.len(), metadata.entries.len());
    drop(pinned);
    drop(metadata);
    drop(credits);
    summary.flush().unwrap();
    drop(summary);
    let mut ledger = Ledger::new(&root, PRIOR_NATIVE);
    let legacy_root = root.join("focused-legacy-control");
    fs::create_dir(&legacy_root).unwrap();
    assert!(
        ledger.spent + 75_478 + cases[26..].iter().map(|c| c.bound()).sum::<u64>() <= CAMPAIGN_CAP
    );
    ledger.spent += 75_478;
    writeln!(ledger.log,"FIXED_CHARGE legacy_negative_controls bound=75478 charged={} prior_failed_allowance_retained=109490560",ledger.spent).unwrap();
    ledger.log.flush().unwrap();
    writeln!(
        phases,
        "PHASE legacy_begin native={} logical={} dyadic={}",
        ledger.spent,
        h.units,
        h.exact.counts().0
    )
    .unwrap();
    phases.flush().unwrap();
    crate::lifecycle::original_residual_controls(&mut h, |fixture, h| {
        capture_legacy(&legacy_root, fixture, h).expect("legacy original/candidate evidence");
    });
    for c in &cases[26..] {
        writeln!(
            phases,
            "CASE new_begin label={} native={} logical={} dyadic={}",
            c.label(),
            ledger.spent,
            h.units,
            h.exact.counts().0
        )
        .unwrap();
        phases.flush().unwrap();
        results.push(run(*c, &root, &mut ledger, &mut h, Some(&numeric_io)));
        writeln!(
            phases,
            "CASE new_complete label={} native={} logical={} dyadic={} numeric_io={:?}",
            c.label(),
            ledger.spent,
            h.units,
            h.exact.counts().0,
            numeric_io.counts()
        )
        .unwrap();
        phases.flush().unwrap();
    }
    completed_identity(&results.iter().map(|r| r.case).collect::<Vec<_>>()).unwrap();
    h.rows(128 * results.iter().map(|r| r.u.len() + r.p.len()).sum::<usize>());
    validate(&results, &root);
    provenance
        .finish()
        .expect("requalification evidence finalization");
    let (read, hashed) = numeric_io.counts();
    fs::write(root.join("completion.txt"),format!("accepted=true complete_histories=29 prior_failed_allowance_retained=109490560 native={} logical={} dyadic={} numeric_read_reserved={read} numeric_hash_reserved={} artifact_envelope_including_development={ARTIFACT_ENVELOPE}\n",ledger.spent,PRIOR_LOGICAL+admission.dev_logical+h.units,admission.dev_dyadic+h.exact.counts().0,PRIOR_HASH+admission.dev_hash+hashed)).unwrap();
}

#[cfg(test)]
mod development {
    use super::*;
    fn bytes(fields: &[(&str, &[f64])], h: &mut Harness) -> Vec<u8> {
        let mut out = Vec::new();
        for (name, values) in fields {
            write_vector(&mut out, name, values, h);
        }
        out
    }
    #[test]
    #[ignore = "bounded synthetic driver controls require an explicit evidence directory"]
    fn synthetic_parser_custody_completion_and_stokes_controls() {
        let root = PathBuf::from(
            std::env::var_os("NAVIER_CHANNEL3_REQUALIFICATION_SYNTHETIC_ROOT")
                .expect("synthetic evidence directory"),
        );
        fs::create_dir(&root).unwrap();
        let mut h = Harness::new(1_000_000, 8_000_000);
        h.exact = exact::Work::new(4_000_000);
        h.debit_path = Some(root.join("synthetic-debits.txt"));
        h.admit(50_000);
        let io_budget =
            resources::NumericalIo::new(root.join("synthetic-io.txt"), 1024 * 1024).unwrap();
        let data = bytes(&[("u", &[0.0, -0.0, 0.125]), ("p", &[0.0])], &mut h);
        let parsed = parse_record(&data, &mut h).unwrap();
        schema(&parsed, &[("u", 3), ("p", 1)]).unwrap();
        assert_eq!(parsed["u"][1].to_bits(), (-0.0_f64).to_bits());
        assert!(schema(&parsed, &[("u", 2), ("p", 1)]).is_err());
        for malformed in [
            data[..data.len() - 1].to_vec(),
            bytes(&[("u", &[1.0]), ("u", &[2.0])], &mut h),
            bytes(&[("u", &[f64::NAN])], &mut h),
        ] {
            assert!(parse_record(&malformed, &mut h).is_err());
        }
        let mut huge = bytes(&[("u", &[])], &mut h);
        let end = huge.len();
        huge[end - 8..].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(parse_record(&huge, &mut h).is_err());
        let path = root.join("synthetic-input.bin");
        fs::write(&path, &data).unwrap();
        let expected = BTreeSet::from([path.clone()]);
        io_budget
            .payload(data.len() as u64, "synthetic expected digest")
            .unwrap();
        h.rows(6);
        assert_eq!(
            bounded_reader(&mut std::io::Cursor::new(b"abc"), 3, 3).unwrap(),
            b"abc"
        );
        assert!(bounded_reader(&mut std::io::Cursor::new(b"abcd"), 3, 3).is_err());
        assert!(bounded_reader(&mut std::io::Cursor::new(b"ab"), 3, 3).is_err());
        assert!(bounded_reader(&mut std::io::Cursor::new(b"abcd"), 4, 3).is_err());
        let metadata_path = root.join("synthetic-seal.txt");
        let metadata_bytes = b"purpose=synthetic\n";
        fs::write(&metadata_path, metadata_bytes).unwrap();
        let metadata_hash = digest(metadata_bytes).unwrap();
        assert_eq!(
            pinned_text(&metadata_path, 128, &metadata_hash)
                .unwrap()
                .as_bytes(),
            metadata_bytes
        );
        assert!(pinned_text(&metadata_path, 128, &"0".repeat(64)).is_err());
        h.rows(schedule().len() + probes().len());
        assert!(historical_artifact_preflight(&schedule(), 8 * 1024 * 1024).is_err());
        historical_artifact_preflight(&probes(), 8 * 1024 * 1024).unwrap();
        let hash = digest(&data).unwrap();
        let text = format!("{hash}  {}\n", path.display());
        let mut inventory = Pinned::parse(&text, &expected).unwrap();
        let read = inventory.read(&path, 4096, &io_budget, &mut h).unwrap();
        same_words(&read["u"], &parsed["u"], &mut h).unwrap();
        assert!(inventory.read(&path, 4096, &io_budget, &mut h).is_err());
        assert!(Pinned::parse(&(text.clone() + &text), &expected).is_err());
        assert!(Pinned::parse("", &expected).is_err());
        assert!(Pinned::parse(&text, &BTreeSet::new()).is_err());
        let mut stale = Pinned::parse(
            &format!("{}  {}\n", "0".repeat(64), path.display()),
            &expected,
        )
        .unwrap();
        assert!(stale.read(&path, 4096, &io_budget, &mut h).is_err());
        let denied = resources::NumericalIo::new(root.join("denied-io.txt"), 0).unwrap();
        let mut denied_inventory = Pinned::parse(&text, &expected).unwrap();
        assert!(denied_inventory.read(&path, 4096, &denied, &mut h).is_err());
        assert_eq!(denied.counts(), (0, 0));
        let work = debug_value(
            "Work { signed: -0.125, absolute: 0.125, pairs: [[0.0, -1.0], [2.0, 3.0]] }",
            &mut h,
        )
        .unwrap();
        compare_tree(&work, &work, &mut h).unwrap();
        debug_value("[(0.0, 0.0, Work { value: -0.125 })]", &mut h).unwrap();
        assert!(debug_value("Work { signed: 1.0, signed: 2.0 }", &mut h).is_err());
        assert!(debug_value("Work { signed: NaN }", &mut h).is_err());
        assert!(debug_value("Work { signed: 0.0 } trailing", &mut h).is_err());
        let different = debug_value(
            "Work { signed: 0.125, absolute: 0.125, pairs: [[0.0, -1.0], [2.0, 3.0]] }",
            &mut h,
        )
        .unwrap();
        assert!(compare_tree(&different, &work, &mut h).is_err());
        let case_log =
            "case=synthetic\nPREOBSERVER step=0 work=0.0\nstep=0 work=0.0\nendpoint energy=0.0\n";
        CaseLines::parse(case_log, 1, false, &mut h).unwrap();
        assert!(
            CaseLines::parse(
                &(case_log.to_owned() + "PREOBSERVER step=0 work=0.0\n"),
                1,
                false,
                &mut h
            )
            .is_err()
        );
        assert!(CaseLines::parse(case_log, 1, true, &mut h).is_err());
        CaseLines::parse("PREOBSERVER step=0 work=0.0\n", 1, true, &mut h).unwrap();
        assert!(CaseLines::parse("PREOBSERVER step=0 work=0.0\n", 1, false, &mut h).is_err());
        let control_case = case(Kind::Temporal, 8, ChannelMethod3::BackwardEuler, 4, false);
        let mut linear_case = case(Kind::Autonomous, 16, ChannelMethod3::RadauIIA, 128, false);
        linear_case.linear = true;
        let linear_work = format!("{:?}", ChannelStageWork3::default());
        let tuple = |values: [f64; 7]| {
            format!(
                "({},{},{linear_work},{},{},{},{},{})",
                values[0], values[1], values[2], values[3], values[4], values[5], values[6]
            )
        };
        let zero = tuple([0.0; 7]);
        recorded_stage_controls(
            &format!("step=0 linear_stages=[{zero},{zero}]"),
            linear_case,
            &mut h,
        )
        .unwrap();
        for (index, limit) in [
            (0, linear_case.momentum()),
            (1, 1e-9),
            (2, 1e-9),
            (3, 1e-8),
            (4, 0.0),
            (5, 1e-10),
            (6, 1e-9),
        ] {
            let mut values = [0.0; 7];
            values[index] = limit;
            let at = tuple(values);
            recorded_stage_controls(
                &format!("step=0 linear_stages=[{at},{zero}]"),
                linear_case,
                &mut h,
            )
            .unwrap();
            values[index] = f64::from_bits(limit.to_bits() + 1);
            let over = tuple(values);
            assert!(
                recorded_stage_controls(
                    &format!("step=0 linear_stages=[{over},{zero}]"),
                    linear_case,
                    &mut h
                )
                .is_err()
            );
        }
        assert!(
            recorded_stage_controls(
                &format!("step=0 linear_stages=[{zero}]"),
                linear_case,
                &mut h
            )
            .is_err()
        );
        assert!(recorded_stage_controls("step=0 linear_stages=[(0.0,0.0,ChannelStageWork3 {residual_work:0.0},0.0,0.0,0.0,0.0,0.0),(0.0,0.0,0.0,0.0,0.0,0.0,0.0,0.0)]",linear_case,&mut h).is_err());
        let nonlinear_work = format!("{:?}", ChannelTransportStageWork3::default());
        let zero = format!("(0.0,0.0,{nonlinear_work},0.0,0.0,0.0,0.0,0.0,0.0,0.0)");
        recorded_stage_controls(&format!("step=0 stages=[{zero}]"), control_case, &mut h).unwrap();
        let bad = format!("(1e-8,0.0,{nonlinear_work},0.0,0.0,0.0,0.0,0.0,0.0,0.0)");
        assert!(
            recorded_stage_controls(&format!("step=0 stages=[{bad}]"), control_case, &mut h)
                .is_err()
        );
        let cg = Grid {
            shape: [3, 1, 4],
            n: 12,
            m: 24,
            inv: [1.0; 3],
            rates: [0.125; 3],
            volume: 1.0,
        };
        let cu = h.zeros(24);
        let cp = h.zeros(12);
        let pairs = [(&cu[..], &cp[..])];
        let iteration = "source_cfl=0.0 initial_residual=1.0 iterations=[ChannelTransportIteration3 {iteration:1, residual:[0.0,0.0], outgoing_cfl:[0.0,0.0], operations:1}] operations=1";
        iteration_controls(
            iteration,
            (ChannelMethod3::BackwardEuler, 0.01, 1e-11, false),
            cg,
            &cu,
            &pairs,
            &mut h,
        )
        .unwrap();
        assert!(
            iteration_controls(
                &iteration.replace("outgoing_cfl:[0.0", "outgoing_cfl:[0.3"),
                (ChannelMethod3::BackwardEuler, 0.01, 1e-11, false),
                cg,
                &cu,
                &pairs,
                &mut h
            )
            .is_err()
        );
        assert!(
            iteration_controls(
                &iteration.replace("residual:[0.0", "residual:[0.75"),
                (ChannelMethod3::BackwardEuler, 0.01, 1e-11, false),
                cg,
                &cu,
                &pairs,
                &mut h
            )
            .is_err()
        );
        let full = schedule();
        completed_identity(&full).unwrap();
        assert!(completed_identity(&full[..28]).is_err());
        let mut duplicate = full.clone();
        duplicate[28] = duplicate[0];
        assert!(completed_identity(&duplicate).is_err());
        let mut fragment = full.clone();
        fragment[26].steps = 1;
        assert!(completed_identity(&fragment).is_err());
        assert_eq!(expected_paths().len(), 1876);
        let partial = Restored {
            case: full[26],
            observed_steps: 1,
            u: Vec::new(),
            p: Vec::new(),
            energy: 0.0,
            initial_energy: 0.0,
            viscous: 0.0,
            temporal: 0.0,
            credits: 0,
            uerror: 0.0,
            perror: 0.0,
            shear: [0.0; 2],
        };
        assert!(partial.complete().is_err());
        for ny in [3, 5] {
            let g = Grid {
                shape: [3, ny, 4],
                n: 12 * ny,
                m: 12 * (3 * ny - 1),
                inv: [0.25, 0.5, 0.125],
                rates: [0.03125, 0.0625, 0.015625],
                volume: 0.375,
            };
            let mut u = h.zeros(g.m);
            g.each(|k, a, q| {
                if a == 1 {
                    u[k] = (q[1] + 1) as f64;
                }
            });
            let p = h.zeros(g.n);
            let force = g.viscous(&u, &mut h).iter().map(|v| -v).collect::<Vec<_>>();
            // This deliberately divergent fixture isolates the equation/work
            // distinction; it is not an accepted incompressible Stokes step.
            assert!(maximum(&g.divergence(&u, &mut h)) > 1e-9);
            for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
                let s = stages(method);
                let pairs = vec![(&u[..], &p[..]); s];
                let forces = vec![&force[..]; s];
                let own = observer::assess_stokes(g, method, &u, &pairs, &forces, 0.01, &mut h);
                assert!(
                    own.stages.iter().all(|v| v
                        .linear
                        .as_ref()
                        .unwrap()
                        .exact_momentum
                        .within(0.0))
                );
                assert!(own.stages.iter().any(|v| !v.exact_momentum.within(0.0)));
                assert_eq!(own.linear_work.unwrap().residual_work, 0.0);
                assert_ne!(own.work.residual_work, 0.0);
                close(own.linear_work.unwrap().defect, 0.0, 1e-14);
                if ny == 5 && s == 2 {
                    let mut out = file(
                        &root.join("synthetic-stokes-stage.bin"),
                        stage_file_limit(g, s, true),
                    );
                    for i in 0..s {
                        write_vector(&mut out, &format!("stage{i}_u"), &u, &mut h);
                        write_vector(&mut out, &format!("stage{i}_p"), &p, &mut h);
                    }
                    for (i, stage) in own.stages.iter().enumerate() {
                        write_stage_residuals(
                            &mut out,
                            i,
                            &stage.residual,
                            &stage.ordinary_residual,
                            &stage.divergence,
                            true,
                            &mut h,
                        );
                        write_linear_residuals(&mut out, i, stage.linear.as_ref().unwrap(), &mut h);
                    }
                    out.flush().unwrap();
                    let actual = stage_file_limit(g, s, true) - out.remaining;
                    assert!(actual > stage_file_limit(g, s, false));
                }
            }
            let pairs = [(&u[..], &p[..]), (&u[..], &p[..])];
            let mut wrong_force = h.copy(&force);
            wrong_force[0] += 0.125;
            let forces = [&wrong_force[..], &force[..]];
            let wrong = observer::assess_stokes(
                g,
                ChannelMethod3::RadauIIA,
                &u,
                &pairs,
                &forces,
                0.01,
                &mut h,
            );
            assert!(
                !wrong.stages[0]
                    .linear
                    .as_ref()
                    .unwrap()
                    .exact_momentum
                    .within(0.0)
            );
            assert!(
                wrong.stages[1]
                    .linear
                    .as_ref()
                    .unwrap()
                    .exact_momentum
                    .within(0.0)
            );
            let mut wrong_p = h.copy(&p);
            wrong_p[1] = 0.25;
            let pairs = [(&u[..], &wrong_p[..]), (&u[..], &p[..])];
            let forces = [&force[..], &force[..]];
            let wrong = observer::assess_stokes(
                g,
                ChannelMethod3::RadauIIA,
                &u,
                &pairs,
                &forces,
                0.01,
                &mut h,
            );
            assert!(
                !wrong.stages[0]
                    .linear
                    .as_ref()
                    .unwrap()
                    .exact_momentum
                    .within(0.0)
            );
            assert!(
                wrong.stages[1]
                    .linear
                    .as_ref()
                    .unwrap()
                    .exact_momentum
                    .within(0.0)
            );
        }
        eprintln!(
            "SYNTHETIC_REQUALIFICATION native=0 retained_payload_reads=0 logical={} dyadic={} synthetic_numeric_io={:?}",
            h.units,
            h.exact.counts().0,
            io_budget.counts()
        );
    }
}

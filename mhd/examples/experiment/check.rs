//! Read back the CSV and published series produced by a small sweep.
use super::{Path, PathBuf, Result, env, fs};

type RunSweep = fn(&[usize], Option<&Path>, &mut Vec<u8>) -> Result<()>;

pub struct Sweep {
    root: PathBuf,
    csv: String,
    pub first_step: usize,
}

impl Drop for Sweep {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

impl Sweep {
    pub fn capture(size: usize, run: RunSweep) -> Self {
        let mut result = Self {
            root: reserve(),
            csv: String::new(),
            first_step: 1,
        };
        let mut csv = Vec::new();
        run(&[size], Some(&result.root), &mut csv).unwrap();
        result.csv = String::from_utf8(csv).unwrap();
        result
    }

    pub fn check_rows(&self, series: usize, rows: usize, numeric: &[&str]) {
        assert_eq!(fs::read_dir(&self.root).unwrap().count(), series);
        let mut lines = self.csv.lines();
        let columns: Vec<_> = lines.next().unwrap().split(',').collect();
        let indexes: Vec<_> = numeric
            .iter()
            .map(|name| {
                columns
                    .iter()
                    .position(|field| field == name)
                    .unwrap_or_else(|| panic!("missing {name}"))
            })
            .collect();
        assert_eq!(lines.clone().count(), rows);
        for line in lines {
            let row: Vec<_> = line.split(',').collect();
            assert_eq!(row.len(), columns.len(), "{line}");
            for &i in &indexes {
                assert!(row[i].parse::<f64>().unwrap().is_finite(), "{line}");
            }
        }
    }

    pub fn check_series(
        &self,
        name: &str,
        prefix: &str,
        rows: usize,
        dt: f64,
        fields: &[&str],
        probe: impl Fn(Row<'_>) -> (&'static str, usize, f64),
    ) {
        let mut lines = self.csv.lines();
        let header = lines.next().unwrap();
        let samples: Vec<_> = lines
            .filter(|line| line.starts_with(prefix))
            .map(|line| Row { header, line })
            .collect();
        assert_eq!(samples.len(), rows);
        for (i, row) in samples.iter().enumerate() {
            assert_eq!(row.get("time_s"), (i + self.first_step) as f64 * dt);
        }
        let dir = self.root.join(name);
        let index = fs::read_to_string(dir.join("series.pvd")).unwrap();
        let mut closing = index.lines().rev().map(str::trim);
        assert_eq!(closing.next(), Some("</VTKFile>"));
        assert_eq!(closing.next(), Some("</Collection>"));
        let entries: Vec<_> = index
            .lines()
            .filter(|line| line.contains("<DataSet "))
            .collect();
        assert_eq!(entries.len(), 4);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), entries.len() + 1);
        for (i, entry) in entries.iter().enumerate() {
            let t: f64 = attribute(entry, "timestep").parse().unwrap();
            let row = samples[(i + 1) * rows / entries.len() - 1];
            assert_eq!(t, row.get("time_s"));
            let file = attribute(entry, "file");
            assert_eq!(file, format!("frame-{i:04}.vti"));
            let frame = fs::read_to_string(dir.join(file)).unwrap();
            assert!(frame.trim_end().ends_with("</VTKFile>"));
            let arrays: Vec<_> = frame
                .lines()
                .filter(|line| line.contains("<DataArray "))
                .collect();
            let lookup = |field: &str| {
                *arrays
                    .iter()
                    .find(|s| attribute(s, "Name") == field)
                    .unwrap_or_else(|| panic!("{name}/{file} lacks {field}"))
            };
            for field in fields {
                lookup(field);
            }
            let (field, axis, expected) = probe(row);
            let measured = first_cell(lookup(field), axis);
            assert!(
                (measured - expected).abs() < 1e-10,
                "{name}/{file} {field}[{axis}] measured {measured}, expected {expected}"
            );
        }
    }
}

#[derive(Clone, Copy)]
pub struct Row<'a> {
    header: &'a str,
    line: &'a str,
}

impl Row<'_> {
    pub fn get(self, key: &str) -> f64 {
        let column = self.header.split(',').position(|k| k == key).unwrap();
        self.line.split(',').nth(column).unwrap().parse().unwrap()
    }
}

// Read just the inline UInt32 byte count and enough Float64 values for one probe.
fn first_cell(array: &str, axis: usize) -> f64 {
    assert_eq!(attribute(array, "format"), "binary");
    let components: usize = attribute(array, "NumberOfComponents").parse().unwrap();
    assert!(axis < components && components <= 3);
    let payload = array.split_once('>').unwrap().1;
    let needed = 8 * (axis + 1);
    let mut raw = Vec::with_capacity(4 + needed);
    let mut bits = 0u32;
    let mut remaining = 0;
    for c in payload.bytes() {
        let digit = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => panic!("truncated or invalid base64"),
        };
        bits = (bits << 6) | u32::from(digit);
        remaining += 6;
        if remaining >= 8 {
            remaining -= 8;
            raw.push((bits >> remaining) as u8);
            if raw.len() == 4 + needed {
                break;
            }
        }
    }
    let bytes = u32::from_le_bytes(raw[..4].try_into().unwrap()) as usize;
    assert!(bytes >= needed && bytes.is_multiple_of(8 * components));
    f64::from_le_bytes(raw[4 + 8 * axis..].try_into().unwrap())
}

fn attribute<'a>(line: &'a str, key: &str) -> &'a str {
    let (_, start) = line.split_once(&format!(" {key}=\"")).unwrap();
    start.split_once('"').unwrap().0
}

fn reserve() -> PathBuf {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    for i in 0..64 {
        let dir = env::temp_dir().join(format!("mhd-sweep-{}-{i}", std::process::id()));
        match builder.create(&dir) {
            Ok(()) => return dir,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => panic!("cannot create experiment directory: {e}"),
        }
    }
    panic!("no free experiment directory")
}

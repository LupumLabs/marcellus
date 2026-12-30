use super::*;

pub(in super::super) fn write_metric_scores(dir: &Path) -> PathBuf {
    let path = dir.join("scores.toml");
    fs::write(
        &path,
        r#"
metric = "listening_distance"
higher_is_better = false

[[scores]]
item = "clip-a"
system = "alpha"
value = 10.0

[[scores]]
item = "clip-a"
system = "beta"
value = 10.5

[[scores]]
item = "clip-a"
system = "gamma"
value = 9.5

[[scores]]
item = "clip-b"
system = "alpha"
value = 10.0

[[scores]]
item = "clip-b"
system = "beta"
value = 9.5

[[scores]]
item = "clip-b"
system = "gamma"
value = 10.0

[[scores]]
item = "clip-c"
system = "alpha"
value = 10.0

[[scores]]
item = "clip-c"
system = "beta"
value = 11.0

[[scores]]
item = "clip-c"
system = "gamma"
value = 10.5

[[scores]]
item = "clip-d"
system = "alpha"
value = 10.0

[[scores]]
item = "clip-d"
system = "beta"
value = 9.0

[[scores]]
item = "clip-d"
system = "gamma"
value = 9.5
"#,
    )
    .unwrap();
    path
}

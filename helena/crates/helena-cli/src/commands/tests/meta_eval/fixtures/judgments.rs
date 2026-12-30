use super::*;

pub(in super::super) fn write_meta_eval_judgments(dir: &Path) -> PathBuf {
    let path = dir.join("judgments.toml");
    fs::write(
        &path,
        r#"
systems = ["alpha", "beta", "gamma"]

[[judgments]]
item = "clip-a"
rater = "r1"
a = "alpha"
b = "beta"
outcome = "a_wins"

[[judgments]]
item = "clip-a"
rater = "r2"
a = "alpha"
b = "beta"
outcome = "tie"

[[judgments]]
item = "clip-a"
rater = "r1"
a = "alpha"
b = "gamma"
outcome = "b_wins"

[[judgments]]
item = "clip-a"
rater = "r2"
a = "alpha"
b = "gamma"
outcome = "tie"

[[judgments]]
item = "clip-a"
rater = "r1"
a = "beta"
b = "gamma"
outcome = "b_wins"

[[judgments]]
item = "clip-a"
rater = "r2"
a = "beta"
b = "gamma"
outcome = "b_wins"

[[judgments]]
item = "clip-b"
rater = "r1"
a = "alpha"
b = "beta"
outcome = "b_wins"

[[judgments]]
item = "clip-b"
rater = "r2"
a = "alpha"
b = "beta"
outcome = "tie"

[[judgments]]
item = "clip-b"
rater = "r1"
a = "alpha"
b = "gamma"
outcome = "tie"

[[judgments]]
item = "clip-b"
rater = "r2"
a = "alpha"
b = "gamma"
outcome = "tie"

[[judgments]]
item = "clip-b"
rater = "r1"
a = "beta"
b = "gamma"
outcome = "a_wins"

[[judgments]]
item = "clip-b"
rater = "r2"
a = "beta"
b = "gamma"
outcome = "tie"

[[judgments]]
item = "clip-c"
rater = "r1"
a = "alpha"
b = "beta"
outcome = "a_wins"

[[judgments]]
item = "clip-c"
rater = "r2"
a = "alpha"
b = "beta"
outcome = "a_wins"

[[judgments]]
item = "clip-c"
rater = "r1"
a = "alpha"
b = "gamma"
outcome = "a_wins"

[[judgments]]
item = "clip-c"
rater = "r2"
a = "alpha"
b = "gamma"
outcome = "tie"

[[judgments]]
item = "clip-c"
rater = "r1"
a = "beta"
b = "gamma"
outcome = "b_wins"

[[judgments]]
item = "clip-c"
rater = "r2"
a = "beta"
b = "gamma"
outcome = "tie"

[[judgments]]
item = "clip-d"
rater = "r1"
a = "alpha"
b = "beta"
outcome = "b_wins"

[[judgments]]
item = "clip-d"
rater = "r2"
a = "alpha"
b = "beta"
outcome = "b_wins"

[[judgments]]
item = "clip-d"
rater = "r1"
a = "alpha"
b = "gamma"
outcome = "b_wins"

[[judgments]]
item = "clip-d"
rater = "r2"
a = "alpha"
b = "gamma"
outcome = "tie"

[[judgments]]
item = "clip-d"
rater = "r1"
a = "beta"
b = "gamma"
outcome = "a_wins"

[[judgments]]
item = "clip-d"
rater = "r2"
a = "beta"
b = "gamma"
outcome = "tie"
"#,
    )
    .unwrap();
    path
}

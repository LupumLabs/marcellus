use std::fs;
use std::io::Write;
use std::path::Path;

use helena::{Error, Result};

pub(in crate::commands) fn write_json<T: serde::Serialize>(
    stdout: &mut impl Write,
    value: &T,
) -> Result<()> {
    serde_json::to_writer_pretty(&mut *stdout, value)?;
    stdout.write_all(b"\n")?;
    Ok(())
}

/// Write pretty JSON atomically, creating the destination parent first.
pub(in crate::commands) fn write_json_artifact<T: serde::Serialize>(
    path: &Path,
    value: &T,
) -> Result<()> {
    if let Some(parent) = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
    {
        fs::create_dir_all(parent)?;
    }
    let bytes = serde_json::to_vec_pretty(value)?;
    helena_io::write_atomic(path, |file| {
        file.write_all(&bytes)?;
        file.write_all(b"\n")
    })
    .map_err(io_err)
}

fn io_err(err: helena_io::IoError) -> Error {
    match err {
        helena_io::IoError::Io(e) => Error::Io(e),
        helena_io::IoError::Json(e) => Error::Json(e),
        other => Error::validation(other.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_artifact_write_creates_parent_and_leaves_no_temp_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("reports/active-rank.json");

        write_json_artifact(&path, &serde_json::json!({ "active_rank": 1 })).unwrap();

        let body: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        assert_eq!(body["active_rank"], 1);
        assert_eq!(fs::read_dir(path.parent().unwrap()).unwrap().count(), 1);
    }

    #[test]
    fn failed_json_artifact_write_preserves_existing_file() {
        use serde::Serialize;

        #[derive(Debug)]
        struct FailingJson;

        impl Serialize for FailingJson {
            fn serialize<S>(&self, _serializer: S) -> std::result::Result<S::Ok, S::Error>
            where
                S: serde::Serializer,
            {
                Err(serde::ser::Error::custom("intentional failure"))
            }
        }

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("active-rank.json");
        fs::write(&path, b"{\"old\":true}\n").unwrap();

        let err = write_json_artifact(&path, &FailingJson).unwrap_err();

        assert!(matches!(err, Error::Json(_)));
        assert_eq!(fs::read(&path).unwrap(), b"{\"old\":true}\n");
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
    }
}

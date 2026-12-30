//! Writing and reloading generated-latent sidecars (PRD §10.3, §19.1).
//!
//! Alongside the WAV ([`crate::write_wav`]) and the artifact metadata
//! ([`crate::write_artifact`]), a run can export the intermediate
//! [`AnyLatent`] it decoded from. Under the refoundation the latent *is* its own
//! export form: [`AnyLatent`] (and the [`helena::FrameSeq`] payload inside it)
//! serialize human-readably (`{"shape": [frames, dim], "values": […]}`), so the
//! old `LatentExport` mirror scaffold, a duplicate type that existed only to
//! give the byte-array tensor serde a readable shape, is gone. These functions
//! are thin [`helena_io`]-backed wrappers around that serde.
//!
//! **Wire-format note.** The sidecar now serializes the new
//! [`AnyLatent`]/[`Latent`](helena::Latent) shapes (a tagged
//! `{"continuous": {"repr": {"shape", "values"}, "time_base": …}}` record
//! carrying the latent clock), not the old shape-and-values `LatentExport`
//! record. This is a sanctioned pre-publish breaking change: sidecars written by
//! the previous architecture do not reload here.

use std::cell::Cell;
use std::io::Write;
use std::path::Path;

use helena::{AnyLatent, Error, Fingerprint, Result};
use sha2::{Digest, Sha256};

/// Upper bound on a latent sidecar's on-disk size.
///
/// A per-window continuous latent is far smaller than this; the cap is a
/// bounded-resource guard at the reload trust boundary so a pathological or
/// hostile sidecar is rejected before it is read into memory.
const MAX_LATENT_SIDECAR_BYTES: u64 = 64 << 20;

/// Serialize an [`AnyLatent`] to a pretty-printed JSON sidecar, mirroring
/// [`crate::write_wav`] and [`crate::write_artifact`].
///
/// Written atomically via [`helena_io::write_atomic`]: staged into a sibling
/// temp file and renamed into place, so a crash never leaves a half-written
/// latent, and a symlink or hardlink at `path` is replaced rather than written
/// through. The [`helena::FrameSeq`]/[`helena::TokenGrid`] payloads are valid by
/// construction (finite, rank/shape-consistent), so there is no separate
/// validate step: a value that reached here already round-trips. Encodings over
/// 64 MiB are rejected without publishing the destination.
pub fn write_latent(latent: &AnyLatent, path: impl AsRef<Path>) -> Result<()> {
    write_latent_with_fingerprint(latent, path).map(|_| ())
}

/// Serialize an [`AnyLatent`] atomically and fingerprint the exact bytes written.
///
/// The write-side cap matches [`read_latent`], so this function cannot publish a
/// sidecar that the paired reader rejects solely because of its encoded size.
pub fn write_latent_with_fingerprint(
    latent: &AnyLatent,
    path: impl AsRef<Path>,
) -> Result<Fingerprint> {
    let overflowed = Cell::new(false);
    let mut digest = None;
    let write = helena_io::write_atomic(path, |file| {
        digest = Some(write_json_bounded(
            file,
            latent,
            MAX_LATENT_SIDECAR_BYTES,
            &overflowed,
        )?);
        Ok(())
    });
    if overflowed.get() {
        return Err(Error::validation(format!(
            "latent sidecar exceeds the {MAX_LATENT_SIDECAR_BYTES} byte limit"
        )));
    }
    write.map_err(io_err)?;
    let digest = digest.expect("successful atomic write produced a digest");
    format!("sha256:{digest:x}").parse()
}

/// Serialize an [`AnyLatent`] into an already-owned writer and fingerprint its bytes.
///
/// This is the capability-oriented counterpart to [`write_latent_with_fingerprint`]:
/// callers retain control of file creation and publication while this function
/// enforces the latent wire-format limit.
pub fn write_latent_to_writer_with_fingerprint(
    latent: &AnyLatent,
    destination: &mut impl Write,
) -> Result<Fingerprint> {
    let overflowed = Cell::new(false);
    let digest =
        match write_json_bounded(destination, latent, MAX_LATENT_SIDECAR_BYTES, &overflowed) {
            Ok(digest) => digest,
            Err(_) if overflowed.get() => {
                return Err(Error::validation(format!(
                    "latent sidecar exceeds the {MAX_LATENT_SIDECAR_BYTES} byte limit"
                )));
            }
            Err(error) => return Err(Error::Io(error)),
        };
    format!("sha256:{digest:x}").parse()
}

fn write_json_bounded<W: Write>(
    destination: &mut W,
    latent: &AnyLatent,
    maximum: u64,
    overflowed: &Cell<bool>,
) -> std::io::Result<sha2::digest::Output<Sha256>> {
    let mut writer = BoundedHashWriter {
        destination,
        written: 0,
        maximum,
        overflowed,
        hasher: Sha256::new(),
    };
    serde_json::to_writer_pretty(&mut writer, latent).map_err(std::io::Error::other)?;
    writer.flush()?;
    Ok(writer.hasher.finalize())
}

struct BoundedHashWriter<'a, W> {
    destination: &'a mut W,
    written: u64,
    maximum: u64,
    overflowed: &'a Cell<bool>,
    hasher: Sha256,
}

impl<W: Write> Write for BoundedHashWriter<'_, W> {
    fn write(&mut self, buffer: &[u8]) -> std::io::Result<usize> {
        let requested = u64::try_from(buffer.len()).unwrap_or(u64::MAX);
        let next = self.written.saturating_add(requested);
        if next > self.maximum {
            self.overflowed.set(true);
            return Err(std::io::Error::other("latent sidecar byte limit exceeded"));
        }
        let written = self.destination.write(buffer)?;
        self.written = self
            .written
            .checked_add(u64::try_from(written).unwrap_or(u64::MAX))
            .ok_or_else(|| std::io::Error::other("latent sidecar byte count overflowed"))?;
        self.hasher.update(&buffer[..written]);
        Ok(written)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.destination.flush()
    }
}

/// Read and reconstruct an [`AnyLatent`] from a sidecar written by
/// [`write_latent`], the reload half of the latent-sidecar trust boundary.
///
/// Bounded via [`helena_io::read_json_bounded`]: at most
/// `MAX_LATENT_SIDECAR_BYTES` are read, so an oversized or non-terminating file
/// is rejected before it is streamed into memory. Deserialization routes through
/// the payload types' validated serde (finite values, shape consistent with the
/// declared shape), so a malformed sidecar surfaces a typed error instead of a
/// panic or a silently wrong latent.
pub fn read_latent(path: impl AsRef<Path>) -> Result<AnyLatent> {
    helena_io::read_json_bounded(path, MAX_LATENT_SIDECAR_BYTES).map_err(io_err)
}

/// Lift a rim [`helena_io::IoError`] into the workspace [`Error`], preserving the
/// structured `Io`/`Json` variants and naming a bounded-read or path rejection.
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
    use helena::{Continuous, FrameSeq, Latent, SampleRate, TimeBase, TokenGrid, Tokens};
    use std::num::NonZeroU32;

    fn tb() -> TimeBase {
        TimeBase::new(
            SampleRate::try_from(16_000).unwrap(),
            NonZeroU32::new(4).unwrap(),
        )
    }

    fn continuous(frames: usize, dim: usize, values: Vec<f32>) -> AnyLatent {
        AnyLatent::from(Latent::<Continuous>::new(
            FrameSeq::new(frames, dim, values).unwrap(),
            tb(),
        ))
    }

    #[test]
    fn writes_inspectable_latent_that_reloads() {
        let latent = continuous(2, 2, vec![0.25, -0.5, 1.0, 2.0]);

        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("latent.json");
        write_latent(&latent, &path).unwrap();

        // Readable floats and an explicit shape, unlike the old byte-array
        // tensor serde.
        let json = std::fs::read_to_string(&path).unwrap();
        assert!(json.contains("0.25"), "values should be readable: {json}");
        assert!(
            json.contains("\"shape\""),
            "shape should be present: {json}"
        );

        // The sidecar alone reconstructs the exact latent, so a consumer can
        // re-decode without the generator (PRD §19.1 "latent export").
        assert_eq!(read_latent(&path).unwrap(), latent);

        // The staged temp file was renamed away, leaving only the destination.
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    #[test]
    fn returned_fingerprint_covers_the_exact_published_bytes() {
        let latent = continuous(2, 2, vec![0.25, -0.5, 1.0, 2.0]);
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("latent.json");

        let fingerprint = write_latent_with_fingerprint(&latent, &path).unwrap();
        let bytes = std::fs::read(path).unwrap();

        assert_eq!(
            fingerprint.to_string(),
            helena::provenance::sha256_hex(&bytes)
        );
    }

    #[test]
    fn write_encoding_rejects_its_resource_limit_before_io() {
        let latent = continuous(1, 1, vec![0.25]);
        let overflowed = Cell::new(false);
        let mut bytes = Vec::new();

        let error = write_json_bounded(&mut bytes, &latent, 1, &overflowed).unwrap_err();

        assert!(error.to_string().contains("byte limit exceeded"));
        assert!(overflowed.get());
        assert!(bytes.len() <= 1);
    }

    #[test]
    fn round_trips_token_latents_too() {
        let latent = AnyLatent::from(Latent::<Tokens>::new(
            TokenGrid::new(vec![vec![0, 1, 2, 3]]).unwrap(),
            tb(),
        ));
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("tokens.json");
        write_latent(&latent, &path).unwrap();

        assert_eq!(read_latent(&path).unwrap(), latent);
    }

    #[test]
    fn read_latent_rejects_malformed_json() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("latent.json");
        std::fs::write(&path, b"{ not valid json").unwrap();

        assert!(read_latent(&path).is_err());
    }

    #[test]
    fn read_latent_rejects_a_shape_inconsistent_sidecar() {
        // A hand-built record whose declared shape does not match its values
        // fails closed at the FrameSeq deserialization gate, not at a later
        // decode. The wire form is a tagged `AnyLatent` carrying the payload's
        // `{shape, values}` and the clock.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("latent.json");
        std::fs::write(
            &path,
            r#"{"continuous":{"repr":{"shape":[2,3],"values":[0.25,-0.5]},"time_base":{"rate":16000,"stride":4}}}"#,
        )
        .unwrap();

        assert!(read_latent(&path).is_err());
    }

    #[test]
    fn read_latent_rejects_oversized_sidecar() {
        // A sparse file just past the cap exercises the bounded-read guard
        // without writing tens of megabytes of real bytes to disk.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("latent.json");
        std::fs::File::create(&path)
            .unwrap()
            .set_len(MAX_LATENT_SIDECAR_BYTES + 1)
            .unwrap();

        assert!(matches!(read_latent(&path), Err(Error::Validation(_))));
    }
}

use std::path::Path;

use helena::{Manifest, Result, SourceBatch};

use super::reader::{BuiltinReader, SourceReader};

/// Read every item in a validated [`Manifest`] into a [`SourceBatch`].
///
/// The reader is selected from the manifest's [`SourceKind`](helena::SourceKind)
/// with [`BuiltinReader::for_kind`] (total — every kind has a reader), so this
/// function is infallible in its reader choice; only I/O and per-item parsing
/// can fail.
pub fn read_source_batch(manifest: &Manifest, root: impl AsRef<Path>) -> Result<SourceBatch> {
    let reader = BuiltinReader::for_kind(manifest.source_type());
    read_source_batch_with(&reader, manifest, root)
}

/// [`read_source_batch`] with an explicit reader.
///
/// Item paths are [`ItemPath`](helena::ItemPath)s — pre-confined by the
/// manifest's validation — so resolving them is a plain
/// [`ItemPath::join`](helena::ItemPath::join) under `root`; the defensive
/// re-check the old `resolve_source_path` performed is gone with the type that
/// made it necessary. Manifest order is preserved: the batch is ordered
/// evidence.
pub fn read_source_batch_with(
    reader: &impl SourceReader,
    manifest: &Manifest,
    root: impl AsRef<Path>,
) -> Result<SourceBatch> {
    let root = root.as_ref();
    let mut items = Vec::with_capacity(manifest.items().len());
    for item in manifest.items() {
        let bytes = std::fs::read(item.source_path().join(root))?;
        items.push(reader.read_item(&bytes)?);
    }
    Ok(SourceBatch::new(items))
}

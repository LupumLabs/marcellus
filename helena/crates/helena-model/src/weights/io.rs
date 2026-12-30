use std::io::Write as _;
use std::path::Path;

use burn::module::Module;
use helena::Result;

use super::format::{TensorRecord, WEIGHTS_MAGIC, WeightParseLimits, parse};
use super::visit::{LazyShapes, WeightCollector, WeightInstaller, WeightInventory, encode_records};
use crate::checkpoint::{MAX_WEIGHTS_BYTES, io_err};

/// Serialize a module's float parameters into helena's keyed weight-blob bytes.
///
/// The in-memory counterpart of [`save_weights`], shared with the checkpoint
/// staging path (which fsyncs the blob before its sidecar). Non-F32 leaves
/// fail with [`Error::Checkpoint`](helena::Error::Checkpoint).
pub(crate) fn encode<M: Module>(module: &M) -> Result<Vec<u8>> {
    let mut collector = WeightCollector::for_module(module)?;
    module.visit(&mut collector);
    if let Some(err) = collector.error {
        return Err(err);
    }
    if collector.records.len() != collector.shapes.len() {
        return Err(helena::Error::Checkpoint(
            "weight inventory changed during encoding".into(),
        ));
    }
    Ok(encode_records(WEIGHTS_MAGIC, &collector.records))
}

/// Serialize `module`'s float parameters to `path` in helena's keyed weight
/// format, atomically (a reader never sees a half-written blob).
///
/// Every parameter must be F32 and finite. Other leaves fail with
/// [`Error::Checkpoint`](helena::Error::Checkpoint). The write goes
/// through [`helena_io::write_atomic`], so it stages into a sibling temp file,
/// fsyncs, and renames into place with the destination mode preserved.
pub fn save_weights<M: Module>(module: &M, path: impl AsRef<Path>) -> Result<()> {
    let buf = encode(module)?;
    helena_io::write_atomic(path, |file| file.write_all(&buf)).map_err(io_err)
}

/// Restore `skeleton`'s float parameters from a keyed blob written by
/// [`save_weights`], enforcing *exact one-to-one coverage*.
///
/// The blob is read bounded to [`MAX_WEIGHTS_BYTES`] (an oversized or
/// non-terminating file is refused before its payload is allocated), parsed into
/// keyed records, and matched against the skeleton's parameters by visit-order
/// key. A missing key, an extra key, or a dim mismatch is each a named
/// [`Error::Checkpoint`](helena::Error::Checkpoint); wrong magic or a truncated blob likewise. Read failures
/// remain [`Error::Io`](helena::Error::Io).
pub fn load_weights<M: Module>(skeleton: M, path: impl AsRef<Path>) -> Result<M> {
    let bytes = helena_io::read_bounded(path, MAX_WEIGHTS_BYTES).map_err(io_err)?;
    load_weights_from_bytes(skeleton, &bytes)
}

/// Check every declared dimension before initializing any parameter.
/// Use [`load_weights`] for skeletons whose lazy initializers change shape.
pub fn load_declared_weights<M: Module>(skeleton: M, path: impl AsRef<Path>) -> Result<M> {
    let bytes = helena_io::read_bounded(path, MAX_WEIGHTS_BYTES).map_err(io_err)?;
    load_declared_weights_from_bytes(skeleton, &bytes)
}

/// Reload a denoiser under its backbone's lazy shape contract.
pub fn load_denoiser_weights<M: Module + crate::Denoiser>(
    skeleton: M,
    path: impl AsRef<Path>,
) -> Result<M> {
    if skeleton.has_exact_lazy_shapes() {
        load_declared_weights(skeleton, path)
    } else {
        load_weights(skeleton, path)
    }
}

pub(crate) fn load_weights_from_bytes<M: Module>(skeleton: M, bytes: &[u8]) -> Result<M> {
    let parsed = parse_for(&skeleton, bytes)?;
    install(skeleton, parsed, LazyShapes::Mapped)
}

pub(crate) fn load_declared_weights_from_bytes<M: Module>(skeleton: M, bytes: &[u8]) -> Result<M> {
    let parsed = parse_for(&skeleton, bytes)?;
    load_parsed_weights(skeleton, parsed)
}

fn parse_for(skeleton: &impl Module, bytes: &[u8]) -> Result<ParsedWeights> {
    let mut inventory = WeightInventory::new();
    skeleton.visit(&mut inventory);
    parse_weights(bytes, inventory.finish()?)
}

/// Records parsed under an explicit architecture budget.
pub(crate) struct ParsedWeights(Vec<TensorRecord>);

impl ParsedWeights {
    /// Verify exact record count, sequential visit-order keys (`"0".."N"`), and
    /// tensor shapes against an architecture-derived inventory before allocating
    /// the target module skeleton.
    pub(crate) fn validate_exact_inventory(&self, expected_shapes: &[Vec<usize>]) -> Result<()> {
        if self.0.len() != expected_shapes.len() {
            return Err(helena::Error::Checkpoint(format!(
                "checkpoint contains {} tensor records, expected exact architecture count {}",
                self.0.len(),
                expected_shapes.len()
            )));
        }
        let mut by_key = std::collections::HashMap::with_capacity(self.0.len());
        for record in &self.0 {
            by_key.insert(record.key.as_str(), record.dims.as_slice());
        }
        for (idx, expected) in expected_shapes.iter().enumerate() {
            let key = idx.to_string();
            let Some(&actual) = by_key.get(key.as_str()) else {
                return Err(helena::Error::Checkpoint(format!(
                    "checkpoint is missing expected parameter key {key:?}"
                )));
            };
            if actual != expected.as_slice() {
                return Err(helena::Error::Checkpoint(format!(
                    "checkpoint parameter {key:?} has shape {actual:?}, expected {expected:?}"
                )));
            }
        }
        Ok(())
    }
}

/// Validate and materialize a weight blob before constructing its target module.
pub(crate) fn parse_weights(bytes: &[u8], limits: WeightParseLimits) -> Result<ParsedWeights> {
    parse(bytes, limits).map(ParsedWeights)
}

/// Install an already bounded and uniquely keyed record inventory.
pub(crate) fn load_parsed_weights<M: Module>(skeleton: M, parsed: ParsedWeights) -> Result<M> {
    install(skeleton, parsed, LazyShapes::Declared)
}

fn install<M: Module>(skeleton: M, parsed: ParsedWeights, shapes: LazyShapes) -> Result<M> {
    let mut installer = WeightInstaller::new(parsed.0, shapes)?;
    installer.preflight(&skeleton)?;
    let loaded = skeleton.map(&mut installer);
    installer.finish()?;
    Ok(loaded)
}

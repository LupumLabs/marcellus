use std::collections::HashSet;

use helena::{Error, Result};

/// Magic and version for the keyed weights format. Bumped from the positional
/// `HELMLP\x00\x01`: the wire format is a sanctioned pre-publish breaking change
/// (positional checkpoints do not load), so the magic distinguishes them and an
/// old blob fails closed with a clear "bad magic or version" error.
pub(super) const WEIGHTS_MAGIC: &[u8; 6] = b"HELW\x00\x02";

/// One parameter as read from a keyed blob: its key, dims, and f32 payload.
#[derive(Debug)]
pub(super) struct TensorRecord {
    pub(super) key: String,
    pub(super) dims: Vec<usize>,
    pub(super) values: Vec<f32>,
}

/// Resource and topology limits applied before record payload allocation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct WeightParseLimits {
    maximum_records: usize,
    maximum_rank: usize,
    maximum_elements: usize,
}

impl WeightParseLimits {
    pub(crate) const fn new(
        maximum_records: usize,
        maximum_rank: usize,
        maximum_elements: usize,
    ) -> Self {
        Self {
            maximum_records,
            maximum_rank,
            maximum_elements,
        }
    }
}

const MAX_KEY_BYTES: usize = 32;

/// Take `n` bytes from the cursor, or a truncation error.
pub(super) fn take<'a>(cur: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    if cur.len() < n {
        return Err(Error::Checkpoint(format!(
            "checkpoint truncated: needed {n} more bytes, have {}",
            cur.len()
        )));
    }
    let (head, tail) = cur.split_at(n);
    *cur = tail;
    Ok(head)
}

fn take_u64(cur: &mut &[u8]) -> Result<u64> {
    Ok(u64::from_le_bytes(
        take(cur, 8)?.try_into().expect("took 8 bytes"),
    ))
}

fn take_u32(cur: &mut &[u8]) -> Result<u32> {
    Ok(u32::from_le_bytes(
        take(cur, 4)?.try_into().expect("took 4 bytes"),
    ))
}

/// Parse a keyed blob under an architecture-derived allocation budget.
pub(super) fn parse(bytes: &[u8], limits: WeightParseLimits) -> Result<Vec<TensorRecord>> {
    let mut cur = bytes;
    let magic = take(&mut cur, WEIGHTS_MAGIC.len())?;
    if magic != WEIGHTS_MAGIC {
        return Err(Error::Checkpoint(
            "not a helena weight checkpoint (bad magic or version)".into(),
        ));
    }
    let declared_count = take_u64(&mut cur)?;
    if declared_count > limits.maximum_records as u64 {
        return Err(Error::Checkpoint(format!(
            "checkpoint declares {declared_count} tensor records, exceeding the architecture limit of {}; excess tensors have no matching parameter",
            limits.maximum_records
        )));
    }
    let count = usize::try_from(declared_count)
        .map_err(|_| Error::Checkpoint("checkpoint tensor count exceeds usize".into()))?;
    // Each tensor record requires at least 4 bytes (key_len) + 1 byte (rank), so cap
    // pre-allocation to what the remaining slice can physically hold.
    let initial_cap = count.min(cur.len() / 5);
    let mut records = Vec::with_capacity(initial_cap);
    let mut keys = HashSet::with_capacity(initial_cap);
    let mut total_elements = 0usize;
    for _ in 0..count {
        let key_len = usize::try_from(take_u32(&mut cur)?)
            .map_err(|_| Error::Checkpoint("checkpoint key length exceeds usize".into()))?;
        if key_len > MAX_KEY_BYTES {
            return Err(Error::Checkpoint(format!(
                "checkpoint tensor key is {key_len} bytes; limit is {MAX_KEY_BYTES}"
            )));
        }
        let key = std::str::from_utf8(take(&mut cur, key_len)?)
            .map_err(|_| Error::Checkpoint("checkpoint key is not valid UTF-8".into()))?
            .to_owned();
        if !keys.insert(key.clone()) {
            return Err(Error::Checkpoint(format!(
                "checkpoint has a duplicate tensor key {key:?}"
            )));
        }
        let rank = usize::from(take(&mut cur, 1)?[0]);
        if rank > limits.maximum_rank {
            return Err(Error::Checkpoint(format!(
                "checkpoint tensor {key:?} has rank {rank}; architecture limit is {}",
                limits.maximum_rank
            )));
        }
        let mut dims = Vec::with_capacity(rank);
        let mut count_elems = 1usize;
        for _ in 0..rank {
            let raw = take_u64(&mut cur)?;
            let d = usize::try_from(raw).map_err(|_| {
                Error::Checkpoint(format!("checkpoint dimension {raw} exceeds usize"))
            })?;
            count_elems = count_elems.checked_mul(d).ok_or_else(|| {
                Error::Checkpoint("checkpoint tensor size overflows usize".into())
            })?;
            dims.push(d);
        }
        total_elements = total_elements.checked_add(count_elems).ok_or_else(|| {
            Error::Checkpoint("checkpoint cumulative tensor size overflows usize".into())
        })?;
        if total_elements > limits.maximum_elements {
            return Err(Error::Checkpoint(format!(
                "checkpoint declares {total_elements} tensor elements, exceeding the architecture limit of {}",
                limits.maximum_elements
            )));
        }
        let byte_len = count_elems
            .checked_mul(size_of::<f32>())
            .ok_or_else(|| Error::Checkpoint("checkpoint tensor size overflows usize".into()))?;
        let raw = take(&mut cur, byte_len)?;
        let words = raw.as_chunks::<4>().0;
        let mut values = Vec::with_capacity(count_elems);
        for (index, &bytes) in words.iter().enumerate() {
            let value = f32::from_le_bytes(bytes);
            if !value.is_finite() {
                return Err(Error::Checkpoint(format!(
                    "checkpoint tensor {key:?} value {index} is not finite"
                )));
            }
            values.push(value);
        }
        records.push(TensorRecord { key, dims, values });
    }
    if !cur.is_empty() {
        return Err(Error::Checkpoint(format!(
            "checkpoint has {} unexpected trailing bytes",
            cur.len()
        )));
    }
    Ok(records)
}

/// Append one keyed tensor record (key, dims, f32 payload) to a buffer.
pub(super) fn write_record(buf: &mut Vec<u8>, key: &str, dims: &[usize], values: &[f32]) {
    buf.extend_from_slice(&(key.len() as u32).to_le_bytes());
    buf.extend_from_slice(key.as_bytes());
    buf.push(dims.len() as u8);
    for &d in dims {
        buf.extend_from_slice(&(d as u64).to_le_bytes());
    }
    for &v in values {
        buf.extend_from_slice(&v.to_le_bytes());
    }
}

/// The error a module with a non-float (integer or bool) parameter earns: helena
/// weights serialize float leaves only.
pub(super) fn non_float_error() -> Error {
    Error::Checkpoint(
        "module has a non-float (integer or bool) parameter; helena weights serialize \
         float parameters only"
            .into(),
    )
}

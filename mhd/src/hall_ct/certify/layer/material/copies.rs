//! Check all x-fastest copies against the first normal line.

#[allow(clippy::question_mark)] // Keep error propagation explicit for extraction.
pub(super) fn copies<E>(
    n: usize,
    sites: usize,
    read: impl Fn(usize, usize) -> Result<(u64, u64), E>,
) -> Result<Option<usize>, E> {
    let mut i = n;
    while i < sites {
        let (word, first) = match read(i, i % n) {
            Ok(pair) => pair,
            Err(e) => return Err(e),
        };
        if word != first {
            return Ok(Some(i));
        }
        i += 1;
    }
    Ok(None)
}

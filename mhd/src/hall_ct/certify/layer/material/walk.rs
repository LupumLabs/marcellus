//! Centered-chain traversal shared by the prepared material comparisons.

pub(super) enum WalkResult<S> {
    Even(S, S),
    Odd(S),
}

#[allow(clippy::question_mark)] // Keep Result branches explicit for extraction.
fn scan<S: Copy, E>(
    n: usize,
    start: usize,
    count: usize,
    mut state: S,
    step: impl Fn(S, usize, usize) -> Result<S, E>,
    finish: impl Fn(usize, S) -> Result<(), E>,
) -> Result<S, E> {
    let mut i = 0;
    while i < count {
        // The caller takes n from a live slice of f64, so 2 * n fits in usize.
        let center = (start + 2 * i + 1) % n;
        state = match step(state, i, center) {
            Ok(next) => next,
            Err(e) => return Err(e),
        };
        i += 1;
    }
    match finish(start, state) {
        Ok(()) => Ok(state),
        Err(e) => Err(e),
    }
}

/// Validate the first chain before starting the second from the original state.
#[allow(clippy::question_mark)] // Keep Result branches explicit for extraction.
pub(super) fn walk<S: Copy, E>(
    n: usize,
    initial: S,
    step: impl Fn(S, usize, usize) -> Result<S, E> + Copy,
    finish: impl Fn(usize, S) -> Result<(), E> + Copy,
) -> Result<WalkResult<S>, E> {
    if n.is_multiple_of(2) {
        let count = n / 2;
        let first = match scan(n, 0, count, initial, step, finish) {
            Ok(state) => state,
            Err(e) => return Err(e),
        };
        match scan(n, 1, count, initial, step, finish) {
            Ok(second) => Ok(WalkResult::Even(first, second)),
            Err(e) => Err(e),
        }
    } else {
        match scan(n, 0, n, initial, step, finish) {
            Ok(state) => Ok(WalkResult::Odd(state)),
            Err(e) => Err(e),
        }
    }
}

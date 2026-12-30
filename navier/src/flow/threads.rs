//! Work that is split into parts, each of which writes its own memory.
use std::{
    io,
    sync::{Mutex, PoisonError},
    thread::{self, Builder},
};

#[cfg(test)]
mod tests;

/// Calls `work` once on every part, on one thread for each of the `hands`. A thread
/// takes the next part when it is done with one, so the hands and the order in which
/// parts are done must not show in what is written.
///
/// With a single hand it runs here and allocates nothing.
pub(super) fn share<H: Send, P>(
    hands: &mut [H],
    parts: impl Iterator<Item = P> + Send,
    work: impl Fn(&mut H, P) + Sync,
) {
    share_on(hands, parts, work, || Ok(Builder::new()));
}

/// As [`share`], on threads from `builder`. Those that did start do all the parts if one
/// does not.
fn share_on<H: Send, P>(
    hands: &mut [H],
    parts: impl Iterator<Item = P> + Send,
    work: impl Fn(&mut H, P) + Sync,
    mut builder: impl FnMut() -> io::Result<Builder>,
) {
    let (here, others) = hands.split_first_mut().expect("there is a thread");
    let extra = parts.size_hint().1.map_or(others.len(), |upper| {
        upper.saturating_sub(1).min(others.len())
    });
    if extra == 0 {
        parts.for_each(|part| work(here, part));
        return;
    }
    let parts = Mutex::new(parts);
    let run = |hand: &mut H| {
        loop {
            // Only a panic in the iterator could poison this, and `scope` passes that on.
            let part = parts.lock().unwrap_or_else(PoisonError::into_inner).next();
            let Some(part) = part else { break };
            work(hand, part);
        }
    };
    thread::scope(|scope| {
        for hand in &mut others[..extra] {
            let start = builder().and_then(|thread| thread.spawn_scoped(scope, || run(hand)));
            if start.is_err() {
                break;
            }
        }
        run(here);
    });
}

/// How many layers of `layers` to put in a part for `hands` threads: always an even
/// number above zero, as the pressure solver needs. Several parts for each thread, as
/// they differ in speed.
pub(super) fn thickness(layers: usize, hands: usize) -> usize {
    let parts = if hands == 1 { 1 } else { 4 * hands };
    layers.div_ceil(parts).next_multiple_of(2).max(2)
}

/// Sets every entry of `table` to the `value` of its index.
pub(super) fn tabulate<H: Send, T: Send>(
    hands: &mut [H],
    table: &mut [T],
    value: impl Fn(usize) -> T + Sync,
) {
    let len = thickness(table.len(), hands.len());
    share(
        hands,
        table.chunks_mut(len).enumerate(),
        |_, (part, table)| {
            for (i, entry) in table.iter_mut().enumerate() {
                *entry = value(part * len + i);
            }
        },
    );
}

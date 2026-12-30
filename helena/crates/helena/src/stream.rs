//! Streaming synthesis contracts (PRD NFR-004).
//!
//! [`StreamSpec`] fixes geometry; [`StreamingDecoder`] opens independent
//! sessions; [`crate::laws`] checks bit-exact offline/stream equivalence.
//! Each call consumes ownership. Only emission or unchanged refusal returns
//! the session; execution failure and finish retire it. Drop abandons the tail.

use crate::error::{Error, Result};
use crate::latent::{LatentBlock, LatentKind};
use crate::seams::AudioDecoder;
use crate::signal::PcmBlock;
use crate::time::{Frames, TimeBase};

/// Constructor-fixed streaming facts, derived from the causal plan
/// ([`crate::plan`]) before any weight exists.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StreamSpec {
    block: Frames,
    lookahead: Frames,
    time_base: TimeBase,
}

impl StreamSpec {
    /// Describe a stream consuming `block` latent frames per step with
    /// `lookahead` frames of future context (`0` for a strictly causal
    /// decoder), on the given clock.
    ///
    /// Returns an error if `block` is zero.
    pub fn new(block: Frames, lookahead: Frames, time_base: TimeBase) -> Result<Self> {
        if block.get() == 0 {
            return Err(crate::error::Error::validation(
                "stream block size must be nonzero",
            ));
        }
        Ok(Self {
            block,
            lookahead,
            time_base,
        })
    }

    /// Latent frames consumed per [`StreamSession::push`].
    pub fn block(&self) -> Frames {
        self.block
    }

    /// Future context the decoder needs before emitting; `0` means strictly
    /// causal.
    pub fn lookahead(&self) -> Frames {
        self.lookahead
    }

    /// The latent clock the stream ticks on.
    pub fn time_base(&self) -> TimeBase {
        self.time_base
    }

    /// Worst-case algorithmic latency in seconds: the time to accumulate one
    /// block plus the lookahead, on this clock. Compute cost is measured, not
    /// promised, so it is deliberately absent.
    pub fn latency_seconds(&self) -> f64 {
        self.time_base.seconds(Frames(
            self.block.get().saturating_add(self.lookahead.get()),
        ))
    }
}

/// A decoder that can synthesize incrementally, block by block.
///
/// The offline path ([`AudioDecoder::decode`]) and the streaming path are
/// two views of one function: the streaming law
/// ([`crate::laws::streaming_matches_offline`]) requires their outputs to be
/// bit-identical. `spec()` is a constructor-fixed fact, never a runtime
/// negotiation.
pub trait StreamingDecoder<K: LatentKind>: AudioDecoder<K> {
    /// Per-stream decode state, minted fresh by [`open`](Self::open).
    type Session: StreamSession<K>;

    /// The stream's fixed facts (block size, lookahead, clock).
    fn spec(&self) -> StreamSpec;

    /// Open a fresh stream. Each session owns its own history; sessions are
    /// never shared, reused across streams, or valid for another decoder
    /// instance.
    fn open(&self) -> Self::Session;
}

/// The right to continue a stream, separated from the diagnostic cause.
///
/// Dropping an emitted or refused outcome abandons its session and pending tail.
#[must_use = "continue, finish, or explicitly abandon the returned session"]
#[derive(Debug)]
pub enum PushOutcome<S, R> {
    /// The block was accepted. PCM may be empty while interpolation waits.
    Emitted {
        /// Exclusive ownership of the advanced stream.
        session: S,
        /// Audio made final by this block.
        pcm: PcmBlock,
    },
    /// Preflight rejected the block without changing stream state.
    Refused {
        /// Exclusive ownership of the unchanged stream.
        session: S,
        /// Correctable input or unsupported operation; not an execution error.
        reason: R,
    },
    /// Execution failed. State may have advanced; no session or PCM is returned.
    Failed {
        /// The underlying execution failure.
        cause: Error,
    },
}

impl<S, R: Into<Error>> PushOutcome<S, R> {
    /// Abandon refused sessions and map diagnostics into the shared taxonomy.
    ///
    /// Use this at boundaries that abort on any error. Match [`Self::Refused`]
    /// directly when the caller intends to correct the request and continue.
    pub fn into_result(self) -> Result<(S, PcmBlock)> {
        match self {
            Self::Emitted { session, pcm } => Ok((session, pcm)),
            Self::Refused { reason, .. } => Err(reason.into()),
            Self::Failed { cause } => Err(cause),
        }
    }
}

/// One exclusively owned stream: push blocks in order, then drain by value.
///
/// `finish(self)` consumes the session on success or error. Ownership alone
/// does not guarantee tail delivery if the caller drops the session instead.
/// Implementations must not expose aliases or clones of mutable stream history.
///
/// A failed push leaves no capability to reuse:
///
/// ```compile_fail,E0382
/// use helena::{LatentBlock, LatentKind, PushOutcome, StreamSession};
///
/// fn reuse<K: LatentKind, S: StreamSession<K>>(session: S, block: &LatentBlock<K>) {
///     if let PushOutcome::Failed { .. } = session.push(block) {
///         let _ = session.finish();
///     }
/// }
/// ```
pub trait StreamSession<K: LatentKind>: Sized {
    /// Implementation-specific preflight diagnostics, before any mutation.
    type Refusal: std::error::Error + Into<Error>;

    /// Consume the next `spec().block` latent frames and return continuation
    /// ownership only on emission or unchanged preflight refusal.
    ///
    /// A wrong frame count must be refused, never panicked on. Once execution
    /// may mutate state, any returned error must be [`PushOutcome::Failed`].
    /// Failure does not promise rollback or tail recovery.
    fn push(self, block: &LatentBlock<K>) -> PushOutcome<Self, Self::Refusal>;

    /// Return pending audio and consume the stream, including on error.
    /// A successful tail may be empty. An error returns no tail or session.
    fn finish(self) -> Result<PcmBlock>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::time::SampleRate;
    use std::num::NonZeroU32;

    fn tb() -> TimeBase {
        TimeBase::new(
            SampleRate::try_from(48_000).unwrap(),
            NonZeroU32::new(480).unwrap(),
        )
    }

    #[test]
    fn spec_rejects_zero_block() {
        assert!(StreamSpec::new(Frames(0), Frames(0), tb()).is_err());
        assert!(StreamSpec::new(Frames(1), Frames(0), tb()).is_ok());
    }

    #[test]
    fn latency_is_block_plus_lookahead_on_the_clock() {
        // 480-sample stride at 48 kHz: 10 ms per frame.
        let spec = StreamSpec::new(Frames(4), Frames(2), tb()).unwrap();
        assert!((spec.latency_seconds() - 0.060).abs() < 1e-12);
        // Three causal frames fit the 20–60 ms morph band (PRD §12.1).
        let causal = StreamSpec::new(Frames(3), Frames(0), tb()).unwrap();
        assert!((causal.latency_seconds() - 0.030).abs() < 1e-12);
    }
}

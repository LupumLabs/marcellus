//! Clocked extents and exclusively prepared forward progress.

use super::{Frames, TimeBase, advance::bounded_end};

/// An absolute latent-frame position, distinct from a frame count.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FramePosition(u64);

impl FramePosition {
    /// Identify a position on the clock supplied by its containing span.
    pub const fn new(value: u64) -> Self {
        Self(value)
    }

    /// The absolute frame index.
    pub const fn get(self) -> u64 {
        self.0
    }
}

/// Refusal of an empty, overflowing, or out-of-range frame extent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum FrameSpanError {
    /// An admitted extent must contain at least one frame.
    #[error("a frame span must be nonempty")]
    Empty,
    /// The exclusive endpoint cannot be represented.
    #[error("frame span endpoint overflows u64")]
    EndpointOverflow,
    /// The requested prefix would pass the admitted endpoint.
    #[error("{count} frames from {position} exceed frame endpoint {end}")]
    BeyondEnd {
        /// Current absolute frame index.
        position: u64,
        /// Requested frame count.
        count: u64,
        /// Exclusive admitted endpoint.
        end: u64,
    },
}

/// A nonempty half-open frame extent on one exact clock.
///
/// This describes geometry, not permission to replay or continue a decoder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameSpan {
    time_base: TimeBase,
    start: FramePosition,
    end: FramePosition,
}

impl FrameSpan {
    /// Admit `[start, start + frames)` without truncation or wrapping.
    pub fn new(
        time_base: TimeBase,
        start: FramePosition,
        frames: Frames,
    ) -> Result<Self, FrameSpanError> {
        if frames.get() == 0 {
            return Err(FrameSpanError::Empty);
        }
        let end = bounded_end(start.get(), u64::MAX, frames.get())
            .ok_or(FrameSpanError::EndpointOverflow)?;
        Ok(Self {
            time_base,
            start,
            end: FramePosition::new(end),
        })
    }

    /// Exact clock shared by both endpoints.
    pub const fn time_base(self) -> TimeBase {
        self.time_base
    }

    /// Inclusive first frame position.
    pub const fn start(self) -> FramePosition {
        self.start
    }

    /// Exclusive final frame position.
    pub const fn end(self) -> FramePosition {
        self.end
    }

    /// Positive number of frames in this extent.
    pub const fn frames(self) -> Frames {
        Frames(self.end.get() - self.start.get())
    }
}

/// Exclusive progress through a finite frame extent.
///
/// Preparing a prefix borrows the cursor exclusively. Only committing that
/// preparation advances it. This does not make external execution transactional.
///
/// A second preparation cannot coexist with the first:
///
/// ```compile_fail,E0499
/// use helena::{FrameCursor, Frames};
/// fn overlap(cursor: &mut FrameCursor) {
///     let first = cursor.prepare(Frames(1)).unwrap();
///     let second = cursor.prepare(Frames(1)).unwrap();
///     first.commit();
///     second.commit();
/// }
/// ```
#[derive(Debug)]
pub struct FrameCursor {
    span: FrameSpan,
    next: FramePosition,
}

impl FrameCursor {
    /// Start at the extent's first frame.
    pub const fn new(span: FrameSpan) -> Self {
        Self {
            next: span.start,
            span,
        }
    }

    /// The complete admitted extent.
    pub const fn span(&self) -> FrameSpan {
        self.span
    }

    /// Next uncommitted frame, or the exclusive endpoint when exhausted.
    pub const fn position(&self) -> FramePosition {
        self.next
    }

    /// Frames still available to prepare.
    pub const fn remaining(&self) -> Frames {
        Frames(self.span.end.get() - self.next.get())
    }

    /// Reserve a positive prefix without advancing the cursor.
    pub fn prepare(&mut self, frames: Frames) -> Result<PreparedFrameStep<'_>, FrameSpanError> {
        if frames.get() == 0 {
            return Err(FrameSpanError::Empty);
        }
        let end = bounded_end(self.next.get(), self.span.end.get(), frames.get()).ok_or(
            FrameSpanError::BeyondEnd {
                position: self.next.get(),
                count: frames.get(),
                end: self.span.end.get(),
            },
        )?;
        let span = FrameSpan {
            time_base: self.span.time_base,
            start: self.next,
            end: FramePosition::new(end),
        };
        Ok(PreparedFrameStep { cursor: self, span })
    }
}

/// A prefix bound to the exact cursor that admitted it.
///
/// Drop cancels this numeric reservation. External effects are not rolled back.
/// Commit consumes the preparation, so the same prefix cannot be committed twice.
#[must_use = "commit the prepared prefix or drop it without advancing"]
#[derive(Debug)]
pub struct PreparedFrameStep<'a> {
    cursor: &'a mut FrameCursor,
    span: FrameSpan,
}

impl PreparedFrameStep<'_> {
    /// The extent whose completion permits advancement.
    pub const fn span(&self) -> FrameSpan {
        self.span
    }

    /// Advance exactly the admitted cursor and return the completed extent.
    pub fn commit(self) -> FrameSpan {
        self.cursor.next = self.span.end;
        self.span
    }
}

#[cfg(test)]
mod tests;

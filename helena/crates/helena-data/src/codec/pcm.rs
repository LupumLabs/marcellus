use std::num::NonZeroU32;

use helena::{
    AudioDecoder, AudioEncoder, ChannelLayout, Clocked, Continuous, Error, FrameSeq, Latent, Pcm,
    Result, SampleRate, TimeBase,
};

/// A frozen analytic codec that treats continuous latents as reframed PCM.
///
/// A clip's interleaved samples are packed into a `[rows, width]`
/// [`FrameSeq`], where `width = frame_size × channels` is the interleaved
/// sample count of one latent row and `frame_size` is the per-channel audio
/// frames it carries. Valid inputs round-trip exactly (it is the
/// perfect-reconstruction ceiling, PRD §16.4).
///
/// The latent clock is [`TimeBase::new(rate, frame_size)`](TimeBase::new): one
/// latent row advances `frame_size` audio frames on the PCM clock, so
/// `latent.duration ≡ pcm.duration` regardless of channel count. The kind is
/// the type parameter [`Continuous`] — the old runtime `latent_kind()` method
/// is gone, its value now carried by the type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PcmCodec {
    rate: SampleRate,
    layout: ChannelLayout,
    frame_size: NonZeroU32,
    time_base: TimeBase,
}

impl PcmCodec {
    /// Build a codec at `rate` over `layout`, packing `frame_size` per-channel
    /// audio frames into each latent row.
    ///
    /// Infallible: the interleaved row width `frame_size × channels` cannot
    /// overflow (`channels` is 1 or 2 and `frame_size` is a `u32`), and every
    /// argument already proves its own non-zero / closed-set invariant, so
    /// there is nothing left to reject.
    pub fn new(rate: SampleRate, layout: ChannelLayout, frame_size: NonZeroU32) -> Self {
        Self {
            rate,
            layout,
            frame_size,
            time_base: TimeBase::new(rate, frame_size),
        }
    }

    /// The channel layout this codec encodes and decodes.
    pub fn layout(&self) -> ChannelLayout {
        self.layout
    }

    /// Per-channel audio frames packed into each latent row.
    pub fn frame_size(&self) -> NonZeroU32 {
        self.frame_size
    }

    /// Interleaved sample count of one latent row (`frame_size × channels`):
    /// the width of the [`FrameSeq`] payload.
    pub fn row_width(&self) -> usize {
        self.frame_size.get() as usize * self.layout.channels()
    }
}

impl Clocked for PcmCodec {
    fn time_base(&self) -> TimeBase {
        self.time_base
    }
}

impl AudioEncoder<Continuous> for PcmCodec {
    fn encode(&self, pcm: &Pcm) -> Result<Latent<Continuous>> {
        if pcm.rate() != self.rate {
            return Err(Error::validation(format!(
                "pcm rate {} does not match codec rate {}",
                pcm.rate(),
                self.rate
            )));
        }
        if pcm.layout() != self.layout {
            return Err(Error::validation(format!(
                "pcm layout {} does not match codec layout {}",
                pcm.layout(),
                self.layout
            )));
        }
        let width = self.row_width();
        let len = pcm.samples().len();
        if !len.is_multiple_of(width) {
            return Err(Error::validation(format!(
                "pcm sample count {len} is not a multiple of the codec row width {width}"
            )));
        }
        let rows = len / width;
        let seq = FrameSeq::new(rows, width, pcm.samples().to_vec())?;
        Ok(Latent::new(seq, self.time_base))
    }
}

impl AudioDecoder<Continuous> for PcmCodec {
    fn decode(&self, latent: &Latent<Continuous>) -> Result<Pcm> {
        let seq = latent.repr();
        let width = self.row_width();
        // `FrameSeq` already guarantees rank-2 and dim ≥ 1, so the only thing
        // left to prove is that the row width matches this codec's stride. A
        // mismatch is a bug to surface (a generator emitting the wrong latent
        // width), so it fails closed rather than truncating or padding.
        if seq.dim() != width {
            return Err(Error::shape(
                vec![seq.frames(), width],
                vec![seq.frames(), seq.dim()],
            ));
        }
        Pcm::new(self.rate, self.layout, seq.values().to_vec())
    }
}

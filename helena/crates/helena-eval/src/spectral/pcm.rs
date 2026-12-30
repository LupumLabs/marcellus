//! Shared [`Pcm`] pair validation for the spectral reductions.
//!
//! [`Pcm`]'s own invariants — a nonzero [`SampleRate`](helena::SampleRate), a
//! closed [`ChannelLayout`](helena::ChannelLayout), whole interleaved frames,
//! and *finite samples* — hold from construction, so the non-finite-sample and
//! zero-rate rejections the previous `Waveform`-based metrics carried are gone:
//! a NaN or a zero rate is unrepresentable in a [`Pcm`], not something these
//! folds re-scan for. Only the metric's own preconditions remain — a non-empty
//! clip and a commensurate pair (same rate, layout, and frame count).

use helena::{Error, Pcm, Result};

/// Validate a reference/candidate pair and return their shared
/// `(channels, frames)`.
///
/// Returns [`Error::Validation`] if either clip is empty, or if the two clips
/// disagree on sample rate, channel layout, or frame count.
pub(super) fn validated_pair(reference: &Pcm, candidate: &Pcm) -> Result<(usize, usize)> {
    validated_pcm(reference, "reference")?;
    validated_pcm(candidate, "candidate")?;
    if reference.rate() != candidate.rate() {
        return Err(Error::validation(format!(
            "spectral distance compares clips at one sample rate; reference {} != candidate {}",
            reference.rate(),
            candidate.rate()
        )));
    }
    if reference.layout() != candidate.layout() {
        return Err(Error::validation(format!(
            "spectral distance compares clips with one channel layout; reference {} != candidate {}",
            reference.layout(),
            candidate.layout()
        )));
    }
    // Layouts agree, so equal frame counts follow from equal sample counts; the
    // check names the frame count so a length mismatch reports in frames.
    if reference.frames() != candidate.frames() {
        return Err(Error::validation(format!(
            "spectral distance compares clips of equal length; reference {} != candidate {} frames",
            reference.frames(),
            candidate.frames()
        )));
    }
    Ok((reference.channels(), reference.frames()))
}

fn validated_pcm(pcm: &Pcm, role: &str) -> Result<()> {
    if pcm.samples().is_empty() {
        return Err(Error::validation(format!("{role} clip has no samples")));
    }
    Ok(())
}

/// De-interleave one channel of a [`Pcm`] into a fresh contiguous buffer, the
/// single-channel form [`StftAnalyzer`](helena_dsp::StftAnalyzer) analyses.
pub(super) fn channel(pcm: &Pcm, ch: usize, frames: usize) -> Vec<f32> {
    let channels = pcm.channels();
    let samples = pcm.samples();
    (0..frames).map(|f| samples[f * channels + ch]).collect()
}

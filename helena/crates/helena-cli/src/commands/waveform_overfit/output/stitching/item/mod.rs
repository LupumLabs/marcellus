use helena::{Error, Result};

#[derive(Default)]
pub(super) struct StitchedItem {
    sums: Vec<f64>,
    counts: Vec<u32>,
}

impl StitchedItem {
    pub(super) fn frames(&self) -> usize {
        self.counts.len()
    }

    pub(super) fn add_window(
        &mut self,
        start_frame: usize,
        frames: usize,
        channels: usize,
        samples: &[f32],
    ) -> Result<()> {
        let end_frame = start_frame
            .checked_add(frames)
            .ok_or_else(|| Error::validation("waveform-overfit stitched window end overflows"))?;
        let expected_samples = frames
            .checked_mul(channels)
            .ok_or_else(|| Error::validation("waveform-overfit stitched window overflows usize"))?;
        if samples.len() != expected_samples {
            return Err(Error::validation(format!(
                "waveform-overfit stitched window has {} sample(s), expected {expected_samples}",
                samples.len()
            )));
        }
        let end_sample = end_frame
            .checked_mul(channels)
            .ok_or_else(|| Error::validation("waveform-overfit stitched window overflows usize"))?;
        if self.sums.len() < end_sample {
            self.sums.resize(end_sample, 0.0);
        }
        if self.counts.len() < end_frame {
            self.counts.resize(end_frame, 0);
        }

        for frame in 0..frames {
            let output_frame = start_frame + frame;
            self.counts[output_frame] =
                self.counts[output_frame].checked_add(1).ok_or_else(|| {
                    Error::validation("waveform-overfit stitched coverage count overflows")
                })?;
            let src = frame * channels;
            let dst = output_frame * channels;
            for channel in 0..channels {
                self.sums[dst + channel] += f64::from(samples[src + channel]);
            }
        }
        Ok(())
    }

    pub(super) fn append_averaged(&self, channels: usize, out: &mut Vec<f32>) -> Result<()> {
        for (frame, &count) in self.counts.iter().enumerate() {
            if count == 0 {
                let len = out.len().checked_add(channels).ok_or_else(|| {
                    Error::validation("waveform-overfit stitched output overflows usize")
                })?;
                out.resize(len, 0.0);
                continue;
            }
            let scale = f64::from(count);
            let offset = frame
                .checked_mul(channels)
                .ok_or_else(|| Error::validation("waveform-overfit stitched frame overflows"))?;
            for channel in 0..channels {
                out.push((self.sums[offset + channel] / scale) as f32);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;

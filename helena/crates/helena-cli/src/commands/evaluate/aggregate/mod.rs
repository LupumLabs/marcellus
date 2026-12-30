use std::num::NonZeroUsize;

use helena::eval::{ClusterBootstrap, WaveformQuality};
use helena::{Error, Pcm, Result};

use crate::reports::{AggregateMetrics, OptionalMetricAggregateReport, SpectralReport};

use super::spectral::SpectralAccumulator;

mod frame_counts;

pub(super) use frame_counts::EvaluatedFrameCounts;

pub(super) struct EvaluateAggregateAccumulator {
    items: usize,
    sum_generated_rms: f64,
    sum_generated_clipping_rate: f64,
    sum_generated_dc_offset_rms: f64,
    generated_crest_factor: OptionalMetricAccumulator,
    generated_zero_crossing_rate: OptionalMetricAccumulator,
    generated_normalized_first_difference_rms: OptionalMetricAccumulator,
    sum_reference_coverage: f64,
    sum_generated_coverage: f64,
    spectral: SpectralAccumulator,
}

impl EvaluateAggregateAccumulator {
    pub(super) fn standard() -> Self {
        Self {
            items: 0,
            sum_generated_rms: 0.0,
            sum_generated_clipping_rate: 0.0,
            sum_generated_dc_offset_rms: 0.0,
            generated_crest_factor: OptionalMetricAccumulator::default(),
            generated_zero_crossing_rate: OptionalMetricAccumulator::default(),
            generated_normalized_first_difference_rms: OptionalMetricAccumulator::default(),
            sum_reference_coverage: 0.0,
            sum_generated_coverage: 0.0,
            spectral: SpectralAccumulator::standard(),
        }
    }

    pub(super) fn measure_spectral(
        &mut self,
        reference: &Pcm,
        generated: &Pcm,
        frame_counts: EvaluatedFrameCounts,
    ) -> Result<Option<SpectralReport>> {
        self.spectral
            .measure_item(reference, generated, frame_counts.compared())
    }

    pub(super) fn record_item(
        &mut self,
        generated_quality: &WaveformQuality,
        frame_counts: EvaluatedFrameCounts,
    ) {
        self.items += 1;
        self.sum_generated_rms += generated_quality.rms() as f64;
        self.sum_generated_clipping_rate += generated_quality.clipping_rate() as f64;
        self.sum_generated_dc_offset_rms += generated_quality.dc_offset_rms() as f64;
        self.generated_crest_factor
            .record(generated_quality.crest_factor());
        self.generated_zero_crossing_rate
            .record(generated_quality.zero_crossing_rate());
        self.generated_normalized_first_difference_rms
            .record(generated_quality.normalized_first_difference_rms());
        self.sum_reference_coverage += frame_counts.reference_coverage();
        self.sum_generated_coverage += frame_counts.generated_coverage();
    }

    pub(super) fn finish(self, bootstrap: &ClusterBootstrap) -> Result<AggregateMetrics> {
        let items = NonZeroUsize::new(self.items).ok_or_else(|| {
            Error::validation("cannot aggregate evaluate metrics without scored items")
        })?;
        let items = items.get() as f64;
        Ok(AggregateMetrics {
            spectral: self.spectral.aggregate(bootstrap)?,
            mean_generated_rms: (self.sum_generated_rms / items) as f32,
            mean_generated_clipping_rate: (self.sum_generated_clipping_rate / items) as f32,
            mean_generated_dc_offset_rms: (self.sum_generated_dc_offset_rms / items) as f32,
            generated_crest_factor: self.generated_crest_factor.finish(),
            generated_zero_crossing_rate: self.generated_zero_crossing_rate.finish(),
            generated_normalized_first_difference_rms: self
                .generated_normalized_first_difference_rms
                .finish(),
            mean_reference_coverage: (self.sum_reference_coverage / items) as f32,
            mean_generated_coverage: (self.sum_generated_coverage / items) as f32,
        })
    }
}

#[derive(Default)]
struct OptionalMetricAccumulator {
    items: usize,
    sum: f64,
}

impl OptionalMetricAccumulator {
    fn record(&mut self, value: Option<f32>) {
        if let Some(value) = value {
            self.items += 1;
            self.sum += f64::from(value);
        }
    }

    fn finish(self) -> OptionalMetricAggregateReport {
        OptionalMetricAggregateReport {
            items_scored: self.items,
            mean: NonZeroUsize::new(self.items).map(|items| (self.sum / items.get() as f64) as f32),
        }
    }
}

#[cfg(test)]
mod tests;

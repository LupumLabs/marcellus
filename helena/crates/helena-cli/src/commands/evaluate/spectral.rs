use helena::eval::ClusterBootstrap;
use helena::{Pcm, Result};
use helena_dsp::{FrameSpec, SpectralLadder};
use helena_eval::SpectralDistance;

use crate::reports::{ConfidenceIntervalReport, SpectralAggregateReport, SpectralReport};

pub(super) struct SpectralAccumulator {
    standard: SpectralLadder,
    observations: Vec<SpectralObservation>,
}

impl SpectralAccumulator {
    pub(super) fn standard() -> Self {
        Self {
            standard: SpectralLadder::standard(),
            observations: Vec::new(),
        }
    }

    pub(super) fn measure_item(
        &mut self,
        reference: &Pcm,
        generated: &Pcm,
        frames: usize,
    ) -> Result<Option<SpectralReport>> {
        fitting_ladder(&self.standard, frames)
            .map(|ladder| -> Result<SpectralReport> {
                let reference_clip = truncate(reference, frames)?;
                let generated_clip = truncate(generated, frames)?;
                let distance =
                    SpectralDistance::measure(&reference_clip, &generated_clip, &ladder)?;
                let windows = ladder.rungs().iter().map(|r| r.window().get()).collect();
                self.observations.push(SpectralObservation::from(&distance));
                Ok(SpectralReport::new(&distance, windows))
            })
            .transpose()
    }

    pub(super) fn aggregate(
        &self,
        bootstrap: &ClusterBootstrap,
    ) -> Result<Option<SpectralAggregateReport>> {
        if self.observations.is_empty() {
            return Ok(None);
        }
        Ok(Some(SpectralAggregateReport {
            items_scored: self.observations.len(),
            total: interval(bootstrap, self.observations.iter().map(|obs| obs.total))?,
            spectral_convergence: interval(
                bootstrap,
                self.observations.iter().map(|obs| obs.spectral_convergence),
            )?,
            log_magnitude: interval(
                bootstrap,
                self.observations.iter().map(|obs| obs.log_magnitude),
            )?,
        }))
    }
}

struct SpectralObservation {
    total: f64,
    spectral_convergence: f64,
    log_magnitude: f64,
}

impl From<&SpectralDistance> for SpectralObservation {
    fn from(distance: &SpectralDistance) -> Self {
        Self {
            total: distance.total() as f64,
            spectral_convergence: distance.spectral_convergence() as f64,
            log_magnitude: distance.log_magnitude() as f64,
        }
    }
}

fn interval(
    bootstrap: &ClusterBootstrap,
    values: impl Iterator<Item = f64>,
) -> Result<ConfidenceIntervalReport> {
    let clusters: Vec<Vec<f64>> = values.map(|x| vec![x]).collect();
    Ok(ConfidenceIntervalReport::new(
        &bootstrap.measure(&clusters)?,
    ))
}

/// The standard ladder's rungs whose window fits `frames`, or `None` when even the
/// smallest window is longer than the clip.
fn fitting_ladder(standard: &SpectralLadder, frames: usize) -> Option<SpectralLadder> {
    let rungs: Vec<FrameSpec> = standard
        .rungs()
        .iter()
        .copied()
        .filter(|r| r.window().get() <= frames)
        .collect();
    SpectralLadder::new(rungs).ok()
}

fn truncate(pcm: &Pcm, frames: usize) -> Result<Pcm> {
    let channels = pcm.channels();
    let samples = pcm.samples()[..frames * channels].to_vec();
    Pcm::new(pcm.rate(), pcm.layout(), samples)
}

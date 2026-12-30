use std::time::Instant;

use helena::{Error, Result};

#[derive(Default)]
pub(super) struct ActiveRankProgressTimingState {
    encoding_started_at: Option<Instant>,
    spectrum_started_at: Option<Instant>,
    runtime_load_seconds: Option<f64>,
    encode_seconds: Option<f64>,
    spectrum_seconds: Option<f64>,
    analysis_seconds: Option<f64>,
}

impl ActiveRankProgressTimingState {
    pub(super) fn encoding_started(&mut self, command_started: Instant, now: Instant) {
        self.encoding_started_at = Some(now);
        self.runtime_load_seconds = Some(now.duration_since(command_started).as_secs_f64());
    }

    pub(super) fn spectrum_started(&mut self, now: Instant) {
        self.spectrum_started_at = Some(now);
        if let Some(started) = self.encoding_started_at {
            self.encode_seconds = Some(now.duration_since(started).as_secs_f64());
        }
    }

    pub(super) fn finished(&mut self, command_started: Instant, now: Instant) {
        if let Some(started) = self.spectrum_started_at {
            self.spectrum_seconds = Some(now.duration_since(started).as_secs_f64());
        }
        self.analysis_seconds = Some(now.duration_since(command_started).as_secs_f64());
    }

    pub(super) fn completed(&self) -> Result<CompletedActiveRankTimings> {
        let runtime_load = required_timing(
            self.runtime_load_seconds,
            "active-rank runtime load timing was not recorded",
        )?;
        let encode = required_timing(
            self.encode_seconds,
            "active-rank encode timing was not recorded",
        )?;
        let spectrum = required_timing(
            self.spectrum_seconds,
            "active-rank spectrum timing was not recorded",
        )?;
        let analysis = required_timing(
            self.analysis_seconds,
            "active-rank analysis timing was not recorded",
        )?;
        Ok(CompletedActiveRankTimings {
            runtime_load,
            encode,
            spectrum,
            analysis,
        })
    }
}

#[derive(Debug)]
pub(in crate::commands::active_rank) struct CompletedActiveRankTimings {
    pub(in crate::commands::active_rank) runtime_load: f64,
    pub(in crate::commands::active_rank) encode: f64,
    pub(in crate::commands::active_rank) spectrum: f64,
    pub(in crate::commands::active_rank) analysis: f64,
}

fn required_timing(value: Option<f64>, message: &'static str) -> Result<f64> {
    let Some(value) = value else {
        return Err(Error::validation(message));
    };
    if !value.is_finite() || value < 0.0 {
        return Err(Error::validation(format!(
            "active-rank timing must be finite and non-negative, got {value}"
        )));
    }
    Ok(value)
}

#[cfg(test)]
mod tests;

//! Original stored-word rows for optional finite-stage accuracy checking.
//!
//! This internal capture supplies no certificate or installation authority.
use super::*;
use crate::cartesian::channel3::{advection_layout::CenteredBoundary3, temporal::Temporal3};

mod rows;
mod squares;

pub use squares::{
    AccuracyRowBudget3, CompleteStageMomentumSquares3, StageMomentumSquares3,
    StageMomentumSquares3Error, StageMomentumSquares3Outcome,
};

use rows::{QuarticTerm3, RowWords3};

/// An owned polynomial capture, without authority over the prepared state.
#[allow(dead_code)] // Consumed by the subsequent bounded accuracy producer.
#[derive(Debug)]
pub(super) struct AccuracyRow3 {
    pub(super) stage: usize,
    pub(super) face: usize,
    pub(super) temporal: Temporal3,
    pub(super) timestep: u64,
    pub(super) source_time: u64,
    pub(super) stage_time: u64,
    pub(super) recorded_source_time: u64,
    pub(super) recorded_stage_time: u64,
    pub(super) volume: u64,
    terms: [QuarticTerm3; 46],
}

impl PreparedChannelTransport3<'_, '_> {
    /// Reads the actual immutable preparation. The body leaves the complete
    /// owner unchanged. Invalid stage/face inputs refuse
    /// before reading numerical words; no rounded difference enters the row.
    #[allow(dead_code)] // Selected directly by the extraction viability recipe.
    pub(super) fn accuracy_row(&self, stage: usize, face: usize) -> Option<AccuracyRow3> {
        let temporal = self.receipt.forcing.method().descriptor();
        let faces = self
            .state
            .current
            .pair
            .velocity
            .operator
            .layout
            .face_count();
        if stage >= temporal.stages() || face >= faces {
            return None;
        }
        match &self.receipt.forcing {
            ChannelForcing3::BackwardEuler(force) => {
                let op = self.state.current.pair.velocity.operator;
                let words = RowWords3::capture(
                    &op.layout,
                    &self.state.current.pair.velocity.values,
                    &self.candidate.pair.velocity.values,
                    &self.candidate.pair.velocity.values,
                    &self.candidate.pair.velocity.values,
                    &self.candidate.pair.pressure.values,
                    &force.values,
                    &op.inverse,
                    &op.rates,
                    self.receipt.timestep,
                    face,
                )?;
                Some(AccuracyRow3 {
                    stage,
                    face,
                    temporal,
                    timestep: self.receipt.timestep.to_bits(),
                    source_time: self.state.current.pair.time.to_bits(),
                    stage_time: self.candidate.pair.time.to_bits(),
                    recorded_source_time: self.receipt.times.source.to_bits(),
                    recorded_stage_time: self.receipt.times.stages[stage].to_bits(),
                    volume: op.volume.to_bits(),
                    terms: words.terms(temporal, stage),
                })
            }
            ChannelForcing3::RadauIIA {
                one_third,
                endpoint,
            } => {
                let first = self.receipt.intermediate.as_ref()?;
                if stage == 0 {
                    let op = self.state.current.pair.velocity.operator;
                    let words = RowWords3::capture(
                        &op.layout,
                        &self.state.current.pair.velocity.values,
                        &first.velocity.values,
                        &self.candidate.pair.velocity.values,
                        &first.velocity.values,
                        &first.pressure.values,
                        &one_third.values,
                        &op.inverse,
                        &op.rates,
                        self.receipt.timestep,
                        face,
                    )?;
                    Some(AccuracyRow3 {
                        stage,
                        face,
                        temporal,
                        timestep: self.receipt.timestep.to_bits(),
                        source_time: self.state.current.pair.time.to_bits(),
                        stage_time: first.time.to_bits(),
                        recorded_source_time: self.receipt.times.source.to_bits(),
                        recorded_stage_time: self.receipt.times.stages[stage].to_bits(),
                        volume: op.volume.to_bits(),
                        terms: words.terms(temporal, stage),
                    })
                } else {
                    let op = self.state.current.pair.velocity.operator;
                    let words = RowWords3::capture(
                        &op.layout,
                        &self.state.current.pair.velocity.values,
                        &first.velocity.values,
                        &self.candidate.pair.velocity.values,
                        &self.candidate.pair.velocity.values,
                        &self.candidate.pair.pressure.values,
                        &endpoint.values,
                        &op.inverse,
                        &op.rates,
                        self.receipt.timestep,
                        face,
                    )?;
                    Some(AccuracyRow3 {
                        stage,
                        face,
                        temporal,
                        timestep: self.receipt.timestep.to_bits(),
                        source_time: self.state.current.pair.time.to_bits(),
                        stage_time: self.candidate.pair.time.to_bits(),
                        recorded_source_time: self.receipt.times.source.to_bits(),
                        recorded_stage_time: self.receipt.times.stages[stage].to_bits(),
                        volume: op.volume.to_bits(),
                        terms: words.terms(temporal, stage),
                    })
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;

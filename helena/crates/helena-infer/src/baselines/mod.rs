use std::collections::HashSet;
use std::f32::consts::TAU;
use std::num::{NonZeroU32, NonZeroUsize};

use helena::{ChannelLayout, Error, Pcm, Result, SampleRate, Tensor};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};

/// Upper bound for built-in rule-based baseline output.
pub const MAX_RULE_BASED_SONIFICATION_FRAMES: usize = 10_000_000;

/// Built-in comparison systems that do not require training.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
#[non_exhaustive]
pub enum EvalBaselineSystem {
    /// The aligned target audio after a codec encode/decode round trip.
    ReconstructionCeiling,
    /// Another item's target audio, paired deterministically with this source item.
    RandomPairing,
    /// A deterministic hand-authored source-data sonification.
    RuleBasedSonification,
    /// The paired target audio for the nearest non-self source item.
    NearestNeighborRetrieval,
}

impl EvalBaselineSystem {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ReconstructionCeiling => "reconstruction-ceiling",
            Self::RandomPairing => "random-pairing",
            Self::RuleBasedSonification => "rule-based-sonification",
            Self::NearestNeighborRetrieval => "nearest-neighbor-retrieval",
        }
    }

    /// Whether this system reuses paired target audio as its output source.
    pub const fn uses_target_audio(self) -> bool {
        match self {
            Self::ReconstructionCeiling | Self::RandomPairing | Self::NearestNeighborRetrieval => {
                true
            }
            Self::RuleBasedSonification => false,
        }
    }

    /// Whether this system needs source tensors before output rendering.
    pub const fn uses_source_data(self) -> bool {
        match self {
            Self::RuleBasedSonification | Self::NearestNeighborRetrieval => true,
            Self::ReconstructionCeiling | Self::RandomPairing => false,
        }
    }
}

/// Deterministic source-item to target-item assignments for baseline systems.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvalBaselinePlan {
    item_count: usize,
    systems: Vec<EvalBaselineSystem>,
    random_targets: Option<Vec<usize>>,
    nearest_neighbor_targets: Option<Vec<usize>>,
}

impl EvalBaselinePlan {
    /// Build a plan over a closed item set.
    ///
    /// `RandomPairing` is represented as a derangement, so a random baseline can
    /// never pair an item with its own target. The seed fixes the derangement for
    /// reproducible study artifacts.
    pub fn new(
        item_count: usize,
        systems: Vec<EvalBaselineSystem>,
        random_seed: u64,
    ) -> Result<Self> {
        Self::build(item_count, systems, random_seed, None)
    }

    /// Build a plan over a closed item set with source-space nearest neighbors.
    ///
    /// `NearestNeighborRetrieval` is represented as one non-self nearest target
    /// per item. Ties are broken by manifest order so repeated runs produce the
    /// same study cells.
    pub fn new_with_source_tensors(
        item_count: usize,
        systems: Vec<EvalBaselineSystem>,
        random_seed: u64,
        source_tensors: &[Tensor],
    ) -> Result<Self> {
        Self::build(item_count, systems, random_seed, Some(source_tensors))
    }

    fn build(
        item_count: usize,
        systems: Vec<EvalBaselineSystem>,
        random_seed: u64,
        source_tensors: Option<&[Tensor]>,
    ) -> Result<Self> {
        if item_count == 0 {
            return Err(Error::validation(
                "baseline plan needs at least one manifest item",
            ));
        }
        if systems.is_empty() {
            return Err(Error::validation(
                "baseline plan needs at least one baseline system",
            ));
        }
        reject_duplicate_systems(&systems)?;
        let needs_random = systems.contains(&EvalBaselineSystem::RandomPairing);
        let random_targets = needs_random
            .then(|| derangement(item_count, random_seed))
            .transpose()?;
        let needs_nearest = systems.contains(&EvalBaselineSystem::NearestNeighborRetrieval);
        let nearest_neighbor_targets = if needs_nearest {
            let sources = source_tensors.ok_or_else(|| {
                Error::validation("nearest-neighbor retrieval baseline needs source tensors")
            })?;
            Some(nearest_neighbors(item_count, sources)?)
        } else {
            None
        };
        Ok(Self {
            item_count,
            systems,
            random_targets,
            nearest_neighbor_targets,
        })
    }

    pub fn systems(&self) -> &[EvalBaselineSystem] {
        &self.systems
    }

    /// Target item assigned to `source_index` for `system`.
    pub fn target_index(&self, system: EvalBaselineSystem, source_index: usize) -> Result<usize> {
        if source_index >= self.item_count {
            return Err(Error::validation(format!(
                "source item index {source_index} is outside baseline plan of {} items",
                self.item_count
            )));
        }
        if !self.systems.contains(&system) {
            return Err(Error::validation(format!(
                "baseline system {:?} was not included in the plan",
                system
            )));
        }
        match system {
            EvalBaselineSystem::ReconstructionCeiling => Ok(source_index),
            EvalBaselineSystem::RandomPairing => self
                .random_targets
                .as_ref()
                .map(|targets| targets[source_index])
                .ok_or_else(|| Error::validation("random-pairing baseline was not planned")),
            EvalBaselineSystem::RuleBasedSonification => Ok(source_index),
            EvalBaselineSystem::NearestNeighborRetrieval => self
                .nearest_neighbor_targets
                .as_ref()
                .map(|targets| targets[source_index])
                .ok_or_else(|| {
                    Error::validation("nearest-neighbor retrieval baseline was not planned")
                }),
        }
    }
}

/// Deterministic source-tensor to waveform rule for the no-training sonification baseline.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RuleBasedSonificationSpec {
    sample_rate: NonZeroU32,
    frames: NonZeroUsize,
}

impl RuleBasedSonificationSpec {
    /// Build a bounded mono sonification request.
    pub fn new(sample_rate: u32, frames: usize) -> Result<Self> {
        let sample_rate = NonZeroU32::new(sample_rate)
            .ok_or_else(|| Error::validation("rule-based sonification needs a sample rate"))?;
        let frames = NonZeroUsize::new(frames)
            .ok_or_else(|| Error::validation("rule-based sonification needs at least one frame"))?;
        if frames.get() > MAX_RULE_BASED_SONIFICATION_FRAMES {
            return Err(Error::validation(format!(
                "rule-based sonification expands to {} frame(s), limit is {MAX_RULE_BASED_SONIFICATION_FRAMES}",
                frames
            )));
        }
        Ok(Self {
            sample_rate,
            frames,
        })
    }

    pub fn sample_rate(self) -> u32 {
        self.sample_rate.get()
    }

    pub fn frames(self) -> usize {
        self.frames.get()
    }

    /// Render a deterministic mono [`Pcm`] clip from one source item.
    ///
    /// The flat tensor payload is normalized by max absolute value, then mapped to
    /// oscillator pitch and gain. This is an interpretation anchor, not a quality
    /// model.
    pub fn sonify(self, source: &Tensor) -> Result<Pcm> {
        let controls = normalized_controls(source)?;
        let mut samples = Vec::with_capacity(self.frames());
        let mut phase = 0.0f32;
        let (low_hz, high_hz) = frequency_bounds(self.sample_rate());

        for frame in 0..self.frames() {
            let control = interpolated_control(&controls, frame, self.frames());
            let pitch_pos = (control + 1.0) * 0.5;
            let frequency = low_hz * (high_hz / low_hz).powf(pitch_pos);
            phase = (phase + TAU * frequency / self.sample_rate() as f32) % TAU;
            let gain = (0.12 + 0.28 * control.abs())
                * fade_envelope(frame, self.frames(), self.sample_rate());
            samples.push(phase.sin() * gain);
        }

        Pcm::new(
            SampleRate::new(self.sample_rate),
            ChannelLayout::Mono,
            samples,
        )
    }
}

fn normalized_controls(source: &Tensor) -> Result<Vec<f32>> {
    if source.is_empty() {
        return Err(Error::validation(
            "rule-based sonification needs a non-empty source tensor",
        ));
    }
    let mut max_abs = 0.0f32;
    for (index, &value) in source.data().iter().enumerate() {
        if !value.is_finite() {
            return Err(Error::validation(format!(
                "rule-based sonification source value {index} is not finite"
            )));
        }
        max_abs = max_abs.max(value.abs());
    }
    if max_abs == 0.0 {
        return Ok(vec![0.0; source.len()]);
    }
    Ok(source
        .data()
        .iter()
        .map(|value| (value / max_abs).clamp(-1.0, 1.0))
        .collect())
}

fn interpolated_control(controls: &[f32], frame: usize, frames: usize) -> f32 {
    if controls.len() == 1 || frames == 1 {
        return controls[0];
    }
    let position = (frame as f64) * ((controls.len() - 1) as f64) / ((frames - 1) as f64);
    let lo = (position.floor() as usize).min(controls.len() - 1);
    let hi = (lo + 1).min(controls.len() - 1);
    let frac = (position - lo as f64).clamp(0.0, 1.0) as f32;
    controls[lo] * (1.0 - frac) + controls[hi] * frac
}

fn frequency_bounds(sample_rate: u32) -> (f32, f32) {
    let high = (sample_rate as f32 * 0.45).clamp(f32::EPSILON, 2_000.0);
    (high * 0.25, high)
}

fn fade_envelope(frame: usize, frames: usize, sample_rate: u32) -> f32 {
    let fade_frames = ((sample_rate as f32 * 0.005).round() as usize).min(frames / 2);
    if fade_frames == 0 {
        return 1.0;
    }
    let edge_distance = frame.min(frames - 1 - frame);
    if edge_distance >= fade_frames {
        1.0
    } else {
        edge_distance as f32 / fade_frames as f32
    }
}

fn reject_duplicate_systems(systems: &[EvalBaselineSystem]) -> Result<()> {
    let mut seen = HashSet::with_capacity(systems.len());
    for &system in systems {
        if !seen.insert(system) {
            return Err(Error::validation(format!(
                "duplicate baseline system {}",
                system.as_str()
            )));
        }
    }
    Ok(())
}

fn derangement(item_count: usize, seed: u64) -> Result<Vec<usize>> {
    if item_count < 2 {
        return Err(Error::validation(
            "random-pairing baseline needs at least two manifest items",
        ));
    }

    let mut rng = StdRng::seed_from_u64(seed);
    let mut targets: Vec<usize> = (0..item_count).collect();
    for i in (1..item_count).rev() {
        let j = rng.random_range(0..=i);
        targets.swap(i, j);
    }
    for i in 0..item_count {
        if targets[i] == i {
            let j = if i + 1 == item_count { 0 } else { i + 1 };
            targets.swap(i, j);
        }
    }

    debug_assert!(targets.iter().enumerate().all(|(i, &target)| i != target));
    Ok(targets)
}

fn nearest_neighbors(item_count: usize, sources: &[Tensor]) -> Result<Vec<usize>> {
    if item_count < 2 {
        return Err(Error::validation(
            "nearest-neighbor retrieval baseline needs at least two manifest items",
        ));
    }
    if sources.len() != item_count {
        return Err(Error::validation(format!(
            "nearest-neighbor retrieval source count {} does not match manifest item count {item_count}",
            sources.len()
        )));
    }

    let expected_shape = validate_source_tensor(&sources[0], 0)?;
    for (index, source) in sources.iter().enumerate().skip(1) {
        let shape = validate_source_tensor(source, index)?;
        if shape != expected_shape {
            return Err(Error::validation(format!(
                "nearest-neighbor retrieval source tensors must share a shape; item 0 has {:?}, item {index} has {:?}",
                expected_shape, shape
            )));
        }
    }

    let mut targets = Vec::with_capacity(item_count);
    for source_index in 0..item_count {
        let mut best: Option<(usize, f64)> = None;
        for target_index in 0..item_count {
            if target_index == source_index {
                continue;
            }
            let distance = squared_distance(&sources[source_index], &sources[target_index]);
            match best {
                Some((best_index, best_distance))
                    if distance > best_distance
                        || (distance == best_distance && target_index >= best_index) => {}
                _ => best = Some((target_index, distance)),
            }
        }
        let (target, _) = best.expect("item_count >= 2 leaves at least one non-self target");
        targets.push(target);
    }

    debug_assert!(targets.iter().enumerate().all(|(i, &target)| i != target));
    Ok(targets)
}

fn validate_source_tensor(source: &Tensor, index: usize) -> Result<&[usize]> {
    if source.is_empty() {
        return Err(Error::validation(format!(
            "nearest-neighbor retrieval source item {index} is empty"
        )));
    }
    for (value_index, value) in source.data().iter().enumerate() {
        if !value.is_finite() {
            return Err(Error::validation(format!(
                "nearest-neighbor retrieval source item {index} value {value_index} is not finite"
            )));
        }
    }
    Ok(source.shape())
}

fn squared_distance(a: &Tensor, b: &Tensor) -> f64 {
    a.data()
        .iter()
        .zip(b.data())
        .map(|(&x, &y)| {
            let delta = x as f64 - y as f64;
            delta * delta
        })
        .sum()
}

#[cfg(test)]
mod tests;

use std::num::NonZeroU64;
use std::path::Path;

use burn::module::Module;
use helena::{Error, RecipeFingerprint, Result};
use helena_dsp::HaarBand;
use helena_model::{
    HaarMacroPriorCheckpointMeta, HaarMacroPriorConfig, HaarMacroPriorObjectiveProfile,
    HaarMacroPriorSource, HaarMacroStochasticPhysicalSupport, HaarPhysicalGainBounds,
};

use super::VaeTrainingBackend;
use crate::detail::{
    FactorizedPhysicalHaarObjective, HaarMacroInnovationSeed, HaarMacroPriorBatch,
    HaarMacroPriorTargetTokens, HaarMacroPriorTrainer, HaarMacroPriorTrainerConfig,
    HaarMacroPriorTrainerObjective, PhysicalHaarEnergyFirstDifferenceScoreObjective,
    PhysicalHaarEnergyScoreObjective, PhysicalHaarEnergyVariogramScoreObjective,
    freeze_haar_macro_prior_suffix,
};
use crate::metrics::RunMetrics;
use crate::runtime::FrozenHaarMacroAttentionCorpus;
use crate::trainer::{
    CheckpointSchedule, NoTrainProgress, SaveCheckpoint, SynchronizedTrainStep, TrainProgress,
    TrainStep, TrainStepMetrics, Trainer,
};

/// Host-owned teacher-forced examples bound to one exact attention checkpoint.
pub struct FrozenHaarMacroPriorCorpus {
    source: HaarMacroPriorSource,
    batches: Vec<HaarMacroPriorBatch>,
    target_tokens: HaarMacroPriorTargetTokens,
}

type StochasticTargetLocation = (usize, HaarBand, usize, usize, f32);

struct StochasticTargetViolations {
    support: HaarMacroStochasticPhysicalSupport,
    by_band: [usize; 4],
    non_finite_count: usize,
    first_non_finite: Option<StochasticTargetLocation>,
    worst_finite: Option<StochasticTargetLocation>,
}

impl StochasticTargetViolations {
    const fn new(support: HaarMacroStochasticPhysicalSupport) -> Self {
        Self {
            support,
            by_band: [0; 4],
            non_finite_count: 0,
            first_non_finite: None,
            worst_finite: None,
        }
    }

    fn observe(&mut self, target: usize, band: HaarBand, lane: usize, frame: usize, value: f32) {
        let location = (target, band, lane, frame, value);
        if !value.is_finite() {
            self.by_band[band.index()] += 1;
            self.non_finite_count += 1;
            self.first_non_finite.get_or_insert(location);
        } else if value.abs() >= self.support.limit() {
            self.by_band[band.index()] += 1;
            if self
                .worst_finite
                .is_none_or(|(_, _, _, _, worst)| value.abs() > worst.abs())
            {
                self.worst_finite = Some(location);
            }
        }
    }

    fn validate(self) -> Result<()> {
        let total = self.by_band.iter().sum::<usize>();
        if total == 0 {
            return Ok(());
        }
        let finite_evidence = self.worst_finite.map_or_else(
            || "no finite support violations".to_owned(),
            |location| {
                format!(
                    "worst finite target {} {:?} lane {} frame {} is {}",
                    location.0, location.1, location.2, location.3, location.4
                )
            },
        );
        let non_finite_evidence = self.first_non_finite.map_or_else(
            || "non-finite=0".to_owned(),
            |location| {
                format!(
                    "non-finite={}, first target {} {:?} lane {} frame {} is {}",
                    self.non_finite_count,
                    location.0,
                    location.1,
                    location.2,
                    location.3,
                    location.4
                )
            },
        );
        Err(Error::validation(format!(
            "macro prior stochastic physical corpus has {total} invalid value(s) for open (-{limit}, {limit}) support; {finite_evidence}; {non_finite_evidence}; violations by band Low={}, LowMid={}, HighMid={}, High={}",
            self.by_band[HaarBand::Low.index()],
            self.by_band[HaarBand::LowMid.index()],
            self.by_band[HaarBand::HighMid.index()],
            self.by_band[HaarBand::High.index()],
            limit = self.support.limit(),
        )))
    }
}

impl FrozenHaarMacroPriorCorpus {
    /// Exact macro-attention checkpoint conditioning every prefix.
    pub const fn source(&self) -> &HaarMacroPriorSource {
        &self.source
    }

    /// Trailing next-token examples selected from each excerpt.
    pub const fn target_tokens(&self) -> HaarMacroPriorTargetTokens {
        self.target_tokens
    }

    /// Frozen source-bound training examples.
    pub fn batches(&self) -> &[HaarMacroPriorBatch] {
        &self.batches
    }

    /// Derive and preflight the factorized topology's physical gain bounds.
    pub fn validate_factorized_physical_gain_bounds(&self) -> Result<HaarPhysicalGainBounds> {
        let normalization = &self.source.attention().source.probe().normalization;
        let bounds = HaarPhysicalGainBounds::from_normalization(normalization)?;
        for (index, batch) in self.batches.iter().enumerate() {
            batch
                .validate_physical_gain_bounds(normalization, &bounds)
                .map_err(|error| {
                    Error::validation(format!(
                        "macro prior physical target {index} violates factorized gain bounds: {error}"
                    ))
                })?;
        }
        Ok(bounds)
    }

    /// Preflight every stochastic physical target against the topology's open cap.
    pub fn validate_stochastic_physical_targets(&self, config: HaarMacroPriorConfig) -> Result<()> {
        let support = config.stochastic_physical_support().ok_or_else(|| {
            Error::validation("stochastic target preflight requires a stochastic physical topology")
        })?;
        let normalization = &self.source.attention().source.probe().normalization;
        let mut violations = StochasticTargetViolations::new(support);
        for (index, batch) in self.batches.iter().enumerate() {
            batch
                .try_for_each_stochastic_physical_target(
                    normalization,
                    |band, lane, frame, value| {
                        violations.observe(index, band, lane, frame, value);
                        Ok(())
                    },
                )
                .map_err(|error| {
                    Error::validation(format!(
                        "macro prior physical target {index} cannot be scanned for stochastic output bounds: {error}"
                    ))
                })?;
        }
        violations.validate()
    }
}

/// Authenticate attention and select every target in a trailing suffix.
pub fn freeze_trained_haar_macro_prior_corpus(
    attention_dir: impl AsRef<Path>,
    attention_recipe: &RecipeFingerprint,
    attention_corpus: &FrozenHaarMacroAttentionCorpus,
    target_tokens: HaarMacroPriorTargetTokens,
) -> Result<FrozenHaarMacroPriorCorpus> {
    if attention_corpus.batches().is_empty() {
        return Err(Error::validation(
            "a macro prior corpus needs at least one attention batch",
        ));
    }
    let attention_dir = attention_dir.as_ref();
    let meta = helena_model::HaarMacroAttentionCheckpointMeta::load_from_dir(attention_dir)?;
    meta.provenance.verify_recipe(attention_recipe)?;
    if meta.source.identity()? != attention_corpus.source().identity()? {
        return Err(Error::validation(
            "macro prior attention checkpoint does not match the frozen teacher corpus",
        ));
    }
    let source = HaarMacroPriorSource::new(meta)?;
    source.verify_checkpoint(attention_dir)?;

    let total = attention_corpus
        .batches()
        .len()
        .checked_mul(target_tokens.get())
        .ok_or_else(|| Error::validation("macro prior corpus size overflows usize"))?;
    let mut batches = Vec::new();
    batches.try_reserve_exact(total).map_err(|error| {
        Error::validation(format!("cannot allocate macro prior corpus: {error}"))
    })?;
    for (index, batch) in attention_corpus.batches().iter().enumerate() {
        let selected =
            freeze_haar_macro_prior_suffix(batch, &source, target_tokens).map_err(|error| {
                Error::validation(format!(
                    "macro prior attention batch {index} failed suffix selection: {error}"
                ))
            })?;
        batches.extend(selected);
    }
    Ok(FrozenHaarMacroPriorCorpus {
        source,
        batches,
        target_tokens,
    })
}

/// Fully specified prior-only likelihood training run.
pub struct HaarMacroPriorTrainSpec<'a> {
    /// Authenticated host-owned teacher-forced corpus.
    pub corpus: &'a FrozenHaarMacroPriorCorpus,
    /// Directory containing the exact attention checkpoint bound by `corpus`.
    pub attention_dir: &'a Path,
    /// Directory containing the Haar teacher authenticated by macro attention.
    pub teacher_dir: &'a Path,
    /// Optimizer policy for the prior head.
    pub trainer: HaarMacroPriorTrainerConfig,
    /// Prediction and uncertainty topology trained by this run.
    pub prior_config: HaarMacroPriorConfig,
    /// Persisted loss contract and its required runtime capability.
    pub objective: HaarMacroPriorObjectiveProfile,
    /// Total optimizer steps.
    pub max_steps: NonZeroU64,
    /// Loss-sample cadence.
    pub log_every: NonZeroU64,
    /// Backend initialization and stochastic innovation seed.
    pub seed: u64,
    /// Concrete optimization backend.
    pub backend: VaeTrainingBackend,
    /// Checkpoint cadence and prior recipe.
    pub checkpoints: CheckpointSchedule,
    /// Run identifier recorded in metrics and checkpoint provenance.
    pub run_id: String,
}

/// Train a source-bound macro prior with no progress callbacks.
pub fn train_haar_macro_prior(spec: HaarMacroPriorTrainSpec<'_>) -> Result<RunMetrics> {
    train_haar_macro_prior_with_progress(spec, &NoTrainProgress)
}

/// Train through the generic checkpointed runner.
pub fn train_haar_macro_prior_with_progress(
    spec: HaarMacroPriorTrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    if spec.corpus.batches().is_empty() {
        return Err(Error::validation(
            "a macro prior training run needs at least one frozen batch",
        ));
    }
    if spec.objective == HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1 {
        spec.corpus.validate_factorized_physical_gain_bounds()?;
    }
    if matches!(
        spec.objective,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
            | HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
            | HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1
    ) {
        spec.corpus
            .validate_stochastic_physical_targets(spec.prior_config)?;
    }
    spec.corpus.source().verify_checkpoint(spec.attention_dir)?;
    let trainer = init_macro_prior_trainer(&spec)?;
    trainer.validate_batches(spec.corpus.batches())?;
    let mut trainer = CheckpointingHaarMacroPriorTrainer {
        trainer,
        source: spec.corpus.source().clone(),
    };
    Trainer::new(spec.max_steps, spec.log_every).run_with_checkpoints_and_progress(
        &mut trainer,
        spec.corpus.batches(),
        spec.run_id,
        &spec.checkpoints,
        progress,
    )
}

fn init_macro_prior_trainer(spec: &HaarMacroPriorTrainSpec<'_>) -> Result<HaarMacroPriorTrainer> {
    let device = spec.backend.device()?;
    device.seed(spec.seed);
    let context = spec
        .corpus
        .source()
        .load_context(spec.attention_dir, &device)?;
    let objective = match spec.objective {
        HaarMacroPriorObjectiveProfile::GaussianNllV1 => {
            HaarMacroPriorTrainerObjective::GaussianNll
        }
        HaarMacroPriorObjectiveProfile::CodeMseV1 => HaarMacroPriorTrainerObjective::CodeMse,
        HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1 => {
            let teacher = spec
                .corpus
                .source()
                .attention()
                .source
                .load_teacher(spec.teacher_dir, &device)?;
            HaarMacroPriorTrainerObjective::DecodedPhysicalMse(Box::new(teacher.into_decoder()))
        }
        HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1 => {
            let teacher = spec
                .corpus
                .source()
                .attention()
                .source
                .load_teacher(spec.teacher_dir, &device)?;
            HaarMacroPriorTrainerObjective::DeployedOneStepPhysicalMse(Box::new(
                teacher.into_decoder(),
            ))
        }
        HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1 => {
            HaarMacroPriorTrainerObjective::DirectPhysicalHaarMse(Box::new(
                spec.corpus
                    .source()
                    .attention()
                    .source
                    .probe()
                    .normalization
                    .clone(),
            ))
        }
        HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1 => {
            let normalization = spec
                .corpus
                .source()
                .attention()
                .source
                .probe()
                .normalization
                .clone();
            HaarMacroPriorTrainerObjective::FactorizedPhysicalHaarMse(Box::new(
                FactorizedPhysicalHaarObjective::new(normalization)?,
            ))
        }
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1 => {
            let normalization = spec
                .corpus
                .source()
                .attention()
                .source
                .probe()
                .normalization
                .clone();
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(Box::new(
                PhysicalHaarEnergyScoreObjective::new(
                    normalization,
                    HaarMacroInnovationSeed::new(spec.seed),
                ),
            ))
        }
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1 => {
            let normalization = spec
                .corpus
                .source()
                .attention()
                .source
                .probe()
                .normalization
                .clone();
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyVariogramScore(Box::new(
                PhysicalHaarEnergyVariogramScoreObjective::new(
                    normalization,
                    HaarMacroInnovationSeed::new(spec.seed),
                )?,
            ))
        }
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1 => {
            let normalization = spec
                .corpus
                .source()
                .attention()
                .source
                .probe()
                .normalization
                .clone();
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyFirstDifferenceScore(Box::new(
                PhysicalHaarEnergyFirstDifferenceScoreObjective::new(
                    normalization,
                    HaarMacroInnovationSeed::new(spec.seed),
                ),
            ))
        }
    };
    // Loading frozen parameters can advance the device RNG differently for each objective.
    device.seed(spec.seed);
    spec.trainer.init(context, spec.prior_config, objective)
}

struct CheckpointingHaarMacroPriorTrainer {
    trainer: HaarMacroPriorTrainer,
    source: HaarMacroPriorSource,
}

impl TrainStep for CheckpointingHaarMacroPriorTrainer {
    type Batch = HaarMacroPriorBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        self.trainer.train_step(batch)
    }
}

impl SynchronizedTrainStep for CheckpointingHaarMacroPriorTrainer {
    fn synchronize(&self) -> Result<()> {
        self.trainer.synchronize()
    }
}

impl SaveCheckpoint for CheckpointingHaarMacroPriorTrainer {
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<helena_model::CheckpointMeta> {
        let meta = HaarMacroPriorCheckpointMeta::save_prior(
            dir,
            &self.trainer.prior().valid(),
            self.trainer.objective(),
            self.source.clone(),
            run_id,
            step,
            *recipe,
        )?;
        Ok(meta.provenance)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn seeded_prior_weights_are_independent_of_the_objective() {
        use crate::detail::freeze_haar_macro_attention_batch;
        use crate::detail::macro_attention_tests::{corpus, published_teacher_in, recipe};
        use HaarMacroPriorObjectiveProfile as Objective;

        crate::runtime::with_fresh_device(|_| {
            let teacher_dir = tempfile::tempdir().unwrap();
            let attention_dir = tempfile::tempdir().unwrap();
            let output = tempfile::tempdir().unwrap();
            let data = corpus(2_048);
            let (source, teacher) =
                published_teacher_in(&teacher_dir, data.normalization().clone(), 17);
            let batch = freeze_haar_macro_attention_batch(&teacher, &data.batches()[0]).unwrap();
            let decoder = teacher.into_decoder();
            let attention = decoder.init_attention(Default::default()).unwrap();
            let meta = helena_model::HaarMacroAttentionCheckpointMeta::save_attention(
                attention_dir.path(),
                &attention,
                source,
                "attention",
                1,
                recipe('c'),
            )
            .unwrap();
            let source = HaarMacroPriorSource::new(meta).unwrap();
            let target_tokens = HaarMacroPriorTargetTokens::new(1).unwrap();
            let corpus = FrozenHaarMacroPriorCorpus {
                batches: freeze_haar_macro_prior_suffix(&batch, &source, target_tokens).unwrap(),
                source,
                target_tokens,
            };
            let weights = |seed, objective| {
                let step = NonZeroU64::MIN;
                let trainer = init_macro_prior_trainer(&HaarMacroPriorTrainSpec {
                    corpus: &corpus,
                    attention_dir: attention_dir.path(),
                    teacher_dir: teacher_dir.path(),
                    trainer: HaarMacroPriorTrainerConfig::new(1e-3),
                    prior_config: HaarMacroPriorConfig::deterministic_location_mlp_256_v1(),
                    objective,
                    max_steps: step,
                    log_every: step,
                    seed,
                    backend: VaeTrainingBackend::Cpu,
                    checkpoints: CheckpointSchedule::new(output.path(), step, recipe('d')).unwrap(),
                    run_id: "seeded-prior".into(),
                })
                .unwrap();
                assert_eq!(trainer.objective(), objective);
                let path = output.path().join("prior.helw");
                helena_model::save_weights(trainer.prior(), &path).unwrap();
                helena::provenance::sha256_hex(&std::fs::read(path).unwrap())
            };

            let code = weights(23, Objective::CodeMseV1);
            assert_eq!(code, weights(23, Objective::DecodedPhysicalMseV1));
            assert_eq!(code, weights(23, Objective::DeployedOneStepPhysicalMseV1));
            assert_ne!(code, weights(24, Objective::CodeMseV1));
        });
    }

    #[test]
    fn stochastic_target_violations_report_full_band_counts_and_worst_value() {
        let mut violations =
            StochasticTargetViolations::new(HaarMacroStochasticPhysicalSupport::Cap8V1);
        violations.observe(0, HaarBand::Low, 0, 1, 7.9);
        violations.observe(1, HaarBand::LowMid, 0, 2, 8.1);
        violations.observe(2, HaarBand::LowMid, 1, 3, -9.2);
        violations.observe(3, HaarBand::High, 0, 4, f32::NAN);

        let error = violations.validate().unwrap_err().to_string();
        assert!(error.contains("3 invalid value(s)"));
        assert!(error.contains("worst finite target 2 LowMid lane 1 frame 3 is -9.2"));
        assert!(error.contains("non-finite=1, first target 3 High lane 0 frame 4 is NaN"));
        assert!(error.contains("Low=0, LowMid=2, HighMid=0, High=1"));
    }

    #[test]
    fn stochastic_target_violations_report_non_finite_only_corpora() {
        let mut violations =
            StochasticTargetViolations::new(HaarMacroStochasticPhysicalSupport::Cap8V1);
        violations.observe(4, HaarBand::HighMid, 1, 17, f32::INFINITY);

        let error = violations.validate().unwrap_err().to_string();
        assert!(error.contains("no finite support violations"));
        assert!(error.contains("non-finite=1, first target 4 HighMid lane 1 frame 17 is inf"));
    }

    #[test]
    fn stochastic_target_violations_accept_an_interior_corpus() {
        let mut violations =
            StochasticTargetViolations::new(HaarMacroStochasticPhysicalSupport::Cap8V1);
        violations.observe(0, HaarBand::Low, 0, 0, -7.999);
        violations.observe(0, HaarBand::High, 1, 255, 7.999);

        assert!(violations.validate().is_ok());
    }
}

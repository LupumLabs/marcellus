use helena::eval::{
    BradleyTerry, RankAgreementIntervals, Reliability, SoftPairwiseAccuracyInterval,
};
use serde::Serialize;

use super::{BootstrapReport, ConfidenceIntervalReport};

#[derive(Debug, Serialize)]
pub(crate) struct JudgeReport {
    pub judgments: String,
    pub systems: Vec<String>,
    pub items: usize,
    pub raters: usize,
    pub judgment_count: usize,
    pub bradley_terry: BradleyTerryReport,
    pub reliability: ReliabilityReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct BradleyTerryReport {
    pub strengths: Vec<SystemStrengthReport>,
    pub ranking: Vec<String>,
}

#[derive(Debug, Serialize)]
pub(crate) struct SystemStrengthReport {
    pub system: String,
    pub index: usize,
    pub strength: f64,
    pub rank: usize,
}

impl BradleyTerryReport {
    pub(crate) fn new(systems: &[String], fit: &BradleyTerry) -> Self {
        let ranking = fit.ranking();
        let mut rank_by_system = vec![0usize; systems.len()];
        for (rank, &system) in ranking.iter().enumerate() {
            rank_by_system[system] = rank + 1;
        }
        Self {
            strengths: systems
                .iter()
                .enumerate()
                .map(|(index, system)| SystemStrengthReport {
                    system: system.clone(),
                    index,
                    strength: fit.strengths()[index],
                    rank: rank_by_system[index],
                })
                .collect(),
            ranking: ranking
                .into_iter()
                .map(|index| systems[index].clone())
                .collect(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct ReliabilityReport {
    pub krippendorff_alpha: f64,
    pub units: usize,
    pub ratings: usize,
}

impl From<&Reliability> for ReliabilityReport {
    fn from(reliability: &Reliability) -> Self {
        Self {
            krippendorff_alpha: reliability.alpha(),
            units: reliability.units(),
            ratings: reliability.ratings(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct MetaEvalReport {
    pub judgments: String,
    pub scores: String,
    pub metric: Option<String>,
    pub higher_is_better: bool,
    pub systems: Vec<String>,
    pub items: usize,
    pub raters: usize,
    pub judgment_count: usize,
    pub score_count: usize,
    pub rank_agreement: RankAgreementIntervalReport,
    pub soft_pairwise_accuracy: SoftPairwiseAccuracyIntervalReport,
    pub permutation: PairedPermutationReport,
    pub bootstrap: BootstrapReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct RankAgreementIntervalReport {
    pub units: usize,
    pub kendall_tau: ConfidenceIntervalReport,
    pub spearman_rho: ConfidenceIntervalReport,
}

impl From<&RankAgreementIntervals> for RankAgreementIntervalReport {
    fn from(intervals: &RankAgreementIntervals) -> Self {
        Self {
            units: intervals.units(),
            kendall_tau: ConfidenceIntervalReport::new(&intervals.kendall_tau()),
            spearman_rho: ConfidenceIntervalReport::new(&intervals.spearman_rho()),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct SoftPairwiseAccuracyIntervalReport {
    pub pairs: usize,
    pub units: usize,
    pub score: ConfidenceIntervalReport,
}

impl From<&SoftPairwiseAccuracyInterval> for SoftPairwiseAccuracyIntervalReport {
    fn from(interval: &SoftPairwiseAccuracyInterval) -> Self {
        Self {
            pairs: interval.pairs(),
            units: interval.units(),
            score: ConfidenceIntervalReport::new(&interval.score()),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct PairedPermutationReport {
    pub resamples: usize,
    pub seed: u64,
}

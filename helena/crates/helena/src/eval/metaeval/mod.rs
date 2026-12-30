//! Metric-vs-human meta-evaluation of automated metric agreement.
//!
//! [`pairwise`](super::pairwise) turns human comparisons into a system ranking; this
//! module asks the complementary question the small-sample brief makes central, *is a
//! cheap automated metric a trustworthy stand-in for that ranking?* The answer is a
//! correlation, not a benchmark score: on the same conditioning items humans saw, does
//! the metric's per-item score *delta* between two systems move with the human
//! *preference margin*?
//!
//! [`rank_agreement`] reports the brief's secondary statistic, item-blocked Kendall's
//! tau-b and Spearman's rho between those matched margins and deltas. Blocking by
//! conditioning item is the load-bearing choice: correlating raw human scores against
//! raw metric scores across items would reward a metric that merely tracks item
//! difficulty, so the unit of correlation is a within-item `(margin, delta)` pair, which
//! differences item difficulty out. [`soft_pairwise_accuracy`] reports the primary
//! system-level read: do the metric's pairwise system preferences match the human
//! preferences once both are softened by paired permutation tests? The interval helpers
//! use a non-mean clustered bootstrap that resamples conditioning items and recomputes
//! the whole statistic for each draw.
//!
//! [`kendall_tau_b`] and [`spearman_rho`] are the underlying rank-correlation
//! primitives, exposed because they are well-specified on their own and reused by the
//! bootstrap. Total, deterministic, dependency-free host-side folds in the
//! [`pairwise`](super::pairwise) / [`ClusterBootstrap`](super::ClusterBootstrap) mould
//! (no Burn, no FFT, no new dependency).

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;

use super::uncertainty::{ClusterBootstrap, ConfidenceInterval, SplitMix64};
use super::{Judgment, Outcome};
use crate::{Error, Result};

mod correlation;

pub use correlation::{kendall_tau_b, spearman_rho};

/// One automated-metric score: on conditioning `item`, the metric scored the output
/// from `system` at `value`.
///
/// `value` is oriented so that *higher means more preferred*; a lower-is-better metric
/// (a distance) is negated by the caller before it gets here, so a positive
/// [`rank_agreement`] always reads as "the metric tracks humans". Finiteness is a
/// whole-dataset invariant [`MetricScores::new`] checks, so a single record is a
/// transparent carrier with no constructor of its own.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct MetricScore {
    /// The conditioning item the output was generated for.
    pub item: usize,
    /// The system that produced the output.
    pub system: usize,
    /// The metric's scalar score, higher meaning more preferred.
    pub value: f64,
}

/// A metric's scores over `(item, system)` outputs, the automated signal
/// [`rank_agreement`] meta-evaluates against human judgment.
///
/// Constructed once and queried by [`get`](Self::get); the internal `BTreeMap` keys the
/// lookup on `(item, system)` and keeps iteration deterministic. The invariants
/// ([`new`](Self::new) enforces them) are that every `value` is finite and no
/// `(item, system)` is scored twice, so a metric cannot silently contribute a `NaN`
/// delta or a doubled observation.
#[derive(Clone, Debug, PartialEq)]
pub struct MetricScores {
    by_cell: BTreeMap<(usize, usize), f64>,
}

impl MetricScores {
    /// Collect `scores` into a queryable table.
    ///
    /// Returns [`Error::Validation`] if `scores` is empty, if any `value` is non-finite,
    /// or if two records share an `(item, system)` cell.
    pub fn new(scores: Vec<MetricScore>) -> Result<Self> {
        if scores.is_empty() {
            return Err(Error::validation("no metric scores"));
        }
        let mut by_cell = BTreeMap::new();
        for score in scores {
            if !score.value.is_finite() {
                return Err(Error::validation(format!(
                    "metric score for (item {}, system {}) is not finite: {}",
                    score.item, score.system, score.value
                )));
            }
            if by_cell
                .insert((score.item, score.system), score.value)
                .is_some()
            {
                return Err(Error::validation(format!(
                    "metric scores (item {}, system {}) twice",
                    score.item, score.system
                )));
            }
        }
        Ok(Self { by_cell })
    }

    /// The score for `system` on `item`, or `None` if that cell was not scored.
    pub fn get(&self, item: usize, system: usize) -> Option<f64> {
        self.by_cell.get(&(item, system)).copied()
    }
}

/// Deterministic paired sign-flip permutation test used by [`soft_pairwise_accuracy`].
///
/// Each input is an item-level paired difference, oriented so positive means the
/// lower-indexed system is better than the higher-indexed system. The one-tailed
/// p-value estimates `P(null_diff >= observed_diff)`: values below `0.5` mean the
/// first system is preferred, values above `0.5` mean the second is preferred, and
/// values near `0.5` mean the pair is not separated. Tied permutation draws get half
/// credit, so all-zero or exactly tied differences return `0.5` rather than a
/// misleading edge p-value.
#[derive(Clone, Copy, Debug)]
pub struct PairedPermutationTest {
    resamples: NonZeroUsize,
    seed: u64,
}

impl PairedPermutationTest {
    /// Configure a deterministic paired permutation test with `resamples` random
    /// sign-flip draws and a `seed`.
    pub fn new(resamples: NonZeroUsize, seed: u64) -> Self {
        Self { resamples, seed }
    }

    /// One-tailed paired sign-flip p-value for `differences`.
    ///
    /// Returns [`Error::Validation`] if `differences` is empty or contains a
    /// non-finite value.
    pub fn p_value(&self, differences: &[f64]) -> Result<f64> {
        self.p_value_with_salt(differences, 0)
    }

    fn p_value_with_salt(&self, differences: &[f64], salt: u64) -> Result<f64> {
        if differences.is_empty() {
            return Err(Error::validation(
                "paired permutation test needs at least one difference",
            ));
        }
        if let Some(bad) = differences.iter().find(|v| !v.is_finite()) {
            return Err(Error::validation(format!(
                "paired permutation differences must be finite; found {bad}"
            )));
        }
        let observed: f64 = differences.iter().sum();
        let mut greater = 0usize;
        let mut equal = 1usize; // The observed sign assignment, counted as a mid-p tie.
        let mut rng = SplitMix64::new(self.seed ^ mix_salt(salt));
        for _ in 0..self.resamples.get() {
            let sample = differences
                .iter()
                .map(|&d| if rng.next_u64() & 1 == 0 { d } else { -d })
                .sum::<f64>();
            if sample > observed {
                greater += 1;
            } else if sample == observed {
                equal += 1;
            }
        }
        Ok((greater as f64 + 0.5 * equal as f64) / (self.resamples.get() + 1) as f64)
    }
}

/// Item-blocked rank agreement between a metric and human judgment: how well the
/// metric's per-item deltas track human preference margins.
///
/// Produced by [`rank_agreement`]. [`kendall_tau`](Self::kendall_tau) and
/// [`spearman_rho`](Self::spearman_rho) are both in `[-1, 1]`; `+1` is perfect rank
/// agreement, `0` no monotone association, negative an inverted metric. They are read
/// against [`units`](Self::units): a high correlation over a handful of matched
/// comparisons is not yet evidence, which is why the deferred bootstrap will bracket
/// both with confidence intervals.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RankAgreement {
    kendall: f64,
    spearman: f64,
    units: usize,
}

impl RankAgreement {
    /// Kendall's tau-b between human margins and metric deltas, in `[-1, 1]`.
    pub fn kendall_tau(&self) -> f64 {
        self.kendall
    }

    /// Spearman's rho between human margins and metric deltas, in `[-1, 1]`.
    pub fn spearman_rho(&self) -> f64 {
        self.spearman
    }

    /// The number of matched `(item, system-pair)` comparison units the correlations
    /// were computed over; the sample size behind the estimate.
    pub fn units(&self) -> usize {
        self.units
    }
}

/// Clustered-bootstrap intervals for [`rank_agreement`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RankAgreementIntervals {
    kendall: ConfidenceInterval,
    spearman: ConfidenceInterval,
    units: usize,
}

impl RankAgreementIntervals {
    /// Interval for Kendall's tau-b.
    pub fn kendall_tau(&self) -> ConfidenceInterval {
        self.kendall
    }

    /// Interval for Spearman's rho.
    pub fn spearman_rho(&self) -> ConfidenceInterval {
        self.spearman
    }

    /// Number of matched comparison units in the observed data.
    pub fn units(&self) -> usize {
        self.units
    }
}

/// System-level Soft Pairwise Accuracy between human judgment and metric scores.
///
/// For every unordered system pair, the human margins and metric deltas are converted
/// into one-tailed paired permutation p-values. The score is the average
/// `1 - abs(p_human - p_metric)`, so `1` means the metric has the same pairwise
/// system preferences and confidence as humans, while `0` means the preferences are
/// maximally opposed. `pairs` is the number of system pairs in the average and `units`
/// is the number of matched `(item, system-pair)` observations that fed those pair
/// p-values.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SoftPairwiseAccuracy {
    score: f64,
    pairs: usize,
    units: usize,
}

impl SoftPairwiseAccuracy {
    /// SPA score in `[0, 1]`.
    pub fn score(&self) -> f64 {
        self.score
    }

    /// Number of system pairs compared.
    pub fn pairs(&self) -> usize {
        self.pairs
    }

    /// Number of matched item/system-pair units used across all pairs.
    pub fn units(&self) -> usize {
        self.units
    }
}

/// Clustered-bootstrap interval for [`soft_pairwise_accuracy`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SoftPairwiseAccuracyInterval {
    score: ConfidenceInterval,
    pairs: usize,
    units: usize,
}

impl SoftPairwiseAccuracyInterval {
    /// Interval for the SPA score.
    pub fn score(&self) -> ConfidenceInterval {
        self.score
    }

    /// Number of system pairs compared in the observed data.
    pub fn pairs(&self) -> usize {
        self.pairs
    }

    /// Number of matched item/system-pair units in the observed data.
    pub fn units(&self) -> usize {
        self.units
    }
}

/// Meta-evaluate `scores` against `judgments`: the item-blocked rank agreement between
/// the metric's per-item deltas and human preference margins.
///
/// For each conditioning item and unordered system pair, the *human margin* is the net
/// preference (a win for the lower-indexed system `+1`, a loss `-1`, a tie `0`, averaged
/// over the raters who judged that pair, one vote each) and the *metric delta* is the
/// difference of the two systems' scores on that item. A pair contributes a matched unit
/// only when it was both judged and scored for both systems; pairs missing either are
/// dropped. Both quantities are within-item, so item difficulty is differenced out (the
/// blocking the brief requires).
///
/// A margin is one vote per rater, so a rater who judged the same comparison twice is
/// rejected (the same shape [`Reliability::krippendorff_alpha`](super::Reliability)
/// rejects), rather than let one rater silently skew it. This is deliberately *not* a
/// [`BradleyTerry`](super::BradleyTerry) fit, which treats repeated comparisons as extra
/// games; a preference margin is an average of independent opinions.
///
/// Returns [`Error::Validation`] if `judgments` is empty, if a rater judged the same
/// comparison more than once, if fewer than two matched units survive (a correlation
/// needs at least two points), or if either the margins or the deltas have no
/// variability to correlate (see [`kendall_tau_b`] / [`spearman_rho`]).
pub fn rank_agreement(judgments: &[Judgment], scores: &MetricScores) -> Result<RankAgreement> {
    let clusters = matched_unit_clusters(judgments, scores)?;
    rank_agreement_from_clusters(&clusters)
}

/// Clustered-bootstrap intervals for [`rank_agreement`].
///
/// Resamples conditioning items, preserving the matched system-pair units inside each
/// item, then recomputes Kendall and Spearman on every resample. If a resample makes
/// either correlation undefined, the interval is rejected; the study needs more varied
/// item clusters before it can support a non-mean CI.
pub fn rank_agreement_intervals(
    judgments: &[Judgment],
    scores: &MetricScores,
    bootstrap: &ClusterBootstrap,
) -> Result<RankAgreementIntervals> {
    let clusters = matched_unit_clusters(judgments, scores)?;
    let point = rank_agreement_from_clusters(&clusters)?;
    let kendall = bootstrap.measure_cluster_statistic(&clusters, |sample| {
        Ok(rank_agreement_from_clusters(sample)?.kendall_tau())
    })?;
    let spearman = bootstrap.measure_cluster_statistic(&clusters, |sample| {
        Ok(rank_agreement_from_clusters(sample)?.spearman_rho())
    })?;
    Ok(RankAgreementIntervals {
        kendall,
        spearman,
        units: point.units(),
    })
}

/// System-level Soft Pairwise Accuracy between human judgments and metric scores.
///
/// `systems` is the closed set of system indices in the study; every pair among
/// `0..systems` must have at least one matched item-level human margin and metric
/// delta. Human and metric p-values are computed by `permutation`, then compared by
/// `1 - abs(p_human - p_metric)` and averaged over system pairs.
pub fn soft_pairwise_accuracy(
    systems: usize,
    judgments: &[Judgment],
    scores: &MetricScores,
    permutation: &PairedPermutationTest,
) -> Result<SoftPairwiseAccuracy> {
    validate_spa_inputs(systems, judgments, scores)?;
    let clusters = matched_unit_clusters(judgments, scores)?;
    soft_pairwise_accuracy_from_clusters(systems, &clusters, permutation)
}

/// Clustered-bootstrap interval for [`soft_pairwise_accuracy`].
///
/// The observed study must cover every system pair. Each bootstrap resample must also
/// cover every pair; otherwise the interval is rejected rather than changing the pair
/// denominator from draw to draw.
pub fn soft_pairwise_accuracy_interval(
    systems: usize,
    judgments: &[Judgment],
    scores: &MetricScores,
    permutation: &PairedPermutationTest,
    bootstrap: &ClusterBootstrap,
) -> Result<SoftPairwiseAccuracyInterval> {
    validate_spa_inputs(systems, judgments, scores)?;
    let clusters = matched_unit_clusters(judgments, scores)?;
    let point = soft_pairwise_accuracy_from_clusters(systems, &clusters, permutation)?;
    let score = bootstrap.measure_cluster_statistic(&clusters, |sample| {
        Ok(soft_pairwise_accuracy_from_clusters(systems, sample, permutation)?.score())
    })?;
    Ok(SoftPairwiseAccuracyInterval {
        score,
        pairs: point.pairs(),
        units: point.units(),
    })
}

/// The canonical `(lo, hi, vote)` of a judgment: the system pair in index order and the
/// preference for `lo` over `hi` (`+1` lo preferred, `-1` hi preferred, `0` tie), so the
/// two presentation orders of one comparison contribute the same signed vote.
fn canonical_vote(judgment: &Judgment) -> (usize, usize, f64) {
    let (lo, hi) = if judgment.a() < judgment.b() {
        (judgment.a(), judgment.b())
    } else {
        (judgment.b(), judgment.a())
    };
    let vote = match judgment.outcome() {
        Outcome::Tie => 0.0,
        Outcome::AWins => f64::from(if judgment.a() == lo { 1 } else { -1 }),
        Outcome::BWins => f64::from(if judgment.b() == lo { 1 } else { -1 }),
    };
    (lo, hi, vote)
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct MatchedUnit {
    lo: usize,
    hi: usize,
    human_margin: f64,
    metric_delta: f64,
}

fn matched_unit_clusters(
    judgments: &[Judgment],
    scores: &MetricScores,
) -> Result<Vec<Vec<MatchedUnit>>> {
    if judgments.is_empty() {
        return Err(Error::validation("no judgments to meta-evaluate"));
    }

    let mut votes: BTreeMap<(usize, usize, usize), (f64, usize)> = BTreeMap::new();
    let mut rated: BTreeSet<(usize, usize, usize, usize)> = BTreeSet::new();
    for judgment in judgments {
        let (lo, hi, vote) = canonical_vote(judgment);
        if !rated.insert((judgment.item(), lo, hi, judgment.rater())) {
            return Err(Error::validation(format!(
                "rater {} judged the comparison (item {}, systems {lo}/{hi}) more than once",
                judgment.rater(),
                judgment.item()
            )));
        }
        let entry = votes.entry((judgment.item(), lo, hi)).or_insert((0.0, 0));
        entry.0 += vote;
        entry.1 += 1;
    }

    let mut by_item: BTreeMap<usize, Vec<MatchedUnit>> = BTreeMap::new();
    for ((item, lo, hi), (vote_sum, count)) in votes {
        if let (Some(score_lo), Some(score_hi)) = (scores.get(item, lo), scores.get(item, hi)) {
            by_item.entry(item).or_default().push(MatchedUnit {
                lo,
                hi,
                human_margin: vote_sum / count as f64,
                metric_delta: score_lo - score_hi,
            });
        }
    }
    let clusters: Vec<Vec<MatchedUnit>> = by_item.into_values().filter(|c| !c.is_empty()).collect();
    if clusters.is_empty() {
        return Err(Error::validation(
            "no matched human judgments and metric scores to meta-evaluate",
        ));
    }
    Ok(clusters)
}

fn rank_agreement_from_clusters(clusters: &[Vec<MatchedUnit>]) -> Result<RankAgreement> {
    let units = flatten_units(clusters);
    if units.len() < 2 {
        return Err(Error::validation(
            "rank agreement needs at least two matched (item, system-pair) comparison units",
        ));
    }
    let margins: Vec<f64> = units.iter().map(|u| u.human_margin).collect();
    let deltas: Vec<f64> = units.iter().map(|u| u.metric_delta).collect();
    Ok(RankAgreement {
        kendall: kendall_tau_b(&margins, &deltas)?,
        spearman: spearman_rho(&margins, &deltas)?,
        units: units.len(),
    })
}

fn soft_pairwise_accuracy_from_clusters(
    systems: usize,
    clusters: &[Vec<MatchedUnit>],
    permutation: &PairedPermutationTest,
) -> Result<SoftPairwiseAccuracy> {
    let units = flatten_units(clusters);
    let mut by_pair: BTreeMap<(usize, usize), (Vec<f64>, Vec<f64>)> = BTreeMap::new();
    for unit in &units {
        let entry = by_pair.entry((unit.lo, unit.hi)).or_default();
        entry.0.push(unit.human_margin);
        entry.1.push(unit.metric_delta);
    }

    let mut sum = 0.0f64;
    let mut pairs = 0usize;
    let mut used_units = 0usize;
    for lo in 0..systems {
        for hi in (lo + 1)..systems {
            let Some((human, metric)) = by_pair.get(&(lo, hi)) else {
                return Err(Error::validation(format!(
                    "soft pairwise accuracy needs at least one matched item for system pair {lo}/{hi}"
                )));
            };
            let salt = pair_salt(lo, hi);
            let human_p = permutation.p_value_with_salt(human, salt)?;
            let metric_p = permutation.p_value_with_salt(metric, salt)?;
            sum += 1.0 - (human_p - metric_p).abs();
            pairs += 1;
            used_units += human.len();
        }
    }
    Ok(SoftPairwiseAccuracy {
        score: sum / pairs as f64,
        pairs,
        units: used_units,
    })
}

fn flatten_units(clusters: &[Vec<MatchedUnit>]) -> Vec<MatchedUnit> {
    clusters
        .iter()
        .flat_map(|cluster| cluster.iter().copied())
        .collect()
}

fn validate_spa_inputs(
    systems: usize,
    judgments: &[Judgment],
    scores: &MetricScores,
) -> Result<()> {
    if systems < 2 {
        return Err(Error::validation(format!(
            "soft pairwise accuracy needs at least two systems; got {systems}"
        )));
    }
    for (idx, judgment) in judgments.iter().enumerate() {
        if judgment.a() >= systems || judgment.b() >= systems {
            return Err(Error::validation(format!(
                "judgment {idx} references system {} / {} but there are only {systems} systems",
                judgment.a(),
                judgment.b()
            )));
        }
    }
    for &(item, system) in scores.by_cell.keys() {
        if system >= systems {
            return Err(Error::validation(format!(
                "metric score (item {item}, system {system}) is outside the {systems}-system study"
            )));
        }
    }
    Ok(())
}

fn pair_salt(lo: usize, hi: usize) -> u64 {
    ((lo as u64) << 33) ^ ((hi as u64) << 1)
}

fn mix_salt(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

#[cfg(test)]
mod tests;

use std::fs;
use std::path::Path;

use helena::eval::{MetricScore, MetricScores};
use helena::{Error, Result};
use serde::Deserialize;

use crate::commands::shared::parse_config_bytes;

use super::judgments::LoadedJudgments;
use super::names::validate_name;

pub(in crate::commands) struct LoadedMetricScores {
    pub(in crate::commands) metric: Option<String>,
    pub(in crate::commands) higher_is_better: bool,
    pub(in crate::commands) score_count: usize,
    pub(in crate::commands) scores: MetricScores,
}

pub(in crate::commands) fn load_metric_scores(
    path: &Path,
    judgments: &LoadedJudgments,
) -> Result<LoadedMetricScores> {
    let bytes = fs::read(path)?;
    let input: MetricScoresFile = parse_config_bytes(path, &bytes, "metric score file")?;
    input.finish(judgments)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MetricScoresFile {
    #[serde(default)]
    metric: Option<String>,
    #[serde(default = "default_higher_is_better")]
    higher_is_better: bool,
    scores: Vec<MetricScoreRow>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct MetricScoreRow {
    item: String,
    system: String,
    value: f64,
}

impl MetricScoresFile {
    fn finish(self, judgments: &LoadedJudgments) -> Result<LoadedMetricScores> {
        if self.scores.is_empty() {
            return Err(Error::validation("metric score file has no scores"));
        }
        if let Some(metric) = &self.metric {
            validate_name("metric", metric)?;
        }

        let mut scores = Vec::with_capacity(self.scores.len());
        for (row_index, row) in self.scores.into_iter().enumerate() {
            let item = judgments.item_index(&row.item).ok_or_else(|| {
                Error::validation(format!(
                    "metric score row {row_index} references unjudged item {:?}",
                    row.item
                ))
            })?;
            let system = judgments.system_index(&row.system).ok_or_else(|| {
                Error::validation(format!(
                    "metric score row {row_index} references unknown system {:?}",
                    row.system
                ))
            })?;
            let value = if self.higher_is_better {
                row.value
            } else {
                -row.value
            };
            scores.push(MetricScore {
                item,
                system,
                value,
            });
        }

        let score_count = scores.len();
        Ok(LoadedMetricScores {
            metric: self.metric,
            higher_is_better: self.higher_is_better,
            score_count,
            scores: MetricScores::new(scores)?,
        })
    }
}

fn default_higher_is_better() -> bool {
    true
}

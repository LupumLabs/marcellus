use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use helena::eval::{Judgment, Outcome};
use helena::{Error, Result};
use serde::Deserialize;

use crate::commands::shared::parse_config_bytes;

use super::names::{explicit_index, lookup_name, validate_name};

pub(in crate::commands) struct LoadedJudgments {
    pub(in crate::commands) systems: Vec<String>,
    pub(in crate::commands) items: Vec<String>,
    pub(in crate::commands) raters: Vec<String>,
    pub(in crate::commands) judgments: Vec<Judgment>,
    system_index: BTreeMap<String, usize>,
    item_index: BTreeMap<String, usize>,
}

impl LoadedJudgments {
    pub(in crate::commands) fn system_count(&self) -> usize {
        self.systems.len()
    }

    pub(in crate::commands::judgment_input) fn system_index(&self, name: &str) -> Option<usize> {
        self.system_index.get(name).copied()
    }

    pub(in crate::commands::judgment_input) fn item_index(&self, name: &str) -> Option<usize> {
        self.item_index.get(name).copied()
    }
}

pub(in crate::commands) fn load_judgments(path: &Path) -> Result<LoadedJudgments> {
    let bytes = fs::read(path)?;
    let input: JudgmentFile = parse_config_bytes(path, &bytes, "judgment file")?;
    input.finish()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct JudgmentFile {
    systems: Vec<String>,
    judgments: Vec<JudgmentRow>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct JudgmentRow {
    item: String,
    rater: String,
    a: String,
    b: String,
    outcome: JudgmentOutcome,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
enum JudgmentOutcome {
    AWins,
    BWins,
    Tie,
}

impl JudgmentOutcome {
    fn into_core(self) -> Outcome {
        match self {
            Self::AWins => Outcome::AWins,
            Self::BWins => Outcome::BWins,
            Self::Tie => Outcome::Tie,
        }
    }
}

impl JudgmentFile {
    fn finish(self) -> Result<LoadedJudgments> {
        let system_index = explicit_index("system", &self.systems, 2)?;
        if self.judgments.is_empty() {
            return Err(Error::validation("judgment file has no judgments"));
        }

        let mut item_names = BTreeSet::new();
        let mut rater_names = BTreeSet::new();
        for row in &self.judgments {
            validate_name("item", &row.item)?;
            validate_name("rater", &row.rater)?;
            item_names.insert(row.item.clone());
            rater_names.insert(row.rater.clone());
        }

        let items: Vec<String> = item_names.into_iter().collect();
        let raters: Vec<String> = rater_names.into_iter().collect();
        let item_index = explicit_index("item", &items, 1)?;
        let rater_index = explicit_index("rater", &raters, 1)?;

        let mut judgments = Vec::with_capacity(self.judgments.len());
        for (row_index, row) in self.judgments.into_iter().enumerate() {
            let item = lookup_name(&item_index, "item", &row.item, row_index)?;
            let rater = lookup_name(&rater_index, "rater", &row.rater, row_index)?;
            let a = lookup_name(&system_index, "system", &row.a, row_index)?;
            let b = lookup_name(&system_index, "system", &row.b, row_index)?;
            judgments.push(Judgment::new(item, rater, a, b, row.outcome.into_core())?);
        }

        Ok(LoadedJudgments {
            systems: self.systems,
            items,
            raters,
            judgments,
            system_index,
            item_index,
        })
    }
}

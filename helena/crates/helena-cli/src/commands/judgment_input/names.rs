use std::collections::BTreeMap;

use helena::{Error, Result};

pub(in crate::commands::judgment_input) fn explicit_index(
    label: &'static str,
    names: &[String],
    min_count: usize,
) -> Result<BTreeMap<String, usize>> {
    if names.len() < min_count {
        let entry = if min_count == 1 { "entry" } else { "entries" };
        return Err(Error::validation(format!(
            "{label} list needs at least {min_count} {entry}; got {}",
            names.len()
        )));
    }
    let mut index = BTreeMap::new();
    for (i, name) in names.iter().enumerate() {
        validate_name(label, name)?;
        if index.insert(name.clone(), i).is_some() {
            return Err(Error::validation(format!(
                "{label} name {:?} appears more than once",
                name
            )));
        }
    }
    Ok(index)
}

pub(in crate::commands::judgment_input) fn validate_name(label: &str, name: &str) -> Result<()> {
    if name.trim().is_empty() {
        return Err(Error::validation(format!(
            "{label} names must be non-empty"
        )));
    }
    Ok(())
}

pub(in crate::commands::judgment_input) fn lookup_name(
    index: &BTreeMap<String, usize>,
    label: &str,
    name: &str,
    row_index: usize,
) -> Result<usize> {
    index.get(name).copied().ok_or_else(|| {
        Error::validation(format!(
            "judgment row {row_index} references unknown {label} {name:?}"
        ))
    })
}

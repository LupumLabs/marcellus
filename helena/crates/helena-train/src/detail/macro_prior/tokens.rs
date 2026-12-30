use helena::{Error, Result};
use helena_model::{HaarMacroAttentionConfig, HaarMacroPriorConfig};
use serde::{Deserialize, Serialize};

/// Non-empty causal prefix length whose immediately following token is targeted.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "usize", into = "usize")]
pub struct HaarMacroPriorPrefixTokens(pub(super) usize);

impl HaarMacroPriorPrefixTokens {
    /// Validate a prefix against the fixed causal-prior context and work bounds.
    pub fn new(tokens: usize) -> Result<Self> {
        HaarMacroPriorConfig::default().validate_prefix_extent(1, tokens)?;
        Ok(Self(tokens))
    }

    /// Number of complete macro tokens in the causal prefix.
    pub const fn get(self) -> usize {
        self.0
    }
}

impl TryFrom<usize> for HaarMacroPriorPrefixTokens {
    type Error = Error;

    fn try_from(value: usize) -> Result<Self> {
        Self::new(value)
    }
}

impl From<HaarMacroPriorPrefixTokens> for usize {
    fn from(value: HaarMacroPriorPrefixTokens) -> Self {
        value.get()
    }
}

/// Positive number of trailing tokens expanded into teacher-forced examples.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "usize", into = "usize")]
pub struct HaarMacroPriorTargetTokens(usize);

impl HaarMacroPriorTargetTokens {
    /// Validate a target suffix against the fixed macro context.
    pub fn new(tokens: usize) -> Result<Self> {
        let maximum = HaarMacroAttentionConfig::default().context_tokens() - 1;
        if tokens == 0 || tokens > maximum {
            return Err(Error::validation(format!(
                "macro prior target tokens must be in 1..={maximum}, got {tokens}"
            )));
        }
        Ok(Self(tokens))
    }

    /// Number of trailing next-token examples selected per excerpt.
    pub const fn get(self) -> usize {
        self.0
    }
}

impl TryFrom<usize> for HaarMacroPriorTargetTokens {
    type Error = Error;

    fn try_from(value: usize) -> Result<Self> {
        Self::new(value)
    }
}

impl From<HaarMacroPriorTargetTokens> for usize {
    fn from(value: HaarMacroPriorTargetTokens) -> Self {
        value.get()
    }
}

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// Distribution summary of one discrete codebook stream.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CodebookStats {
    pub tokens: usize,
    pub unique: usize,
    pub max_token: Option<u32>,
    pub entropy_bits: f64,
}

/// Token-usage statistics for a token grid.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct TokenStats {
    pub codebooks: usize,
    pub total_tokens: usize,
    pub unique_tokens: usize,
    pub max_token: Option<u32>,
    pub entropy_bits: f64,
    pub perplexity: f64,
    pub per_codebook: Vec<CodebookStats>,
}

impl TokenStats {
    /// Summarize token streams laid out as `[codebooks][frames]`.
    ///
    /// Takes the raw streams rather than a [`helena::TokenGrid`]: token usage is
    /// well defined over any per-codebook streams, so the summary stays decoupled
    /// from the grid's frame-alignment invariant and remains usable on partial or
    /// pooled streams.
    pub fn of_grid(grid: &[Vec<u32>]) -> Self {
        let mut acc = TokenAccumulator::default();
        acc.push_grid(grid);
        acc.finish()
    }
}

#[derive(Clone, Debug, Default)]
struct CodebookAccumulator {
    counts: BTreeMap<u32, u64>,
    total: u64,
    max: Option<u32>,
}

impl CodebookAccumulator {
    fn push(&mut self, token: u32) {
        *self.counts.entry(token).or_insert(0) += 1;
        self.max = Some(self.max.map_or(token, |m| m.max(token)));
        self.total += 1;
    }

    fn summary(&self) -> (usize, Option<u32>, f64) {
        if self.total == 0 {
            return (0, None, 0.0);
        }
        let n = self.total as f64;
        let entropy = self
            .counts
            .values()
            .map(|&c| {
                let p = c as f64 / n;
                -p * p.log2()
            })
            .sum::<f64>()
            .max(0.0);
        (self.counts.len(), self.max, entropy)
    }

    fn finish(&self) -> CodebookStats {
        let (unique, max_token, entropy_bits) = self.summary();
        CodebookStats {
            tokens: self.total as usize,
            unique,
            max_token,
            entropy_bits,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct TokenAccumulator {
    per_codebook: Vec<CodebookAccumulator>,
    pooled: CodebookAccumulator,
}

impl TokenAccumulator {
    pub(super) fn push_grid(&mut self, grid: &[Vec<u32>]) {
        for (i, stream) in grid.iter().enumerate() {
            if i >= self.per_codebook.len() {
                self.per_codebook
                    .resize_with(i + 1, CodebookAccumulator::default);
            }
            for &token in stream {
                self.per_codebook[i].push(token);
                self.pooled.push(token);
            }
        }
    }

    pub(super) fn finish(&self) -> TokenStats {
        let (unique_tokens, max_token, entropy_bits) = self.pooled.summary();
        TokenStats {
            codebooks: self.per_codebook.len(),
            total_tokens: self.pooled.total as usize,
            unique_tokens,
            max_token,
            perplexity: entropy_bits.exp2(),
            entropy_bits,
            per_codebook: self
                .per_codebook
                .iter()
                .map(CodebookAccumulator::finish)
                .collect(),
        }
    }
}

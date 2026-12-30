//! Pairwise human-judgment aggregation and reliability.
//!
//! The small-sample regime has no stable absolute scale, so the trustworthy
//! human signal is *relative*: raters compare two systems on a shared
//! conditioning item and say which they prefer, ties allowed. [`BradleyTerry`]
//! fits a latent strength per system by maximum likelihood, the system-level
//! ranking the metric-vs-human meta-evaluation (a later slice) validates an
//! automated metric against. [`Reliability`] reports Krippendorff alpha over the
//! same records, because a confident ranking over judgments the raters disagreed
//! on is false precision.
//!
//! Total, deterministic, dependency-free host-side folds in the
//! [`sample_dispersion`](super::sample_dispersion) mould (no Burn, no FFT, no new
//! dependency). Unit tests use synthetic records; the feature-gated CLI ingests named
//! judgment files and maps them onto this dense-index core.

use std::collections::BTreeMap;

use crate::{Error, Result};

/// The outcome of one pairwise comparison between two systems `a` and `b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// System `a` was preferred.
    AWins,
    /// System `b` was preferred.
    BWins,
    /// Neither was preferred: a tie, which the two-question protocol allows.
    Tie,
}

/// One pairwise judgment: on conditioning `item`, rater `rater` compared systems
/// `a` and `b` and returned [`outcome`](Self::outcome).
///
/// Systems, items, and raters are caller-assigned dense indices (the CLI maps
/// names to indices when it ingests a judgments file). The one record-level
/// invariant is `a != b` (a system is not compared with itself), enforced by
/// [`new`](Self::new); index bounds against the system count are a whole-dataset
/// property [`BradleyTerry::fit`] checks. `item` and `rater` are carried for the
/// reliability and item-blocked meta-evaluation reads and are not consulted by
/// the strength fit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Judgment {
    item: usize,
    rater: usize,
    a: usize,
    b: usize,
    outcome: Outcome,
}

impl Judgment {
    /// A judgment comparing the distinct systems `a` and `b`. Returns
    /// [`Error::Validation`] if `a == b`.
    pub fn new(item: usize, rater: usize, a: usize, b: usize, outcome: Outcome) -> Result<Self> {
        if a == b {
            return Err(Error::validation(format!(
                "a judgment compares two distinct systems; got a == b == {a}"
            )));
        }
        Ok(Self {
            item,
            rater,
            a,
            b,
            outcome,
        })
    }

    /// The conditioning item the comparison was made on (the meta-evaluation block).
    pub fn item(&self) -> usize {
        self.item
    }

    /// The rater who made the comparison (the reliability unit).
    pub fn rater(&self) -> usize {
        self.rater
    }

    /// The first compared system.
    pub fn a(&self) -> usize {
        self.a
    }

    /// The second compared system.
    pub fn b(&self) -> usize {
        self.b
    }

    /// Which system was preferred.
    pub fn outcome(&self) -> Outcome {
        self.outcome
    }
}

/// Bradley-Terry strengths fit from pairwise judgments by maximum likelihood.
///
/// The Bradley-Terry model gives system `i` a positive strength `p_i` with
/// `P(i beats j) = p_i / (p_i + p_j)`; [`fit`](Self::fit) recovers the strengths
/// from the observed win counts by the MM (minorization-maximization) iteration
/// (Hunter, 2004), the system-level ranking the meta-evaluation validates a
/// metric against. Strengths are identified only up to a common scale, so they
/// are normalized to sum to one and read as relative shares.
///
/// **Ties** split as half a win to each side (the standard reduction when the
/// tie rate is not itself modeled); a Davidson-style explicit tie term is a
/// documented refinement.
///
/// **Identifiability is required, not patched.** The MLE is finite and unique
/// iff the win graph (an edge `i -> j` whenever `i` took a positive win share
/// from `j`) is strongly connected (Ford, 1957): otherwise some system never
/// loses (its strength diverges) or the comparisons split into groups with no
/// cross-result to scale against. [`fit`](Self::fit) checks this and returns
/// [`Error::Validation`] rather than report a regularized strength whose
/// magnitude is set by a prior, not the data, the false precision the
/// small-sample evaluation brief warns against.
#[derive(Clone, Debug, PartialEq)]
pub struct BradleyTerry {
    strengths: Vec<f64>,
}

impl BradleyTerry {
    /// Fit strengths for `systems` systems from `judgments`.
    ///
    /// Returns [`Error::Validation`] if `systems < 2`, if `judgments` is empty,
    /// if any judgment references a system index `>= systems`, if the win graph
    /// is not strongly connected (see the type docs), or if the iteration fails
    /// to converge.
    pub fn fit(systems: usize, judgments: &[Judgment]) -> Result<Self> {
        if systems < 2 {
            return Err(Error::validation(format!(
                "a Bradley-Terry fit needs at least two systems; got {systems}"
            )));
        }
        if judgments.is_empty() {
            return Err(Error::validation("no judgments to fit"));
        }

        // wins[i][j] is i's (possibly fractional, with ties) win share over j.
        let mut wins = vec![vec![0.0f64; systems]; systems];
        for (k, judgment) in judgments.iter().enumerate() {
            let (a, b) = (judgment.a, judgment.b);
            if a >= systems || b >= systems {
                return Err(Error::validation(format!(
                    "judgment {k} references system {a} / {b} but there are only {systems} systems"
                )));
            }
            match judgment.outcome {
                Outcome::AWins => wins[a][b] += 1.0,
                Outcome::BWins => wins[b][a] += 1.0,
                Outcome::Tie => {
                    wins[a][b] += 0.5;
                    wins[b][a] += 0.5;
                }
            }
        }

        if !is_strongly_connected(&wins, systems) {
            return Err(Error::validation(
                "the comparison design does not identify a ranking: the win graph is not \
                 strongly connected (a system never loses or the comparisons are disconnected)",
            ));
        }
        // Strong connectivity gives every system at least one win and one loss,
        // so no numerator or denominator in the MM step below is zero.

        let wins_total: Vec<f64> = wins.iter().map(|row| row.iter().sum()).collect();
        let counts = pair_counts(&wins, systems);
        let strengths = mm_fit(&wins_total, &counts, systems)?;
        Ok(Self { strengths })
    }

    /// The fitted strengths in system-index order, each positive and summing to one.
    pub fn strengths(&self) -> &[f64] {
        &self.strengths
    }

    /// System indices ordered best to worst by strength, ties broken by index.
    pub fn ranking(&self) -> Vec<usize> {
        let mut order: Vec<usize> = (0..self.strengths.len()).collect();
        order.sort_by(|&i, &j| {
            self.strengths[j]
                .total_cmp(&self.strengths[i])
                .then(i.cmp(&j))
        });
        order
    }
}

/// Symmetric per-pair comparison counts `n[i][j] = wins[i][j] + wins[j][i]`, the
/// total games played between each pair however they were split.
fn pair_counts(wins: &[Vec<f64>], n: usize) -> Vec<Vec<f64>> {
    let mut counts = vec![vec![0.0f64; n]; n];
    for (i, row) in counts.iter_mut().enumerate() {
        for (j, c) in row.iter_mut().enumerate() {
            *c = wins[i][j] + wins[j][i];
        }
    }
    counts
}

/// Strong connectivity of the win digraph (edge `i -> j` iff `wins[i][j] > 0`):
/// node 0 reaches every node and every node reaches node 0, which together imply
/// every pair is mutually reachable. Ford's condition for a unique finite MLE.
fn is_strongly_connected(wins: &[Vec<f64>], n: usize) -> bool {
    reach(n, |i, j| wins[i][j] > 0.0) == n && reach(n, |i, j| wins[j][i] > 0.0) == n
}

/// Count of nodes reachable from node 0 (inclusive) by following directed edges
/// `edge(from, to)`. With the reversed predicate it counts nodes that reach 0.
fn reach(n: usize, edge: impl Fn(usize, usize) -> bool) -> usize {
    let mut seen = vec![false; n];
    seen[0] = true;
    let mut stack = vec![0usize];
    let mut count = 1;
    while let Some(i) = stack.pop() {
        for (j, seen_j) in seen.iter_mut().enumerate() {
            if !*seen_j && edge(i, j) {
                *seen_j = true;
                count += 1;
                stack.push(j);
            }
        }
    }
    count
}

/// The MM (minorization-maximization) iteration for Bradley-Terry strengths
/// (Hunter, 2004): `p_i <- W_i / sum_j n_ij / (p_i + p_j)`, renormalized to sum
/// to one each step. The update is scale-equivariant, so the per-step
/// renormalization only fixes the free scale; the ratios converge to the MLE.
/// Geometric convergence under a strongly-connected design.
fn mm_fit(wins_total: &[f64], counts: &[Vec<f64>], n: usize) -> Result<Vec<f64>> {
    const TOL: f64 = 1e-10;
    const MAX_ITERS: usize = 10_000;

    let mut p = vec![1.0 / n as f64; n];
    for _ in 0..MAX_ITERS {
        let mut next = vec![0.0f64; n];
        for (i, slot) in next.iter_mut().enumerate() {
            let mut denom = 0.0f64;
            for j in 0..n {
                if i != j && counts[i][j] > 0.0 {
                    denom += counts[i][j] / (p[i] + p[j]);
                }
            }
            *slot = wins_total[i] / denom;
        }
        let sum: f64 = next.iter().sum();
        for x in &mut next {
            *x /= sum;
        }
        let delta = (0..n).map(|i| (next[i] - p[i]).abs()).fold(0.0, f64::max);
        p = next;
        if delta < TOL {
            return Ok(p);
        }
    }
    Err(Error::validation(
        "Bradley-Terry iteration did not converge",
    ))
}

/// Inter-rater reliability of pairwise judgments by Krippendorff's alpha (nominal).
///
/// A Bradley-Terry ranking is only as trustworthy as the judgments behind it, so
/// the small-sample brief pairs any ranking with this reliability read; a
/// confident order over judgments the raters disagreed on is not a real result.
/// The *unit* of agreement is one comparison question, a (conditioning item,
/// unordered system pair); raters who judged the same unit are compared on the
/// canonical outcome (which system of the pair won, or a tie), so the two
/// presentation orders of one comparison count as the same rated value.
///
/// Alpha is `1` for perfect agreement, `0` at chance, and negative for systematic
/// disagreement. Units judged by fewer than two raters carry no agreement
/// information and are excluded. When every usable rating falls in one category
/// there is no variability to disagree over and alpha is `1` by convention (the
/// raters did agree). Nominal alpha treats the three outcomes as unordered; an
/// ordinal metric that counts a tie-vs-win disagreement as smaller than a
/// win-vs-loss one is a documented refinement.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Reliability {
    alpha: f64,
    units: usize,
    ratings: usize,
}

impl Reliability {
    /// Krippendorff's nominal alpha over `judgments`.
    ///
    /// Returns [`Error::Validation`] if `judgments` is empty, if any rater judged
    /// the same comparison unit more than once, or if no unit was judged by at
    /// least two raters (agreement is then undefined).
    pub fn krippendorff_alpha(judgments: &[Judgment]) -> Result<Self> {
        if judgments.is_empty() {
            return Err(Error::validation("no judgments to assess"));
        }

        // unit (item, lo, hi) -> rater -> category (0 lo-wins, 1 hi-wins, 2 tie).
        // BTreeMap keeps a deterministic accumulation order, so the floating-point
        // sums below are reproducible run to run.
        let mut units: BTreeMap<(usize, usize, usize), BTreeMap<usize, usize>> = BTreeMap::new();
        for judgment in judgments {
            let (lo, hi, category) = canonical_category(judgment);
            let raters = units.entry((judgment.item, lo, hi)).or_default();
            if raters.insert(judgment.rater, category).is_some() {
                return Err(Error::validation(format!(
                    "rater {} judged the comparison (item {}, systems {lo}/{hi}) more than once",
                    judgment.rater, judgment.item
                )));
            }
        }

        // Nominal alpha needs only the coincidence diagonal and the value
        // marginals, not the full matrix.
        let mut n = 0.0f64;
        let mut diagonal = 0.0f64;
        let mut marginal = [0.0f64; 3];
        let mut usable_units = 0;
        let mut ratings = 0;
        for raters in units.values() {
            let m = raters.len();
            if m < 2 {
                continue;
            }
            usable_units += 1;
            ratings += m;
            let mut counts = [0usize; 3];
            for &category in raters.values() {
                counts[category] += 1;
            }
            let pairable = (m - 1) as f64;
            for (category, &count) in counts.iter().enumerate() {
                let nc = count as f64;
                n += nc;
                marginal[category] += nc;
                diagonal += nc * (nc - 1.0) / pairable;
            }
        }

        if usable_units == 0 {
            return Err(Error::validation(
                "reliability needs at least one comparison judged by two or more raters",
            ));
        }

        let expected = n * n - marginal.iter().map(|&x| x * x).sum::<f64>();
        // No expected disagreement: every usable rating shares one category, so
        // the raters agreed perfectly and alpha is 1 by convention.
        let alpha = if expected == 0.0 {
            1.0
        } else {
            1.0 - (n - 1.0) * (n - diagonal) / expected
        };
        Ok(Self {
            alpha,
            units: usable_units,
            ratings,
        })
    }

    /// Krippendorff's alpha: `1` perfect agreement, `0` chance, negative worse.
    pub fn alpha(&self) -> f64 {
        self.alpha
    }

    /// Number of comparison units two or more raters judged; the rest carry no
    /// agreement information and are excluded.
    pub fn units(&self) -> usize {
        self.units
    }

    /// Total ratings over the usable units.
    pub fn ratings(&self) -> usize {
        self.ratings
    }
}

/// The canonical `(lo, hi, category)` of a judgment: the system pair in index
/// order and which of them won (`0` lo, `1` hi) or a tie (`2`), so the two
/// presentation orders of one comparison map to the same rated value.
fn canonical_category(judgment: &Judgment) -> (usize, usize, usize) {
    let (lo, hi) = if judgment.a < judgment.b {
        (judgment.a, judgment.b)
    } else {
        (judgment.b, judgment.a)
    };
    let category = match judgment.outcome {
        Outcome::Tie => 2,
        Outcome::AWins => usize::from(judgment.a != lo),
        Outcome::BWins => usize::from(judgment.b != lo),
    };
    (lo, hi, category)
}

#[cfg(test)]
mod tests;

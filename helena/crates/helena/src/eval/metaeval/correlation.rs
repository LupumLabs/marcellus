use std::cmp::Ordering;

use crate::{Error, Result};

/// Kendall's tau-b rank correlation between paired observations `xs` and `ys`.
///
/// Tau-b is the tie-corrected count `(concordant - discordant)` over all `n(n-1)/2`
/// pairs, normalized by the geometric mean of the untied-pair counts on each side, so a
/// pair tied in either coordinate weakens neither concordance nor discordance but still
/// shrinks the normalizer. The result is in `[-1, 1]`. The tie correction matters here:
/// human margins are heavily tied (many comparisons land at `+1` or `-1`).
///
/// Returns [`Error::Validation`] if the inputs differ in length, hold fewer than two
/// observations, contain a non-finite value, or leave no untied pairs on a side (one
/// coordinate is constant, so no ranking can be recovered). `O(n^2)`, sized for the
/// hundreds of matched comparisons of a small study.
pub fn kendall_tau_b(xs: &[f64], ys: &[f64]) -> Result<f64> {
    let n = check_pair(xs, ys)?;
    let (mut concordant, mut discordant): (i64, i64) = (0, 0);
    let (mut tied_x, mut tied_y): (i64, i64) = (0, 0);
    for i in 0..n {
        for j in (i + 1)..n {
            // Finite (checked), so partial_cmp is total here.
            let dx = xs[i].partial_cmp(&xs[j]).expect("finite");
            let dy = ys[i].partial_cmp(&ys[j]).expect("finite");
            let x_tie = dx == Ordering::Equal;
            let y_tie = dy == Ordering::Equal;
            if x_tie {
                tied_x += 1;
            }
            if y_tie {
                tied_y += 1;
            }
            if !x_tie && !y_tie {
                if dx == dy {
                    concordant += 1;
                } else {
                    discordant += 1;
                }
            }
        }
    }
    let pairs = n as i64 * (n as i64 - 1) / 2;
    let denom_sq = (pairs - tied_x) as f64 * (pairs - tied_y) as f64;
    if denom_sq <= 0.0 {
        return Err(Error::validation(
            "Kendall tau-b is undefined: one coordinate is constant (no untied pairs)",
        ));
    }
    Ok((concordant - discordant) as f64 / denom_sq.sqrt())
}

/// Spearman's rho rank correlation between paired observations `xs` and `ys`: the
/// Pearson correlation of their ranks, with tied values sharing their average rank.
///
/// In `[-1, 1]`. Returns [`Error::Validation`] under the same conditions as
/// [`kendall_tau_b`], including when one coordinate is constant (its ranks have zero
/// variance, so the correlation is undefined).
pub fn spearman_rho(xs: &[f64], ys: &[f64]) -> Result<f64> {
    check_pair(xs, ys)?;
    pearson(&average_ranks(xs), &average_ranks(ys))
}

/// The shared precondition of the rank correlations: equal length, at least two
/// observations, every value finite. Returns the common length.
fn check_pair(xs: &[f64], ys: &[f64]) -> Result<usize> {
    if xs.len() != ys.len() {
        return Err(Error::validation(format!(
            "paired statistics need equal-length inputs; got {} and {}",
            xs.len(),
            ys.len()
        )));
    }
    if xs.len() < 2 {
        return Err(Error::validation(
            "a rank correlation needs at least two observations",
        ));
    }
    if let Some(bad) = xs.iter().chain(ys).find(|v| !v.is_finite()) {
        return Err(Error::validation(format!(
            "rank-correlation inputs must be finite; found {bad}"
        )));
    }
    Ok(xs.len())
}

/// Fractional ranks of `values` (ascending), tied values sharing the average of the
/// ranks they span.
///
/// The sort uses `total_cmp` for a total, deterministic order, but tie *grouping* uses
/// numeric equality (`partial_cmp`), so `-0.0` and `+0.0` share a rank. That keeps
/// Spearman's notion of a tie identical to [`kendall_tau_b`]'s `partial_cmp`; the two
/// must not disagree on what counts as tied. Finiteness is guaranteed by [`check_pair`],
/// so `partial_cmp` is never `None`.
fn average_ranks(values: &[f64]) -> Vec<f64> {
    let n = values.len();
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| values[a].total_cmp(&values[b]));
    let mut ranks = vec![0.0f64; n];
    let mut i = 0;
    while i < n {
        let mut j = i + 1;
        while j < n && values[order[j]].partial_cmp(&values[order[i]]) == Some(Ordering::Equal) {
            j += 1;
        }
        // 1-based ranks (i+1)..=j over the tie group, whose average is their midpoint.
        let average = (i + 1 + j) as f64 / 2.0;
        for &idx in &order[i..j] {
            ranks[idx] = average;
        }
        i = j;
    }
    ranks
}

/// Pearson correlation of two equal-length finite vectors. Returns
/// [`Error::Validation`] if either has zero variance (an undefined correlation).
fn pearson(xs: &[f64], ys: &[f64]) -> Result<f64> {
    let n = xs.len() as f64;
    let mean_x = xs.iter().sum::<f64>() / n;
    let mean_y = ys.iter().sum::<f64>() / n;
    let (mut cov, mut var_x, mut var_y) = (0.0f64, 0.0f64, 0.0f64);
    for (&x, &y) in xs.iter().zip(ys) {
        let (dx, dy) = (x - mean_x, y - mean_y);
        cov += dx * dy;
        var_x += dx * dx;
        var_y += dy * dy;
    }
    let denom = (var_x * var_y).sqrt();
    if denom <= 0.0 {
        return Err(Error::validation(
            "Spearman rho is undefined: one coordinate has zero rank variance",
        ));
    }
    Ok(cov / denom)
}

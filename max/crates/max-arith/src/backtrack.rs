//! Stack budgets for identifying a binary word by adaptive prefix tests.

/// A sufficient question budget before erasures and the first block width.
///
/// Start at the root. Guess each digit by testing the tentative prefix plus
/// a one, then append the reply bit. Push the block's resulting prefix.
/// Check each nonempty top. On no, pop and spend one credit. On yes, guess
/// another block or duplicate a leaf. Stop when extra leaf copies cover the
/// remaining credit. At zero credit read the suffix truthfully.
///
/// Recompute the width with the remaining digits and credit at each extension.
/// The budget applies to a uniform start. Keep the stack across retreats.
/// It minimizes the fixed-width bound, without claiming minimax play.
///
/// Uses constant space and at most two binary searches over positive widths.
/// The empty word has width zero. A truthful search uses one whole block.
///
/// ```
/// use max_arith::plan_backtrack;
/// assert_eq!(plan_backtrack(4, 2), (12, 1));
/// assert_eq!(plan_backtrack(100, 25), (248, 2));
/// ```
pub fn plan_backtrack(digits: u32, lies: u32) -> (u64, u32) {
    if digits == 0 || lies == 0 {
        return (u64::from(digits), digits);
    }
    // Even the cubic crossing test on u32 inputs fits after widening.
    let n = u128::from(digits);
    let t = u128::from(lies);
    let mut lo = 1;
    let mut hi = n;
    // The unrounded cost n/d + dt decreases up to this crossing.
    while lo < hi {
        let mid = (lo + hi) / 2;
        if mid * (mid + 1) * t < n {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }

    // Rounding can extend the minimum to the left. Take the first tie
    // so popping an old block stays affordable at lower credit.
    let best = cost(n, t, lo);
    lo = 1;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if cost(n, t, mid) <= best {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    // Width one bounds best by n + t. The chosen width is at most n.
    ((n + 2 * t + best - 2) as u64, lo as u32)
}

// Positive height and width. Count the first block separately.
fn cost(n: u128, t: u128, width: u128) -> u128 {
    (n - 1) / width + 1 + width * t
}

/// Budget and block width for the empty prefix in the stack search.
///
/// Use this at every visit to the root and [`plan_backtrack`] at every
/// nonempty prefix. Only the initial budget bounds the entire play.
/// At three or more digits with positive credit, fold one extra digit
/// into the first block. This saves up to one question.
///
/// ```
/// use max_arith::{plan_backtrack, plan_backtrack_root};
/// assert_eq!(plan_backtrack_root(3, 3), (12, 2));
/// assert_eq!(plan_backtrack(3, 3), (13, 1));
/// ```
pub fn plan_backtrack_root(digits: u32, lies: u32) -> (u64, u32) {
    if digits < 3 || lies == 0 {
        return plan_backtrack(digits, lies);
    }
    let (budget, width) = plan_backtrack(digits - 1, lies);
    (budget + 1, width + 1)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::{plan_backtrack, plan_backtrack_root};

    #[test]
    fn terminal_and_truthful() {
        assert_eq!(plan_backtrack(0, u32::MAX), (0, 0));
        assert_eq!(plan_backtrack(u32::MAX, 0), (u64::from(u32::MAX), u32::MAX));
    }

    #[test]
    fn a_rounded_tie_can_precede_the_crossing() {
        assert_eq!(plan_backtrack(3, 1), (7, 1));
        assert_eq!(plan_backtrack(4, 2), (12, 1));
    }

    #[test]
    fn every_small_minimum_and_its_first_width() {
        for n in 1..=256_u32 {
            for t in 1..=64_u32 {
                let best = (1..=n)
                    .map(|d| (u64::from(n + n.div_ceil(d) + (d + 2) * t - 2), d))
                    .min()
                    .unwrap();
                assert_eq!(plan_backtrack(n, t), best, "digits={n}, lies={t}");
            }
        }
    }

    #[test]
    fn full_range_products_and_rounding() {
        let n = u32::MAX;
        assert_eq!(plan_backtrack(n, n), (5 * u64::from(n) - 2, 1));
        // (65536 - 1)(65536 + 1) = 2^32 - 1, so 65535 also attains 131072.
        assert_eq!(plan_backtrack(n, 1), (u64::from(n) + 131_072, 65_535));
    }

    #[test]
    fn root_width_and_budget_at_the_boundary() {
        for n in 0..=2 {
            assert_eq!(
                plan_backtrack_root(n, u32::MAX),
                plan_backtrack(n, u32::MAX)
            );
        }
        let n = u32::MAX;
        assert_eq!(plan_backtrack_root(n, 0), (u64::from(n), n));
        assert_eq!(plan_backtrack_root(n, n), (5 * u64::from(n) - 3, 2));
        assert_eq!(plan_backtrack_root(3, 3), (12, 2));
        assert_eq!(plan_backtrack_root(4, 1), (8, 2));
    }

    type Planner = fn(u32, u32) -> (u64, u32);

    // Each mask fixes the positions of false replies, including digit guesses.
    fn replay(root: Planner, n: u32, mut credit: u32, target: u32, mask: u32, budget: u64) -> u64 {
        let mut stack = std::vec![(0, 0)];
        let mut spent = 0;
        let mut ask = |bits: u32, len: u32| {
            assert!(spent < budget);
            let yes = bits == target >> (n - len);
            let lie = mask & (1 << spent) != 0;
            spent += 1;
            yes ^ lie
        };
        loop {
            let &(mut bits, mut len) = stack.last().unwrap();
            if len == n {
                let leaves = stack.iter().rev().take_while(|(_, h)| *h == n).count();
                if leaves > credit as usize {
                    assert_eq!(bits, target);
                    return spent;
                }
            }
            if len > 0 && credit > 0 && !ask(bits, len) {
                stack.pop();
                credit -= 1;
                continue;
            }
            let plan = if len == 0 { root } else { plan_backtrack };
            let (_, width) = plan(n - len, credit);
            for _ in 0..width {
                len += 1;
                bits = (bits << 1) | u32::from(ask((bits << 1) | 1, len));
            }
            stack.push((bits, len));
        }
    }

    fn check_all_plays(root: Planner) {
        for n in 1..=5 {
            for t in 0..=3 {
                let (budget, _) = root(n, t);
                let mut worst = 0;
                for mask in (0..1_u32 << budget).filter(|m| m.count_ones() <= t) {
                    for target in 0..1 << n {
                        worst = worst.max(replay(root, n, t, target, mask, budget));
                    }
                }
                if n >= 2 {
                    assert_eq!(worst, budget);
                }
            }
        }
    }

    #[test]
    fn fixed_targets_survive_all_small_lie_patterns() {
        check_all_plays(plan_backtrack);
        check_all_plays(plan_backtrack_root);
    }
}

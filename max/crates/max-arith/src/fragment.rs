//! One-lie prefix search with a heavy shell and a separate heavy island.
//!
//! All binary words of length `m` are live. On the all-zero path let B(j)
//! denote the prefix of length `m - j`. A fixed target may lie once if it
//! lies in B(r) outside B(a), or in B(s). All other targets answer truthfully.
//! For another distinguished path, XOR the query with the equally long path prefix.

/// Suffix to append to B(r) to obtain the first physical query.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FragmentQuery {
    /// Ask B(r) itself.
    Ancestor,
    /// Append `1`, asking the largest whole shell sibling.
    Sibling,
    /// Append `10`, asking half of that sibling.
    HalfSibling,
}

/// Minimum worst-case question count and first query for the initial four-height game.
///
/// Returns `None` unless `s < a < r <= m`. The prescription uses the triangular
/// thresholds for complete initial support. A reply can leave this family.
/// Track the actual surviving prefixes separately before choosing another query.
///
/// Constant space, O(sqrt(m)) additions. The count can exceed `u32::MAX`.
///
/// ```
/// use max_arith::{FragmentQuery, plan_fragment};
/// assert_eq!(plan_fragment(4, 4, 0, 3), Some((7, FragmentQuery::HalfSibling)));
/// assert_eq!(plan_fragment(4, 4, 2, 3), Some((8, FragmentQuery::Sibling)));
/// ```
pub fn plan_fragment(m: u32, r: u32, s: u32, a: u32) -> Option<(u64, FragmentQuery)> {
    if s >= a || a >= r || r > m {
        return None;
    }
    let m = u64::from(m);
    let r = u64::from(r);
    let s = u64::from(s);
    let a = u64::from(a);

    // b = d(d-1)/2 < m. On exit d+1 is the least overhead covering m.
    let mut d = 1;
    let mut b = 0;
    while b + d < m {
        b += d;
        d += 1;
    }
    let e = d + 1;
    let upper = r + e;
    if upper <= m + 1 {
        return Some((m + 1, FragmentQuery::Ancestor));
    }

    // In the one-question gap the lower budget is r + d.
    // Compare by addition so even an empty island range stays empty.
    if r <= b {
        if a + e >= m + 2 {
            return Some((r + d, FragmentQuery::Sibling));
        }
        // At the critical last sibling, s + 2 <= triangular(e-2)
        // is equivalent to s + e <= b.
        if a + e == m + 1 && m + 4 <= b + e && s + e <= b {
            let query = if a + 1 == r {
                FragmentQuery::Ancestor
            } else {
                FragmentQuery::Sibling
            };
            return Some((r + d, query));
        }
    } else if a + 1 == r && m + 3 <= b + e && s + 2 <= b {
        return Some((r + d, FragmentQuery::HalfSibling));
    }
    Some((upper, FragmentQuery::Sibling))
}

#[cfg(test)]
mod tests {
    extern crate std;

    use self::std::collections::HashMap;
    use super::FragmentQuery::{Ancestor, HalfSibling, Sibling};
    use super::plan_fragment;

    #[test]
    fn strict_heights_and_wide_counts() {
        for (m, r, s, a) in [(4, 4, 3, 3), (4, 4, 2, 4), (4, 5, 0, 3), (0, 0, 0, 0)] {
            assert_eq!(plan_fragment(m, r, s, a), None);
        }
        let m = u32::MAX;
        assert_eq!(
            plan_fragment(m, m, m - 2, m - 1),
            Some((4_295_059_978, Sibling))
        );
        assert_eq!(plan_fragment(m, 2, 0, 1), Some((1 << 32, Ancestor)));
    }

    #[test]
    fn the_last_sibling_can_require_a_different_cut() {
        // The first two games admit only 10 and 11 at seven. The last
        // has demand 100 <= 128 but no winning first query at seven.
        assert_eq!(plan_fragment(4, 4, 0, 3), Some((7, HalfSibling)));
        assert_eq!(plan_fragment(4, 4, 1, 3), Some((7, HalfSibling)));
        assert_eq!(plan_fragment(4, 4, 2, 3), Some((8, Sibling)));
        assert_eq!(plan_fragment(13, 9, 0, 8), Some((15, Sibling)));
        assert_eq!(plan_fragment(13, 10, 8, 9), Some((15, Sibling)));
        assert_eq!(plan_fragment(13, 11, 8, 10), Some((16, HalfSibling)));
        assert_eq!(plan_fragment(13, 11, 9, 10), Some((17, Sibling)));
        assert_eq!(plan_fragment(13, 12, 8, 10), Some((18, Sibling)));
        assert_eq!(plan_fragment(16, 11, 8, 10), Some((17, Ancestor)));
        assert_eq!(plan_fragment(16, 11, 9, 10), Some((18, Sibling)));
        assert_eq!(plan_fragment(16, 12, 8, 10), Some((18, Sibling)));
    }

    // Literal minimax on up to 16 leaves. No symmetry or mixed-state oracle.
    fn wins(
        live: u32,
        heavy: u32,
        k: u64,
        leaves: usize,
        cache: &mut HashMap<(u32, u32, u64), bool>,
    ) -> bool {
        if live.count_ones() <= 1 {
            return true;
        }
        if k == 0 || u64::from(live.count_ones()) + k * u64::from(heavy.count_ones()) > 1 << k {
            return false;
        }
        if let Some(&known) = cache.get(&(live, heavy, k)) {
            return known;
        }
        let result = (0..=leaves.ilog2()).any(|level| {
            let width = 1 << level;
            (0..leaves).step_by(width).any(|start| {
                let query = ((1 << width) - 1) << start;
                [query, !query]
                    .into_iter()
                    .all(|agree| wins((live & agree) | heavy, heavy & agree, k - 1, leaves, cache))
            })
        });
        cache.insert((live, heavy, k), result);
        result
    }

    #[test]
    fn every_initial_game_and_first_reply_through_height_four() {
        let block = |height: u32| (1u32 << (1 << height)) - 1;
        for m in 2..=4 {
            let mut cache = HashMap::new();
            for r in 2..=m {
                for a in 1..r {
                    for s in 0..a {
                        let (k, first) = plan_fragment(m, r, s, a).unwrap();
                        let live = block(m);
                        let heavy = (block(r) & !block(a)) | block(s);
                        let leaves = 1 << m;
                        assert!(!wins(live, heavy, k - 1, leaves, &mut cache));
                        let query = match first {
                            Ancestor => block(r),
                            Sibling => block(r - 1) << (1 << (r - 1)),
                            HalfSibling => block(r - 2) << (1 << (r - 1)),
                        };
                        for agree in [query, !query] {
                            assert!(wins(
                                (live & agree) | heavy,
                                heavy & agree,
                                k - 1,
                                leaves,
                                &mut cache
                            ));
                        }
                    }
                }
            }
        }
    }

    fn overhead(height: u32) -> u32 {
        (1..).find(|e| e * (e - 1) >= 2 * height).unwrap()
    }

    #[test]
    fn unrestricted_peel_recurrence_through_height_64() {
        for m in 2..=64 {
            let e = overhead(m);
            for r in 2..=m {
                let lower = u64::from((m + 1).max(r - 1 + e));
                let upper = u64::from((m + 1).max(r + e));
                for a in 1..r {
                    for s in 0..a {
                        let (k, query) = plan_fragment(m, r, s, a).unwrap();
                        assert!((lower..=upper).contains(&k));
                        if a + 1 < r {
                            let no = plan_fragment(m, r - 1, s, a).unwrap().0;
                            let peel = (1 + no).max(u64::from(r + overhead(r)));
                            assert_eq!(k, upper.min(peel));
                            if k < upper {
                                assert_eq!(query, Sibling);
                            }
                        }
                    }
                }
            }
        }
    }
}

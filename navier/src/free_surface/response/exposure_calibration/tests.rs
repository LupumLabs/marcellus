use super::kernel::{Applied, Outcome, apply, requirement, score, threshold};
use super::*;
use crate::free_surface::response::EXPOSURE_COVARIANCE_WORD_LIMIT;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use proptest::prelude::*;

// Mutation table: each check and rounding site against the test that kills it.
//
// | site                                       | mutation                          | killing test                                 |
// |--------------------------------------------|-----------------------------------|----------------------------------------------|
// | `mass`, Uniform share                      | floor to nearest                  | nearest_masses_fail_at_full_precision        |
// | `mass`, Uniform share                      | floor to ceiling                  | nearest_masses_fail_at_full_precision        |
// | `mass`, Uniform share                      | nearest weights `c round(2^p/N)`  | nearest_weights_fail_at_one_bit              |
// | `mass`, Uniform share                      | division by `N_g` dropped         | duplicates_weigh_once_per_group              |
// | `requirement`                              | ceiling to nearest                | nearest_requirement_fails_at_one_bit,        |
// |                                            |                                   | nearest_requirement_fails_at_full_precision  |
// | `requirement`                              | ceiling to floor                  | nearest_requirement_fails_at_full_precision  |
// | `requirement`                              | `K + 1` replaced by `K`           | infinity_mass_is_kept                        |
// | `requirement`                              | `A 2^p` formed directly           | admitted_extremes_stay_exact (overflow)      |
// | `mass`, Prescribed share                   | scored as Uniform                 | prescribed_index_is_not_uniform              |
// | `mass`, Maximum share                      | first record for the maximum      | group_maximum_covers_every_acquisition       |
// | `threshold`, infinity test                 | dropped (top word returned)       | infinity_mass_is_kept                        |
// | `threshold`, bisection                     | 61 steps                          | bisection_reaches_the_least_word             |
// | `threshold`, bisection                     | `>` for `>=`                      | bisection_reaches_the_least_word             |
// | `threshold`, precision check               | dropped or `>= 62`                | refusals_are_typed_one_by_one                |
// | `admit_level`, `d = 0`                     | dropped                           | refusals_are_typed_one_by_one                |
// | `admit_level`, `n >= d`                    | `n > d`                           | refusals_are_typed_one_by_one                |
// | `admit_shape`, no group                    | dropped                           | refusals_are_typed_one_by_one                |
// | `admit_shape`, group count                 | `>=` for `>`                      | refusals_are_typed_one_by_one                |
// | `admit_shape`, empty group                 | last empty reported, or dropped   | refusals_are_typed_one_by_one                |
// | `admit_shape`, record count                | `>=` for `>`, or one group's size | refusals_are_typed_one_by_one                |
// | `admit_scores`                             | `<` for `<=` against `2^62 - 1`   | refusals_are_typed_one_by_one                |
// | `admit_position`                           | `<` for `<=` (index `N_g` kept)   | prescribed_index_needs_every_group           |
// | `admit_position`                           | `<= j + 1` (last index refused)   | prescribed_index_needs_every_group           |
// | `score`, lower gap                         | `l - U` for `l - L`               | scores_are_outward_and_signed                |
// | `score`, upper gap                         | `L - u` for `U - u`               | scores_are_outward_and_signed                |
// | `score`, reference                         | cut by `[0, inf)`                 | scores_are_outward_and_signed                |
// | `score`, range                             | `<` for `<=` at either bound      | score_range_is_checked_before_subtraction    |
// | `score`, reversed reference                | dropped                           | score_range_is_checked_before_subtraction    |
// | `admit_base`, order and range              | dropped                           | score_range_is_checked_before_subtraction    |
// | `apply`, lower end                         | `l + q` for `l - q`               | acceptance_is_the_word_rule                  |
// | `apply`, upper end                         | `u - q` for `u + q`               | acceptance_is_the_word_rule                  |
// | `apply`, infinite threshold                | read as `q = 0`                   | acceptance_is_the_word_rule                  |
// | `apply`, either comparison                 | strict                            | acceptance_is_the_word_rule                  |
// | `apply`, tolerance and threshold ranges    | dropped                           | acceptance_is_the_word_rule                  |
// | `Debug` of calibration and decision        | derived (expands every record)    | debug_output_does_not_grow_with_the_records, |
// |                                            |                                   | in the integration tests                     |
// | `calibrate`, record scores                 | first record's base for all       | committed_groups_calibrate_and_apply,        |
// |                                            |                                   | in the integration tests                     |
// | `apply`, widened base                      | a stored base for the query's     | committed_groups_calibrate_and_apply,        |
// |                                            |                                   | in the integration tests                     |

const TOP: u64 = (1 << 62) - 1;
const P: u32 = EXPOSURE_CALIBRATION_PRECISION_BITS;
const UNIFORM: ExposureSelection = ExposureSelection::Uniform;
const MAXIMUM: ExposureSelection = ExposureSelection::Maximum;
const INFINITE: Option<u64> = None;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn big(x: u64) -> BigInt {
    BigInt::from(x)
}

fn level(numerator: u64, denominator: u64) -> ExposureCalibrationLevel {
    ExposureCalibrationLevel {
        numerator,
        denominator,
    }
}

fn slices(groups: &[Vec<u64>]) -> Vec<&[u64]> {
    groups.iter().map(Vec::as_slice).collect()
}

fn run(
    precision: u32,
    miss: [u64; 2],
    selection: ExposureSelection,
    groups: &[Vec<u64>],
) -> Result<Outcome, ExposureCalibrationRefusal> {
    threshold(
        precision,
        &level(miss[0], miss[1]),
        selection,
        &slices(groups),
    )
}

fn found(
    precision: u32,
    miss: [u64; 2],
    selection: ExposureSelection,
    groups: &[Vec<u64>],
) -> Option<u64> {
    run(precision, miss, selection, groups).unwrap().threshold
}

/// `1 - n / d`.
fn coverage_level(miss: [u64; 2]) -> Q {
    Q::from_integer(1.into()) - Q::new(big(miss[0]), big(miss[1]))
}

/// The groups other than `held`, in order.
fn others(family: &[Vec<u64>], held: usize) -> Vec<Vec<u64>> {
    family
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != held)
        .map(|(_, group)| group.clone())
        .collect()
}

/// Held-out coverage of a finite exchangeable family under the uniform law
/// over which group is fresh: each group in turn is decided by the kernel
/// threshold of the others, and its covered fraction under the selection is
/// averaged.
fn coverage(
    precision: u32,
    miss: [u64; 2],
    selection: ExposureSelection,
    family: &[Vec<u64>],
) -> Q {
    let mut total = q(0, 1);
    for (held, fresh) in family.iter().enumerate() {
        let threshold = found(precision, miss, selection, &others(family, held));
        let covered = |score: u64| threshold.is_none_or(|word| score <= word);
        let size = fresh.len() as i64;
        total += match selection {
            ExposureSelection::Uniform => {
                q(fresh.iter().filter(|s| covered(**s)).count() as i64, size)
            }
            ExposureSelection::Prescribed(index) => q(i64::from(covered(fresh[index])), 1),
            ExposureSelection::Maximum => q(i64::from(fresh.iter().all(|s| covered(*s))), 1),
        };
    }
    total / q(family.len() as i64, 1)
}

/// Independent directed rule in big integers: the least observed word, in
/// sorted order, whose floor masses reach the ceiling requirement.
fn sorted_directed(precision: u32, miss: [u64; 2], groups: &[Vec<u64>]) -> Option<u64> {
    let unit = BigInt::from(1) << precision;
    let k = BigInt::from(groups.len());
    let denominator = big(miss[1]);
    let needed =
        ((k + 1) * (&denominator - big(miss[0])) * &unit + &denominator - 1) / &denominator;
    let mut words: Vec<u64> = groups.iter().flatten().copied().collect();
    words.sort_unstable();
    words.dedup();
    words.into_iter().find(|&s| {
        let mass: BigInt = groups
            .iter()
            .map(|g| {
                BigInt::from(g.iter().filter(|x| **x <= s).count()) * &unit / BigInt::from(g.len())
            })
            .sum();
        mass >= needed
    })
}

/// The exact rule in rationals: the least observed word whose group mass
/// `sum_g c_g(s) / N_g` reaches `(K + 1)(1 - n / d)`.
fn exact(miss: [u64; 2], groups: &[Vec<u64>]) -> Option<u64> {
    let target = Q::from_integer(BigInt::from(groups.len() + 1)) * coverage_level(miss);
    let mut words: Vec<u64> = groups.iter().flatten().copied().collect();
    words.sort_unstable();
    words.dedup();
    words.into_iter().find(|&s| {
        let mass: Q = groups
            .iter()
            .map(|g| q(g.iter().filter(|x| **x <= s).count() as i64, g.len() as i64))
            .sum();
        mass >= target
    })
}

/// `None` is the largest threshold.
fn at_most(low: Option<u64>, high: Option<u64>) -> bool {
    match (low, high) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(a), Some(b)) => a <= b,
    }
}

fn reduce(groups: &[Vec<u64>], selection: ExposureSelection) -> Vec<Vec<u64>> {
    groups
        .iter()
        .map(|g| match selection {
            ExposureSelection::Uniform => g.clone(),
            ExposureSelection::Prescribed(index) => vec![g[index]],
            ExposureSelection::Maximum => vec![*g.iter().max().unwrap()],
        })
        .collect()
}

// ---- Regression instances ----

#[test]
fn duplicates_weigh_once_per_group() {
    // Groups (0, 0) and (1, 1) at a = 1/3: each held-out threshold is
    // infinite and the uniform acquisition is always covered. Counting
    // acquisitions as units (the share without `/ N_g`) gives thresholds 1
    // and 0 and coverage 1/2 < 2/3.
    let family = [vec![0, 0], vec![1, 1]];
    for held in 0..2 {
        assert_eq!(found(P, [1, 3], UNIFORM, &others(&family, held)), INFINITE);
    }
    assert_eq!(coverage(P, [1, 3], UNIFORM, &family), q(1, 1));
}

#[test]
fn prescribed_index_is_not_uniform() {
    // Every group is (1, 0) at a = 3/4. The uniform threshold 0 covers half
    // of the fresh group but never its first acquisition. Prescribed index 0
    // reduces each group to its first score: threshold 1, which covers it.
    // Scoring Prescribed as Uniform gives first-index coverage 0 < 1/4.
    let family = [vec![1, 0], vec![1, 0]];
    let calibration = others(&family, 1);
    assert_eq!(found(P, [3, 4], UNIFORM, &calibration), Some(0));
    assert_eq!(coverage(P, [3, 4], UNIFORM, &family), q(1, 2));
    let first = ExposureSelection::Prescribed(0);
    assert_eq!(found(P, [3, 4], first, &calibration), Some(1));
    assert_eq!(coverage(P, [3, 4], first, &family), q(1, 1));
    assert!(coverage(P, [3, 4], first, &family) >= coverage_level([3, 4]));
}

#[test]
fn prescribed_index_needs_every_group() {
    // A group without the index is refused, never skipped; the last index
    // of the shortest group is admitted.
    let groups = [vec![4, 7], vec![1, 2, 3]];
    assert_eq!(
        run(P, [1, 2], ExposureSelection::Prescribed(2), &groups).unwrap_err(),
        ExposureCalibrationRefusal::ShortGroup { group: 0 }
    );
    let swapped = [vec![1, 2, 3], vec![4, 7], vec![5]];
    assert_eq!(
        run(P, [1, 2], ExposureSelection::Prescribed(1), &swapped).unwrap_err(),
        ExposureCalibrationRefusal::ShortGroup { group: 2 }
    );
    // Index 1 reduces to (7, 2): rank ceil(3 / 2) = 2 is the score 7.
    assert_eq!(
        found(P, [1, 2], ExposureSelection::Prescribed(1), &groups),
        Some(7)
    );
    assert_eq!(
        found(P, [1, 2], ExposureSelection::Prescribed(0), &groups),
        Some(4)
    );
}

#[test]
fn group_maximum_covers_every_acquisition() {
    // Groups (0, 3), (1, 1), (2, 0) at a = 1/3: rank 2 of the two other
    // maxima gives thresholds 2, 3, 3 and covers every acquisition of the
    // fresh group with probability 2/3. Taking the first record for the
    // maximum gives 1/3 < 2/3.
    let family = [vec![0, 3], vec![1, 1], vec![2, 0]];
    let thresholds: Vec<_> = (0..3)
        .map(|held| found(P, [1, 3], MAXIMUM, &others(&family, held)))
        .collect();
    assert_eq!(thresholds, [Some(2), Some(3), Some(3)]);
    assert_eq!(coverage(P, [1, 3], MAXIMUM, &family), q(2, 3));
}

#[test]
fn infinity_mass_is_kept() {
    // Singletons 1 and 2 at a = 1/4: the requirement (K + 1)(1 - a) = 3/2
    // exceeds every mass, so both thresholds are infinite and coverage is
    // one. The requirement K (1 - a), without the infinity mass, gives
    // thresholds 2 and 1 and coverage 1/2 < 3/4.
    let family = [vec![1], vec![2]];
    for held in 0..2 {
        let outcome = run(P, [1, 4], UNIFORM, &others(&family, held)).unwrap();
        assert_eq!(outcome.threshold, INFINITE);
        assert_eq!(outcome.requirement, 3 << 61);
    }
    assert_eq!(coverage(P, [1, 4], UNIFORM, &family), q(1, 1));
    // a = 0 admits no finite threshold.
    assert_eq!(
        found(P, [0, 7], UNIFORM, &[vec![0], vec![0], vec![0]]),
        INFINITE
    );
}

#[test]
fn nearest_weights_fail_at_one_bit() {
    // Instance at p = 1: groups (2) and (1, 1, 1), a = 1/4. Both
    // held-out thresholds are infinite, coverage one. Weights 2^p / N rounded
    // to nearest, c round(2^p / N), give threshold 1 when (2) is held out and
    // coverage 1/2 < 3/4.
    let family = [vec![2], vec![1, 1, 1]];
    for held in 0..2 {
        let outcome = run(1, [1, 4], UNIFORM, &others(&family, held)).unwrap();
        assert_eq!(outcome.threshold, INFINITE);
        assert_eq!(outcome.requirement, 3);
    }
    assert_eq!(coverage(1, [1, 4], UNIFORM, &family), q(1, 1));
}

#[test]
fn nearest_requirement_fails_at_one_bit() {
    // Instance at p = 1: singletons (2) and (1), a = 2/5. The
    // requirement 12/5 rounds up to 3, above both masses: thresholds
    // infinite. Rounded to nearest (or down) it is 2: thresholds 1 and 2,
    // coverage 1/2 < 3/5.
    let family = [vec![2], vec![1]];
    for held in 0..2 {
        let outcome = run(1, [2, 5], UNIFORM, &others(&family, held)).unwrap();
        assert_eq!(outcome.requirement, 3);
        assert_eq!(outcome.threshold, INFINITE);
    }
    assert!(coverage(1, [2, 5], UNIFORM, &family) >= coverage_level([2, 5]));
}

#[test]
fn nearest_masses_fail_at_full_precision() {
    // p = 62, groups (0, 0, 2) and (1), a = n / d with n = (2^64 - 1) / 3 and
    // d = 2^63, so 1 - a = 1/3 + 1 / (3 2^63) and R = (2^63 + 1) / 3. The
    // floor mass of (0, 0, 2) at 0 is (2^63 - 2) / 3 < R: threshold 2.
    // Rounded to nearest or up it is R: threshold 0, which misses the fresh
    // score 1, and coverage (0 + 2/3) / 2 = 1/3 < 1 - a.
    let miss = [u64::MAX / 3, 1 << 63];
    let family = [vec![0, 0, 2], vec![1]];
    let held_b = run(P, miss, UNIFORM, &others(&family, 1)).unwrap();
    assert_eq!(held_b.requirement, ((1 << 63) + 1) / 3);
    assert_eq!(held_b.threshold, Some(2));
    assert_eq!(found(P, miss, UNIFORM, &others(&family, 0)), Some(1));
    let covered = coverage(P, miss, UNIFORM, &family);
    assert_eq!(covered, q(5, 6));
    assert!(covered >= coverage_level(miss));
    assert!(q(1, 3) < coverage_level(miss));
}

#[test]
fn nearest_requirement_fails_at_full_precision() {
    // p = 62, singletons (2) and (1), a = 2^62 / (2^63 + 1): the exact
    // requirement 2^62 + 2^62 / (2^63 + 1) rounds up to 2^62 + 1, above both
    // masses 2^62: thresholds infinite. Rounded to nearest or down it is
    // 2^62: thresholds 1 and 2, coverage 1/2 < 1 - a.
    let miss = [1 << 62, (1 << 63) + 1];
    let family = [vec![2], vec![1]];
    for held in 0..2 {
        let outcome = run(P, miss, UNIFORM, &others(&family, held)).unwrap();
        assert_eq!(outcome.requirement, (1 << 62) + 1);
        assert_eq!(outcome.threshold, INFINITE);
    }
    assert_eq!(coverage(P, miss, UNIFORM, &family), q(1, 1));
    assert!(q(1, 2) < coverage_level(miss));
}

// ---- Scores ----

#[test]
fn scores_are_outward_and_signed() {
    // A signed target -2 in reference [-3, 1] against base [0, 0] has latent
    // score 2; cutting the reference by [0, inf) gives 1, the outward score 3.
    assert_eq!(score([0, 0], [-3, 1]), Ok(3));
    // l - L, not l - U: base [5, 6], reference [1, 2].
    assert_eq!(score([5, 6], [1, 2]), Ok(4));
    // U - u, not L - u: base [0, 1], reference [3, 7].
    assert_eq!(score([0, 1], [3, 7]), Ok(6));
    // Inside the base the score is zero; both gaps take the larger.
    assert_eq!(score([-4, 4], [-1, 2]), Ok(0));
    assert_eq!(score([0, 0], [-5, 2]), Ok(5));
    assert_eq!(score([0, 0], [-2, 5]), Ok(5));
}

#[test]
fn score_range_is_checked_before_subtraction() {
    let limit = EXPOSURE_COVARIANCE_WORD_LIMIT;
    let top = i128::from(limit - 1);
    let range = Err(ExposureCalibrationRefusal::Range(
        ExposureCalibrationWord::Score,
    ));
    // Score 2^62 - 1 is admitted on either side, 2^62 is not.
    assert_eq!(score([0, 0], [-top, 0]), Ok(TOP));
    assert_eq!(score([0, 0], [0, top]), Ok(TOP));
    assert_eq!(score([0, 0], [-top - 1, 0]), range);
    assert_eq!(score([0, 0], [0, top + 1]), range);
    // Extreme references are refused without forming a difference.
    let low = limit - 1;
    assert_eq!(score([-low, low], [i128::MIN, i128::MAX]), range);
    assert_eq!(score([-low, low], [i128::MIN, 0]), range);
    assert_eq!(score([-low, low], [0, i128::MAX]), range);
    assert_eq!(score([low, low], [i128::MAX - 1, i128::MAX]), range);
    assert_eq!(score([-low, -low], [i128::MIN, i128::MIN + 1]), range);
    // A reference far beyond either end still scores exactly when in range.
    assert_eq!(score([low, low], [1, 1]), Ok(TOP - 1));
    assert_eq!(score([-low, -low], [-top, 0]), Ok(TOP));
    // U - u = 2 (2^62 - 1) is out of range although U itself is admitted.
    assert_eq!(score([-low, -low], [-top, top]), range);
    let malformed = |word| Err(ExposureCalibrationRefusal::Malformed(word));
    assert_eq!(
        score([0, 0], [1, 0]),
        malformed(ExposureCalibrationWord::Reference)
    );
    assert_eq!(
        score([1, 0], [0, 0]),
        malformed(ExposureCalibrationWord::Base)
    );
    let base = Err(ExposureCalibrationRefusal::Range(
        ExposureCalibrationWord::Base,
    ));
    assert_eq!(score([-limit, 0], [0, 0]), base);
    assert_eq!(score([0, limit], [0, 0]), base);
    assert_eq!(score([-low, low], [0, 0]), Ok(0));
}

// ---- Refusals ----

#[test]
fn refusals_are_typed_one_by_one() {
    use ExposureCalibrationRefusal::*;
    let one = [vec![0]];
    // Precision.
    assert!(run(P, [0, 1], UNIFORM, &one).is_ok());
    assert_eq!(
        run(P + 1, [0, 1], UNIFORM, &one).unwrap_err(),
        Range(ExposureCalibrationWord::Precision)
    );
    // Level: d = 0, then n >= d, with the admitted neighbour n = d - 1.
    assert_eq!(run(P, [0, 0], UNIFORM, &one).unwrap_err(), ZeroDenominator);
    assert_eq!(run(P, [6, 6], UNIFORM, &one).unwrap_err(), Level);
    assert_eq!(run(P, [7, 6], UNIFORM, &one).unwrap_err(), Level);
    assert!(run(P, [5, 6], UNIFORM, &one).is_ok());
    assert_eq!(ExposureCalibrationLevel::new(1, 0), Err(ZeroDenominator));
    assert_eq!(ExposureCalibrationLevel::new(2, 2), Err(Level));
    assert_eq!(ExposureCalibrationLevel::new(1, 2), Ok(level(1, 2)));
    // No group.
    assert_eq!(run(P, [1, 2], UNIFORM, &[]).unwrap_err(), Empty);
    // Group count: 2^12 admitted, one more refused.
    let many = vec![vec![1]; EXPOSURE_CALIBRATION_MAX_GROUPS];
    assert!(run(P, [1, 2], UNIFORM, &many).is_ok());
    let too_many = vec![vec![1]; EXPOSURE_CALIBRATION_MAX_GROUPS + 1];
    assert_eq!(
        run(P, [1, 2], UNIFORM, &too_many).unwrap_err(),
        TooManyGroups
    );
    // The first empty group is named.
    let empty = [vec![1], vec![], vec![2], vec![]];
    assert_eq!(
        run(P, [1, 2], UNIFORM, &empty).unwrap_err(),
        EmptyGroup { group: 1 }
    );
    // Record count: 2^16 admitted in one group or several, one more refused.
    let records = EXPOSURE_CALIBRATION_MAX_RECORDS;
    assert!(run(P, [1, 2], UNIFORM, &[vec![3; records]]).is_ok());
    assert!(run(P, [1, 2], UNIFORM, &[vec![3; records - 1], vec![3]]).is_ok());
    assert_eq!(
        run(P, [1, 2], UNIFORM, &[vec![3; records + 1]]).unwrap_err(),
        TooManyRecords
    );
    assert_eq!(
        run(P, [1, 2], UNIFORM, &[vec![3; records], vec![3]]).unwrap_err(),
        TooManyRecords
    );
    // Scores: 2^62 - 1 admitted, 2^62 refused.
    assert_eq!(found(P, [1, 2], UNIFORM, &[vec![TOP]]), Some(TOP));
    assert_eq!(
        run(P, [0, 1], UNIFORM, &[vec![0], vec![TOP + 1]]).unwrap_err(),
        Range(ExposureCalibrationWord::Score)
    );
    assert_eq!(
        run(P, [0, 1], MAXIMUM, &[vec![u64::MAX]]).unwrap_err(),
        Range(ExposureCalibrationWord::Score)
    );
    // Order: the level is checked before the structure, the structure
    // before the scores, the scores before the index.
    assert_eq!(run(P, [1, 0], UNIFORM, &[]).unwrap_err(), ZeroDenominator);
    assert_eq!(
        run(P, [1, 2], UNIFORM, &[vec![TOP + 1], vec![]]).unwrap_err(),
        EmptyGroup { group: 1 }
    );
    assert_eq!(
        run(
            P,
            [1, 2],
            ExposureSelection::Prescribed(3),
            &[vec![TOP + 1]]
        )
        .unwrap_err(),
        Range(ExposureCalibrationWord::Score)
    );
}

// ---- Bisection and ranges ----

#[test]
fn bisection_reaches_the_least_word() {
    // The least word is found anywhere in [0, 2^62): at both ends, beside a
    // power of two, and between observed words it is never interpolated.
    for target in [
        0,
        1,
        2,
        3,
        (1 << 61) - 1,
        1 << 61,
        (1 << 61) + 1,
        TOP - 1,
        TOP,
    ] {
        assert_eq!(found(P, [1, 2], UNIFORM, &[vec![target]]), Some(target));
        let groups = [vec![0], vec![target]];
        assert_eq!(found(P, [1, 2], UNIFORM, &groups), Some(target));
    }
    // Ties: a mass of exactly R is accepted, at a = 1/2 and a = 3/4.
    assert_eq!(found(P, [1, 2], UNIFORM, &[vec![5, 9]]), Some(9));
    assert_eq!(
        run(P, [1, 2], UNIFORM, &[vec![5, 9]]).unwrap().requirement,
        1 << 62
    );
    assert_eq!(found(P, [3, 4], UNIFORM, &[vec![5, 9]]), Some(5));
    assert_eq!(
        run(P, [3, 4], UNIFORM, &[vec![5, 9]]).unwrap().requirement,
        1 << 61
    );
    // Unobserved words are never returned: scores (10, 20) at a = 1/2.
    assert_eq!(
        found(P, [1, 2], UNIFORM, &[vec![10, 20], vec![10, 20]]),
        Some(20)
    );
}

#[test]
fn admitted_extremes_stay_exact() {
    // The largest admitted calibration: 2^12 groups of 16 records, d at the
    // top of u64. Debug arithmetic panics on overflow, so completion checks
    // every bound; the results match the big-integer reference.
    let groups: Vec<Vec<u64>> = (0..EXPOSURE_CALIBRATION_MAX_GROUPS as u64)
        .map(|g| (0..16).map(|j| TOP - ((g * 16 + j) % 97)).collect())
        .collect();
    for miss in [
        [0, u64::MAX],
        [1, u64::MAX],
        [u64::MAX - 1, u64::MAX],
        [u64::MAX / 3, u64::MAX / 2],
    ] {
        let outcome = run(P, miss, UNIFORM, &groups).unwrap();
        let k = BigInt::from(groups.len() + 1);
        let unit = BigInt::from(1) << P;
        let direct = (k * (big(miss[1]) - big(miss[0])) * unit + big(miss[1]) - 1) / big(miss[1]);
        assert_eq!(BigInt::from(outcome.requirement), direct);
        assert_eq!(outcome.threshold, sorted_directed(P, miss, &groups));
    }
}

// ---- Acceptance ----

fn applied(
    base: [i64; 2],
    tolerance: i64,
    threshold: Option<u64>,
) -> Result<Applied, ExposureCalibrationRefusal> {
    apply(base, tolerance, threshold)
}

fn verdict(base: [i64; 2], tolerance: i64, threshold: Option<u64>) -> ExposureCalibratedVerdict {
    applied(base, tolerance, threshold).unwrap().verdict
}

#[test]
fn acceptance_is_the_word_rule() {
    use ExposureCalibratedVerdict::{Accept, Unresolved};
    // Equality at both ends accepts; one unit beyond does not.
    assert_eq!(
        applied([-1, 2], 3, Some(1)).unwrap().interval,
        Some([-2, 3])
    );
    assert_eq!(verdict([-1, 2], 3, Some(1)), Accept);
    assert_eq!(verdict([-1, 2], 2, Some(1)), Unresolved);
    assert_eq!(verdict([-2, 1], 3, Some(1)), Accept);
    assert_eq!(verdict([-3, 1], 3, Some(1)), Unresolved);
    assert_eq!(verdict([-1, 3], 3, Some(1)), Unresolved);
    // `l + q` would accept [-1, 1] here; `u - q` would accept [-1, 1] there.
    assert_eq!(verdict([-2, 0], 2, Some(1)), Unresolved);
    assert_eq!(verdict([0, 2], 2, Some(1)), Unresolved);
    // An infinite threshold never accepts and publishes no interval; read as
    // `q = 0` it would accept [0, 0] at tolerance 0.
    assert_eq!(applied([0, 0], 0, None).unwrap().interval, None);
    assert_eq!(verdict([0, 0], 0, None), Unresolved);
    assert_eq!(verdict([0, 0], 0, Some(0)), Accept);
    // The largest words stay exact.
    let top = EXPOSURE_COVARIANCE_WORD_LIMIT - 1;
    assert_eq!(
        applied([-top, top], top, Some(TOP)).unwrap().interval,
        Some([-2 * i128::from(top), 2 * i128::from(top)])
    );
    assert_eq!(verdict([0, 0], top, Some(TOP)), Accept);
    // Ranges are rechecked.
    let range = |word| Err(ExposureCalibrationRefusal::Range(word));
    assert_eq!(
        applied([0, 0], -1, Some(0)),
        range(ExposureCalibrationWord::Tolerance)
    );
    assert_eq!(
        applied([0, 0], top + 1, Some(0)),
        range(ExposureCalibrationWord::Tolerance)
    );
    assert_eq!(
        applied([0, 0], 0, Some(TOP + 1)),
        range(ExposureCalibrationWord::Threshold)
    );
    assert_eq!(
        applied([0, top + 1], 0, Some(0)),
        range(ExposureCalibrationWord::Base)
    );
    assert_eq!(
        applied([1, 0], 0, None),
        Err(ExposureCalibrationRefusal::Malformed(
            ExposureCalibrationWord::Base
        ))
    );
}

// ---- Properties ----

fn families() -> impl Strategy<Value = Vec<Vec<u64>>> {
    prop::collection::vec(prop::collection::vec(0_u64..=6, 1..=5), 1..=5)
}

fn levels() -> impl Strategy<Value = [u64; 2]> {
    (1_u64..=12).prop_flat_map(|d| (0..d).prop_map(move |n| [n, d]))
}

fn precisions() -> impl Strategy<Value = u32> {
    prop::sample::select(vec![0_u32, 1, 2, 3, 5, 62])
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn directed_threshold_is_sort_free_and_conservative(
        groups in families(), miss in levels(), precision in precisions(), position in 0_usize..5,
    ) {
        let uniform = found(precision, miss, UNIFORM, &groups);
        prop_assert_eq!(uniform, sorted_directed(precision, miss, &groups));
        prop_assert!(at_most(exact(miss, &groups), uniform));
        let maximum = found(precision, miss, MAXIMUM, &groups);
        let reduced = reduce(&groups, MAXIMUM);
        prop_assert_eq!(maximum, sorted_directed(precision, miss, &reduced));
        // Singletons are exact at every precision: the rank rule.
        prop_assert_eq!(maximum, exact(miss, &reduced));
        let prescribed = ExposureSelection::Prescribed(position);
        match groups.iter().position(|g| g.len() <= position) {
            Some(group) => prop_assert_eq!(
                run(precision, miss, prescribed, &groups).unwrap_err(),
                ExposureCalibrationRefusal::ShortGroup { group }
            ),
            None => {
                let reduced = reduce(&groups, prescribed);
                let found = found(precision, miss, prescribed, &groups);
                prop_assert_eq!(found, sorted_directed(precision, miss, &reduced));
                prop_assert_eq!(found, exact(miss, &reduced));
            }
        }
    }

    #[test]
    fn directed_threshold_is_exact_when_sizes_divide_the_precision(
        shapes in prop::collection::vec((0_u32..=3, prop::collection::vec(0_u64..=6, 8)), 1..=5),
        miss in levels(), precision in prop::sample::select(vec![3_u32, 4, 62]),
    ) {
        let groups: Vec<Vec<u64>> = shapes
            .iter()
            .map(|(bits, words)| words[..1 << bits].to_vec())
            .collect();
        prop_assert_eq!(found(precision, miss, UNIFORM, &groups), exact(miss, &groups));
    }

    #[test]
    fn held_out_coverage_meets_the_level(groups in families(), miss in levels()) {
        // Every finite family, the uniform law over which group is fresh.
        prop_assume!(groups.len() >= 2);
        prop_assert!(coverage(1, miss, UNIFORM, &groups) >= coverage_level(miss));
        prop_assert!(coverage(P, miss, UNIFORM, &groups) >= coverage_level(miss));
        prop_assert!(coverage(P, miss, MAXIMUM, &groups) >= coverage_level(miss));
    }

    #[test]
    fn requirement_is_the_direct_ceiling(
        groups in 1_usize..=EXPOSURE_CALIBRATION_MAX_GROUPS,
        denominator in prop_oneof![Just(u64::MAX), 1_u64..=u64::MAX],
        fraction in 0_u64..=u64::MAX, precision in 0_u32..=62,
    ) {
        let numerator = ((u128::from(fraction) * u128::from(denominator)) >> 64) as u64;
        let found = requirement(precision, &level(numerator, denominator), groups);
        let d = big(denominator);
        let direct = (BigInt::from(groups + 1) * (&d - big(numerator)) * (BigInt::from(1) << precision) + &d - 1) / &d;
        prop_assert_eq!(BigInt::from(found), direct);
    }

    #[test]
    fn scores_match_the_signed_upper_score(
        base in prop::array::uniform2(-1000_i64..=1000), reference in prop::array::uniform2(-3000_i128..=3000),
    ) {
        let [l, u] = [base[0].min(base[1]), base[0].max(base[1])];
        let [low, high] = [reference[0].min(reference[1]), reference[0].max(reference[1])];
        let expected = 0.max(i128::from(l) - low).max(high - i128::from(u));
        prop_assert_eq!(score([l, u], [low, high]).map(i128::from), Ok(expected));
        // Every target in the reference has latent score at most the outward one.
        for v in [low, (low + high) / 2, high] {
            let latent = 0.max(i128::from(l) - v).max(v - i128::from(u));
            prop_assert!(latent <= expected);
        }
    }
}

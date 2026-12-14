//! Calibration from committed decisions. Each group is one committed history
//! under its own loads; its acquisitions are quarter strips at four origins,
//! whose moment witnesses the producer derives and the kernel decides, so
//! every reference carries the strip's signed covariance. The base interval
//! is a constant predictor, the hull of the references of a separate history.
//! Scores, requirements and thresholds are recomputed in big integers from
//! the decision words by a sorted scan.

use super::*;
use navier::free_surface::phase::TurnCoordinate;
use num_bigint::BigInt;
use std::sync::OnceLock;

const BITS: u32 = 40;
/// Origins along y of the four strips of every history, in turns.
const ORIGINS: [u64; 4] = [0, 1 << 61, 1 << 62, 3 << 61];
const MASK: [bool; MODES] = [true, true, false];
const SHUTTER: [f64; 2] = [0.0, 1.0];
const DIRECTION: [f64; 2] = [1.0, 0.0];

fn loads(scale: f64) -> Loads {
    std::array::from_fn(|m| Traction {
        normal: [scale * (m + 1) as f64 / 4.0, -scale / 8.0],
        shear: [[scale / 16.0, -scale / 32.0], [0.0, scale / 64.0]],
    })
}

fn shared() -> &'static Operator {
    static OPERATOR: OnceLock<Operator> = OnceLock::new();
    OPERATOR.get_or_init(|| operator(2))
}

/// One Euler commit of duration 1/8 from rest under loads of this scale.
fn history(scale: f64) -> Vec<ProbedCell<'static>> {
    let mut state = shared().rest(0.0).unwrap();
    let mut probe = ResponseProbe::bind(
        &state,
        [TurnCoordinate::from_word(0); 2],
        DetailDepth::new(1.0).unwrap(),
    );
    let cell = state
        .operator()
        .traction_cell(state.time(), 0.125, loads(scale), loads(-scale))
        .unwrap();
    let prepared = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    vec![probe.commit(prepared, &mut budget()).unwrap()]
}

/// The strip from `origin` along y, a full turn along x.
fn strip(
    cells: &[ProbedCell<'_>],
    origin: u64,
    mask: [bool; MODES],
    span: u128,
    shutter: [f64; 2],
    direction: [f64; 2],
) -> ExposureIdentity {
    ExposureIdentity::new(
        ExposureLineage::new(cells).unwrap(),
        HorizontalObservationMask::new(mask),
        ExposureRectangle::new(
            [0, origin].map(TurnCoordinate::from_word),
            [EXPOSURE_TURN_Q64, span],
        )
        .unwrap(),
        shutter.map(|theta| CellLocalTime::new(theta).unwrap()),
        direction.map(f64::to_bits),
    )
    .unwrap()
}

fn standard(cells: &[ProbedCell<'_>], origin: u64) -> ExposureIdentity {
    strip(
        cells,
        origin,
        MASK,
        EXPOSURE_TURN_Q64 / 4,
        SHUTTER,
        DIRECTION,
    )
}

/// A claim and the producer's witness for one acquisition.
struct Acquired {
    claim: ExposureClaim,
    witness: ExposureWitness,
}

impl Acquired {
    fn new(identity: ExposureIdentity, bits: u32) -> Self {
        let witness = identity.moment_witness(bits).unwrap();
        let tolerance = ExposureTolerance::new(0, bits).unwrap();
        Self {
            claim: ExposureClaim::new(identity, tolerance),
            witness,
        }
    }

    fn decide(&self) -> ExposureDecision<'_> {
        self.claim.decide(&self.witness).unwrap()
    }
}

struct Fixture {
    training: Vec<Acquired>,
    calibration: Vec<Vec<Acquired>>,
    fresh: Vec<Acquired>,
    /// A strip of the first calibration history with mode 1 omitted as well.
    other_mask: Acquired,
    /// The first calibration strip at one bit less.
    coarse: Acquired,
}

fn fixture() -> &'static Fixture {
    static FIXTURE: OnceLock<Fixture> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let group = |scale: f64| {
            let cells = history(scale);
            ORIGINS
                .iter()
                .map(|&origin| Acquired::new(standard(&cells, origin), BITS))
                .collect::<Vec<_>>()
        };
        let first = history(1.0);
        Fixture {
            training: group(0.5),
            calibration: [1.0, 1.5, 2.0].map(group).into(),
            fresh: group(0.75),
            other_mask: Acquired::new(
                strip(
                    &first,
                    0,
                    [true, false, false],
                    EXPOSURE_TURN_Q64 / 4,
                    SHUTTER,
                    DIRECTION,
                ),
                BITS,
            ),
            coarse: Acquired::new(standard(&first, 0), BITS - 1),
        }
    })
}

/// The constant predictor: the hull of the training references.
fn base() -> ExposureBaseInterval {
    let decisions: Vec<_> = fixture().training.iter().map(Acquired::decide).collect();
    let lower = decisions
        .iter()
        .map(|d| d.interval().lower())
        .min()
        .unwrap();
    let upper = decisions
        .iter()
        .map(|d| d.interval().upper())
        .max()
        .unwrap();
    ExposureBaseInterval::new(
        i64::try_from(lower).unwrap(),
        i64::try_from(upper).unwrap(),
        BITS,
    )
    .unwrap()
}

fn decisions(groups: &[Vec<Acquired>]) -> Vec<Vec<ExposureDecision<'_>>> {
    groups
        .iter()
        .map(|group| group.iter().map(Acquired::decide).collect())
        .collect()
}

fn records<'a>(
    decisions: &'a [Vec<ExposureDecision<'a>>],
    base: ExposureBaseInterval,
) -> Vec<Vec<ExposureCalibrationRecord<'a>>> {
    decisions
        .iter()
        .map(|group| {
            group
                .iter()
                .map(|decision| ExposureCalibrationRecord::new(decision, base).unwrap())
                .collect()
        })
        .collect()
}

/// `max(0, l - L, U - u)` in big integers.
fn outward(base: ExposureBaseInterval, decision: &ExposureDecision<'_>) -> u64 {
    let interval = decision.interval();
    let low = BigInt::from(base.lower()) - BigInt::from(interval.lower());
    let high = BigInt::from(interval.upper()) - BigInt::from(base.upper());
    u64::try_from(BigInt::from(0).max(low).max(high)).unwrap()
}

fn requirement(groups: usize, miss: [u64; 2]) -> BigInt {
    let d = BigInt::from(miss[1]);
    (BigInt::from(groups + 1) * (&d - miss[0]) * (BigInt::from(1) << 62) + &d - 1) / &d
}

/// The least observed word whose directed mass reaches the requirement.
fn directed(scores: &[Vec<u64>], miss: [u64; 2]) -> Option<u64> {
    let needed = requirement(scores.len(), miss);
    let mut words: Vec<u64> = scores.iter().flatten().copied().collect();
    words.sort_unstable();
    let mass = |s: u64| -> BigInt {
        scores
            .iter()
            .map(|g| (BigInt::from(g.iter().filter(|x| **x <= s).count()) << 62) / g.len())
            .sum()
    };
    words.into_iter().find(|&s| mass(s) >= needed)
}

fn reduce(scores: &[Vec<u64>], selection: ExposureSelection) -> Vec<Vec<u64>> {
    scores
        .iter()
        .map(|g| match selection {
            ExposureSelection::Uniform => g.clone(),
            ExposureSelection::Prescribed(index) => vec![g[index]],
            ExposureSelection::Maximum => vec![*g.iter().max().unwrap()],
        })
        .collect()
}

/// The per-origin predictor: each strip's base is the training reference of
/// the strip at the same origin, so bases differ between acquisitions.
fn bases() -> [ExposureBaseInterval; ORIGINS.len()] {
    let training = &fixture().training;
    std::array::from_fn(|origin| {
        let interval = training[origin].decide().interval();
        ExposureBaseInterval::new(
            i64::try_from(interval.lower()).unwrap(),
            i64::try_from(interval.upper()).unwrap(),
            BITS,
        )
        .unwrap()
    })
}

#[test]
fn committed_groups_calibrate_and_apply() {
    // Every record and every fresh query carries its own base. Scoring all
    // references against the first record's base changes every threshold
    // below, and widening a stored base instead of the query's changes the
    // endpoints of every fresh strip but the first.
    let bases = bases();
    assert!(bases.windows(2).all(|pair| pair[0] != pair[1]), "{bases:?}");
    let decided = decisions(&fixture().calibration);
    let groups: Vec<Vec<ExposureCalibrationRecord<'_>>> = decided
        .iter()
        .map(|group| {
            group
                .iter()
                .zip(bases)
                .map(|(decision, base)| ExposureCalibrationRecord::new(decision, base).unwrap())
                .collect()
        })
        .collect();
    let scores_with = |base: &dyn Fn(usize) -> ExposureBaseInterval| -> Vec<Vec<u64>> {
        decided
            .iter()
            .map(|group| {
                group
                    .iter()
                    .enumerate()
                    .map(|(origin, d)| outward(base(origin), d))
                    .collect()
            })
            .collect()
    };
    let scores = scores_with(&|origin| bases[origin]);
    let first_base = scores_with(&|_| bases[0]);
    // Nonzero signal: the strips' references differ within and across
    // histories, and most leave the training references.
    let mut distinct: Vec<u64> = scores.iter().flatten().copied().collect();
    distinct.sort_unstable();
    distinct.dedup();
    assert!(distinct.len() >= 4, "{scores:?}");
    assert!(
        scores.iter().all(|g| g.iter().any(|s| *s > 0)),
        "{scores:?}"
    );
    let identity = fixture().calibration[0][0].claim.identity();
    let miss = [1, 2];
    let level = ExposureCalibrationLevel::new(miss[0], miss[1]).unwrap();
    for selection in [
        ExposureSelection::Uniform,
        ExposureSelection::Prescribed(1),
        ExposureSelection::Maximum,
    ] {
        let calibration = ExposureCalibration::calibrate(&groups, selection, level).unwrap();
        let expected = directed(&reduce(&scores, selection), miss);
        assert_eq!(calibration.threshold().word(), expected, "{selection:?}");
        assert_ne!(directed(&reduce(&first_base, selection), miss), expected);
        let Some(q) = expected else {
            panic!("infinite at 1/2: {scores:?}")
        };
        assert!(q > 0);
        // The contract the threshold was computed under.
        assert!(std::ptr::eq(calibration.groups(), &groups[..]));
        let contract = calibration.contract();
        assert_eq!(contract.selection(), selection);
        assert_eq!(contract.level(), level);
        assert_eq!(contract.groups(), 3);
        assert_eq!(contract.sizes(), [4, 4, 4]);
        assert_eq!(contract.fractional_bits(), BITS);
        assert_eq!(contract.precision(), EXPOSURE_CALIBRATION_PRECISION_BITS);
        assert_eq!(BigInt::from(contract.requirement()), requirement(3, miss));
        let kind = contract.kind();
        assert_eq!(kind.mask(), identity.mask());
        assert_eq!(kind.span_q64(), identity.rectangle().span_q64());
        assert_eq!(kind.shutter(), identity.shutter());
        assert_eq!(kind.direction(), identity.direction());
        // Each fresh strip widens its own base by q and is decided at
        // tolerances on both sides of its widened magnitude.
        for (fresh, base) in fixture().fresh.iter().zip(bases) {
            let fresh = fresh.claim.identity();
            let reach = i64::try_from(q).unwrap();
            let [low, high] = [base.lower() - reach, base.upper() + reach];
            let magnitude = low.abs().max(high.abs());
            for (eps, verdict) in [
                (magnitude, ExposureCalibratedVerdict::Accept),
                (magnitude - 1, ExposureCalibratedVerdict::Unresolved),
            ] {
                let tolerance = ExposureTolerance::new(eps, BITS).unwrap();
                let decision = calibration.apply(fresh, base, tolerance).unwrap();
                let interval = decision.interval().unwrap();
                assert_eq!(
                    [interval.lower(), interval.upper()],
                    [low, high].map(i128::from)
                );
                assert_eq!(interval.fractional_bits(), BITS);
                assert_eq!(decision.verdict(), verdict);
                assert!(std::ptr::eq(decision.calibration(), &calibration));
                assert!(std::ptr::eq(decision.identity(), fresh));
                assert_eq!(decision.base(), base);
                assert_eq!(decision.tolerance(), tolerance);
            }
        }
    }
    // At a = 1/10 the requirement 18/5 exceeds three groups: infinite, never
    // accepted, no interval published.
    let strict = ExposureCalibrationLevel::new(1, 10).unwrap();
    let calibration =
        ExposureCalibration::calibrate(&groups, ExposureSelection::Uniform, strict).unwrap();
    assert_eq!(calibration.threshold().word(), None);
    let tolerance = ExposureTolerance::new(EXPOSURE_COVARIANCE_WORD_LIMIT - 1, BITS).unwrap();
    let fresh = fixture().fresh[0].claim.identity();
    let decision = calibration.apply(fresh, bases[0], tolerance).unwrap();
    assert_eq!(decision.interval(), None);
    assert_eq!(decision.verdict(), ExposureCalibratedVerdict::Unresolved);
}

#[test]
fn records_share_one_kind_and_denominator() {
    let base = base();
    let decided = decisions(&fixture().calibration);
    let groups = records(&decided, base);
    let level = ExposureCalibrationLevel::new(1, 2).unwrap();
    let uniform = ExposureSelection::Uniform;
    // A record of another mask, in the last group.
    let other = fixture().other_mask.decide();
    let mut mixed = groups.clone();
    mixed[2].push(ExposureCalibrationRecord::new(&other, base).unwrap());
    assert_eq!(
        ExposureCalibration::calibrate(&mixed, uniform, level).unwrap_err(),
        ExposureCalibrationRefusal::Kind(ExposurePart::Mask)
    );
    // A record on another denominator, refused at construction against its
    // own decision and in the calibration against the first record.
    let coarse = fixture().coarse.decide();
    assert_eq!(
        ExposureCalibrationRecord::new(&coarse, base).unwrap_err(),
        ExposureCalibrationRefusal::Scale
    );
    let coarse_base =
        ExposureBaseInterval::new(base.lower() >> 1, base.upper() >> 1, BITS - 1).unwrap();
    let mut mixed = groups.clone();
    mixed[1].push(ExposureCalibrationRecord::new(&coarse, coarse_base).unwrap());
    assert_eq!(
        ExposureCalibration::calibrate(&mixed, uniform, level).unwrap_err(),
        ExposureCalibrationRefusal::Scale
    );
    // The fresh query is bound to the kind part by part, then to the scale.
    let calibration = ExposureCalibration::calibrate(&groups, uniform, level).unwrap();
    let cells = history(0.75);
    let tolerance = ExposureTolerance::new(0, BITS).unwrap();
    let quarter = EXPOSURE_TURN_Q64 / 4;
    for (identity, part) in [
        (
            strip(&cells, 0, [true; MODES], quarter, SHUTTER, DIRECTION),
            ExposurePart::Mask,
        ),
        (
            strip(&cells, 0, MASK, quarter / 2, SHUTTER, DIRECTION),
            ExposurePart::Rectangle,
        ),
        (
            strip(&cells, 0, MASK, quarter, [0.0, 0.5], DIRECTION),
            ExposurePart::Shutter,
        ),
        (
            strip(&cells, 0, MASK, quarter, SHUTTER, [0.0, 1.0]),
            ExposurePart::Direction,
        ),
    ] {
        assert_eq!(
            calibration.apply(&identity, base, tolerance).unwrap_err(),
            ExposureCalibrationRefusal::Kind(part)
        );
    }
    // Lineage and origin are not part of the kind.
    let moved = strip(&cells, 1 << 60, MASK, quarter, SHUTTER, DIRECTION);
    assert!(calibration.apply(&moved, base, tolerance).is_ok());
    assert_eq!(
        calibration
            .apply(&moved, coarse_base, tolerance)
            .unwrap_err(),
        ExposureCalibrationRefusal::Scale
    );
    let coarse_tolerance = ExposureTolerance::new(0, BITS - 1).unwrap();
    assert_eq!(
        calibration
            .apply(&moved, base, coarse_tolerance)
            .unwrap_err(),
        ExposureCalibrationRefusal::Scale
    );
}

fn calibrate(
    groups: &[Vec<ExposureCalibrationRecord<'_>>],
    selection: ExposureSelection,
) -> Option<ExposureCalibrationRefusal> {
    let level = ExposureCalibrationLevel::new(1, 2).unwrap();
    ExposureCalibration::calibrate(groups, selection, level).err()
}

#[test]
fn group_structure_is_refused_before_records() {
    use ExposureCalibrationRefusal::*;
    let base = base();
    let decided = decisions(&fixture().calibration);
    let groups = records(&decided, base);
    let uniform = ExposureSelection::Uniform;
    assert_eq!(calibrate(&[], uniform), Some(Empty));
    let mut holed = groups.clone();
    holed.insert(1, Vec::new());
    assert_eq!(calibrate(&holed, uniform), Some(EmptyGroup { group: 1 }));
    // Prescribed position 3 is the last strip of every group; 4 is in none.
    assert_eq!(calibrate(&groups, ExposureSelection::Prescribed(3)), None);
    assert_eq!(
        calibrate(&groups, ExposureSelection::Prescribed(4)),
        Some(ShortGroup { group: 0 })
    );
    let mut short = groups.clone();
    short[2].pop();
    assert_eq!(
        calibrate(&short, ExposureSelection::Prescribed(3)),
        Some(ShortGroup { group: 2 })
    );
    // The limits, on copies of one committed record.
    let record = groups[0][0];
    let most = vec![vec![record]; EXPOSURE_CALIBRATION_MAX_GROUPS];
    assert_eq!(calibrate(&most, uniform), None);
    let more = vec![vec![record]; EXPOSURE_CALIBRATION_MAX_GROUPS + 1];
    assert_eq!(calibrate(&more, uniform), Some(TooManyGroups));
    let full = vec![vec![record; EXPOSURE_CALIBRATION_MAX_RECORDS]];
    assert_eq!(calibrate(&full, uniform), None);
    let over = vec![
        vec![record; EXPOSURE_CALIBRATION_MAX_RECORDS - 1],
        vec![record; 2],
    ];
    assert_eq!(calibrate(&over, uniform), Some(TooManyRecords));
    // The structure is refused before any record is read.
    let other = fixture().other_mask.decide();
    let mut mixed = holed.clone();
    mixed[0].push(ExposureCalibrationRecord::new(&other, base).unwrap());
    assert_eq!(calibrate(&mixed, uniform), Some(EmptyGroup { group: 1 }));
    // Base intervals are admitted at construction.
    let limit = EXPOSURE_COVARIANCE_WORD_LIMIT;
    assert_eq!(
        ExposureBaseInterval::new(1, 0, BITS),
        Err(Malformed(ExposureCalibrationWord::Base))
    );
    assert_eq!(
        ExposureBaseInterval::new(-limit, 0, BITS),
        Err(Range(ExposureCalibrationWord::Base))
    );
    assert_eq!(
        ExposureBaseInterval::new(0, 0, EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS + 1),
        Err(Range(ExposureCalibrationWord::FractionalBits))
    );
    assert!(ExposureBaseInterval::new(1 - limit, limit - 1, 62).is_ok());
}

#[test]
fn debug_output_does_not_grow_with_the_records() {
    // A derived Debug prints every borrowed record's claim and witness, so
    // 2^16 copies of one record would print 2^17 identities; the summary
    // prints the contract and the record count only.
    let base = base();
    let decided = decisions(&fixture().calibration);
    let groups = records(&decided, base);
    let record = groups[0][0];
    let level = ExposureCalibrationLevel::new(1, 2).unwrap();
    let uniform = ExposureSelection::Uniform;
    let single = [vec![record]];
    let full = [vec![record; EXPOSURE_CALIBRATION_MAX_RECORDS]];
    let small = ExposureCalibration::calibrate(&single, uniform, level).unwrap();
    let large = ExposureCalibration::calibrate(&full, uniform, level).unwrap();
    let [small_text, large_text] = [&small, &large].map(|c| format!("{c:?}"));
    assert!(large_text.contains("records: 65536"), "{large_text}");
    // Only the record count and the one size gain digits: 4 each.
    assert!(large_text.len() <= small_text.len() + 8, "{large_text}");
    assert!(!large_text.contains("lineage"), "{large_text}");
    let fresh = fixture().fresh[0].claim.identity();
    let tolerance = ExposureTolerance::new(0, BITS).unwrap();
    let decision = large.apply(fresh, base, tolerance).unwrap();
    let text = format!("{decision:?}");
    assert!(
        text.contains(&large_text) && !text.contains("lineage"),
        "{text}"
    );
    assert!(text.len() < large_text.len() + 512, "{text}");
}

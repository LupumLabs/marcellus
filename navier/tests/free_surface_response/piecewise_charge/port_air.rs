//! The air corner kernel against exact transcriptions of the hypotheses of
//! Lean `AirRectangle.response_of_rectangle`, on the twelve benchmark rectangles.
use super::air_records::{AirRecordFixture, RECORDS, ROUGHNESS};
use super::port::{BENCHMARK, exact, wave_numbers, words};
use super::port_allowance::{below, ratio_to_f64, upper_root};
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
    kernel::{
        drift::definite::{ComplexIntervalV1, IntervalWordsV1},
        port::{
            PortRefusal,
            stored::{
                StoredWeightV1,
                air::{
                    AirCorner, AirCornerCandidates, AirDirection, AirLawV1, AirMediumV1,
                    AirRecordV1, AirRectangleV1, AirReference, AirReferenceCandidates,
                    AirReferenceLawV1, AirRefusal, evaluate_air_corner, evaluate_air_reference,
                },
            },
        },
    },
};
use proptest::prelude::*;
use std::sync::LazyLock;

/// Air density of the rectangle benchmark, in kg/m^3.
pub(super) const AIR: f64 = 1.225;

pub(super) static WATER: LazyLock<[u64; 6]> =
    LazyLock::new(|| Parameters::new(BENCHMARK).unwrap().bits());

/// Exact value of a nonnegative decimal string.
fn decimal(text: &str) -> Q {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let digits = format!("{whole}{fraction}");
    let scale = BigInt::from(10).pow(fraction.len() as u32);
    Q::new(digits.parse::<BigInt>().unwrap(), scale)
}

fn next_up(value: f64) -> f64 {
    value.next_up()
}

fn next_down(value: f64) -> f64 {
    value.next_down()
}

pub(super) fn medium(parameters: &[u64; 6], air: u64) -> AirMediumV1 {
    AirMediumV1 {
        depth: parameters[0],
        density: parameters[1],
        gravity: parameters[3],
        tension: parameters[4],
        base_wave_number: parameters[5],
        air_density: air,
    }
}

pub(super) fn record(fixture: &AirRecordFixture) -> AirRecordV1 {
    AirRecordV1 {
        mode: fixture.mode,
        direction: if fixture.following {
            AirDirection::Following
        } else {
            AirDirection::Opposing
        },
        wind: fixture.wind.to_bits(),
        roughness: ROUGHNESS.to_bits(),
    }
}

fn interval(words: [u64; 2]) -> IntervalWordsV1 {
    IntervalWordsV1 {
        lower: words[0],
        upper: words[1],
    }
}

/// The rectangle of one record over the benchmark water and air.
pub(super) fn rectangle(fixture: &AirRecordFixture) -> AirRectangleV1 {
    AirRectangleV1 {
        record: record(fixture),
        medium: medium(&WATER, AIR.to_bits()),
        frequency: interval(fixture.frequency_words),
        response: ComplexIntervalV1 {
            real: interval(fixture.real_words),
            imaginary: interval(fixture.imaginary_words),
        },
    }
}

/// Stored weight of a signed binary64 value.
pub(super) fn weight(x: f64) -> StoredWeightV1 {
    StoredWeightV1 {
        magnitude: words(x.abs()),
        lowers: x < 0.0,
    }
}

/// The moment-form law of one record with the stored weight `Hs`.
pub(super) fn law_with(fixture: &AirRecordFixture, stored: f64) -> AirLawV1 {
    AirLawV1 {
        record: record(fixture),
        gyro: fixture.gyro.to_bits(),
        weight: weight(stored),
        wave_number: wave_numbers()[fixture.mode],
    }
}

/// The moment-form law: `Gam = 2 rho_a V`, `Hs = -K_inf`.
pub(super) fn law(fixture: &AirRecordFixture) -> AirLawV1 {
    law_with(fixture, -fixture.stiffness)
}

fn weight_value(weight: &StoredWeightV1) -> Q {
    let magnitude = exact(weight.magnitude);
    if weight.lowers { -magnitude } else { magnitude }
}

/// The failing row named by the oracle, in the kernel's order.
#[derive(Debug, PartialEq, Eq)]
enum Row {
    NegativeFrequency,
    InvertedFrequency,
    InvertedReal,
    InvertedImaginary,
    OpposingQuadrature,
    InsufficientInertia,
    ExcessiveInertia,
    InsufficientCorner,
    InsufficientSpread,
}

fn row_of(refusal: &AirRefusal) -> Option<Row> {
    Some(match refusal {
        AirRefusal::NegativeFrequency => Row::NegativeFrequency,
        AirRefusal::InvertedFrequency => Row::InvertedFrequency,
        AirRefusal::InvertedReal => Row::InvertedReal,
        AirRefusal::InvertedImaginary => Row::InvertedImaginary,
        AirRefusal::OpposingQuadrature => Row::OpposingQuadrature,
        AirRefusal::InsufficientInertia => Row::InsufficientInertia,
        AirRefusal::ExcessiveInertia => Row::ExcessiveInertia,
        AirRefusal::InsufficientCorner => Row::InsufficientCorner,
        AirRefusal::InsufficientSpread => Row::InsufficientSpread,
        _ => return None,
    })
}

/// Exact words of one evaluation and the hypotheses of Lean
/// `response_of_rectangle` (centre `(Hs, 0)`) or
/// `reference_spread_of_rectangle` (centre `(Hr, Gr)`) on them.
struct Exact {
    air: Q,
    square: Q,
    frequency: [Q; 2],
    real: [Q; 2],
    imaginary: [Q; 2],
    /// `g = s Gam`.
    gyro: Q,
    centre: [Q; 2],
    opposing: bool,
}

impl Exact {
    fn new(
        rectangle: &AirRectangleV1,
        mode: usize,
        gyro: u64,
        centre: [Q; 2],
        parameters: &[u64; 6],
        air: u64,
    ) -> Self {
        let n = WAVES[mode];
        let base = word(parameters[5]);
        let turn = word(gyro);
        let opposing = rectangle.record.direction == AirDirection::Opposing;
        let pair = |interval: &IntervalWordsV1| [word(interval.lower), word(interval.upper)];
        Self {
            air: word(air),
            square: &base * &base * q((n[0] * n[0] + n[1] * n[1]) as i64),
            frequency: pair(&rectangle.frequency),
            real: pair(&rectangle.response.real),
            imaginary: pair(&rectangle.response.imaginary),
            gyro: if opposing { -turn } else { turn },
            centre,
            opposing,
        }
    }

    fn corner(rectangle: &AirRectangleV1, law: &AirLawV1, parameters: &[u64; 6], air: u64) -> Self {
        let centre = [weight_value(&law.weight), q(0)];
        Self::new(
            rectangle,
            law.record.mode,
            law.gyro,
            centre,
            parameters,
            air,
        )
    }

    fn reference(
        rectangle: &AirRectangleV1,
        law: &AirReferenceLawV1,
        parameters: &[u64; 6],
        air: u64,
    ) -> Self {
        let centre = [word(law.reactive), word(law.slope)];
        Self::new(
            rectangle,
            law.record.mode,
            law.gyro,
            centre,
            parameters,
            air,
        )
    }

    fn quartic(&self, frequency: &Q) -> Q {
        let square = frequency * frequency;
        &self.air * &self.air * &square * &square
    }

    /// `upper`: `0 <= iU` and `rho_a^2 wU^4 <= iU^2 Q`.
    fn upper(&self, high: &Q) -> bool {
        high >= &q(0) && self.quartic(&self.frequency[1]) <= high * high * &self.square
    }

    /// `lower`: `iL <= 0` or `iL^2 Q <= rho_a^2 wL^4`.
    fn lower(&self, low: &Q) -> bool {
        low <= &q(0) || low * low * &self.square <= self.quartic(&self.frequency[0])
    }

    /// The left side of `corner` or `spread`.
    fn demand(&self, inertia: &[Q; 2]) -> Q {
        let ends = [
            &self.gyro * &self.frequency[0],
            &self.gyro * &self.frequency[1],
        ];
        let least = ends[0].clone().min(ends[1].clone());
        let most = ends[0].clone().max(ends[1].clone());
        let floor = &inertia[0] - most - &self.real[1] - &self.centre[0];
        let ceiling = &inertia[1] - least - &self.real[0] - &self.centre[0];
        let reactive = (&floor * &floor).max(&ceiling * &ceiling);
        let lower = &self.imaginary[0] - &self.centre[1];
        let upper = &self.imaginary[1] - &self.centre[1];
        let quadrature = (&lower * &lower).max(&upper * &upper);
        reactive + quadrature
    }

    fn check(&self, words: &IntervalWordsV1, radius: RadiusWordsV1, short: Row) -> Result<(), Row> {
        let inertia = [word(words.lower), word(words.upper)];
        if self.frequency[0] < q(0) {
            return Err(Row::NegativeFrequency);
        }
        if self.frequency[1] < self.frequency[0] {
            return Err(Row::InvertedFrequency);
        }
        if self.real[1] < self.real[0] {
            return Err(Row::InvertedReal);
        }
        if self.imaginary[1] < self.imaginary[0] {
            return Err(Row::InvertedImaginary);
        }
        if self.opposing && (self.imaginary[0] != q(0) || self.imaginary[1] != q(0)) {
            return Err(Row::OpposingQuadrature);
        }
        if !self.upper(&inertia[1]) {
            return Err(Row::InsufficientInertia);
        }
        if !self.lower(&inertia[0]) {
            return Err(Row::ExcessiveInertia);
        }
        let radius = exact(radius);
        if &radius * &radius < self.demand(&inertia) {
            return Err(short);
        }
        Ok(())
    }

    /// The least inertia words and the least radius word.
    fn least(&self) -> (IntervalWordsV1, RadiusWordsV1) {
        let low = self.greatest_lower();
        let high = self.least_upper();
        let inertia = [Q::from_float(low).unwrap(), Q::from_float(high).unwrap()];
        let words = IntervalWordsV1 {
            lower: low.to_bits(),
            upper: high.to_bits(),
        };
        (words, upper_root(&self.demand(&inertia)))
    }

    /// Smallest binary64 `iU` passing `upper`.
    fn least_upper(&self) -> f64 {
        let guess = ratio_to_f64(&(&self.air * &self.frequency[1] * &self.frequency[1]))
            / ratio_to_f64(&self.square).sqrt();
        let mut value = guess.max(0.0);
        while !self.upper(&Q::from_float(value).unwrap()) {
            value = next_up(value);
        }
        while value > 0.0 && self.upper(&Q::from_float(next_down(value)).unwrap()) {
            value = next_down(value);
        }
        value
    }

    /// Largest binary64 `iL` passing `lower`.
    fn greatest_lower(&self) -> f64 {
        let guess = ratio_to_f64(&(&self.air * &self.frequency[0] * &self.frequency[0]))
            / ratio_to_f64(&self.square).sqrt();
        let mut value = guess;
        while !self.lower(&Q::from_float(value).unwrap()) {
            value = next_down(value);
        }
        while self.lower(&Q::from_float(next_up(value)).unwrap()) {
            value = next_up(value);
        }
        value
    }
}

/// The proposer: the least inertia interval and the least corner word.
pub(super) fn propose(
    rectangle: &AirRectangleV1,
    law: &AirLawV1,
    parameters: &[u64; 6],
    air: u64,
) -> AirCornerCandidates {
    let (inertia, corner) = Exact::corner(rectangle, law, parameters, air).least();
    AirCornerCandidates { inertia, corner }
}

/// The proposer of a reference: the least inertia interval and spread word.
pub(super) fn propose_reference(
    rectangle: &AirRectangleV1,
    law: &AirReferenceLawV1,
    parameters: &[u64; 6],
    air: u64,
) -> AirReferenceCandidates {
    let (inertia, spread) = Exact::reference(rectangle, law, parameters, air).least();
    AirReferenceCandidates { inertia, spread }
}

/// The reference law of one record centred on its rectangle: `Hr` and `Gr`
/// the binary64 words nearest the midpoints of the intervals of `Hc` and `G`,
/// with the moment-form `Gam` and the given mass words.
pub(super) fn centred(
    fixture: &AirRecordFixture,
    mass: u64,
    mass_spread: RadiusWordsV1,
) -> AirReferenceLawV1 {
    let rectangle = rectangle(fixture);
    let exact = Exact::corner(&rectangle, &law(fixture), &WATER, AIR.to_bits());
    let (inertia, _) = exact.least();
    let inertia = [word(inertia.lower), word(inertia.upper)];
    let ends = [
        &exact.gyro * &exact.frequency[0],
        &exact.gyro * &exact.frequency[1],
    ];
    let low = &inertia[0] - ends[0].clone().max(ends[1].clone()) - &exact.real[1];
    let high = &inertia[1] - ends[0].clone().min(ends[1].clone()) - &exact.real[0];
    let reactive = ratio_to_f64(&((low + high) / q(2)));
    let slope = ratio_to_f64(&((&exact.imaginary[0] + &exact.imaginary[1]) / q(2)));
    AirReferenceLawV1 {
        record: record(fixture),
        reactive: reactive.to_bits(),
        slope: slope.to_bits(),
        gyro: fixture.gyro.to_bits(),
        mass,
        mass_spread,
        wave_number: wave_numbers()[fixture.mode],
    }
}

/// The derived reference of one record under the benchmark water and air.
pub(super) fn derived_reference(
    fixture: &AirRecordFixture,
    law: &AirReferenceLawV1,
) -> AirReference {
    let rectangle = rectangle(fixture);
    let candidates = propose_reference(&rectangle, law, &WATER, AIR.to_bits());
    evaluate_air_reference(&rectangle, law, &WATER, AIR.to_bits(), &candidates).unwrap()
}

/// The derived corner of one record under the benchmark water and air.
pub(super) fn derived(fixture: &AirRecordFixture, law: &AirLawV1) -> AirCorner {
    let rectangle = rectangle(fixture);
    let candidates = propose(&rectangle, law, &WATER, AIR.to_bits());
    evaluate_air_corner(&rectangle, law, &WATER, AIR.to_bits(), &candidates).unwrap()
}

fn run(
    rectangle: &AirRectangleV1,
    law: &AirLawV1,
    candidates: &AirCornerCandidates,
) -> Result<AirCorner, AirRefusal> {
    let actual = evaluate_air_corner(rectangle, law, &WATER, AIR.to_bits(), candidates);
    let expected = Exact::corner(rectangle, law, &WATER, AIR.to_bits()).check(
        &candidates.inertia,
        candidates.corner,
        Row::InsufficientCorner,
    );
    match (&actual, &expected) {
        (Ok(_), Ok(())) => {}
        (Err(refusal), Err(row)) => assert_eq!(row_of(refusal).as_ref(), Some(row)),
        _ => panic!("kernel {:?} against oracle {expected:?}", actual.err()),
    }
    actual
}

fn run_reference(
    rectangle: &AirRectangleV1,
    law: &AirReferenceLawV1,
    candidates: &AirReferenceCandidates,
) -> Result<AirReference, AirRefusal> {
    let actual = evaluate_air_reference(rectangle, law, &WATER, AIR.to_bits(), candidates);
    let expected = Exact::reference(rectangle, law, &WATER, AIR.to_bits()).check(
        &candidates.inertia,
        candidates.spread,
        Row::InsufficientSpread,
    );
    match (&actual, &expected) {
        (Ok(_), Ok(())) => {}
        (Err(refusal), Err(row)) => assert_eq!(row_of(refusal).as_ref(), Some(row)),
        _ => panic!("kernel {:?} against oracle {expected:?}", actual.err()),
    }
    actual
}

#[test]
fn twelve_records_derive_reference_spreads_of_their_width() {
    for fixture in &RECORDS {
        let rectangle = rectangle(fixture);
        let law = centred(fixture, 0, RadiusWordsV1::ZERO);
        let candidates = propose_reference(&rectangle, &law, &WATER, AIR.to_bits());
        let reference = run_reference(&rectangle, &law, &candidates).unwrap();
        assert_eq!(reference.spread(), candidates.spread);
        assert_eq!(reference.record(), record(fixture));
        assert_eq!(reference.law(), law);
        assert_eq!(reference.parameters(), *WATER);
        assert_eq!(reference.air_density(), AIR.to_bits());
        assert_eq!(reference.frequency(), rectangle.frequency);
        assert_eq!(reference.inertia(), candidates.inertia);
        let words = reference.reference();
        assert_eq!(
            (words.reactive, words.slope, words.gyro),
            (law.reactive, law.slope, law.gyro)
        );
        assert_eq!(words.spread, candidates.spread);
        assert_eq!(words.gyro_spread, RadiusWordsV1::ZERO);
        // The spread is the half diagonal of the rectangle of `(Hc, G)` up to
        // the rounding of the centre: at most 1e-10 Pa/m on every record.
        let value = ratio_to_f64(&exact(reference.spread()));
        assert!(value < 1.0e-10, "{value}");
        eprintln!(
            "mode {} {:>4} m/s {}: derived spread {value:.3e} Pa/m",
            fixture.mode,
            fixture.wind,
            if fixture.following { "+" } else { "-" },
        );
        let low = AirReferenceCandidates {
            spread: below(candidates.spread),
            ..candidates
        };
        assert!(matches!(
            run_reference(&rectangle, &law, &low),
            Err(AirRefusal::InsufficientSpread)
        ));
        let short = AirReferenceCandidates {
            inertia: IntervalWordsV1 {
                upper: next_down(f64::from_bits(candidates.inertia.upper)).to_bits(),
                ..candidates.inertia
            },
            ..candidates
        };
        assert!(matches!(
            run_reference(&rectangle, &law, &short),
            Err(AirRefusal::InsufficientInertia)
        ));
    }
    // The reference binds its record as the corner does.
    let law = centred(&RECORDS[2], 0, RadiusWordsV1::ZERO);
    let candidates = propose_reference(&rectangle(&RECORDS[2]), &law, &WATER, AIR.to_bits());
    assert!(matches!(
        evaluate_air_reference(
            &rectangle(&RECORDS[4]),
            &law,
            &WATER,
            AIR.to_bits(),
            &candidates
        ),
        Err(AirRefusal::ForeignWind)
    ));
    let mut ragged = candidates;
    ragged.spread.significand >>= 1;
    assert!(matches!(
        evaluate_air_reference(
            &rectangle(&RECORDS[2]),
            &law,
            &WATER,
            AIR.to_bits(),
            &ragged
        ),
        Err(AirRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::Noncanonical
        )))
    ));
}

#[test]
fn rectangle_words_round_outward_and_tightly() {
    for fixture in &RECORDS {
        for (decimals, words) in [
            (fixture.real, fixture.real_words),
            (fixture.imaginary, fixture.imaginary_words),
            (fixture.frequency, fixture.frequency_words),
        ] {
            let [low, high] = [decimal(decimals[0]), decimal(decimals[1])];
            let [lower, upper] = words.map(f64::from_bits);
            assert!(low <= high);
            assert!(Q::from_float(lower).unwrap() <= low);
            assert!(Q::from_float(upper).unwrap() >= high);
            assert!(Q::from_float(next_up(lower)).unwrap() > low);
            assert!(Q::from_float(next_down(upper)).unwrap() < high);
        }
        // Opposing records carry no quadrature.
        if !fixture.following {
            assert_eq!(fixture.imaginary_words, [0, 0]);
        }
    }
    // The medium words are those of the benchmark water and the record's air.
    let water = medium(&WATER, AIR.to_bits());
    let nearest = [1.0, 1000.0, 9.81, 0.072, 0.7, 1.225].map(f64::to_bits);
    assert_eq!(
        [
            water.depth,
            water.density,
            water.gravity,
            water.tension,
            water.base_wave_number,
            water.air_density,
        ],
        nearest
    );
}

#[test]
fn twelve_records_derive_their_least_corners() {
    for fixture in &RECORDS {
        let rectangle = rectangle(fixture);
        let law = law(fixture);
        let candidates = propose(&rectangle, &law, &WATER, AIR.to_bits());
        let corner = run(&rectangle, &law, &candidates).unwrap();
        assert_eq!(corner.response(), candidates.corner);
        assert_eq!(corner.record(), record(fixture));
        assert_eq!(corner.law(), law);
        assert_eq!(corner.parameters(), *WATER);
        assert_eq!(corner.air_density(), AIR.to_bits());
        assert_eq!(corner.frequency(), rectangle.frequency);
        assert_eq!(corner.inertia(), candidates.inertia);
        let value = ratio_to_f64(&exact(corner.response()));
        assert!(
            (value - fixture.audit).abs() < 1.0e-6,
            "{value} against {}",
            fixture.audit
        );
        eprintln!(
            "mode {} {:>4} m/s {}: derived corner {value:.7} Pa/m (reference {:.6})",
            fixture.mode,
            fixture.wind,
            if fixture.following { "+" } else { "-" },
            fixture.audit
        );

        // Each least word passes and one unit in its last place fails.
        let low = AirCornerCandidates {
            corner: below(candidates.corner),
            ..candidates
        };
        assert!(matches!(
            run(&rectangle, &law, &low),
            Err(AirRefusal::InsufficientCorner)
        ));
        let short = AirCornerCandidates {
            inertia: IntervalWordsV1 {
                upper: next_down(f64::from_bits(candidates.inertia.upper)).to_bits(),
                ..candidates.inertia
            },
            ..candidates
        };
        assert!(matches!(
            run(&rectangle, &law, &short),
            Err(AirRefusal::InsufficientInertia)
        ));
        let excess = AirCornerCandidates {
            inertia: IntervalWordsV1 {
                lower: next_up(f64::from_bits(candidates.inertia.lower)).to_bits(),
                ..candidates.inertia
            },
            ..candidates
        };
        assert!(matches!(
            run(&rectangle, &law, &excess),
            Err(AirRefusal::ExcessiveInertia)
        ));
    }
}

#[test]
fn records_bind_their_mode_direction_wind_roughness_and_medium() {
    let ten = &RECORDS[2];
    assert!(ten.mode == 0 && ten.following && ten.wind == 10.0);
    let law = law(ten);
    let own = rectangle(ten);
    let candidates = propose(&own, &law, &WATER, AIR.to_bits());
    assert!(run(&own, &law, &candidates).is_ok());
    let refused = |rectangle: &AirRectangleV1, law: &AirLawV1| {
        evaluate_air_corner(rectangle, law, &WATER, AIR.to_bits(), &candidates).err()
    };
    // Another record: the 20 m/s rectangle for the 10 m/s law.
    assert!(matches!(
        refused(&rectangle(&RECORDS[4]), &law),
        Some(AirRefusal::ForeignWind)
    ));
    // The other direction.
    assert!(matches!(
        refused(&rectangle(&RECORDS[3]), &law),
        Some(AirRefusal::ForeignDirection)
    ));
    // Another mode: the (1,2) rectangle at 10 m/s.
    assert!(matches!(
        refused(&rectangle(&RECORDS[8]), &law),
        Some(AirRefusal::ForeignMode)
    ));
    let mut rough = own;
    rough.record.roughness = 1.0e-4_f64.to_bits();
    assert!(matches!(
        refused(&rough, &law),
        Some(AirRefusal::ForeignRoughness)
    ));
    let mut lost = law;
    lost.record.mode = 3;
    assert!(matches!(
        refused(&own, &lost),
        Some(AirRefusal::UnknownMode)
    ));
    // Medium words: each one, then the evaluation's own words.
    for index in 0..6 {
        let mut other = own;
        let field = match index {
            0 => &mut other.medium.depth,
            1 => &mut other.medium.density,
            2 => &mut other.medium.gravity,
            3 => &mut other.medium.tension,
            4 => &mut other.medium.base_wave_number,
            _ => &mut other.medium.air_density,
        };
        *field = next_up(f64::from_bits(*field)).to_bits();
        assert!(matches!(
            refused(&other, &law),
            Some(AirRefusal::ForeignMedium)
        ));
    }
    let mut viscous = *WATER;
    viscous[2] = 0.002_f64.to_bits();
    assert!(evaluate_air_corner(&own, &law, &viscous, AIR.to_bits(), &candidates).is_ok());
    assert!(matches!(
        evaluate_air_corner(&own, &law, &WATER, 1.2_f64.to_bits(), &candidates),
        Err(AirRefusal::ForeignMedium)
    ));
}

#[test]
fn every_new_refusal_names_its_row() {
    let fixture = &RECORDS[2];
    let law = law(fixture);
    let own = rectangle(fixture);
    let candidates = propose(&own, &law, &WATER, AIR.to_bits());
    let with = |change: &dyn Fn(&mut AirRectangleV1)| {
        let mut changed = own;
        change(&mut changed);
        run(&changed, &law, &candidates).err()
    };
    let swap = |interval: &mut IntervalWordsV1| {
        std::mem::swap(&mut interval.lower, &mut interval.upper);
    };
    assert!(matches!(
        with(&|r| swap(&mut r.response.real)),
        Some(AirRefusal::InvertedReal)
    ));
    assert!(matches!(
        with(&|r| swap(&mut r.response.imaginary)),
        Some(AirRefusal::InvertedImaginary)
    ));
    assert!(matches!(
        with(&|r| swap(&mut r.frequency)),
        Some(AirRefusal::InvertedFrequency)
    ));
    assert!(matches!(
        with(&|r| r.frequency.lower = (-1.0_f64).to_bits()),
        Some(AirRefusal::NegativeFrequency)
    ));
    // A negative zero frequency word is the value zero.
    let zero = AirRectangleV1 {
        frequency: IntervalWordsV1 {
            lower: (-0.0_f64).to_bits(),
            ..own.frequency
        },
        ..own
    };
    let low = propose(&zero, &law, &WATER, AIR.to_bits());
    assert!(run(&zero, &law, &low).is_ok());

    // An opposing rectangle with a quadrature word.
    let opposing = &RECORDS[3];
    let against = law_with(opposing, -opposing.stiffness);
    let mut quadrature = rectangle(opposing);
    quadrature.response.imaginary.upper = 1.0e-12_f64.to_bits();
    let proposal = propose(&quadrature, &against, &WATER, AIR.to_bits());
    assert!(matches!(
        run(&quadrature, &against, &proposal),
        Err(AirRefusal::OpposingQuadrature)
    ));
    // A following rectangle may carry it.
    let mut following = own;
    following.response.imaginary.lower = 0;
    let proposal = propose(&following, &law, &WATER, AIR.to_bits());
    assert!(run(&following, &law, &proposal).is_ok());

    // The inertia upper word below zero fails its sign.
    let negative = AirCornerCandidates {
        inertia: IntervalWordsV1 {
            upper: (-1.0_f64).to_bits(),
            lower: (-2.0_f64).to_bits(),
        },
        ..candidates
    };
    assert!(matches!(
        run(&own, &law, &negative),
        Err(AirRefusal::InsufficientInertia)
    ));

    // Word-level refusals.
    let evaluate = |rectangle: &AirRectangleV1, law: &AirLawV1, air: u64, candidates| {
        evaluate_air_corner(rectangle, law, &WATER, air, candidates).err()
    };
    let mut noncanonical = law;
    noncanonical.weight = StoredWeightV1 {
        magnitude: RadiusWordsV1::ZERO,
        lowers: true,
    };
    assert!(matches!(
        evaluate(&own, &noncanonical, AIR.to_bits(), &candidates),
        Some(AirRefusal::NoncanonicalWeight)
    ));
    let mut negative_air = own;
    negative_air.medium.air_density = (-AIR).to_bits();
    assert!(matches!(
        evaluate(&negative_air, &law, (-AIR).to_bits(), &candidates),
        Some(AirRefusal::NegativeAirDensity)
    ));
    let mut unnatural = own;
    unnatural.response.real.upper = f64::NAN.to_bits();
    assert!(matches!(
        evaluate(&unnatural, &law, AIR.to_bits(), &candidates),
        Some(AirRefusal::Nonfinite)
    ));
    let mut fine = own;
    fine.response.imaginary.lower = 1.0e-300_f64.to_bits();
    assert!(matches!(
        evaluate(&fine, &law, AIR.to_bits(), &candidates),
        Some(AirRefusal::InputCapacity)
    ));
    let mut ragged = candidates;
    ragged.corner.significand >>= 1;
    assert!(matches!(
        evaluate(&own, &law, AIR.to_bits(), &ragged),
        Some(AirRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::Noncanonical
        )))
    ));
}

#[test]
fn any_gyroscopic_split_is_exact() {
    // The corner moves with the split, but every split passes its own rows:
    // the moments are no premise.
    let fixture = &RECORDS[2];
    let own = rectangle(fixture);
    let mut corners = Vec::new();
    for gyro in [0.0, fixture.gyro, 2.0 * fixture.gyro, -fixture.gyro] {
        let law = AirLawV1 {
            gyro: gyro.to_bits(),
            ..law(fixture)
        };
        let candidates = propose(&own, &law, &WATER, AIR.to_bits());
        let corner = run(&own, &law, &candidates).unwrap();
        corners.push(ratio_to_f64(&exact(corner.response())));
    }
    // The moment split is the smallest of these.
    assert!(corners[1] < corners[0] && corners[1] < corners[2] && corners[1] < corners[3]);
}

#[test]
fn the_grid_reaches_every_row_on_both_signs_of_the_gyroscopic_term() {
    // Small dyadic words over both directions, both signs of `g`, inertia
    // words of both signs and corners on both sides of every threshold.
    let mut reached = std::collections::BTreeSet::new();
    let values: [f64; 4] = [-1.0, 0.0, 0.5, 2.0];
    for fixture in [&RECORDS[2], &RECORDS[3]] {
        for gyro in [-3.0_f64, 0.0, 3.0] {
            for low in values {
                for high in values {
                    for (real, imaginary) in [
                        ((-1.0, 2.0), (0.0, 0.0)),
                        ((-1.0, 2.0), (0.0, 1.0)),
                        ((-1.0, 2.0), (1.0, 0.0)),
                        ((2.0, -1.0), (0.0, 0.0)),
                    ] {
                        for (start, end) in [(0.5, 1.0), (1.0, 0.5), (-0.5, 1.0)] {
                            for corner in [0.0_f64, 1.0, 4.0, 16.0] {
                                let mut rectangle = rectangle(fixture);
                                rectangle.response.real =
                                    interval([f64::to_bits(real.0), f64::to_bits(real.1)]);
                                rectangle.response.imaginary = interval([
                                    f64::to_bits(imaginary.0),
                                    f64::to_bits(imaginary.1),
                                ]);
                                rectangle.frequency =
                                    interval([f64::to_bits(start), f64::to_bits(end)]);
                                let law = AirLawV1 {
                                    gyro: gyro.to_bits(),
                                    ..law_with(fixture, 0.25)
                                };
                                let candidates = AirCornerCandidates {
                                    inertia: interval([low.to_bits(), high.to_bits()]),
                                    corner: words(corner),
                                };
                                let row = match run(&rectangle, &law, &candidates) {
                                    Ok(_) => "accepted".to_string(),
                                    Err(refusal) => format!("{:?}", row_of(&refusal).unwrap()),
                                };
                                reached.insert(row);
                            }
                        }
                    }
                }
            }
        }
    }
    let every = [
        "accepted",
        "NegativeFrequency",
        "InvertedFrequency",
        "InvertedReal",
        "InvertedImaginary",
        "OpposingQuadrature",
        "InsufficientInertia",
        "ExcessiveInertia",
        "InsufficientCorner",
    ];
    assert_eq!(
        reached,
        every.iter().map(|row| row.to_string()).collect(),
        "{reached:?}"
    );
}

fn dyadic() -> impl Strategy<Value = f64> {
    (-48_i32..=48).prop_map(|k| k as f64 / 4.0)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn acceptance_matches_the_lean_hypotheses(
        index in 0usize..12,
        real in (dyadic(), dyadic()),
        imaginary in (dyadic(), dyadic()),
        frequency in (dyadic(), dyadic()),
        inertia in (dyadic(), dyadic()),
        gyro in dyadic(),
        stored in dyadic(),
        corner in 0_i32..=64,
    ) {
        let fixture = &RECORDS[index];
        let mut rectangle = rectangle(fixture);
        rectangle.response.real = IntervalWordsV1 { lower: real.0.to_bits(), upper: real.1.to_bits() };
        rectangle.response.imaginary =
            IntervalWordsV1 { lower: imaginary.0.to_bits(), upper: imaginary.1.to_bits() };
        rectangle.frequency =
            IntervalWordsV1 { lower: frequency.0.to_bits(), upper: frequency.1.to_bits() };
        let law = AirLawV1 { gyro: gyro.to_bits(), ..law_with(fixture, stored) };
        let candidates = AirCornerCandidates {
            inertia: IntervalWordsV1 { lower: inertia.0.to_bits(), upper: inertia.1.to_bits() },
            corner: words(corner as f64 / 2.0),
        };
        let _ = run(&rectangle, &law, &candidates);
    }

    #[test]
    fn least_words_bracket_every_record_under_any_law(
        index in 0usize..12,
        gyro in dyadic(),
        stored in dyadic(),
    ) {
        let fixture = &RECORDS[index];
        let rectangle = rectangle(fixture);
        let law = AirLawV1 { gyro: (gyro * 8.0).to_bits(), ..law_with(fixture, stored * 16.0) };
        let candidates = propose(&rectangle, &law, &WATER, AIR.to_bits());
        prop_assert!(run(&rectangle, &law, &candidates).is_ok());
        let low = AirCornerCandidates { corner: below(candidates.corner), ..candidates };
        prop_assert!(matches!(run(&rectangle, &law, &low), Err(AirRefusal::InsufficientCorner)));
    }
}

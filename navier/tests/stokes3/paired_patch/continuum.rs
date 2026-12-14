//! Conditional scalar checks for the fixed positive X patch.
//! The comparison assumes the supplied continuum intervals, including their
//! Taylor polynomial and stability premises.

use super::{Age, Decision, Work, r};
use num_rational::BigRational as R;

// Exact decimal endpoints for the degree-two comparison at 1/16 s.
const COMPARISON_DEGREE_TWO: [&str; 2] = [
    "0.01920791524370334639507656066103049677901755556880",
    "0.02081881663990883950578309960358457189890673259575",
];
// Exact decimal endpoints for the degree-three comparison at 1/16 s.
const COMPARISON_DEGREE_THREE: [&str; 2] = [
    "0.01993310775768677802136899457794279056814785237663",
    "0.02011171350810686794088600971799053993969090512206",
];
// Held-out degree-three comparison at 3/32 s.
const HELD_OUT_DEGREE_THREE: [&str; 2] = [
    "0.01982287115248345144019734991901679893260717468256",
    "0.02080062269675708319868450714850126731082921243909",
];

#[derive(Debug, PartialEq, Eq)]
enum ScalarError {
    InvertedInterval,
    NonfiniteCenter,
}

struct Interval {
    lower: R,
    upper: R,
}
impl Interval {
    fn new(lower: R, upper: R) -> Result<Self, ScalarError> {
        if lower > upper {
            return Err(ScalarError::InvertedInterval);
        }
        Ok(Self { lower, upper })
    }

    fn report([lower, upper]: [&str; 2]) -> Self {
        // Ratio::from_str parses the integer numerator and denominator exactly.
        fn decimal(value: &str) -> R {
            let (whole, fraction) = value.split_once('.').unwrap();
            let denominator = format!("1{}", "0".repeat(fraction.len()));
            format!("{whole}{fraction}/{denominator}").parse().unwrap()
        }
        Self::new(decimal(lower), decimal(upper)).unwrap()
    }

    fn signed_error(&self, word: u64) -> Result<(R, R), ScalarError> {
        let center = R::from_float(f64::from_bits(word)).ok_or(ScalarError::NonfiniteCenter)?;
        Ok((&center - &self.upper, center - &self.lower))
    }

    fn decision(&self, word: u64) -> Result<Decision, ScalarError> {
        let (lower, upper) = self.signed_error(word)?;
        let tolerance = r(1, 500);
        let negative = -&tolerance;
        Ok(if lower >= negative && upper <= tolerance {
            Decision::Meets
        } else if lower > tolerance || upper < negative {
            Decision::Misses
        } else {
            Decision::ValidWide
        })
    }
}

#[derive(Clone, Copy)]
pub(super) struct Words {
    pub(super) coarse: u64,
    pub(super) fine: u64,
    pub(super) paired: u64,
    pub(super) adverse: u64,
}

// Independent initial paired-traction bounds for the fixed positive X patch.
const ARCHIVE: [Words; 2] = [
    Words {
        coarse: 0x3f9c_c06f_055d_6027,
        fine: 0x3f96_b275_4766_98f2,
        paired: 0x3f94_adcc_b2bf_0136,
        adverse: 0x3fad_6e17_f530_a885,
    },
    Words {
        coarse: 0x3f9c_f532_b4f8_e658,
        fine: 0x3f96_f7f5_71fa_fcff,
        paired: 0x3f94_f8e1_0651_048c,
        adverse: 0x3fad_8d7f_50f9_30d4,
    },
];

pub(super) fn check_x_normal(age: Age, words: Words) {
    let (degree, endpoints) = match age {
        Age::Comparison => (2, COMPARISON_DEGREE_TWO),
        Age::HeldOut => (3, HELD_OUT_DEGREE_THREE),
    };
    let interval = Interval::report(endpoints);
    assert_eq!(interval.decision(words.paired), Ok(Decision::Meets));
    assert_eq!(interval.decision(words.adverse), Ok(Decision::Misses));
    let fine = interval.decision(words.fine).unwrap();
    let tightened_fine = (age == Age::Comparison).then(|| {
        Interval::report(COMPARISON_DEGREE_THREE)
            .decision(words.fine)
            .unwrap()
    });
    let archived = ARCHIVE[age.index()];
    eprintln!(
        "STOKES3_CONDITIONAL_X time={:016x} degree={degree} paired={:016x} archived={:016x} fine={fine:?} fine_deg3={tightened_fine:?} same_archive=[{},{},{},{}]",
        age.time().to_bits(),
        words.paired,
        archived.paired,
        words.coarse == archived.coarse,
        words.fine == archived.fine,
        words.paired == archived.paired,
        words.adverse == archived.adverse,
    );
}

#[test]
fn continuum_archived_x_normal_scalar() {
    let mut work = Work::new();
    for age in [Age::Comparison, Age::HeldOut] {
        let words = ARCHIVE[age.index()];
        let remade = work
            .rounded(
                [f64::from_bits(words.coarse); 3],
                [f64::from_bits(words.fine); 3],
            )
            .unwrap()[0];
        assert_eq!(remade.to_bits(), words.paired);
        check_x_normal(age, words);
    }
    let fine = ARCHIVE[Age::Comparison.index()].fine;
    assert_eq!(
        Interval::report(COMPARISON_DEGREE_TWO).decision(fine),
        Ok(Decision::ValidWide)
    );
    let tighter = Interval::report(COMPARISON_DEGREE_THREE);
    assert_eq!(tighter.decision(fine), Ok(Decision::Misses));
    assert!(tighter.signed_error(fine).unwrap().0 > r(1, 500));
    // Finest paired-traction benchmark at positive time.
    let next_grid = 0x3f95_0f3e_85b3_5ce8;
    assert_eq!(
        Interval::report(COMPARISON_DEGREE_TWO).decision(next_grid),
        Ok(Decision::Meets)
    );
}

#[test]
fn continuum_scalar_decision_boundaries_and_refusals() {
    let zero = 0.0_f64.to_bits();
    let tolerance = r(1, 500);
    let outside = r(2001, 1_000_000);
    for sign in [-1, 1] {
        let boundary = r(sign, 1) * &tolerance;
        let exterior = r(sign, 1) * &outside;
        let at_boundary = Interval::new(boundary.clone(), boundary.clone()).unwrap();
        assert_eq!(at_boundary.decision(zero), Ok(Decision::Meets));
        let beyond = Interval::new(exterior.clone(), exterior.clone()).unwrap();
        assert_eq!(beyond.decision(zero), Ok(Decision::Misses));
        let touching = Interval::new(
            boundary.clone().min(exterior.clone()),
            boundary.max(exterior),
        )
        .unwrap();
        assert_eq!(touching.decision(zero), Ok(Decision::ValidWide));
    }
    assert!(matches!(
        Interval::new(r(1, 1), r(0, 1)),
        Err(ScalarError::InvertedInterval)
    ));
    let target = Interval::report(COMPARISON_DEGREE_TWO);
    for nonfinite in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert_eq!(
            target.decision(nonfinite.to_bits()),
            Err(ScalarError::NonfiniteCenter)
        );
    }
}

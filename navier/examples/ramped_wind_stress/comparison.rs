use super::{checked, natural};
use navier::free_surface::{
    phase::{self, TurnCoordinate},
    response::{
        Budget, CellLocalTime, MODES, PROBE_POINT_FRACTIONAL_BITS, Receipt, Vorticity,
        VorticityCoefficient, VorticityDepth, WAVES,
    },
};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use std::{fmt, io};

pub(super) const CURL_TOLERANCE_DENOMINATOR: u16 = 512;
pub(super) const CURL_COMPONENTS: [&str; 3] = ["curl_x", "curl_y", "curl_z"];
pub(super) const PHASES: usize = 2 * MODES;
pub(super) type PhaseCoefficients = [BigRational; PHASES];
pub(super) type ModalCurlDifference = [PhaseCoefficients; 3];
pub(super) type PhaseBox = [[BigRational; 2]; PHASES];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ToleranceDecision {
    Within,
    Exceeds,
    Unresolved,
}

impl fmt::Display for ToleranceDecision {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Within => "within",
            Self::Exceeds => "exceeds",
            Self::Unresolved => "unresolved",
        })
    }
}

pub(super) fn common_denominator<'a>(values: impl Iterator<Item = &'a BigRational>) -> BigInt {
    values.fold(BigInt::from(1), |common, value| {
        let denominator = value.denom();
        let mut a = common.clone();
        let mut b = denominator.clone();
        while b != BigInt::ZERO {
            let remainder = &a % &b;
            a = b;
            b = remainder;
        }
        common / a * denominator
    })
}

/// Closed interval for a difference or its magnitude in the quantity's physical units.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct DifferenceInterval {
    lower: BigRational,
    upper: BigRational,
}

impl DifferenceInterval {
    fn zero() -> Self {
        Self {
            lower: BigRational::ZERO,
            upper: BigRational::ZERO,
        }
    }

    pub(super) fn new(lower: BigRational, upper: BigRational) -> Self {
        assert!(lower <= upper, "reversed difference interval");
        Self { lower, upper }
    }

    pub(super) fn lower(&self) -> &BigRational {
        &self.lower
    }

    pub(super) fn upper(&self) -> &BigRational {
        &self.upper
    }

    pub(super) fn absolute(&self) -> Self {
        Self {
            lower: BigRational::ZERO.max(self.lower.clone()).max(-&self.upper),
            upper: self.upper.clone().max(-&self.lower),
        }
    }

    /// Compare the entire interval to the closed band from −tolerance to +tolerance.
    pub(super) fn decision(&self, tolerance: &BigRational) -> ToleranceDecision {
        assert!(tolerance >= &BigRational::ZERO, "negative tolerance");
        let negative_tolerance = -tolerance;
        if self.lower() >= &negative_tolerance && self.upper() <= tolerance {
            ToleranceDecision::Within
        } else if self.lower() > tolerance || self.upper() < &negative_tolerance {
            ToleranceDecision::Exceeds
        } else {
            ToleranceDecision::Unresolved
        }
    }

    /// Round outward to integer words in units of 2^−fraction_bits for display.
    pub(super) fn outward_words(&self, fraction_bits: u32) -> [BigInt; 2] {
        let scale = BigInt::from(1) << fraction_bits;
        [
            (self.lower() * &scale).floor().to_integer(),
            (self.upper() * &scale).ceil().to_integer(),
        ]
    }

    fn add_phase_term(&mut self, coefficient: &BigRational, mut phase: [&BigRational; 2]) {
        if coefficient.numer().sign() == Sign::Minus {
            phase.swap(0, 1);
        }
        self.lower += coefficient * phase[0];
        self.upper += coefficient * phase[1];
    }
}

pub(super) fn coefficient_ratio(value: &VorticityCoefficient) -> BigRational {
    let mut numerator = BigInt::from(natural(value.numerator()));
    let mut denominator = BigInt::from(natural(value.denominator()));
    if value.is_negative() {
        numerator = -numerator;
    }
    let exponent = value.binary_exponent();
    if exponent >= 0 {
        numerator <<= exponent as usize;
    } else {
        denominator <<= exponent.unsigned_abs() as usize;
    }
    BigRational::new(numerator, denominator)
}

pub(super) fn receipt_curl_difference(
    candidate: (&Receipt<'_>, &mut Budget),
    hold: (&Receipt<'_>, &mut Budget),
    depth: VorticityDepth,
    time: CellLocalTime,
) -> io::Result<ModalCurlDifference> {
    let [candidate, hold] = receipt_curl_pair(candidate, hold, depth, time)?;
    modal_curl_difference(&candidate, &hold)
}

pub(super) fn receipt_curl_pair<'r, 'o>(
    (candidate, candidate_budget): (&'r Receipt<'o>, &mut Budget),
    (hold, hold_budget): (&'r Receipt<'o>, &mut Budget),
    depth: VorticityDepth,
    time: CellLocalTime,
) -> io::Result<[Vorticity<'r, 'o>; 2]> {
    let candidate = checked(
        "observe candidate successor curl",
        candidate.vorticity(depth, time, candidate_budget),
    )?;
    let hold = checked(
        "observe hold successor curl",
        hold.vorticity(depth, time, hold_budget),
    )?;
    Ok([candidate, hold])
}

/// Candidate minus hold curl coefficients in x/y/z order, then by wave and phase.
pub(super) fn modal_curl_difference(
    candidate: &Vorticity<'_, '_>,
    hold: &Vorticity<'_, '_>,
) -> io::Result<ModalCurlDifference> {
    let actual = candidate.receipt();
    let control = hold.receipt();
    if candidate.words().depth != hold.words().depth
        || candidate.words().time != hold.words().time
        || actual.operator().parameters() != control.operator().parameters()
        || actual.start().to_bits() != control.start().to_bits()
        || actual.duration().to_bits() != control.duration().to_bits()
        || actual.method() != control.method()
        || actual
            .stage_times()
            .iter()
            .map(|time| time.to_bits())
            .ne(control.stage_times().iter().map(|time| time.to_bits()))
    {
        return Err(io::Error::other(
            "curl readings have different query contexts",
        ));
    }

    let mut differences = std::array::from_fn(|_| std::array::from_fn(|_| BigRational::ZERO));
    for (index, wave) in WAVES.into_iter().enumerate() {
        let mismatch = || io::Error::other("curl readings have different catalogue waves");
        let actual = candidate.mode(index).ok_or_else(mismatch)?;
        let control = hold.mode(index).ok_or_else(mismatch)?;
        if actual.wave() != wave || control.wave() != wave {
            return Err(mismatch());
        }
        let phases = [
            (actual.cosine(), control.cosine()),
            (actual.sine(), control.sine()),
        ];
        for (phase, (actual, control)) in phases.into_iter().enumerate() {
            for ((component, actual), control) in differences.iter_mut().zip(actual).zip(control) {
                component[2 * index + phase] =
                    coefficient_ratio(actual) - coefficient_ratio(control);
            }
        }
    }
    Ok(differences)
}

pub(super) fn phase_box(site: [TurnCoordinate; 2]) -> PhaseBox {
    let phases = WAVES.map(|wave| {
        let bounds = phase::evaluate(wave, site);
        [bounds.cosine(), bounds.sine()]
    });
    let denominator = BigInt::from(1_u64 << 48);
    std::array::from_fn(|index| {
        let bounds = phases[index / 2][index % 2];
        [bounds.lower_q48(), bounds.upper_q48()]
            .map(|word| BigRational::new(word.into(), denominator.clone()))
    })
}

pub(super) fn point_interval(
    coefficients: &PhaseCoefficients,
    phases: &PhaseBox,
) -> DifferenceInterval {
    let mut interval = DifferenceInterval::zero();
    for (coefficient, phase) in coefficients.iter().zip(phases) {
        interval.add_phase_term(coefficient, phase.each_ref());
    }
    interval
}

pub(super) fn tolerance(denominator: u16) -> BigRational {
    BigRational::new(1.into(), denominator.into())
}

/// Report the first proved exceedance and the first unresolved bound before it.
/// Without a proved exceedance, look for unresolved bounds across the full scan.
pub(super) fn first_exceedance(
    samples: impl IntoIterator<Item = (usize, ToleranceDecision)>,
) -> (Option<usize>, Option<usize>) {
    let mut first_unresolved = None;
    for (boundary, decision) in samples {
        match decision {
            ToleranceDecision::Exceeds => return (Some(boundary), first_unresolved),
            ToleranceDecision::Unresolved => {
                first_unresolved.get_or_insert(boundary);
            }
            ToleranceDecision::Within => {}
        }
    }
    (None, first_unresolved)
}

/// Candidate minus hold pressure jump in Pa. Inputs are signed lower and upper Q64 words.
/// The caller matches the predecessor and query site.
pub(super) fn pressure_jump_difference(
    [candidate_lower, candidate_upper]: [&BigInt; 2],
    [hold_lower, hold_upper]: [&BigInt; 2],
) -> io::Result<DifferenceInterval> {
    if candidate_lower > candidate_upper || hold_lower > hold_upper {
        return Err(io::Error::other("pressure jump interval is reversed"));
    }
    let denominator = BigInt::from(1) << PROBE_POINT_FRACTIONAL_BITS;
    Ok(DifferenceInterval {
        lower: BigRational::new(candidate_lower - hold_upper, denominator.clone()),
        upper: BigRational::new(candidate_upper - hold_lower, denominator),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use navier::free_surface::response::{
        Budget, CellLocalTime, Limits, MODES, Method, ModeCoefficients, Operator, Parameters,
        Receipt, Traction, VORTICITY_WORK_BOUND, VerticalOrder, VorticityDepth,
    };

    const SITE: [TurnCoordinate; 2] = [TurnCoordinate::from_word(1 << 61); 2];

    fn curl_difference(
        candidate: &Vorticity<'_, '_>,
        hold: &Vorticity<'_, '_>,
        site: [TurnCoordinate; 2],
    ) -> io::Result<[DifferenceInterval; 3]> {
        let differences = modal_curl_difference(candidate, hold)?;
        let phases = phase_box(site);
        Ok(differences
            .each_ref()
            .map(|component| point_interval(component, &phases)))
    }

    fn q(numerator: i64, denominator: i64) -> BigRational {
        BigRational::new(numerator.into(), denominator.into())
    }

    #[test]
    fn signed_phase_terms_reverse_the_negative_products() {
        let mut interval = DifferenceInterval::zero();
        interval.add_phase_term(&q(2, 1), [&q(1, 4), &q(3, 4)]);
        interval.add_phase_term(&q(-4, 1), [&q(-1, 4), &q(1, 2)]);
        assert_eq!(interval.lower(), &q(-3, 2));
        assert_eq!(interval.upper(), &q(5, 2));
    }

    #[test]
    fn tolerance_is_closed_and_a_straddling_interval_is_unresolved() {
        use ToleranceDecision::{Exceeds, Unresolved, Within};
        for (lower, upper, expected) in [
            (-1, 1, Within),
            (-1, -1, Within),
            (1, 1, Within),
            (1, 2, Unresolved),
            (-2, -1, Unresolved),
            (-2, 2, Unresolved),
            (2, 3, Exceeds),
            (-3, -2, Exceeds),
        ] {
            let interval = DifferenceInterval {
                lower: q(lower, 1),
                upper: q(upper, 1),
            };
            assert_eq!(interval.decision(&q(1, 1)), expected);
        }
        assert_eq!(DifferenceInterval::zero().decision(&q(0, 1)), Within);
    }

    #[test]
    fn outward_words_enclose_negative_and_positive_endpoints() {
        let interval = DifferenceInterval {
            lower: q(-1, 3),
            upper: q(-1, 5),
        };
        assert_eq!(interval.outward_words(3), [-3, -1].map(BigInt::from));
        let interval = DifferenceInterval {
            lower: q(1, 5),
            upper: q(1, 3),
        };
        assert_eq!(interval.outward_words(3), [1, 3].map(BigInt::from));
    }

    #[test]
    fn pressure_jump_subtraction_uses_opposite_endpoints() {
        let candidate = [-11, -5].map(BigInt::from);
        let hold = [2, 7].map(BigInt::from);
        let delta = pressure_jump_difference(candidate.each_ref(), hold.each_ref()).unwrap();
        assert_eq!(delta.outward_words(64), [-18, -7].map(BigInt::from));
        let equal = pressure_jump_difference(candidate.each_ref(), candidate.each_ref()).unwrap();
        assert_eq!(equal.outward_words(64), [-6, 6].map(BigInt::from));
        assert!(pressure_jump_difference([&candidate[1], &candidate[0]], hold.each_ref()).is_err());
    }

    fn receipt(operator: &Operator, start: f64, transverse_phase: [f64; 2]) -> Receipt<'_> {
        let mut values = [ModeCoefficients::ZERO; MODES];
        values[0].transverse[0] = transverse_phase;
        let mut state = operator.state(values, start).unwrap();
        let loads = [Traction::ZERO; MODES];
        let cell = operator
            .traction_cell(start, 1.0 / 16.0, loads, loads)
            .unwrap();
        state
            .prepare(
                &cell,
                Method::RadauIIA,
                Limits::default(),
                &mut Budget::new(super::super::WORK),
            )
            .unwrap()
            .commit()
    }

    fn observe<'r, 'o>(receipt: &'r Receipt<'o>, depth: f64, time: f64) -> Vorticity<'r, 'o> {
        receipt
            .vorticity(
                VorticityDepth::new(depth).unwrap(),
                CellLocalTime::new(time).unwrap(),
                &mut Budget::new(VORTICITY_WORK_BOUND),
            )
            .unwrap()
    }

    #[test]
    fn identical_modal_fields_cancel_with_shared_phase_at_the_same_query() {
        let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
        let high = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
        let low = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
        let candidate = receipt(&high, 0.0, [1.0, 0.5]);
        let hold = receipt(&low, 0.0, [1.0, 0.5]);
        let candidate = observe(&candidate, 0.5, 0.0);
        let point = candidate.point(SITE).unwrap();
        let x = &point.components()[0];
        assert!(coefficient_ratio(x.lower()) < coefficient_ratio(x.upper()));
        let difference = curl_difference(&candidate, &observe(&hold, 0.5, 0.0), SITE).unwrap();
        assert_eq!(
            difference,
            std::array::from_fn(|_| DifferenceInterval::zero())
        );
        assert!(curl_difference(&candidate, &observe(&hold, 0.75, 0.0), SITE).is_err());
        assert!(curl_difference(&candidate, &observe(&hold, 0.5, 0.5), SITE).is_err());
        let later = receipt(&low, 1.0 / 16.0, [1.0, 0.5]);
        assert!(curl_difference(&candidate, &observe(&later, 0.5, 0.0), SITE).is_err());
    }

    #[test]
    fn modal_difference_encloses_the_signed_eighth_turn_curl() {
        let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
        let operator = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
        let candidate = receipt(&operator, 0.0, [2.0, 1.0]);
        let hold = receipt(&operator, 0.0, [1.0, 0.5]);
        let candidate = observe(&candidate, 0.5, 0.0);
        let hold = observe(&hold, 0.5, 0.0);
        let forward = curl_difference(&candidate, &hold, SITE).unwrap();
        let reverse = curl_difference(&hold, &candidate, SITE).unwrap();

        // The source difference is B(r)=r in cosine and r/2 in sine.
        // At the eighth turn both normalized phases are one, so x=−3/2 and z=−1/4.
        for ((forward, reverse), value) in
            forward
                .iter()
                .zip(reverse)
                .zip([q(-3, 2), q(0, 1), q(-1, 4)])
        {
            assert!(forward.lower() <= &value && &value <= forward.upper());
            assert!(forward.upper() - forward.lower() < q(1, 1 << 39));
            assert_eq!(-forward.lower(), *reverse.upper());
            assert_eq!(-forward.upper(), *reverse.lower());
        }
    }
}

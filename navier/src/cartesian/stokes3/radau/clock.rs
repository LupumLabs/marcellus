//! Exact finite-word clock discrepancies. The comparison uses integer rows;
//! rounded binary64 readouts never decide admission.
use super::*;
use crate::cartesian::clock as shared;

pub(super) struct Discrepancy {
    exact: shared::Discrepancy,
    pub(super) nonzero: bool,
    pub(super) reading: f64,
}
fn error(error: shared::ClockError) -> Error {
    match error {
        shared::ClockError::Arithmetic => Error::Arithmetic,
        shared::ClockError::Exact(error) => Error::ExactClock(error),
    }
}
fn difference(timestamp: f64, source: f64, dt: f64, divisor: u64) -> Result<Discrepancy, Error> {
    let exact = shared::difference(timestamp, source, dt, divisor).map_err(error)?;
    Ok(Discrepancy {
        nonzero: exact.nonzero,
        reading: exact.reading,
        exact,
    })
}
impl Discrepancy {
    pub(super) fn gate(&self, stage: RadauTransport3Stage, limit: f64) -> Result<(), Error> {
        if self.exact.exceeds(limit).map_err(error)? {
            Err(Error::Clock {
                stage,
                reading: self.reading,
                limit,
            })
        } else {
            Ok(())
        }
    }
}

fn third_delta(dt: f64) -> f64 {
    dt / 3.0
}

fn add_delta(source: f64, delta: f64) -> f64 {
    source + delta
}

fn strictly_before(left: f64, right: f64) -> bool {
    left < right
}

pub(super) fn times(
    source: f64,
    dt: f64,
) -> Result<(RadauTransport3Times, [Discrepancy; 2]), Error> {
    admit_timestep(dt)?;
    let one_third = add_delta(source, third_delta(dt));
    let endpoint = add_delta(source, dt);
    if !source.is_finite()
        || !one_third.is_finite()
        || !endpoint.is_finite()
        || !(strictly_before(source, one_third) && strictly_before(one_third, endpoint))
    {
        return Err(Error::Time);
    }
    let first = difference(one_third, source, dt, 3)?;
    let last = difference(endpoint, source, dt, 1)?;
    let times = RadauTransport3Times {
        source,
        one_third,
        endpoint,
        one_third_rounding: first.reading,
        endpoint_rounding: last.reading,
        one_third_rounding_nonzero: first.nonzero,
        endpoint_rounding_nonzero: last.nonzero,
    };
    Ok((times, [first, last]))
}

/// Admit the original stored times in stage order against the same limit word.
pub(super) fn admitted_times(
    source: f64,
    dt: f64,
    limits: &RadauTransport3Limits,
) -> Result<RadauTransport3Times, Error> {
    let (times, errors) = times(source, dt)?;
    let limit = limits.stage_time_error;
    errors[0].gate(RadauTransport3Stage::OneThird, limit)?;
    errors[1].gate(RadauTransport3Stage::Endpoint, limit)?;
    Ok(times)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scaled::{ExactDyadic, RangeRefusal, round_rational_status};
    use proptest::prelude::*;
    use rustfft::num_traits::Signed;

    fn check(timestamp: f64, source: f64, dt: f64, divisor: u64) {
        let exact = (ExactDyadic::word(timestamp)
            .mul(ExactDyadic::word(divisor as f64))
            .sub(ExactDyadic::word(source).mul(ExactDyadic::word(divisor as f64)))
            .sub(ExactDyadic::word(dt)))
        .rational()
            / ExactDyadic::word(divisor as f64).rational();
        let reference = round_rational_status(&exact);
        let actual = difference(timestamp, source, dt, divisor);
        let expected = match reference {
            Ok(v) => v,
            Err(RangeRefusal::RoundedZero { negative }) => {
                if negative {
                    -0.0
                } else {
                    0.0
                }
            }
            Err(RangeRefusal::Overflow { .. }) => {
                assert!(matches!(actual, Err(Error::Arithmetic)));
                return;
            }
        };
        let actual = actual.unwrap();
        assert_eq!(actual.reading.to_bits(), expected.to_bits());
        assert_eq!(
            actual.nonzero,
            exact != num_rational::BigRational::from_integer(0.into())
        );
        for limit in [0.0, f64::from_bits(1), actual.reading.abs(), 1.0, f64::MAX] {
            let accepted = actual.gate(RadauTransport3Stage::OneThird, limit).is_ok();
            assert_eq!(accepted, exact.abs() <= ExactDyadic::word(limit).rational());
        }
    }
    #[test]
    fn exact_clock_readout_and_limit_edges_match_independent_rationals() {
        let minimum = f64::from_bits(1);
        let sub = difference(minimum, 0.0, 4.0 * minimum, 3).unwrap();
        assert_eq!(sub.reading.to_bits(), (-0.0_f64).to_bits());
        assert!(sub.nonzero);
        assert!(matches!(
            sub.gate(RadauTransport3Stage::OneThird, 0.0),
            Err(Error::Clock { .. })
        ));
        assert!(sub.gate(RadauTransport3Stage::OneThird, minimum).is_ok());
        for (t, s, dt, d) in [
            (1.0, 2.0_f64.powi(-200), 3.0, 3),
            (3.0, 2.0_f64.powi(-200), 3.0, 1),
            (0.0, 0.0, 1.0, 3),
            (0.0, 0.0, f64::from_bits(1), 3),
            (f64::MAX, -f64::MAX, 1.0, 1),
            (0.0, -f64::MAX, f64::MAX, 3),
        ] {
            check(t, s, dt, d);
        }
    }
    fn finite() -> impl Strategy<Value = f64> {
        (any::<bool>(), 0_u64..=2046, 0_u64..(1_u64 << 52)).prop_map(
            |(negative, exponent, fraction)| {
                f64::from_bits((u64::from(negative) << 63) | (exponent << 52) | fraction)
            },
        )
    }
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]
        #[test]
        fn fixed_clock_rows_match_arbitrary_precision_oracle(t in finite(),s in finite(),dt in finite(),third in any::<bool>()){
            check(t,s,dt,if third{3}else{1});
        }
    }
}

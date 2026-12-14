use super::{Bounds, add_bounds, product_bounds, quotient_bounds};
use crate::heat::{BranchHeatProbeError, HeatCertificateError, WattInterval};

use BranchHeatProbeError::{ArithmeticRange, InconsistentPower, UnresolvedDifference};

pub(in crate::heat) fn infer(
    [base, first, second]: [WattInterval; 3],
    [g0, g1, g2]: [f64; 3],
) -> Result<WattInterval, BranchHeatProbeError> {
    let base = Bounds {
        lower: base.lower(),
        upper: base.upper(),
    };
    let first = Bounds {
        lower: first.lower(),
        upper: first.upper(),
    };
    let second = Bounds {
        lower: second.lower(),
        upper: second.upper(),
    };
    if first.upper < base.lower || second.upper < first.lower || second.upper < base.lower {
        return Err(InconsistentPower);
    }
    if first.upper == base.lower || second.upper == first.lower || second.upper == base.lower {
        // A reverse touch forces equality of true totals. The common response
        // law then puts all three totals at the same value.
        if base.lower.max(first.lower).max(second.lower)
            > base.upper.min(first.upper).min(second.upper)
        {
            return Err(InconsistentPower);
        }
        return Ok(point(0.0).watts());
    }
    if second.lower <= first.upper {
        return Err(UnresolvedDifference);
    }

    let first_increase = difference(point(g1), point(g0))?;
    let second_increase = difference(point(g2), point(g0))?;
    let increase_span = difference(point(g2), point(g1))?;
    let first_response = nonnegative_difference(first, base)?;
    let second_response = nonnegative_difference(second, base)?;
    // Subtract the probe totals directly so the shared baseline cancels.
    let response_span = difference(second, first)?;

    let ratio = divide(point(g0), first_increase)?;
    let span_fraction = divide(increase_span, second_increase)?;
    let gain = multiply(ratio, span_fraction)?;
    let weighted_first = multiply(gain, first_response)?;
    let relative_second = divide(second_response, response_span)?;
    Ok(multiply(weighted_first, relative_second)?.watts())
}

fn point(value: f64) -> Bounds {
    Bounds {
        lower: value,
        upper: value,
    }
}

fn difference(left: Bounds, right: Bounds) -> Result<Bounds, BranchHeatProbeError> {
    let map_error = |error| match error {
        HeatCertificateError::Allocation => BranchHeatProbeError::Allocation,
        _ => ArithmeticRange,
    };
    let lower = add_bounds(&[left.lower, -right.upper], None)
        .map_err(map_error)?
        .lower;
    let upper = add_bounds(&[left.upper, -right.lower], None)
        .map_err(map_error)?
        .upper;
    Ok(Bounds { lower, upper })
}

fn nonnegative_difference(left: Bounds, right: Bounds) -> Result<Bounds, BranchHeatProbeError> {
    let bounds = difference(left, right)?;
    Ok(Bounds {
        lower: bounds.lower.max(0.0),
        upper: bounds.upper,
    })
}

fn multiply(left: Bounds, right: Bounds) -> Result<Bounds, BranchHeatProbeError> {
    let lower = product_bounds(left.lower, right.lower)
        .ok_or(ArithmeticRange)?
        .lower;
    let upper = product_bounds(left.upper, right.upper)
        .ok_or(ArithmeticRange)?
        .upper;
    Ok(Bounds { lower, upper })
}

fn divide(numerator: Bounds, denominator: Bounds) -> Result<Bounds, BranchHeatProbeError> {
    if denominator.lower <= 0.0 {
        return Err(ArithmeticRange);
    }
    let lower = quotient_bounds(numerator.lower, denominator.upper)
        .ok_or(ArithmeticRange)?
        .lower;
    let upper = quotient_bounds(numerator.upper, denominator.lower)
        .ok_or(ArithmeticRange)?
        .upper;
    Ok(Bounds { lower, upper })
}

#[cfg(test)]
mod tests {
    use super::{InconsistentPower, UnresolvedDifference, WattInterval, infer};

    fn watts(lower: f64, upper: f64) -> WattInterval {
        WattInterval { lower, upper }
    }

    #[test]
    fn reverse_touch_certifies_zero_only_when_totals_can_share_it() {
        let g = [0.25, 1.25, 2.25];
        let base = watts(2.0, 4.0);
        let first = watts(1.0, 2.0);
        assert_eq!(
            infer([base, first, watts(2.0, 5.0)], g),
            Ok(watts(0.0, 0.0))
        );
        assert_eq!(
            infer([base, first, watts(2.5, 5.0)], g),
            Err(InconsistentPower)
        );
        assert_eq!(
            infer([base, watts(3.0, 4.0), watts(2.0, 2.5)], g),
            Err(InconsistentPower)
        );
    }

    #[test]
    fn direct_probe_difference_cancels_the_uncertain_baseline() {
        let g = [0.25, 1.25, 2.25];
        let base = watts(0.75, 0.875);
        let first = watts(1.0, 1.0);
        // Bounding the response difference with two separate baseline
        // subtractions loses the entire lower bound in this case.
        assert_eq!(
            infer([base, first, watts(1.125, 1.125)], g),
            Ok(watts(1.0 / 32.0, 3.0 / 32.0))
        );
        assert_eq!(
            infer([base, watts(1.0, 1.125), watts(1.125, 1.25)], g),
            Err(UnresolvedDifference)
        );
    }

    #[test]
    fn factored_response_preserves_exact_heat_at_wide_scales() {
        for exponent in [-800, 700] {
            let scale = 2.0_f64.powi(exponent);
            let g = [0.25, 1.25, 2.25].map(|value| value * scale);
            let totals = [3.0 / 16.0, 15.0 / 32.0, 9.0 / 16.0]
                .map(|value| watts(value * scale, value * scale));
            let target = (9.0 / 64.0) * scale;
            assert_eq!(
                infer(totals, g),
                Ok(watts(target, target)),
                "scale exponent {exponent}"
            );
        }
    }
}

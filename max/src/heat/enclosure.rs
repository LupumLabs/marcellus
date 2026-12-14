use std::cmp::Ordering;

mod product;

use product::{brackets_square_root, compare_magnitudes};

use crate::sum::ExactSum;
use crate::{Error, Face, Node, PotentialInputs, PotentialSolution};

use super::forest::{CheckedWitness, PortForest};
use super::{HeatCertificate, HeatCertificateError, WattInterval};

#[derive(Clone, Copy, Debug, PartialEq)]
struct Bounds {
    lower: f64,
    upper: f64,
}

impl Bounds {
    fn absolute(self) -> Self {
        let lower = if self.lower <= 0.0 && self.upper >= 0.0 {
            0.0
        } else {
            self.lower.abs().min(self.upper.abs())
        };
        Self {
            lower,
            upper: self.lower.abs().max(self.upper.abs()),
        }
    }

    fn watts(self) -> WattInterval {
        WattInterval {
            lower: self.lower,
            upper: self.upper,
        }
    }
}

pub(super) fn enclose(
    input: PotentialInputs<'_>,
    solution: &PotentialSolution<'_>,
    witness: CheckedWitness<'_>,
) -> Result<HeatCertificate, HeatCertificateError> {
    let (replay_heat, gap_upper) = enclose_replay(input, solution, &witness)?;
    finish_zero_port_certificate(
        replay_heat,
        gap_upper,
        solution.currents().power().ohmic_heat(),
    )
}

pub(super) fn enclose_with_ports(
    input: PotentialInputs<'_>,
    solution: &PotentialSolution<'_>,
    forest: PortForest<'_>,
) -> Result<HeatCertificate, HeatCertificateError> {
    let (replay_heat, gap_upper) = {
        let feasible = forest.seeded_witness()?;
        enclose_replay(input, solution, &feasible)?
    };
    let steady_heat = enclose_port_heat(replay_heat, gap_upper, || {
        let flow = forest.port_only()?;
        flow_energy_upper(&flow.circuit().conductance, flow.sums())
    })?;
    finish_certificate(
        replay_heat,
        steady_heat,
        gap_upper,
        solution.currents().power().ohmic_heat(),
    )
}

fn enclose_replay(
    input: PotentialInputs<'_>,
    solution: &PotentialSolution<'_>,
    witness: &CheckedWitness<'_>,
) -> Result<(Bounds, f64), HeatCertificateError> {
    let circuit = witness.circuit();
    let input = PotentialInputs {
        boundary_inflow: witness.ports().unwrap_or(input.boundary_inflow),
        ..input
    };
    replay_totals(
        circuit.faces(),
        &circuit.conductance,
        input,
        solution.cell_potential(),
        witness.sums(),
    )
}

fn endpoint_potential(node: Node, cell: &[f64], electrode: &[f64]) -> f64 {
    match node {
        Node::Cell(index) => cell[index],
        Node::Electrode(index) => electrode[index],
    }
}

struct FaceReplay {
    current: Bounds,
    heat: Bounds,
}

fn enclose_face_replay(
    tail: f64,
    head: f64,
    motion: f64,
    conductance: f64,
    position: Option<usize>,
) -> Result<FaceReplay, HeatCertificateError> {
    let range = HeatCertificateError::EnclosureRange { face: position };
    let voltage = add_bounds(&[tail, -head, motion], position)?;
    let current = Bounds {
        lower: product_bounds(conductance, voltage.lower)
            .ok_or(range)?
            .lower,
        upper: product_bounds(conductance, voltage.upper)
            .ok_or(range)?
            .upper,
    };

    // The exact voltage and current have the same sign. Multiply their
    // magnitudes to avoid an intermediate voltage or current square.
    let abs_current = current.absolute();
    let abs_voltage = voltage.absolute();
    let heat = Bounds {
        lower: product_bounds(abs_current.lower, abs_voltage.lower)
            .ok_or(range)?
            .lower,
        upper: product_bounds(abs_current.upper, abs_voltage.upper)
            .ok_or(range)?
            .upper,
    };
    Ok(FaceReplay { current, heat })
}

fn enclose_face_gap(
    current: Bounds,
    witness: &ExactSum,
    conductance: f64,
    position: Option<usize>,
) -> Result<f64, HeatCertificateError> {
    let range = HeatCertificateError::EnclosureRange { face: position };
    let feasible = exact_sum_bounds(witness).ok_or(range)?;
    let difference = Bounds {
        lower: add_bounds(&[feasible.lower, -current.upper], position)?.lower,
        upper: add_bounds(&[feasible.upper, -current.lower], position)?.upper,
    };
    square_div_upper(difference.absolute().upper, conductance).ok_or(range)
}

fn replay_totals(
    faces: &[Face],
    conductance: &[f64],
    input: PotentialInputs<'_>,
    cell_potential: &[f64],
    witness: &[ExactSum],
) -> Result<(Bounds, f64), HeatCertificateError> {
    let mut heat_lower = ExactSum::default();
    let mut heat_upper = ExactSum::default();
    let mut gap_upper = ExactSum::default();
    let mut index = 0;
    while index < faces.len() {
        let position = Some(index);
        let range = HeatCertificateError::EnclosureRange { face: position };
        let face = &faces[index];
        let (motion, _) =
            face.motional_voltage_and_cross(input.velocity[index], input.magnetic_induction[index]);
        let conductance = conductance[index];
        let replay = enclose_face_replay(
            endpoint_potential(face.tail, cell_potential, input.electrode_potential),
            endpoint_potential(face.head, cell_potential, input.electrode_potential),
            motion,
            conductance,
            position,
        )?;
        add_term(&mut heat_lower, replay.heat.lower, position)?;
        add_term(&mut heat_upper, replay.heat.upper, position)?;
        let gap = enclose_face_gap(
            replay.current,
            witness.get(index).ok_or(range)?,
            conductance,
            position,
        )?;
        add_term(&mut gap_upper, gap, position)?;
        index += 1;
    }

    let total_range = HeatCertificateError::EnclosureRange { face: None };
    let replay_heat = Bounds {
        lower: exact_sum_bounds(&heat_lower).ok_or(total_range)?.lower,
        upper: exact_sum_bounds(&heat_upper).ok_or(total_range)?.upper,
    };
    let gap_upper = exact_sum_bounds(&gap_upper).ok_or(total_range)?.upper;
    Ok((replay_heat, gap_upper))
}

fn finish_zero_port_certificate(
    replay_heat: Bounds,
    gap_upper: f64,
    reported_heat: f64,
) -> Result<HeatCertificate, HeatCertificateError> {
    let steady_heat = Bounds {
        lower: add_bounds(&[replay_heat.lower, -gap_upper], None)?
            .lower
            .max(0.0),
        upper: replay_heat.upper,
    };
    finish_certificate(replay_heat, steady_heat, gap_upper, reported_heat)
}

fn finish_certificate(
    replay_heat: Bounds,
    steady_heat: Bounds,
    gap_upper: f64,
    reported_heat: f64,
) -> Result<HeatCertificate, HeatCertificateError> {
    let reported_error = Bounds {
        lower: add_bounds(&[reported_heat, -steady_heat.upper], None)?.lower,
        upper: add_bounds(&[reported_heat, -steady_heat.lower], None)?.upper,
    };
    Ok(HeatCertificate {
        replay_heat: replay_heat.watts(),
        steady_heat: steady_heat.watts(),
        reported_error: reported_error.watts(),
        reported_heat,
        gap_upper,
    })
}

fn flow_energy_upper(
    conductance: &[f64],
    flow: &[ExactSum],
) -> Result<Option<f64>, HeatCertificateError> {
    let mut total = ExactSum::default();
    let mut index = 0;
    while index < conductance.len() {
        let conductance = conductance[index];
        let face = Some(index);
        let range = HeatCertificateError::EnclosureRange { face };
        let Some(value) = exact_sum_bounds(flow.get(index).ok_or(range)?) else {
            return Ok(None);
        };
        let Some(energy) = square_div_upper(value.absolute().upper, conductance) else {
            return Ok(None);
        };
        add_term(&mut total, energy, face)?;
        index += 1;
    }
    let Some(bounds) = exact_sum_bounds(&total) else {
        return Ok(None);
    };
    Ok(Some(bounds.upper))
}

fn enclose_port_heat(
    replay: Bounds,
    gap_upper: f64,
    port_energy: impl FnOnce() -> Result<Option<f64>, HeatCertificateError>,
) -> Result<Bounds, HeatCertificateError> {
    if gap_upper == 0.0 {
        return Ok(replay);
    }
    let range = HeatCertificateError::EnclosureRange { face: None };
    let gap_root = sqrt_bounds(gap_upper).ok_or(range)?.upper;
    let norm = enclose_norm_heat(replay, gap_upper, gap_root)?;
    let bounds = match tighten_port_heat(replay, gap_upper, gap_root, norm, port_energy()) {
        Ok(bounds) => bounds,
        Err(
            HeatCertificateError::Allocation
            | HeatCertificateError::WitnessRange { .. }
            | HeatCertificateError::EnclosureRange { .. },
        ) if norm.upper.is_finite() => norm,
        Err(error) => return Err(error),
    };
    if !bounds.upper.is_finite() || bounds.lower > bounds.upper {
        return Err(range);
    }
    Ok(bounds)
}

fn tighten_port_heat(
    replay: Bounds,
    gap_upper: f64,
    gap_root: f64,
    norm: Bounds,
    port_energy: Result<Option<f64>, HeatCertificateError>,
) -> Result<Bounds, HeatCertificateError> {
    let Some(port_upper) = port_energy? else {
        return Ok(norm);
    };
    let range = HeatCertificateError::EnclosureRange { face: None };

    // The upper signed correction is at most Q. Its maximum over 0 <= E <= U
    // is attained at E = Q when Q <= U, and at E = U otherwise.
    let port_root = sqrt_bounds(port_upper).ok_or(range)?.upper;
    let mut bounds = Bounds {
        lower: norm.lower,
        upper: norm.upper.min(upper_sum(&[replay.upper, port_upper])?),
    };
    if let Some(work) = product_bounds(gap_root, port_root) {
        let work = work.upper;
        if let Some(signed) = add_bounds_if_finite(&[replay.lower, -gap_upper, -work, -work], None)?
        {
            bounds.lower = bounds.lower.max(signed.lower);
        }
        if gap_upper < port_upper {
            bounds.upper = bounds
                .upper
                .min(upper_sum(&[replay.upper, -gap_upper, work, work])?);
        }
    }
    Ok(bounds)
}

fn enclose_norm_heat(
    replay: Bounds,
    gap_upper: f64,
    gap_root: f64,
) -> Result<Bounds, HeatCertificateError> {
    // The triangle and reverse triangle inequalities in the resistance norm.
    // If the upper candidate overflows, separate port-work evidence can bound it.
    let range = HeatCertificateError::EnclosureRange { face: None };
    let replay_root = sqrt_bounds(replay.upper).ok_or(range)?.upper;
    let upper = match product_bounds(replay_root, gap_root) {
        Some(cross) => upper_sum(&[replay.upper, gap_upper, cross.upper, cross.upper])?,
        None => f64::INFINITY,
    };
    let lower = if replay.lower > gap_upper {
        let replay_root = sqrt_bounds(replay.lower).ok_or(range)?.lower;
        let radius = add_bounds(&[replay_root, -gap_root], None)?.lower.max(0.0);
        product_bounds(radius, radius).ok_or(range)?.lower
    } else {
        0.0
    };
    Ok(Bounds { lower, upper })
}

fn add_term(
    sum: &mut ExactSum,
    value: f64,
    face: Option<usize>,
) -> Result<(), HeatCertificateError> {
    match sum.add_for_total(value, face.unwrap_or(0)) {
        Ok(()) => Ok(()),
        Err(Error::Allocation) => Err(HeatCertificateError::Allocation),
        Err(_) => Err(HeatCertificateError::EnclosureRange { face }),
    }
}

fn add_bounds(words: &[f64], face: Option<usize>) -> Result<Bounds, HeatCertificateError> {
    add_bounds_if_finite(words, face)?.ok_or(HeatCertificateError::EnclosureRange { face })
}

fn upper_sum(words: &[f64]) -> Result<f64, HeatCertificateError> {
    Ok(match add_bounds_if_finite(words, None)? {
        Some(bounds) => bounds.upper,
        None => f64::INFINITY,
    })
}

fn add_bounds_if_finite(
    words: &[f64],
    face: Option<usize>,
) -> Result<Option<Bounds>, HeatCertificateError> {
    let mut sum = ExactSum::default();
    let mut index = 0;
    while index < words.len() {
        add_term(&mut sum, words[index], face)?;
        index += 1;
    }
    Ok(exact_sum_bounds(&sum))
}

fn exact_sum_bounds(sum: &ExactSum) -> Option<Bounds> {
    let rounded = sum.total()?;
    // The second word is the leading word of the exact remainder. A nonzero
    // remainder is at least one subnormal unit, so its sign survives rounding.
    let mut words = sum.words();
    let remainder = match words.next() {
        Some(_) => words.next(),
        None => None,
    };
    let direction = match remainder {
        Some(value) if value.is_sign_negative() => Ordering::Less,
        Some(_) => Ordering::Greater,
        None => Ordering::Equal,
    };
    directed_bounds(rounded, direction)
}

fn directed_bounds(rounded: f64, direction: Ordering) -> Option<Bounds> {
    let bounds = match direction {
        Ordering::Less => Bounds {
            lower: rounded.next_down(),
            upper: rounded,
        },
        Ordering::Equal => Bounds {
            lower: rounded,
            upper: rounded,
        },
        Ordering::Greater => Bounds {
            lower: rounded,
            upper: rounded.next_up(),
        },
    };
    if bounds.lower.is_finite() && bounds.upper.is_finite() {
        Some(bounds)
    } else {
        None
    }
}

fn product_bounds(left: f64, right: f64) -> Option<Bounds> {
    let rounded = left * right;
    if !rounded.is_finite() {
        return None;
    }
    let mut direction = compare_magnitudes(left.to_bits(), right.to_bits(), rounded.to_bits());
    if left.is_sign_negative() != right.is_sign_negative() {
        direction = direction.reverse();
    }
    directed_bounds(rounded, direction)
}

fn sqrt_bounds(value: f64) -> Option<Bounds> {
    debug_assert!(value.is_finite() && value >= 0.0);
    let rounded = value.sqrt();
    let root = rounded.to_bits();
    let direction = compare_magnitudes(root, root, value.to_bits()).reverse();
    let bounds = directed_bounds(rounded, direction)?;
    // An ordinary square could underflow or overflow even for a finite root.
    if brackets_square_root(
        bounds.lower.to_bits(),
        bounds.upper.to_bits(),
        value.to_bits(),
    ) {
        Some(bounds)
    } else {
        None
    }
}

fn quotient_bounds(numerator: f64, denominator: f64) -> Option<Bounds> {
    debug_assert!(numerator >= 0.0 && denominator > 0.0);
    let rounded = numerator / denominator;
    if !rounded.is_finite() {
        return None;
    }
    // With positive denominator the quotient is above the rounded value iff
    // the exact product of the rounded value and denominator is below numerator.
    let direction = compare_magnitudes(
        rounded.to_bits(),
        denominator.to_bits(),
        numerator.to_bits(),
    )
    .reverse();
    directed_bounds(rounded, direction)
}

fn square_div_upper(radius: f64, conductance: f64) -> Option<f64> {
    // Dividing first covers large radii whose square overflows. Squaring first
    // can still bound a small radius when the first quotient is too large.
    match square_div_upper_by_quotient(radius, conductance) {
        Some(upper) => Some(upper),
        None => square_div_upper_by_square(radius, conductance),
    }
}

fn square_div_upper_by_quotient(radius: f64, conductance: f64) -> Option<f64> {
    let quotient_upper = quotient_bounds(radius, conductance)?.upper;
    Some(product_bounds(quotient_upper, radius)?.upper)
}

fn square_div_upper_by_square(radius: f64, conductance: f64) -> Option<f64> {
    let square_upper = product_bounds(radius, radius)?.upper;
    Some(quotient_bounds(square_upper, conductance)?.upper)
}

pub(super) mod branch_probe;

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_point(bounds: Option<Bounds>, value: f64) {
        assert_eq!(
            bounds,
            Some(Bounds {
                lower: value,
                upper: value,
            }),
        );
    }

    #[test]
    fn exact_sums_preserve_cancellation_and_maximum_finite() {
        let tiny = f64::from_bits(1);
        assert_point(add_bounds(&[1.0, tiny, -1.0], None).ok(), tiny);
        assert_point(
            add_bounds(&[f64::MAX, f64::MAX, -f64::MAX], None).ok(),
            f64::MAX,
        );
        assert_eq!(
            add_bounds(&[f64::MAX, 2.0_f64.powi(969)], Some(4)),
            Err(HeatCertificateError::EnclosureRange { face: Some(4) }),
        );
    }

    #[test]
    fn exact_sum_exports_the_remainder_on_both_sides() {
        let tiny = f64::from_bits(1);
        let one = 1.0_f64;
        for (remainder, expected) in [
            (
                -tiny,
                Bounds {
                    lower: one.next_down(),
                    upper: one,
                },
            ),
            (
                tiny,
                Bounds {
                    lower: one,
                    upper: one.next_up(),
                },
            ),
        ] {
            assert_eq!(add_bounds(&[one, remainder], None), Ok(expected));
            assert_eq!(
                add_bounds(
                    &[f64::MAX, f64::MAX, -f64::MAX, -f64::MAX, one, remainder],
                    None,
                ),
                Ok(expected),
            );
        }
        assert_point(
            add_bounds(&[f64::MAX, f64::MAX, -f64::MAX, -f64::MAX], None).ok(),
            0.0,
        );
    }

    #[test]
    fn directed_product_keeps_the_low_dyadic_term() {
        let input = 1.0_f64.next_up();
        let nearest = input * input;
        assert_eq!(
            product_bounds(input, input),
            Some(Bounds {
                lower: nearest,
                upper: nearest.next_up(),
            }),
        );
        assert_eq!(
            product_bounds(-input, input),
            Some(Bounds {
                lower: (-nearest).next_down(),
                upper: -nearest,
            }),
        );
        assert_point(product_bounds(f64::MAX, 1.0), f64::MAX);
        assert_point(product_bounds(-f64::MAX, 1.0), -f64::MAX);

        // This exact product is a quarter of an ulp above the largest word.
        let max_significand = (1_u64 << 53) - 1;
        let significand = (4 * max_significand + 1) / 5;
        let near_max = f64::from_bits((2046_u64 << 52) | (significand - (1 << 52)));
        assert_eq!(near_max * 1.25, f64::MAX);
        assert_eq!(product_bounds(near_max, 1.25), None);
        assert_eq!(product_bounds(-near_max, 1.25), None);
    }

    #[test]
    fn underflow_keeps_outward_subnormal_endpoints() {
        let tiny = f64::from_bits(1);
        let positive = Some(Bounds {
            lower: 0.0,
            upper: tiny,
        });
        assert_eq!(product_bounds(tiny, 0.5), positive);
        assert_eq!(quotient_bounds(tiny, 2.0), positive);
        assert_eq!(
            product_bounds(-tiny, 0.5),
            Some(Bounds {
                lower: -tiny,
                upper: -0.0,
            }),
        );
        assert_point(product_bounds(tiny, 0.0), 0.0);
    }

    #[test]
    fn directed_square_root_checks_subnormal_and_overflowing_squares() {
        assert_point(sqrt_bounds(0.0), 0.0);
        let negative_zero = sqrt_bounds(-0.0).unwrap();
        assert_eq!(negative_zero.lower.to_bits(), (-0.0_f64).to_bits());
        assert_eq!(negative_zero.upper.to_bits(), (-0.0_f64).to_bits());
        assert_point(sqrt_bounds(f64::from_bits(1)), 2.0_f64.powi(-537));

        let upper = 2.0_f64.powi(512);
        assert!((upper * upper).is_infinite());
        assert_eq!(
            sqrt_bounds(f64::MAX),
            Some(Bounds {
                lower: upper.next_down(),
                upper,
            }),
        );
    }

    #[test]
    fn zero_gap_returns_replay_without_calling_port_energy() {
        let replay = Bounds {
            lower: 1.0,
            upper: 1.0_f64.next_up(),
        };
        let heat = enclose_port_heat(replay, 0.0, || panic!("port work is unnecessary"));
        assert_eq!(heat, Ok(replay));
    }

    #[test]
    fn optional_work_preserves_a_finite_norm_but_propagates_imbalance() {
        let replay = Bounds {
            lower: 4.0,
            upper: 4.0,
        };
        let norm = Bounds {
            lower: 1.0,
            upper: 9.0,
        };
        for error in [
            HeatCertificateError::Allocation,
            HeatCertificateError::WitnessRange { cell: 0 },
            HeatCertificateError::EnclosureRange { face: Some(0) },
        ] {
            assert_eq!(enclose_port_heat(replay, 1.0, || Err(error)), Ok(norm));
        }
        let imbalance = HeatCertificateError::WitnessImbalance { cell: 0 };
        assert_eq!(
            enclose_port_heat(replay, 1.0, || Err(imbalance)),
            Err(imbalance)
        );

        let large = 2.0_f64.powi(1023);
        let large_replay = Bounds {
            lower: large,
            upper: large,
        };
        assert_eq!(
            enclose_port_heat(large_replay, large, || Err(
                HeatCertificateError::Allocation
            )),
            Err(HeatCertificateError::Allocation)
        );
    }

    #[test]
    fn port_work_uses_separate_roots_across_energy_scales() {
        for (gap_exponent, port_exponent) in [(600, 700), (-800, -700), (-800, 800)] {
            let gap = 2.0_f64.powi(gap_exponent);
            let port = 2.0_f64.powi(port_exponent);
            let replay = Bounds {
                lower: port,
                upper: port,
            };
            let twice_work = 2.0_f64.powi(1 + (gap_exponent + port_exponent) / 2);
            let delta = add_bounds(&[twice_work, -gap], None).unwrap();
            let expected_upper = add_bounds(&[port, twice_work, -gap], None).unwrap().upper;
            assert!(delta.lower > 0.0);
            let heat = enclose_port_heat(replay, gap, || Ok(Some(port))).unwrap();
            assert_eq!(heat.upper, expected_upper);
        }
    }

    #[test]
    fn overflowing_bound_candidates_do_not_discard_other_finite_evidence() {
        let large = 2.0_f64.powi(1023);
        let replay = Bounds {
            lower: large,
            upper: large,
        };
        // The triangle upper bound overflows while the port-work bound is finite.
        assert_eq!(
            enclose_port_heat(replay, large, || Ok(Some(1.0)))
                .unwrap()
                .upper,
            large.next_up()
        );
        let no_replay = Bounds {
            lower: 0.0,
            upper: 0.0,
        };
        // With zero replay, the triangle upper bound is U even when 2 sqrt(UQ)
        // exceeds the largest word.
        assert_eq!(
            enclose_port_heat(no_replay, large, || Ok(Some(large.next_up())))
                .unwrap()
                .upper,
            large
        );
        // Both port-work upper candidates exceed the largest word. The norm
        // candidate's exact excess above U is less than the remaining ulp.
        let replay_one = Bounds {
            lower: 1.0,
            upper: 1.0,
        };
        let ceiling = f64::MAX;
        assert_eq!(
            enclose_port_heat(replay_one, ceiling.next_down(), || Ok(Some(ceiling)))
                .unwrap()
                .upper,
            ceiling
        );
        assert_eq!(
            enclose_port_heat(replay, large, || Ok(Some(large))),
            Err(HeatCertificateError::EnclosureRange { face: None })
        );
    }

    #[test]
    fn non_dyadic_quotient_retains_the_directed_side() {
        let third = 1.0_f64 / 3.0;
        assert_eq!(
            quotient_bounds(1.0, 3.0),
            Some(Bounds {
                lower: third,
                upper: third.next_up(),
            }),
        );
        let tenth = 1.0_f64 / 10.0;
        assert_eq!(
            quotient_bounds(1.0, 10.0),
            Some(Bounds {
                lower: tenth.next_down(),
                upper: tenth,
            }),
        );
    }

    #[test]
    fn gap_uses_a_representable_order_of_operations() {
        let large = 2.0_f64.powi(600);
        let large_conductance = 2.0_f64.powi(900);
        let large_energy = 2.0_f64.powi(300);
        assert_eq!(square_div_upper_by_square(large, large_conductance), None);
        assert_eq!(
            square_div_upper_by_quotient(large, large_conductance),
            Some(large_energy),
        );
        assert_eq!(
            square_div_upper(large, large_conductance),
            Some(large_energy),
        );

        let small = 2.0_f64.powi(-50);
        let tiny = f64::from_bits(1);
        let small_energy = 2.0_f64.powi(974);
        assert_eq!(square_div_upper_by_quotient(small, tiny), None);
        assert_eq!(square_div_upper_by_square(small, tiny), Some(small_energy));
        assert_eq!(square_div_upper(small, tiny), Some(small_energy));
        assert_eq!(square_div_upper(tiny, tiny), Some(tiny));
        assert_eq!(square_div_upper(f64::MAX, 1.0), None);
    }
}

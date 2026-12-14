//! Signed defect of a retained X-normal stress word.
use super::{Axis3, PatchTraction3};
use crate::reference::{
    Register,
    triple::{self, Term},
};

const ONE: u64 = 0x3ff0_0000_0000_0000;

fn terms(
    sample: u64,
    pressure: u64,
    viscosity: u64,
    inverse: u64,
    positive_velocity: u64,
    negative_velocity: u64,
) -> [Term; 6] {
    let subtract_positive = Term {
        factors: [viscosity, inverse, positive_velocity],
        subtract: true,
    };
    let add_negative = Term {
        factors: [viscosity, inverse, negative_velocity],
        subtract: false,
    };
    [
        Term {
            factors: [ONE, ONE, sample],
            subtract: false,
        },
        Term {
            factors: [ONE, ONE, pressure],
            subtract: false,
        },
        subtract_positive,
        subtract_positive,
        add_negative,
        add_negative,
    ]
}

/// Select the retained sample and its exact stencil on the same borrowed frame.
fn select_terms(observation: &PatchTraction3<'_, '_>, cell: usize) -> Option<[Term; 6]> {
    if observation.patch.axis() != Axis3::X {
        return None;
    }
    let sample = observation.samples.get(cell)?[0];
    let frame = observation.frame;
    let operator = frame.velocity.operator;
    let pair = operator
        .grid
        .stress_velocity_pair(cell, Axis3::X, Axis3::X, false)?;
    let pressure = frame.pressure.values.get(cell)?.to_bits();
    let positive_velocity = frame.velocity.values.get(pair.positive())?.to_bits();
    let negative_velocity = frame.velocity.values.get(pair.negative())?.to_bits();
    Some(terms(
        sample,
        pressure,
        operator.viscosity.to_bits(),
        operator.inverse_spacing[Axis3::X.index()].to_bits(),
        positive_velocity,
        negative_velocity,
    ))
}

/// Returns the signed difference in units of 2^-3222.
/// The patch orientation is applied by the weighted fold.
pub(super) fn evaluate(
    observation: &PatchTraction3<'_, '_>,
    cell: usize,
) -> Result<Option<(bool, Register<99>)>, triple::Error> {
    let Some(terms) = select_terms(observation, cell) else {
        return Ok(None);
    };
    let row = triple::evaluate(&terms)?;
    Ok(Some((row.negative(), row.numerator().clone())))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cartesian::{
        Grid3, GridLimits, PatchOrientation3, PatchTraction3Limits, PeriodicPatch3,
        PeriodicStokes3, RationalTurn3, Stokes3Budget, TurnSpan3,
    };

    #[test]
    fn retained_sample_defect_keeps_a_subnormal_at_the_wrapped_x_face() {
        let shape = [3, 4, 5];
        let cells = shape.into_iter().product::<usize>();
        let grid = Grid3::new(
            shape,
            shape.map(|n| n as f64),
            GridLimits {
                cells,
                faces: 3 * cells,
            },
        )
        .unwrap();
        let op = PeriodicStokes3::new(grid, 0.5).unwrap();
        let mut velocity = vec![0.0; 3 * cells];
        for x in velocity[..cells].iter_mut().step_by(shape[0]) {
            *x = f64::from_bits(1);
        }
        let cell = shape[0];
        let mut pressure = vec![0.0; cells];
        pressure[cell] = 1.0;
        let state = op.state(velocity, pressure, 0.0).unwrap();
        let stress = state.current().stress_flux();
        let observe = |axis| {
            stress
                .patch_traction(
                    PeriodicPatch3::new(
                        axis,
                        PatchOrientation3::Positive,
                        RationalTurn3::new(1, 6).unwrap(),
                        [RationalTurn3::new(0, 1).unwrap(); 2],
                        [TurnSpan3::full(); 2],
                    ),
                    PatchTraction3Limits {
                        workspace_bytes: 1_000_000,
                        mode_terms: 10_000,
                        phase_evaluations: 10_000,
                    },
                    &mut Stokes3Budget::new(1_000_000),
                )
                .unwrap()
        };
        let observed = observe(Axis3::X);
        assert!(core::ptr::eq(observed.frame(), state.current()));
        assert_eq!(
            observed.stress_column_words()[cell][0],
            (-1.0_f64).to_bits()
        );
        let selected = select_terms(&observed, cell).unwrap();
        assert_eq!(selected[2].factors, [0.5_f64.to_bits(), ONE, 1]);
        assert_eq!(selected[4].factors, [0.5_f64.to_bits(), ONE, 0]);
        let (negative, magnitude) = evaluate(&observed, cell).unwrap().unwrap();
        assert!(negative);
        let mut expected = [0; 99];
        expected[33] = 1 << 36;
        assert_eq!(magnitude.limbs(), &expected);
        assert!(evaluate(&observed, cells).unwrap().is_none());
        assert!(evaluate(&observe(Axis3::Y), cell).unwrap().is_none());
    }

    #[test]
    fn repeated_products_cancel_even_when_doubling_viscosity_would_overflow() {
        let largest = f64::MAX.to_bits();
        let zero = terms((-1.0_f64).to_bits(), ONE, largest, ONE, largest, largest);
        let row = triple::evaluate(&zero).unwrap();
        assert!(!row.negative());
        assert!(row.numerator().is_zero());
    }
}

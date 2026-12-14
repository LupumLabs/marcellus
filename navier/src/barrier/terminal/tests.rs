use super::*;
use crate::barrier::{Graph, Mesh, Parameters, Slab};
use num_bigint::BigInt;

#[test]
fn outward_exchange_handles_one_sided_influx_and_egress() {
    for (terminal_lower, terminal_upper, expected_lower, expected_upper) in
        [(7, 8, -4, -2), (12, 14, 1, 4)]
    {
        let mut budget = Budget::new(2, 0).unwrap();
        let result = outward_exchange(
            &integer(10),
            &integer(11),
            &Bounds {
                lo: integer(terminal_lower),
                hi: integer(terminal_upper),
            },
            &mut Arithmetic(&mut budget),
        )
        .unwrap();
        assert_eq!(result.lo, integer(expected_lower));
        assert_eq!(result.hi, integer(expected_upper));
        assert_eq!(budget.remaining_operations(), 0);
    }
}

#[test]
fn endpoint_evaluator_refuses_intermediate_arithmetic_capacity() {
    let problem = Problem::new(
        Parameters {
            epsilon: Scalar::ratio(1, 5).unwrap(),
            kappa: Scalar::ONE,
            outer_radius: Scalar::ratio(5, 4).unwrap(),
            minimum_radius: Scalar::ratio(1, 2).unwrap(),
            boundary: Boundary::Closed,
        },
        vec![super::super::Observation {
            outer_radius: Scalar::ratio(5, 4).unwrap(),
            amount: AmountBounds::exact(Scalar::ZERO).unwrap(),
        }],
    )
    .unwrap();
    let mut coefficients = [[Scalar::ZERO; 4]; 4];
    coefficients[0][2] = Scalar::ONE;
    let proposal = Proposal::new(
        Scalar::ONE,
        Mesh::new(vec![Scalar::ZERO, Scalar::ONE]).unwrap(),
        vec![Slab::new(Scalar::ONE, Scalar::ONE, vec![Graph::new(coefficients)]).unwrap()],
    )
    .unwrap();
    // This internal probe isolates width admission, not a checked continuum history.
    // The point fits the arithmetic limit, but squaring its mapped coordinate does not.
    let point = Rat::new(1.into(), 3.into()) + Rat::new(1.into(), BigInt::from(1) << 4000);
    let mut budget = Budget::new(100, 0).unwrap();
    let result = terminal_graph(&problem, &proposal, &point, &mut Arithmetic(&mut budget));
    assert_eq!(result, Err(CheckError::Arithmetic));
    assert!(budget.remaining_operations() > 0 && budget.remaining_operations() < 100);
    assert_eq!(budget.remaining_boxes(), 0);
}

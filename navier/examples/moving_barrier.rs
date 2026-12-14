//! A strict improvement over the analytic fallback, conditional on the radial comparison premise.

use navier::barrier::{
    AmountBounds, Boundary, Budget, Graph, Mesh, Observation, Pair, Parameters, Problem, Proposal,
    Refinement, Scalar, Slab, evaluate,
};

fn ratio(n: i64, d: u64) -> Scalar {
    Scalar::ratio(n, d).expect("fixed rational coefficient")
}

fn proposal(end: Scalar, coefficients: [[Scalar; 4]; 4]) -> Proposal {
    Proposal::new(
        Scalar::ONE,
        Mesh::new(vec![Scalar::ZERO, Scalar::ONE]).unwrap(),
        vec![Slab::new(ratio(1, 4), end, vec![Graph::new(coefficients)]).unwrap()],
    )
    .unwrap()
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let z = Scalar::ZERO;
    // P+ = 5 L y; P- = L (9y/2 + y^2/4), where L = (B^3-a^3)/3.
    let pair = Pair {
        upper_deficit: proposal(
            ratio(19, 20),
            [
                [z, ratio(305, 192), z, z],
                [z, ratio(1, 4), z, z],
                [z, ratio(-1, 80), z, z],
                [z, ratio(1, 4800), z, z],
            ],
        ),
        lower_deficit: proposal(
            ratio(79, 80),
            [
                [z, ratio(183, 128), ratio(61, 768), z],
                [z, ratio(9, 160), ratio(1, 320), z],
                [z, ratio(-9, 12800), ratio(-1, 25600), z],
                [z, ratio(3, 1024000), ratio(1, 6144000), z],
            ],
        ),
    };
    for boundary in [Boundary::Controlled(z), Boundary::Closed] {
        let problem = Problem::new(
            Parameters {
                epsilon: ratio(1, 5),
                kappa: Scalar::ONE,
                outer_radius: ratio(5, 4),
                minimum_radius: ratio(1, 2),
                boundary,
            },
            vec![Observation {
                outer_radius: ratio(5, 4),
                amount: AmountBounds::exact(z)?,
            }],
        )?;
        let fallback = problem.fallback(ratio(1, 4))?;
        let result = evaluate(&problem, &pair, &mut Budget::new(4_000_000, 4096)?)?;
        assert_eq!(result.refinement(), Refinement::InequalitiesVerified);
        println!(
            "{boundary:?}: fallback=[{},{}], checked inequalities=[{},{}], operations={}, boxes={}",
            fallback.lower(),
            fallback.upper(),
            result.interval().lower(),
            result.interval().upper(),
            result.operations(),
            result.boxes()
        );
    }
    Ok(())
}

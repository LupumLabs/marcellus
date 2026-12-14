use super::{super::Ldl, *};
use crate::reciprocal_graph::TraceInterval;

#[test]
fn convective_forcing_uses_each_stage_and_keeps_the_kinematic_audit() {
    let ratio = |n: i64, d: i64| Q::new(n.into(), d.into());
    let problem = Problem {
        mass: vec![vec![Q::ONE]],
        viscosity: vec![vec![Q::ZERO]],
        wind: [vec![ratio(4, 1)], vec![ratio(-10, 1)]],
        waves: vec![[1, 0]],
        restoring: vec![Q::ONE],
        duration: ratio(1, 2),
    };
    let trace = [vec![TraceInterval::rational(&Q::ZERO).unwrap()]];
    let prepared = Prepared::new(&problem, &trace).unwrap();
    let source = State {
        velocity: vec![1.0],
        height: vec![0.0],
    };
    let loads = [vec![I::integer(2)], vec![I::integer(4)]];
    let stages = solve_with_convection(&prepared, &source, &loads).unwrap();
    assert_eq!(stages[0].velocity, vec![ratio(2, 1)]);
    assert_eq!(stages[1].velocity, vec![Q::ZERO]);
    let rows = |n| vec![I::integer(n)];
    let mass = [rows(1)];
    let audit = Audit {
        mass: &mass,
        mass_factor: &Ldl::factor(&mass).unwrap(),
        viscosity: &[rows(0)],
        trace: &[rows(0)],
        restoring: &rows(1),
        duration: &I::exact(&problem.duration),
        wind: &[rows(4), rows(-10)],
    };
    let source = state_rows(&ExactState::decode(&source, 1, 1).unwrap());
    let mut stages = stages.each_ref().map(state_rows);
    let residual = |stages: &[StateRows; 2], loads: &[Vec<I>; 2]| {
        convection_residual_square(&audit, &source, stages, loads).upper()
    };
    assert_eq!(residual(&stages, &loads), Q::ZERO);
    assert_eq!(residual(&stages, &[rows(4), rows(4)]), ratio(3, 4));
    assert_eq!(residual(&stages, &[rows(2), rows(2)]), ratio(1, 4));

    stages[1].height[0] = I::exact(&ratio(1, 2));
    assert_eq!(residual(&stages, &loads), ratio(7, 16));
}

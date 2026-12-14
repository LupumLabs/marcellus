use super::DURATION;
use navier::free_surface::response::{
    Budget, Equation, Limits, Loads, MODES, Method, Operator, Receipt, State,
};

fn commit<'o>(state: &mut State<'o>, budget: &mut Budget, start: Loads, end: Loads) -> Receipt<'o> {
    let load = state
        .operator()
        .traction_cell(state.time(), DURATION, start, end)
        .unwrap();
    state
        .prepare(&load, Method::RadauIIA, Limits::default(), budget)
        .unwrap()
        .commit()
}

pub(super) fn two_cell_refinement<'o>(
    coarse: &'o Operator,
    fine: &'o Operator,
    [start, join, end]: [Loads; 3],
    [candidate_budget, hold_budget]: [&mut Budget; 2],
) -> [Receipt<'o>; 2] {
    let mut candidate = coarse.rest(0.0).unwrap();
    let mut hold = coarse.rest(0.0).unwrap();
    let candidate_previous = commit(&mut candidate, candidate_budget, start, join);
    let hold_previous = commit(&mut hold, hold_budget, start, join);
    for mode in 0..MODES {
        for phase in 0..2 {
            assert_eq!(
                candidate_previous.capture(mode, phase, 0, Equation::Kinematic),
                hold_previous.capture(mode, phase, 0, Equation::Kinematic),
            );
        }
    }

    let (mut candidate, _) = candidate.transfer(fine, &candidate_previous).unwrap();
    let (mut hold, _) = hold.transfer(coarse, &hold_previous).unwrap();
    let candidate = commit(&mut candidate, candidate_budget, join, end);
    let hold = commit(&mut hold, hold_budget, join, end);
    assert_eq!(candidate.source(), hold.source());
    assert_eq!(candidate.start_load(), candidate_previous.end_load());
    assert_eq!(hold.start_load(), candidate.start_load());
    assert_eq!(hold.end_load(), candidate.end_load());
    [candidate, hold]
}

use super::*;
use navier::free_surface::response::piecewise_flow::{
    PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
};
use navier::free_surface::response::{Budget, Cancellation, Traction};

fn exact_time(time: &ExactPhysicalTime) -> Q {
    let numerator = natural(time.magnitude());
    Q::new(
        if time.negative() {
            -numerator
        } else {
            numerator
        },
        BigInt::from(1) << time.fractional_bits() as usize,
    )
}

fn operator(budget: &mut Budget) -> PiecewiseOperator {
    PiecewiseOperator::new(
        Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]).unwrap(),
        PiecewiseFlowLimits::default(),
        budget,
    )
    .unwrap()
}

#[test]
fn diagnostics_preserve_representable_small_dyadics_and_signed_subnormal_origins() {
    use navier::free_surface::response::piecewise_flow::charge::radius::{
        DimensionalRadius, RadiusWordsV1,
    };
    let tiny = DimensionalRadius::admit(RadiusWordsV1 {
        significand: 1 << 63,
        exponent: -1024,
    })
    .unwrap();
    assert_eq!(tiny.approximate(), Some(f64::from_bits(62_u64 << 52)));
    let mut budget = Budget::new(1 << 60);
    let op = operator(&mut budget);
    for bits in [1_u64, (1_u64 << 63) | 1] {
        let origin = f64::from_bits(bits);
        let state = op.rest(origin).unwrap();
        let initial = InitialDiscrepancyAssumption::assume_same_rest(&state).unwrap();
        let history =
            ConditionalHistory::new(&state, initial, PiecewiseChargeLimits::default()).unwrap();
        assert_eq!(history.semantic_start().approximate(), Some(origin));
    }
}

fn tenths(origin: f64) {
    let mut budget = Budget::new(1 << 60);
    let op = operator(&mut budget);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let dt = 0.1_f64;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
    let dual_plan = PiecewiseDualPlan::new(&op, cl, &mut budget).unwrap();
    let mut state = op.rest(origin).unwrap();
    let initial = InitialDiscrepancyAssumption::assume_same_rest(&state).unwrap();
    let mut history = ConditionalHistory::new(&state, initial, cl).unwrap();
    let mut expected = word(origin.to_bits());
    let mut load = [Traction::ZERO; 3];
    let mut previous = None;
    let mut rounded_difference = false;
    for i in 0..8 {
        let start = state.time();
        let mut end = load;
        end[0].normal[0] = if i < 2 { (i + 1) as f64 } else { 0.0 };
        let cell = op.traction_cell(start, dt, load, end).unwrap();
        let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
        let packet = pending.receipt().capture();
        if let Some(endpoint) = previous {
            assert_eq!(packet.source, endpoint);
        }
        let dual = dual_plan
            .propose(pending.receipt(), cl, &mut budget)
            .unwrap();
        let assessed = pending
            .assess(
                &mut history,
                &dual,
                TractionJoin::Continuous,
                cl,
                &mut budget,
            )
            .unwrap();
        let receipt = assessed.commit(&mut budget).unwrap();
        assert_eq!(receipt.receipt().capture(), packet);
        previous = Some(packet.stages[1]);
        rounded_difference |=
            f64::from_bits(packet.stage_times[1]) - f64::from_bits(packet.start) != dt;
        expected += word(dt.to_bits());
        assert_eq!(exact_time(history.semantic_end()), expected);
        assert_eq!(history.recorded_end_word(), state.time().to_bits());
        assert_eq!(history.cells(), i + 1);
        assert_eq!(history.steps(), state.steps());
        load = end;
    }
    assert!(rounded_difference);
    assert_eq!(exact_time(history.semantic_start()), word(origin.to_bits()));
    if origin < 0.0 {
        assert!(exact_time(history.semantic_start()) < q(0));
        assert!(exact_time(history.semantic_end()) > q(0));
    }
    assert!(!history.radius().is_zero());
    history.acceptance(&mut budget).unwrap();
}

#[test]
fn original_tenth_durations_have_exact_semantic_joins_despite_rounded_clock_subtractions() {
    tenths(0.0);
}
#[test]
fn negative_semantic_origin_crosses_zero_with_original_signed_start_preserved() {
    tenths(-0.15);
}

#[test]
fn initial_owner_source_and_workspace_bindings_are_refused_before_publication() {
    let mut budget = Budget::new(1 << 60);
    let op = operator(&mut budget);
    let other = operator(&mut budget);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let dt = 1.0 / 256.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let other_state = other.rest(0.0).unwrap();
    let initial = InitialDiscrepancyAssumption::assume_same_rest(&other_state).unwrap();
    let mut wrong_owner = ConditionalHistory::new(&other_state, initial, cl).unwrap();
    let zero = [Traction::ZERO; 3];
    let cell = op.traction_cell(0.0, dt, zero, zero).unwrap();
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let before = budget.remaining();
    assert!(
        pending
            .assess(
                &mut wrong_owner,
                &DualNodeWords::ZERO,
                TractionJoin::Continuous,
                cl,
                &mut budget
            )
            .is_err()
    );
    assert_eq!(budget.remaining(), before);
    assert_eq!(state.steps(), 0);
    assert_eq!(wrong_owner.cells(), 0);
    let initial = InitialDiscrepancyAssumption::assume_same_rest(&state).unwrap();
    state
        .prepare(&plan, &cell, limits, &mut budget)
        .unwrap()
        .commit();
    assert!(matches!(
        ConditionalHistory::new(&state, initial, cl),
        Err(PiecewiseChargeError::InitialAssumption)
    ));
    let mut current = op.rest(0.0).unwrap();
    let initial = InitialDiscrepancyAssumption::assume_same_rest(&current).unwrap();
    let mut history = ConditionalHistory::new(&current, initial, cl).unwrap();
    let low = PiecewiseChargeLimits {
        workspace_bytes: PIECEWISE_CHARGE_WORKSPACE_BYTES - 1,
    };
    let pending = current.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let before = budget.remaining();
    assert!(matches!(
        pending.assess(
            &mut history,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            low,
            &mut budget
        ),
        Err(PiecewiseChargeError::Storage { .. })
    ));
    assert_eq!(budget.remaining(), before);
    assert_eq!(current.steps(), 0);
    assert_eq!(history.cells(), 0);
    let before = budget.remaining();
    assert!(matches!(
        PiecewiseDualPlan::new(&op, low, &mut budget),
        Err(PiecewiseChargeError::Storage { .. })
    ));
    assert_eq!(budget.remaining(), before);
}

#[test]
fn assessed_drop_cancel_terminal_cancellation_budget_and_bad_dual_preserve_both_states() {
    let mut budget = Budget::new(1 << 60);
    let op = operator(&mut budget);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let dt = 1.0 / 256.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let initial = InitialDiscrepancyAssumption::assume_same_rest(&state).unwrap();
    let mut history = ConditionalHistory::new(&state, initial, cl).unwrap();
    let start = [Traction::ZERO; 3];
    let mut end = start;
    end[0].normal[0] = 1.0;
    let cell = op.traction_cell(0.0, dt, start, end).unwrap();
    let original = *state.values();
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let before = budget.remaining();
    drop(
        pending
            .assess(
                &mut history,
                &DualNodeWords::ZERO,
                TractionJoin::Continuous,
                cl,
                &mut budget,
            )
            .unwrap(),
    );
    assert!(budget.remaining() < before);
    assert_eq!(*state.values(), original);
    assert_eq!(state.steps(), 0);
    assert_eq!(history.cells(), 0);
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let assessed = pending
        .assess(
            &mut history,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            cl,
            &mut budget,
        )
        .unwrap();
    assessed.cancel();
    assert_eq!(state.steps(), 0);
    assert_eq!(history.cells(), 0);
    let cancellation = Cancellation::default();
    let mut cb = Budget::with_cancellation(1 << 60, cancellation.clone());
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let assessed = pending
        .assess(
            &mut history,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            cl,
            &mut cb,
        )
        .unwrap();
    let spent = cb.remaining();
    cancellation.cancel();
    assert!(assessed.commit(&mut cb).is_err());
    assert_eq!(cb.remaining(), spent);
    assert_eq!(state.steps(), 0);
    assert_eq!(history.cells(), 0);
    assert_eq!(*state.values(), original);
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let before = cb.remaining();
    assert!(
        pending
            .assess(
                &mut history,
                &DualNodeWords::ZERO,
                TractionJoin::Continuous,
                cl,
                &mut cb
            )
            .is_err()
    );
    assert!(cb.remaining() < before);
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let mut tiny = Budget::new(PIECEWISE_CELL_CHARGE_WORK - 1);
    assert!(
        pending
            .assess(
                &mut history,
                &DualNodeWords::ZERO,
                TractionJoin::Continuous,
                cl,
                &mut tiny
            )
            .is_err()
    );
    assert_eq!(tiny.remaining(), PIECEWISE_CELL_CHARGE_WORK - 1);
    let mut dual = DualNodeWords::ZERO;
    dual.values[0][0].poloidal[0][0] = f64::NAN.to_bits();
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let before = budget.remaining();
    assert!(
        pending
            .assess(
                &mut history,
                &dual,
                TractionJoin::Continuous,
                cl,
                &mut budget
            )
            .is_err()
    );
    assert!(budget.remaining() < before);
    assert_eq!(state.steps(), 0);
    assert_eq!(history.cells(), 0);
    assert_eq!(*state.values(), original);
    assert!(history.radius().is_zero());
}

#[test]
fn declared_traction_jump_retains_both_sides_without_reset_and_stale_legacy_history_refuses() {
    let mut budget = Budget::new(1 << 60);
    let op = operator(&mut budget);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let dt = 1.0 / 256.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let initial = InitialDiscrepancyAssumption::assume_same_rest(&state).unwrap();
    let mut history = ConditionalHistory::new(&state, initial, cl).unwrap();
    let zero = [Traction::ZERO; 3];
    let mut left = zero;
    left[0].normal[0] = 1.0;
    let cell = op.traction_cell(0.0, dt, zero, left).unwrap();
    state
        .prepare(&plan, &cell, limits, &mut budget)
        .unwrap()
        .assess(
            &mut history,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            cl,
            &mut budget,
        )
        .unwrap()
        .commit(&mut budget)
        .unwrap();
    let old_radius = history.radius().approximate().unwrap();
    let old = *state.values();
    let mut right = zero;
    right[0].normal[0] = -2.0;
    let cell = op.traction_cell(state.time(), dt, right, zero).unwrap();
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    assert!(matches!(
        pending.assess(
            &mut history,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            cl,
            &mut budget
        ),
        Err(PiecewiseChargeError::LoadJoin)
    ));
    assert_eq!(*state.values(), old);
    assert_eq!(state.steps(), 1);
    assert_eq!(history.cells(), 1);
    let checked = state
        .prepare(&plan, &cell, limits, &mut budget)
        .unwrap()
        .assess(
            &mut history,
            &DualNodeWords::ZERO,
            TractionJoin::DeclaredJump,
            cl,
            &mut budget,
        )
        .unwrap()
        .commit(&mut budget)
        .unwrap();
    assert_eq!(checked.traction_join(), TractionJoin::DeclaredJump);
    assert_eq!(
        checked.previous_endpoint_load_words().unwrap()[0][0][0],
        1.0_f64.to_bits()
    );
    assert_eq!(
        checked.receipt().capture().endpoint_load[0][0][0][0],
        (-2.0_f64).to_bits()
    );
    assert!(history.radius().approximate().unwrap() >= old_radius);
    let cell = op.traction_cell(state.time(), dt, zero, zero).unwrap();
    state
        .prepare(&plan, &cell, limits, &mut budget)
        .unwrap()
        .commit();
    let before = *state.values();
    let steps = state.steps();
    let cell = op.traction_cell(state.time(), dt, zero, zero).unwrap();
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    assert!(matches!(
        pending.assess(
            &mut history,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            cl,
            &mut budget
        ),
        Err(PiecewiseChargeError::History(_))
    ));
    assert_eq!(*state.values(), before);
    assert_eq!(state.steps(), steps);
    assert_eq!(history.cells(), 2);
}

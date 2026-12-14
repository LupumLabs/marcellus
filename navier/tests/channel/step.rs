use super::*;
use navier::cartesian::{
    ChannelCheckBudget, ChannelCheckConclusion as Decision, ChannelCheckError, ChannelCheckLimits,
    ChannelEndpoint, ChannelEndpointPressure, ChannelHistory, ChannelState, ChannelStepError,
    ChannelStepPolicy, ChannelStepProposal, ChannelVelocity,
};

fn limits() -> ChannelCheckLimits {
    ChannelCheckLimits {
        cells: 64,
        faces: 128,
        rational_entries: 4096,
        integer_bits: 8192,
    }
}

fn policy() -> ChannelStepPolicy {
    ChannelStepPolicy::new(0.0, 0.0, limits()).unwrap()
}

fn step_channel(nx: usize, ny: usize) -> Channel2 {
    Channel2::new(
        [nx, ny],
        [nx as f64, ny as f64],
        0.125,
        GridLimits {
            cells: 64,
            faces: 128,
        },
    )
    .unwrap()
}

fn sample_bits(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn endpoint_bits(endpoint: &ChannelEndpoint<'_>) -> (Vec<u64>, Vec<u64>, u64, u64) {
    (
        sample_bits(endpoint.velocity().as_slice()),
        sample_bits(endpoint.pressure().as_slice()),
        endpoint.time().to_bits(),
        endpoint.step_id(),
    )
}

fn state_bits(state: &ChannelState<'_>) -> Vec<(Vec<u64>, Vec<u64>, u64, u64)> {
    let mut endpoints = vec![endpoint_bits(state.current())];
    if let Some(previous) = state.previous() {
        endpoints.push(endpoint_bits(previous));
    }
    endpoints
}

struct Proposal<'a> {
    velocity: ChannelVelocity<'a>,
    pressure: ChannelEndpointPressure<'a>,
    force: Vec<f64>,
}

fn oracle_order(oracle: &Oracle, channel: &Channel2, raw: &[f64]) -> Vec<Q> {
    let mut result = vec![zero(); raw.len()];
    for (face, &value) in channel.grid().faces().zip(raw) {
        let x = face.tail() % oracle.nx;
        let y = face.tail() / oracle.nx;
        let index = match face.axis() {
            Axis::X => y * oracle.nx + (x + 1) % oracle.nx,
            Axis::Y => oracle.nx * oracle.ny + y * oracle.nx + x,
        };
        result[index] = Q::from_float(value).unwrap();
    }
    result
}

fn oracle_proposal<'a>(
    state: &ChannelState<'a>,
    oracle: &Oracle,
    u: &[Q],
    p: &[Q],
    timestep: f64,
) -> Proposal<'a> {
    let channel = state.channel();
    let alpha = q(1, 1) / Q::from_float(timestep).unwrap();
    let b = combine(&apply(&oracle.h(&alpha), u), &q(1, 1), &apply(&oracle.g, p));
    let previous = oracle_order(oracle, channel, state.current().velocity().as_slice());
    let force = combine(&b, &(-alpha.clone()), &previous);
    assert_eq!(
        oracle.coupled(&alpha, &b, &vec![zero(); p.len()]),
        (u.to_vec(), p.to_vec())
    );
    Proposal {
        velocity: channel
            .velocity(oracle.production_order(channel, u))
            .unwrap(),
        pressure: channel
            .endpoint_pressure(p.iter().map(approximate).collect())
            .unwrap(),
        force: oracle.production_order(channel, &force),
    }
}

fn fixture(channel: &Channel2) -> (ChannelState<'_>, Oracle, Vec<Q>, Vec<Q>) {
    let oracle = Oracle::new(3, 2, q(1, 1), q(1, 1), q(1, 8));
    let old = words(&[0, 1, -1, 0, -1, 1, -1, 2, -1]);
    let old_pressure = words(&[1, -1, 0, -1, 0, 1]);
    assert_eq!(oracle.divergence(&old), vec![zero(); 6]);
    let u = old.iter().map(|value| q(5, 4) * value).collect();
    let p = old_pressure.iter().map(|value| q(5, 4) * value).collect();
    let state = ChannelState::new(
        channel
            .velocity(oracle.production_order(channel, &old))
            .unwrap(),
        channel
            .endpoint_pressure(old_pressure.iter().map(approximate).collect())
            .unwrap(),
        0.5,
    )
    .unwrap();
    (state, oracle, u, p)
}

fn retained_fixture(channel: &Channel2) -> (ChannelState<'_>, Oracle, Vec<Q>, Vec<Q>) {
    let (mut state, oracle, u, p) = fixture(channel);
    let proposal = oracle_proposal(&state, &oracle, &u, &p, 0.25);
    drop(
        state
            .prepare(
                ChannelStepProposal::new(
                    proposal.velocity,
                    proposal.pressure,
                    proposal.force,
                    0.25,
                ),
                policy(),
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap()
            .commit(),
    );
    (state, oracle, u, p)
}

fn refused(error: ChannelStepError, expected: Decision) -> navier::cartesian::ChannelStepEvidence {
    match error {
        ChannelStepError::NotAccepted {
            conclusion,
            evidence,
        } => {
            assert_eq!(conclusion, expected);
            assert_eq!(evidence.conclusion(), expected);
            *evidence
        }
        other => panic!("expected a completed numerical refusal, got {other:?}"),
    }
}

#[test]
fn exact_oracle_pair_commits_identical_words_and_complete_history() {
    let channel = step_channel(3, 2);
    let (mut state, oracle, u, p) = fixture(&channel);
    let initial = endpoint_bits(state.current());
    assert!(state.previous().is_none());
    let proposal = oracle_proposal(&state, &oracle, &u, &p, 0.25);
    let expected_u = sample_bits(proposal.velocity.as_slice());
    let expected_p = sample_bits(proposal.pressure.as_slice());
    let expected_force = sample_bits(&proposal.force);
    let mut budget = ChannelCheckBudget::new(100_000);
    let prepared = state
        .prepare(
            ChannelStepProposal::new(proposal.velocity, proposal.pressure, proposal.force, 0.25),
            policy(),
            &mut budget,
            None,
        )
        .unwrap();
    assert_eq!(prepared.evidence().conclusion(), Decision::Accepted);
    assert_eq!(prepared.evidence().momentum_residual(), vec![zero(); 9]);
    assert_eq!(prepared.evidence().divergence(), vec![zero(); 6]);
    assert_eq!(endpoint_bits(prepared.source()), initial);
    assert_eq!(prepared.candidate().time(), 0.75);
    assert_eq!(prepared.candidate().step_id(), 1);
    let candidate_velocity = prepared.candidate().velocity().as_slice().as_ptr();
    let candidate_pressure = prepared.candidate().pressure().as_slice().as_ptr();
    let retained_force = prepared.force().as_ptr();
    let remaining = budget.remaining();
    let outcome = prepared.commit();
    assert_eq!(budget.remaining(), remaining);
    assert_eq!(
        outcome.current().velocity().as_slice().as_ptr(),
        candidate_velocity
    );
    assert_eq!(
        outcome.current().pressure().as_slice().as_ptr(),
        candidate_pressure
    );
    assert_eq!(outcome.receipt().force().as_ptr(), retained_force);
    assert_eq!(
        sample_bits(outcome.current().velocity().as_slice()),
        expected_u
    );
    assert_eq!(
        sample_bits(outcome.current().pressure().as_slice()),
        expected_p
    );
    assert_eq!(endpoint_bits(outcome.source()), initial);
    assert_eq!(outcome.current().time(), 0.75);
    assert_eq!(outcome.current().step_id(), 1);
    assert_eq!(sample_bits(outcome.receipt().force()), expected_force);
    assert_eq!(outcome.receipt().timestep(), 0.25);
    assert_eq!(
        outcome.receipt().evidence().conclusion(),
        Decision::Accepted
    );
    let target = outcome.receipt().target();
    assert!(std::ptr::eq(
        target.velocity(),
        outcome.current().velocity()
    ));
    assert_eq!(sample_bits(target.pressure()), expected_p);
    match target.history() {
        ChannelHistory::BackwardEuler { previous } => {
            assert!(std::ptr::eq(previous, outcome.source().velocity()));
        }
        _ => panic!("complete-step ownership prepares BE only"),
    }
    drop(outcome);
    assert_eq!(endpoint_bits(state.previous().unwrap()), initial);

    let first = endpoint_bits(state.current());
    let next_u: Vec<_> = u.iter().map(|value| q(2, 1) * value).collect();
    let next_p: Vec<_> = p.iter().map(|value| q(2, 1) * value).collect();
    let next = oracle_proposal(&state, &oracle, &next_u, &next_p, 0.25);
    let outcome = state
        .prepare(
            ChannelStepProposal::new(next.velocity, next.pressure, next.force, 0.25),
            policy(),
            &mut budget,
            None,
        )
        .unwrap()
        .commit();
    assert_eq!(endpoint_bits(outcome.source()), first);
    assert_eq!(outcome.current().time(), 1.0);
    assert_eq!(outcome.current().step_id(), 2);
    drop(outcome);
    assert_eq!(endpoint_bits(state.previous().unwrap()), first);
}

#[test]
fn accepted_scalar_step_retains_optional_witness_refusal_after_commit() {
    let channel = step_channel(3, 2);
    let (mut state, oracle, u, p) = fixture(&channel);
    let initial = endpoint_bits(state.current());
    let proposal = oracle_proposal(&state, &oracle, &u, &p, 0.25);
    let scalar_operations = state
        .prepare(
            ChannelStepProposal::new(proposal.velocity, proposal.pressure, proposal.force, 0.25),
            policy(),
            &mut ChannelCheckBudget::new(100_000),
            None,
        )
        .unwrap()
        .evidence()
        .operations();
    assert_eq!(endpoint_bits(state.current()), initial);
    assert!(state.previous().is_none());

    let proposal = oracle_proposal(&state, &oracle, &u, &p, 0.25);
    let mut budget = ChannelCheckBudget::new(scalar_operations);
    let witness = vec![0.0; channel.grid().face_count()];
    let prepared = state
        .prepare(
            ChannelStepProposal::new(proposal.velocity, proposal.pressure, proposal.force, 0.25),
            policy(),
            &mut budget,
            Some(&witness),
        )
        .unwrap();
    assert_eq!(prepared.evidence().conclusion(), Decision::Accepted);
    assert_eq!(
        prepared.evidence().witness_refusal(),
        Some(&ChannelCheckError::Work)
    );
    assert!(prepared.evidence().witness().is_none());
    let candidate = endpoint_bits(prepared.candidate());
    let outcome = prepared.commit();
    assert_eq!(budget.remaining(), 0);
    assert_eq!(endpoint_bits(outcome.current()), candidate);
    assert_eq!(endpoint_bits(outcome.source()), initial);
    assert_eq!(
        outcome.receipt().evidence().conclusion(),
        Decision::Accepted
    );
    assert_eq!(
        outcome.receipt().evidence().witness_refusal(),
        Some(&ChannelCheckError::Work)
    );
    assert_eq!(outcome.receipt().evidence().operations(), scalar_operations);
    assert!(outcome.receipt().evidence().witness().is_none());
}

#[test]
fn foreign_candidate_owners_preserve_both_endpoints_without_spending_work() {
    let channel = step_channel(3, 2);
    let other = step_channel(3, 2);
    let (mut state, oracle, u, p) = retained_fixture(&channel);
    let before = state_bits(&state);
    assert_eq!(before.len(), 2);
    for foreign_velocity in [true, false] {
        let mut proposal = oracle_proposal(&state, &oracle, &u, &p, 0.25);
        if foreign_velocity {
            proposal.velocity = other
                .velocity(proposal.velocity.as_slice().to_vec())
                .unwrap();
        } else {
            proposal.pressure = other
                .endpoint_pressure(proposal.pressure.as_slice().to_vec())
                .unwrap();
        }
        let mut budget = ChannelCheckBudget::new(100_000);
        let error = state
            .prepare(
                ChannelStepProposal::new(
                    proposal.velocity,
                    proposal.pressure,
                    proposal.force,
                    0.25,
                ),
                policy(),
                &mut budget,
                None,
            )
            .unwrap_err();
        assert!(matches!(
            error,
            ChannelStepError::Check(ChannelCheckError::Owner)
        ));
        assert_eq!(budget.remaining(), 100_000);
        assert_eq!(state_bits(&state), before);
    }
}

#[test]
fn malformed_forcing_preserves_both_endpoints_and_reached_work() {
    let channel = step_channel(3, 2);
    let (mut state, oracle, u, p) = retained_fixture(&channel);
    let before = state_bits(&state);
    assert_eq!(before.len(), 2);
    for value in [
        None,
        Some(f64::NAN),
        Some(f64::INFINITY),
        Some(f64::NEG_INFINITY),
    ] {
        let mut proposal = oracle_proposal(&state, &oracle, &u, &p, 0.25);
        if let Some(value) = value {
            proposal.force[4] = value;
        } else {
            proposal.force.pop();
        }
        let mut budget = ChannelCheckBudget::new(100_000);
        let error = state
            .prepare(
                ChannelStepProposal::new(
                    proposal.velocity,
                    proposal.pressure,
                    proposal.force,
                    0.25,
                ),
                policy(),
                &mut budget,
                None,
            )
            .unwrap_err();
        if value.is_some() {
            assert!(matches!(
                error,
                ChannelStepError::Check(ChannelCheckError::Nonfinite)
            ));
            assert!(budget.remaining() < 100_000);
        } else {
            assert!(matches!(
                error,
                ChannelStepError::Check(ChannelCheckError::Shape)
            ));
            assert_eq!(budget.remaining(), 100_000);
        }
        assert_eq!(state_bits(&state), before);
    }
}

#[test]
fn proposals_for_altered_old_velocity_or_force_cannot_install() {
    let channel = step_channel(3, 2);
    for alter_source in [true, false] {
        let (state, oracle, u, p) = fixture(&channel);
        let mut proposal = oracle_proposal(&state, &oracle, &u, &p, 0.25);
        let mut state = if alter_source {
            let mut wrong_old = state.current().velocity().as_slice().to_vec();
            wrong_old[0] += 0.25;
            ChannelState::new(
                channel.velocity(wrong_old).unwrap(),
                channel
                    .endpoint_pressure(state.current().pressure().as_slice().to_vec())
                    .unwrap(),
                state.current().time(),
            )
            .unwrap()
        } else {
            proposal.force[0] += 0.25;
            state
        };
        let before = state_bits(&state);
        let error = state
            .prepare(
                ChannelStepProposal::new(
                    proposal.velocity,
                    proposal.pressure,
                    proposal.force,
                    0.25,
                ),
                policy(),
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap_err();
        let evidence = refused(error, Decision::Inconclusive);
        assert!(evidence.momentum_residual().iter().any(|r| r != &zero()));
        assert_eq!(evidence.divergence(), vec![zero(); 6]);
        assert_eq!(state_bits(&state), before);
    }
}

#[test]
fn exact_velocity_and_continuity_do_not_admit_a_pressure_only_defect() {
    let channel = step_channel(3, 2);
    for constant_shift in [false, true] {
        let (mut state, oracle, u, p) = fixture(&channel);
        let proposal = oracle_proposal(&state, &oracle, &u, &p, 0.25);
        let mut wrong_p = proposal.pressure.as_slice().to_vec();
        if constant_shift {
            for value in &mut wrong_p {
                *value += 0.25;
            }
        } else {
            wrong_p[0] += 0.25;
            wrong_p[1] -= 0.25;
        }
        let before = state_bits(&state);
        let error = state
            .prepare(
                ChannelStepProposal::new(
                    proposal.velocity,
                    channel.endpoint_pressure(wrong_p).unwrap(),
                    proposal.force,
                    0.25,
                ),
                policy(),
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap_err();
        let evidence = refused(
            error,
            if constant_shift {
                Decision::ProvedPressureMeanViolation
            } else {
                Decision::Inconclusive
            },
        );
        assert_eq!(evidence.divergence(), vec![zero(); 6]);
        if constant_shift {
            assert_eq!(evidence.momentum_residual(), vec![zero(); 9]);
            assert_eq!(evidence.pressure_mean(), &q(1, 4));
        } else {
            assert!(evidence.momentum_residual().iter().any(|r| r != &zero()));
        }
        assert_eq!(state_bits(&state), before);
    }
}

#[test]
fn zero_complete_momentum_defect_does_not_admit_divergence() {
    let channel =
        Channel2::new([4, 1], [1.0, 1.0], 0.125, GridLimits { cells: 4, faces: 4 }).unwrap();
    let oracle = Oracle::new(4, 1, q(1, 4), q(1, 1), q(1, 8));
    let p = vec![q(21, 256), q(-21, 256), q(21, 256), q(-21, 256)];
    let gp = apply(&oracle.g, &p);
    let u: Vec<_> = gp.iter().map(|g| -g / q(21, 2)).collect();
    assert_eq!(
        combine(&apply(&oracle.h(&q(2, 1)), &u), &q(1, 1), &gp),
        vec![zero(); 4]
    );
    assert!(oracle.divergence(&u).iter().any(|d| d != &zero()));
    let mut state = ChannelState::new(
        channel.velocity(vec![0.0; 4]).unwrap(),
        channel.endpoint_pressure(vec![0.0; 4]).unwrap(),
        0.0,
    )
    .unwrap();
    let before = state_bits(&state);
    let error = state
        .prepare(
            ChannelStepProposal::new(
                channel
                    .velocity(oracle.production_order(&channel, &u))
                    .unwrap(),
                channel
                    .endpoint_pressure(p.iter().map(approximate).collect())
                    .unwrap(),
                vec![0.0; 4],
                0.5,
            ),
            policy(),
            &mut ChannelCheckBudget::new(100_000),
            None,
        )
        .unwrap_err();
    let evidence = refused(error, Decision::Inconclusive);
    assert_eq!(evidence.momentum_residual(), vec![zero(); 4]);
    assert!(evidence.divergence_energy_upper() > &zero());
    assert_eq!(state_bits(&state), before);
}

#[test]
fn dropped_preparation_and_checker_refusals_preserve_both_complete_pairs() {
    let channel = step_channel(3, 2);
    let (mut state, oracle, u, p) = fixture(&channel);
    let first = oracle_proposal(&state, &oracle, &u, &p, 0.25);
    drop(
        state
            .prepare(
                ChannelStepProposal::new(first.velocity, first.pressure, first.force, 0.25),
                policy(),
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap()
            .commit(),
    );
    let before = state_bits(&state);
    assert_eq!(before.len(), 2);
    let candidate = oracle_proposal(&state, &oracle, &u, &p, 0.25);
    let mut budget = ChannelCheckBudget::new(100_000);
    let prepared = state
        .prepare(
            ChannelStepProposal::new(
                candidate.velocity,
                candidate.pressure,
                candidate.force,
                0.25,
            ),
            policy(),
            &mut budget,
            None,
        )
        .unwrap();
    let operations = prepared.evidence().operations();
    drop(prepared);
    assert_eq!(budget.remaining(), 100_000 - operations);
    assert_eq!(state_bits(&state), before);

    for credits in [0, 1, operations / 2, operations - 1] {
        let candidate = oracle_proposal(&state, &oracle, &u, &p, 0.25);
        let mut budget = ChannelCheckBudget::new(credits);
        let error = state
            .prepare(
                ChannelStepProposal::new(
                    candidate.velocity,
                    candidate.pressure,
                    candidate.force,
                    0.25,
                ),
                policy(),
                &mut budget,
                None,
            )
            .unwrap_err();
        assert!(matches!(
            error,
            ChannelStepError::Check(ChannelCheckError::Work)
        ));
        assert_eq!(budget.remaining(), 0);
        assert_eq!(state_bits(&state), before);
    }
    let candidate = oracle_proposal(&state, &oracle, &u, &p, 0.25);
    let mut small = limits();
    small.rational_entries = 0;
    let mut budget = ChannelCheckBudget::new(100_000);
    let error = state
        .prepare(
            ChannelStepProposal::new(
                candidate.velocity,
                candidate.pressure,
                candidate.force,
                0.25,
            ),
            ChannelStepPolicy::new(0.0, 0.0, small).unwrap(),
            &mut budget,
            None,
        )
        .unwrap_err();
    assert!(matches!(
        error,
        ChannelStepError::Check(ChannelCheckError::StorageLimit)
    ));
    assert_eq!(budget.remaining(), 100_000);
    assert_eq!(state_bits(&state), before);
}

#[test]
fn endpoint_admission_and_clock_refusals_preserve_state() {
    let channel = step_channel(3, 2);
    assert!(matches!(
        channel.endpoint_pressure(vec![0.0; 5]),
        Err(ChannelCheckError::Shape)
    ));
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(matches!(
            channel.endpoint_pressure(vec![value; 6]),
            Err(ChannelCheckError::Nonfinite)
        ));
    }
    let pressure = channel.endpoint_pressure(vec![-0.0; 6]).unwrap();
    assert_eq!(
        sample_bits(pressure.as_slice()),
        vec![(-0.0_f64).to_bits(); 6]
    );
    for time in [-1.0, f64::NAN, f64::INFINITY] {
        assert!(matches!(
            ChannelState::new(
                channel.velocity(vec![0.0; 9]).unwrap(),
                channel.endpoint_pressure(vec![0.0; 6]).unwrap(),
                time
            ),
            Err(ChannelStepError::Time)
        ));
    }
    let other = step_channel(3, 2);
    assert!(matches!(
        ChannelState::new(
            channel.velocity(vec![0.0; 9]).unwrap(),
            other.endpoint_pressure(vec![0.0; 6]).unwrap(),
            0.0
        ),
        Err(ChannelStepError::Check(ChannelCheckError::Owner))
    ));
    let (mut state, oracle, u, p) = fixture(&channel);
    let before = state_bits(&state);
    for timestep in [0.0, -1.0, f64::NAN, f64::INFINITY, f64::from_bits(1)] {
        let candidate = oracle_proposal(&state, &oracle, &u, &p, 0.25);
        let mut budget = ChannelCheckBudget::new(100_000);
        let error = state
            .prepare(
                ChannelStepProposal::new(
                    candidate.velocity,
                    candidate.pressure,
                    candidate.force,
                    timestep,
                ),
                policy(),
                &mut budget,
                None,
            )
            .unwrap_err();
        assert!(matches!(
            error,
            ChannelStepError::Check(ChannelCheckError::Parameter) | ChannelStepError::TimeAdvance
        ));
        assert_eq!(budget.remaining(), 100_000);
        assert_eq!(state_bits(&state), before);
    }
    let mut state = ChannelState::new(
        channel.velocity(vec![0.0; 9]).unwrap(),
        channel.endpoint_pressure(vec![0.0; 6]).unwrap(),
        f64::MAX,
    )
    .unwrap();
    let before = state_bits(&state);
    for timestep in [1.0, f64::MAX] {
        let error = state
            .prepare(
                ChannelStepProposal::new(
                    channel.velocity(vec![0.0; 9]).unwrap(),
                    channel.endpoint_pressure(vec![0.0; 6]).unwrap(),
                    vec![0.0; 9],
                    timestep,
                ),
                policy(),
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap_err();
        assert!(matches!(error, ChannelStepError::TimeAdvance));
        assert_eq!(state_bits(&state), before);
    }
}

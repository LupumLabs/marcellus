use minerva::metis::PetriSelectionError;
use navier::{
    hybrid::{
        AuditedReleaseError, DelayBudget, Horizon, HybridError, MassTolerance, Particle,
        Simulation,
        program::{Fuel, Instruction, Next, Owner, Program, Target, Termination},
    },
    inventory::{InventoryBudget, InventoryPolicy},
    periodic::PeriodicTransport,
    reference::release::audit::{AuditBudget, AuditError, evaluate},
};
use num_bigint::BigUint;
use proptest::prelude::*;

fn simulation(cells: usize, amount: f64, position: f64, actions: u64) -> Simulation {
    Simulation::new(
        PeriodicTransport::new(cells, 1.0, 0.0, 0.0).unwrap(),
        vec![amount; cells],
        Particle {
            position,
            salt_amount: 1.0,
        },
        actions,
        DelayBudget {
            attempts: 2,
            accepted: 1,
        },
        MassTolerance {
            absolute: 1e-10,
            relative: 1e-10,
        },
    )
    .unwrap()
}

fn bits(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn integer(limbs: &[u64]) -> BigUint {
    BigUint::from_bytes_le(
        &limbs
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

#[test]
fn absorbed_stock_is_reported_without_changing_measured_acceptance() {
    let mut sim = simulation(3, 2.0_f64.powi(54), 0.0, 1);
    let mut budget = AuditBudget::new(1);
    let pending = sim.prepare_release_audited(&mut budget).unwrap();
    let numerator = integer(pending.audit().numerator().limbs());
    let denominator = integer(pending.audit().scaled_length().limbs()) << 1074;
    assert_eq!(numerator, denominator);
    assert_eq!(
        pending.audit().words().source,
        pending.audit().words().candidate
    );
    assert_eq!(budget.remaining(), 0);
    let (retired, measured, report) = pending.commit();
    assert!(sim.state().particle().is_none());
    assert_eq!(retired.particle().unwrap().salt_amount, 1.0);
    assert_eq!(measured.mass_error, 0.0);
    assert_eq!(report.words().candidate, bits(sim.state().dissolved()));
    assert_eq!(sim.marking(), &[0]);
    assert_eq!(sim.remaining_actions(), 0);
}

#[test]
fn dropping_audited_preparation_keeps_the_owner_and_spends_work() {
    let mut sim = simulation(64, 1.0, 0.999, 1);
    let source = sim.state().clone();
    let delays = sim.delay_budget();
    let mut budget = AuditBudget::new(2);
    let pending = sim.prepare_release_audited(&mut budget).unwrap();
    assert_eq!(budget.remaining(), 1);
    drop(pending);
    assert_eq!(sim.state(), &source);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(sim.remaining_actions(), 1);
    assert_eq!(sim.delay_budget(), delays);
    let (retired, _, _) = sim.prepare_release_audited(&mut budget).unwrap().commit();
    assert_eq!(budget.remaining(), 0);
    assert_eq!(retired, source);
    assert_eq!(sim.remaining_actions(), 0);
}

#[test]
fn exhaustion_precedes_dimension_and_refusal_keeps_physical_state() {
    let mut sim = simulation(65, 1.0, 0.5, 1);
    let source = sim.state().clone();
    let delays = sim.delay_budget();
    let mut empty = AuditBudget::new(0);
    assert!(matches!(
        sim.prepare_release_audited(&mut empty),
        Err(AuditedReleaseError::Audit(AuditError::Exhausted))
    ));
    assert_eq!(empty.remaining(), 0);
    let mut available = AuditBudget::new(1);
    assert!(matches!(
        sim.prepare_release_audited(&mut available),
        Err(AuditedReleaseError::Audit(AuditError::Dimension {
            actual: 65
        }))
    ));
    assert_eq!(available.remaining(), 0);
    assert_eq!(sim.state(), &source);
    assert_eq!(sim.marking(), &[1]);
    assert_eq!(sim.remaining_actions(), 1);
    assert_eq!(sim.delay_budget(), delays);
    sim.prepare_release().unwrap().commit();
    assert_eq!(sim.remaining_actions(), 0);
}

#[test]
fn preparation_refusal_precedes_audit_and_does_not_charge_it() {
    let mut sim = simulation(3, 1.0, 0.0, 0);
    let source = sim.state().clone();
    let mut budget = AuditBudget::new(2);
    assert!(matches!(
        sim.prepare_release_audited(&mut budget),
        Err(AuditedReleaseError::Preparation(HybridError::Selection(_)))
    ));
    assert_eq!(budget.remaining(), 2);
    assert_eq!(sim.state(), &source);
}

#[test]
fn measured_refusal_retains_audit_credit_even_when_exhausted() {
    let mut sim = Simulation::new(
        PeriodicTransport::new(3, 3.0, 0.0, 0.0).unwrap(),
        vec![1e16, 0.0, 0.0],
        Particle {
            position: 0.5,
            salt_amount: 2.0,
        },
        1,
        DelayBudget {
            attempts: 0,
            accepted: 0,
        },
        MassTolerance {
            absolute: 0.0,
            relative: 0.0,
        },
    )
    .unwrap();
    let source = sim.state().clone();
    for credit in [0, 1] {
        let mut budget = AuditBudget::new(credit);
        assert!(matches!(
            sim.prepare_release_audited(&mut budget),
            Err(AuditedReleaseError::Preparation(
                HybridError::Inventory { .. }
            ))
        ));
        assert_eq!(budget.remaining(), credit);
        assert_eq!(sim.state(), &source);
        assert_eq!(sim.marking(), &[1]);
        assert_eq!(sim.remaining_actions(), 1);
    }
}

#[test]
fn report_retains_signed_zero_words() {
    let mut sim = simulation(3, -0.0, -0.0, 1);
    let mut budget = AuditBudget::new(1);
    let pending = sim.prepare_release_audited(&mut budget).unwrap();
    assert_eq!(pending.audit().words().source, &[(-0.0_f64).to_bits(); 3]);
    assert_eq!(pending.audit().words().position, (-0.0_f64).to_bits());
}

#[test]
fn program_handoff_audits_only_the_actual_completed_owner() {
    let program = Program::new(&[Instruction {
        horizon: Horizon::new(0.25).unwrap(),
        next: Next::Always(Target::Stop),
    }])
    .unwrap();
    for cancelled in [true, false] {
        for credits in [0, 1] {
            let mut audit_budget = AuditBudget::new(credits);
            let dispatch = program.execute_then(
                Owner {
                    simulation: simulation(4, 1.0, 0.5, 1),
                    checks: InventoryBudget::new(1),
                    fuel: Fuel::new(1),
                },
                InventoryPolicy::new(4, 0, 1).unwrap(),
                || cancelled,
                |mut owner, steps| {
                    assert_eq!(steps.len(), 1);
                    assert_eq!(owner.simulation.state().time(), 0.25);
                    let release = owner
                        .simulation
                        .prepare_release_audited(&mut audit_budget)
                        .map(|pending| pending.commit());
                    (release, owner)
                },
            );
            let execution = dispatch.execution.unwrap();
            let owner = dispatch.owner;
            if cancelled {
                assert!(matches!(
                    execution.termination,
                    Termination::Cancelled { next: 0 }
                ));
                assert!(execution.steps.is_empty());
                assert_eq!(owner.simulation.state().time(), 0.0);
                assert_eq!(owner.checks.remaining(), 1);
                assert_eq!(owner.fuel.remaining(), 1);
                assert_eq!(audit_budget.remaining(), credits);
                assert_eq!(owner.simulation.marking(), &[1]);
                continue;
            }
            assert_eq!(execution.steps.len(), 1);
            assert_eq!(owner.simulation.state().time(), 0.25);
            assert_eq!(owner.checks.remaining(), 0);
            assert_eq!(owner.fuel.remaining(), 0);
            assert_eq!(
                owner.simulation.delay_budget(),
                DelayBudget {
                    attempts: 1,
                    accepted: 0
                }
            );
            assert_eq!(audit_budget.remaining(), 0);
            let Termination::Completed(release) = execution.termination else {
                panic!("the checked program must complete before release dispatch");
            };
            if credits == 0 {
                assert!(matches!(
                    release,
                    Err(AuditedReleaseError::Audit(AuditError::Exhausted))
                ));
                assert_eq!(owner.simulation.marking(), &[1]);
                assert_eq!(owner.simulation.remaining_actions(), 1);
                assert!(owner.simulation.state().particle().is_some());
            } else {
                let (retired, _, report) = release.unwrap();
                assert_eq!(retired.time(), 0.25);
                assert_eq!(report.words().source, bits(retired.dissolved()));
                assert_eq!(
                    report.words().candidate,
                    bits(owner.simulation.state().dissolved())
                );
                assert_eq!(owner.simulation.marking(), &[0]);
                assert_eq!(owner.simulation.remaining_actions(), 0);
                assert!(owner.simulation.state().particle().is_none());
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn committed_report_binds_every_native_word(
        field in proptest::collection::vec(0u32..=1000, 3..=64),
        length_units in 1u16..=1024,
        stock_units in 1u16..=1024,
        coordinate in 0u32..1_000_000,
    ) {
        let length = f64::from(length_units) / 8.0;
        let stock = f64::from(stock_units) / 8.0;
        let position = f64::from(coordinate) / 1_000_000.0 * length;
        let mut sim = Simulation::new(
            PeriodicTransport::new(field.len(), length, 0.0, 0.0).unwrap(),
            field.into_iter().map(f64::from).collect(),
            Particle { position, salt_amount: stock },
            1,
            DelayBudget { attempts: 2, accepted: 1 },
            MassTolerance { absolute: 1e-10, relative: 1e-10 },
        ).unwrap();
        let source = sim.state().clone();
        let mut budget = AuditBudget::new(1);
        let pending = sim.prepare_release_audited(&mut budget).unwrap();
        let candidate = pending.candidate().clone();
        let words = pending.audit().words();
        prop_assert_eq!(words.source, bits(source.dissolved()));
        prop_assert_eq!(words.candidate, bits(candidate.dissolved()));
        prop_assert_eq!(words.length, length.to_bits());
        prop_assert_eq!(words.position, position.to_bits());
        prop_assert_eq!(words.stock, stock.to_bits());
        let mut independent = AuditBudget::new(1);
        let residual = evaluate(words, &mut independent).unwrap();
        prop_assert_eq!(pending.audit().numerator(), residual.numerator());
        prop_assert_eq!(pending.audit().scaled_length(), residual.scaled_length());
        let (retired, _, report) = pending.commit();
        prop_assert_eq!(&retired, &source);
        prop_assert_eq!(sim.state(), &candidate);
        prop_assert_eq!(report.words().source, bits(retired.dissolved()));
        prop_assert_eq!(report.words().candidate, bits(sim.state().dissolved()));
        prop_assert_eq!(budget.remaining(), 0);
        prop_assert_eq!(sim.marking(), &[0]);
    }
}

#[test]
fn committed_release_refusal_keeps_a_retryable_owner() {
    let mut sim = simulation(4, 0.0, 0.875, 2);
    let source = sim.state().clone();
    let delays = sim.delay_budget();
    assert!(matches!(
        sim.release_audited(&mut AuditBudget::new(0)),
        Err(AuditedReleaseError::Audit(AuditError::Exhausted))
    ));
    assert_eq!(sim.state(), &source);
    assert_eq!(sim.remaining_actions(), 2);
    assert_eq!(sim.delay_budget(), delays);
    let mut budget = AuditBudget::new(2);
    let (retired, receipt, audit) = sim.release_audited(&mut budget).unwrap();
    assert_eq!(retired, source);
    assert_eq!(sim.state().dissolved(), &[0.5, 0.0, 0.0, 0.5]);
    assert_eq!(audit.words().source, bits(source.dissolved()));
    assert_eq!(audit.words().candidate, bits(sim.state().dissolved()));
    assert_eq!(receipt.total_salt, sim.state().total_salt());
    assert_eq!(sim.remaining_actions(), 1);
    assert_eq!(sim.delay_budget(), delays);
    let installed = sim.state().clone();
    assert!(matches!(
        sim.release_audited(&mut budget),
        Err(AuditedReleaseError::Preparation(HybridError::Selection(_)))
    ));
    assert_eq!(sim.state(), &installed);
    assert_eq!(budget.remaining(), 1);
    assert_eq!(sim.remaining_actions(), 1);
}

#[test]
fn selection_refusals_precede_native_preparation_and_audit_credit() {
    let mut exhausted = simulation(4, 0.0, 0.875, 0);
    let source = exhausted.state().clone();
    for credit in [0, 1] {
        let mut budget = AuditBudget::new(credit);
        assert!(matches!(
            exhausted.release_audited(&mut budget),
            Err(AuditedReleaseError::Preparation(HybridError::Selection(
                PetriSelectionError::Budget
            )))
        ));
        assert_eq!(exhausted.state(), &source);
        assert_eq!(exhausted.marking(), &[1]);
        assert_eq!(exhausted.remaining_actions(), 0);
        assert_eq!(budget.remaining(), credit);
    }

    let mut released = simulation(4, 0.0, 0.875, 1);
    released.release_audited(&mut AuditBudget::new(1)).unwrap();
    let installed = released.state().clone();
    for credit in [0, 1] {
        let mut budget = AuditBudget::new(credit);
        assert!(matches!(
            released.release_audited(&mut budget),
            Err(AuditedReleaseError::Preparation(HybridError::Selection(
                PetriSelectionError::Disabled
            )))
        ));
        assert_eq!(released.state(), &installed);
        assert_eq!(released.marking(), &[0]);
        assert_eq!(released.remaining_actions(), 0);
        assert_eq!(budget.remaining(), credit);
    }
}

#[test]
fn committed_release_retains_an_absorbed_reset_residual() {
    let mut sim = simulation(3, 2.0_f64.powi(54), 0.0, 1);
    let mut budget = AuditBudget::new(1);
    let (_, receipt, audit) = sim.release_audited(&mut budget).unwrap();
    assert_eq!(audit.words().source, audit.words().candidate);
    assert_eq!(
        integer(audit.numerator().limbs()),
        integer(audit.scaled_length().limbs()) << 1074
    );
    assert!(sim.state().particle().is_none());
    assert_eq!(receipt.mass_error, 0.0);
    assert_eq!(budget.remaining(), 0);
    assert_eq!(sim.remaining_actions(), 0);
}

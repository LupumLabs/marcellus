use super::*;
use num_bigint::BigInt;

fn integer<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, d| (n << 64_usize) + BigInt::from(*d))
}

fn assert_zero_register<const N: usize>(value: &Register<N>) {
    for limb in value.limbs() {
        assert_eq!(*limb, 0);
    }
}

fn assert_zero_integer<const N: usize>(value: &Integer<N>) {
    assert!(!value.negative);
    assert_zero_register(&value.magnitude);
}

fn assert_zero_polynomial<const N: usize>(values: &[[Small; N]; 3]) {
    for row in values {
        for value in row {
            assert_zero_integer(value);
        }
    }
}

fn assert_zero_workspace(value: &Workspace) {
    let Workspace {
        inputs,
        factors,
        w,
        chi,
        eta,
        fp,
        ft,
        kappa,
        moments,
        charges,
        denominator,
        checked_denominator,
        total,
    } = value;
    let assembly::Inputs {
        values,
        fractional_bits,
    } = inputs;
    for value in values {
        assert_zero_register(value);
    }
    assert_eq!(*fractional_bits, 0);
    let assembly::Factors {
        p,
        t,
        s4,
        a,
        k,
        s3,
        charge_p,
        charge_t,
        charge_k,
    } = factors;
    for value in p {
        assert_zero_register(value);
    }
    for value in t {
        assert_zero_register(value);
    }
    for value in [s4, a, k, s3, charge_p, charge_t] {
        assert_zero_register(value);
    }
    assert_zero_register(charge_k);
    assert_zero_polynomial(w);
    assert_zero_polynomial(chi);
    assert_zero_polynomial(fp);
    assert_zero_polynomial(ft);
    for row in [eta, kappa] {
        for value in row {
            assert_zero_integer(value);
        }
    }
    for value in moments {
        assert_zero_integer(value);
    }
    for value in charges {
        assert_zero_integer(value);
    }
    assert_zero_register(denominator);
    assert!(checked_denominator.is_none());
    assert_zero_register(total);
}

fn assert_initial_assessment(assessment: &ResidualAssessment<'_, '_>, receipt: &Receipt<'_>) {
    assert!(std::ptr::eq(assessment.receipt(), receipt));
    let State {
        workspace,
        stage,
        terminal,
        mode_phase,
        index,
        channel,
        first,
        second,
        minimum_exponent,
        maximum_top,
        completed_batches,
        chart,
    } = &assessment.state;
    assert_zero_workspace(workspace);
    assert_eq!(*stage, ResidualStage::Admission);
    assert!(terminal.is_none());
    for value in [mode_phase, index, channel, first, second] {
        assert_eq!(*value, 0);
    }
    assert_eq!(*minimum_exponent, 0);
    assert_eq!(*maximum_top, 0);
    assert_eq!(*completed_batches, 0);
    assert_eq!(
        *chart,
        ResidualChart {
            start_bits: receipt.start.to_bits(),
            duration_bits: receipt.duration.to_bits(),
            stage_time_bits: [
                receipt.stage_times[0].to_bits(),
                receipt.stage_times[1].to_bits()
            ],
            active_stages: receipt.method.stages(),
            clock_defect_nonzero: [false; 2],
            strict_recorded_order: [false; 2],
        }
    );
    assert_eq!(
        assessment.progress(),
        ResidualProgress {
            stage: ResidualStage::Admission,
            mode: 0,
            phase: 0,
            index: 0,
            completed_batches: 0,
        }
    );
    assert!(assessment.refusal().is_none());
    let state_bytes = std::mem::size_of_val(&assessment.state);
    let small_bytes = std::mem::size_of_val(&workspace.eta[0]);
    // Source-level moved values: one three-row result, one active row result,
    // and one scalar seed. This is not a compiler/ABI stack-space guarantee.
    let initialization_values = 4 * 12 * small_bytes + small_bytes;
    assert_eq!(RESIDUAL_WORKSPACE_BYTES, state_bytes + 32 * 1024);
    assert!(initialization_values <= 32 * 1024);
    eprintln!(
        "initialization state_bytes={state_bytes} small_bytes={small_bytes} helper_values={initialization_values} scratch=32768 workspace={RESIDUAL_WORKSPACE_BYTES} work={RESIDUAL_WORK_BOUND}"
    );
}

fn original_owner_readouts(receipt: &Receipt<'_>) -> (Vec<u64>, Vec<RowWords>) {
    let mut words = Vec::new();
    for index in 0..ADMISSION_WORDS {
        words.push(owner_word(receipt, index).unwrap());
    }
    let mut rows = Vec::new();
    for mode in 0..MODES {
        for phase in 0..2 {
            for stage in 0..receipt.method.stages() {
                rows.push(
                    receipt
                        .capture(mode, phase, stage, Equation::Kinematic)
                        .unwrap(),
                );
            }
        }
    }
    (words, rows)
}

#[test]
fn initialization_preserves_all_zero_fields_and_original_owner_readouts() {
    let op = Operator::new(
        Parameters::new([1.5, 2.0, 0.25, 1.25, 0.5, 0.75]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut source = [ModeCoefficients::ZERO; MODES];
        for (mode, value) in source.iter_mut().enumerate() {
            value.height = [(mode + 1) as f64 / 128.0, -0.0625];
            value.poloidal[0] = [0.0625, -0.125];
            value.transverse[0] = [-0.03125, 0.015625];
        }
        let mut state = op.state(source, 4.0).unwrap();
        let first = [Traction {
            normal: [0.03, -0.04],
            shear: [[0.01, -0.02], [0.05, -0.06]],
        }; MODES];
        let last = [Traction {
            normal: [-0.07, 0.08],
            shear: [[-0.02, 0.03], [-0.04, 0.01]],
        }; MODES];
        let cell = op.traction_cell(4.0, 0.03125, first, last).unwrap();
        let prepared = state
            .prepare(
                &cell,
                method,
                Limits::default(),
                &mut Budget::new(100_000_000),
            )
            .unwrap();
        let before = original_owner_readouts(prepared.receipt());
        {
            let assessment = prepared.residual_assessment();
            assert_initial_assessment(&assessment, prepared.receipt());
            assert_eq!(original_owner_readouts(prepared.receipt()), before);
        }
        let receipt = prepared.commit();
        let assessment = receipt.residual_assessment();
        assert_initial_assessment(&assessment, &receipt);
        assert_eq!(original_owner_readouts(&receipt), before);
    }
}

#[test]
fn input_words_match_original_parameters_and_duration() {
    let original = [1.5, 2.0, 0.25, 1.25, 0.5, 0.75];
    let op = Operator::new(Parameters::new(original).unwrap(), VerticalOrder::STARTING).unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = op.rest(4.0).unwrap();
        let cell = op
            .traction_cell(4.0, 0.03125, [Traction::ZERO; 3], [Traction::ZERO; 3])
            .unwrap();
        let receipt = state
            .prepare(
                &cell,
                method,
                Limits::default(),
                &mut Budget::new(100_000_000),
            )
            .unwrap()
            .commit();
        let expected = [
            original[0].to_bits(),
            original[1].to_bits(),
            original[2].to_bits(),
            original[3].to_bits(),
            original[4].to_bits(),
            original[5].to_bits(),
            cell.duration().to_bits(),
        ];
        for (index, word) in expected.into_iter().enumerate() {
            assert_eq!(owner_word(&receipt, index), Some(word));
        }
        let scaled = inputs(&receipt, 5).unwrap();
        for (value, expected) in scaled.values.iter().zip([48, 64, 8, 40, 16, 24, 1, 32]) {
            assert_eq!(integer(value), BigInt::from(expected));
        }
        assert_eq!(scaled.fractional_bits, 5);
    }
}

#[test]
fn exact_stage_kinematic_zeros_retain_the_full_interstage_charge() {
    let op = Operator::new(Parameters::new([1.0; 6]).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 1.0, [Traction::ZERO; 3], [Traction::ZERO; 3])
        .unwrap();
    let mut budget = Budget::new(100_000_000);
    let mut receipt = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget)
        .unwrap()
        .commit();
    // A private arbitrary-candidate fixture in actual owned Receipt storage.
    // It deliberately does not assert that the numerical proposer solves it.
    receipt.stages[0][0].height[0] = 2.0;
    receipt.stages[1][0].height[0] = 0.0;
    receipt.stages[0][0].poloidal[0][0] = 3.0;
    receipt.stages[1][0].poloidal[0][0] = -9.0;
    let first = receipt.stages[0][0];
    let last = receipt.stages[1][0];
    assert_eq!(
        (3.0 * first.height[0] + last.height[0]) / 2.0 - first.poloidal[0][0],
        0.0
    );
    assert_eq!(
        (-9.0 * first.height[0] + 5.0 * last.height[0]) / 2.0 - last.poloidal[0][0],
        0.0
    );
    // η=9θ−9θ², E=18θ−27θ². κ=9−36θ+27θ² has strong signed
    // Gram cancellation, ∫κ²=54/5, and exactly one K=2 multiplies it.
    let before = receipt.capture(0, 0, 0, Equation::Kinematic).unwrap();
    let mut assessment = receipt.residual_assessment();
    assessment
        .advance(usize::MAX, &mut Budget::new(RESIDUAL_WORK_BOUND))
        .unwrap();
    let charge = match assessment.finish() {
        ResidualOutcome::Complete(value) => value,
        other => panic!("{other:?}"),
    };
    let value = charge.kinematic();
    assert_eq!(
        integer(value.numerator()) * BigInt::from(5),
        integer(value.denominator().register()) * BigInt::from(108)
    );
    assert!(std::ptr::eq(charge.receipt(), &receipt));
    assert_eq!(
        before,
        receipt.capture(0, 0, 0, Equation::Kinematic).unwrap()
    );
    assert_eq!(receipt.diagnostics.cell_work.kinematic_squared, 0.0);
    assert!(!value.numerator().is_zero());
}

#[test]
fn budget_core_and_wrapper_preserve_guard_debit_and_cancellation() {
    for operations in [0, 5] {
        for remaining in [0, 4, 5, 6] {
            for cancelled in [false, true] {
                let policy = Cancellation::default();
                if cancelled {
                    policy.cancel();
                }
                let mut core = Budget::with_cancellation(remaining, policy.clone());
                let mut wrapper = Budget::with_cancellation(remaining, policy);
                let actual = core.charge_core(operations);
                let mapped = match wrapper.charge(operations) {
                    Ok(()) => Ok(()),
                    Err(Error::Work) => Err(BudgetCoreFailure::Work),
                    Err(Error::Cancelled) => Err(BudgetCoreFailure::Cancelled),
                    other => panic!("{other:?}"),
                };
                let expected = if operations > remaining {
                    Err(BudgetCoreFailure::Work)
                } else if cancelled {
                    Err(BudgetCoreFailure::Cancelled)
                } else {
                    Ok(())
                };
                assert_eq!(actual, expected);
                assert_eq!(mapped, expected);
                let after = if operations > remaining {
                    remaining
                } else {
                    remaining - operations
                };
                assert_eq!(core.remaining(), after);
                assert_eq!(wrapper.remaining(), after);
            }
        }
    }
}

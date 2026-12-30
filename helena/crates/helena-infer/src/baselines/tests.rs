use super::*;

#[test]
fn reconstruction_ceiling_can_plan_one_item() {
    let plan =
        EvalBaselinePlan::new(1, vec![EvalBaselineSystem::ReconstructionCeiling], 0).unwrap();
    assert_eq!(
        plan.target_index(EvalBaselineSystem::ReconstructionCeiling, 0)
            .unwrap(),
        0
    );
}

#[test]
fn random_pairing_is_deterministic_and_deranged() {
    let systems = vec![EvalBaselineSystem::RandomPairing];
    let a = EvalBaselinePlan::new(16, systems.clone(), 42).unwrap();
    let b = EvalBaselinePlan::new(16, systems, 42).unwrap();
    assert_eq!(a, b);
    for source in 0..16 {
        assert_ne!(
            a.target_index(EvalBaselineSystem::RandomPairing, source)
                .unwrap(),
            source
        );
    }
}

#[test]
fn random_pairing_rejects_one_item() {
    let err = EvalBaselinePlan::new(1, vec![EvalBaselineSystem::RandomPairing], 0).unwrap_err();
    assert!(matches!(err, Error::Validation(_)));
}

#[test]
fn duplicate_systems_are_rejected() {
    let err = EvalBaselinePlan::new(
        2,
        vec![
            EvalBaselineSystem::RandomPairing,
            EvalBaselineSystem::RandomPairing,
        ],
        0,
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)));
}

#[test]
fn rule_based_sonification_can_plan_one_item() {
    let plan =
        EvalBaselinePlan::new(1, vec![EvalBaselineSystem::RuleBasedSonification], 0).unwrap();
    assert_eq!(
        plan.target_index(EvalBaselineSystem::RuleBasedSonification, 0)
            .unwrap(),
        0
    );
    assert!(!EvalBaselineSystem::RuleBasedSonification.uses_target_audio());
    assert!(EvalBaselineSystem::RuleBasedSonification.uses_source_data());
}

#[test]
fn rule_based_sonification_is_bounded_and_mono() {
    let spec = RuleBasedSonificationSpec::new(8, 8).unwrap();
    let source = Tensor::vector(vec![1.0, 2.0, -1.0, 0.0]);
    let pcm = spec.sonify(&source).unwrap();

    assert_eq!(pcm.rate().get(), 8);
    assert_eq!(pcm.channels(), 1);
    assert_eq!(pcm.frames(), 8);
    assert!(pcm.samples().iter().all(|sample| sample.is_finite()));
    assert!(
        pcm.samples()
            .iter()
            .all(|sample| sample.abs() <= 0.4 + f32::EPSILON)
    );
}

#[test]
fn rule_based_sonification_rejects_invalid_inputs() {
    assert!(matches!(
        RuleBasedSonificationSpec::new(0, 8),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        RuleBasedSonificationSpec::new(8, 0),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        RuleBasedSonificationSpec::new(8, MAX_RULE_BASED_SONIFICATION_FRAMES + 1),
        Err(Error::Validation(_))
    ));

    let spec = RuleBasedSonificationSpec::new(8, 8).unwrap();
    let empty = Tensor::new([0], Vec::<f32>::new()).unwrap();
    assert!(matches!(spec.sonify(&empty), Err(Error::Validation(_))));
    let non_finite = Tensor::vector(vec![1.0, f32::INFINITY]);
    assert!(matches!(
        spec.sonify(&non_finite),
        Err(Error::Validation(_))
    ));
}

#[test]
fn nearest_neighbor_retrieval_uses_closest_non_self_source() {
    let sources = vec![
        Tensor::vector([0.0, 0.0]),
        Tensor::vector([10.0, 0.0]),
        Tensor::vector([1.0, 0.0]),
    ];
    let plan = EvalBaselinePlan::new_with_source_tensors(
        3,
        vec![EvalBaselineSystem::NearestNeighborRetrieval],
        0,
        &sources,
    )
    .unwrap();

    assert_eq!(
        plan.target_index(EvalBaselineSystem::NearestNeighborRetrieval, 0)
            .unwrap(),
        2
    );
    assert_eq!(
        plan.target_index(EvalBaselineSystem::NearestNeighborRetrieval, 1)
            .unwrap(),
        2
    );
    assert_eq!(
        plan.target_index(EvalBaselineSystem::NearestNeighborRetrieval, 2)
            .unwrap(),
        0
    );
    assert!(EvalBaselineSystem::NearestNeighborRetrieval.uses_target_audio());
    assert!(EvalBaselineSystem::NearestNeighborRetrieval.uses_source_data());
}

#[test]
fn nearest_neighbor_retrieval_ties_by_manifest_order() {
    let sources = vec![
        Tensor::vector([0.0]),
        Tensor::vector([1.0]),
        Tensor::vector([-1.0]),
    ];
    let plan = EvalBaselinePlan::new_with_source_tensors(
        3,
        vec![EvalBaselineSystem::NearestNeighborRetrieval],
        0,
        &sources,
    )
    .unwrap();

    assert_eq!(
        plan.target_index(EvalBaselineSystem::NearestNeighborRetrieval, 0)
            .unwrap(),
        1
    );
}

#[test]
fn nearest_neighbor_retrieval_rejects_missing_or_too_few_sources() {
    assert!(matches!(
        EvalBaselinePlan::new(2, vec![EvalBaselineSystem::NearestNeighborRetrieval], 0),
        Err(Error::Validation(_))
    ));

    let one = [Tensor::vector([0.0])];
    assert!(matches!(
        EvalBaselinePlan::new_with_source_tensors(
            1,
            vec![EvalBaselineSystem::NearestNeighborRetrieval],
            0,
            &one,
        ),
        Err(Error::Validation(_))
    ));
}

#[test]
fn nearest_neighbor_retrieval_rejects_invalid_source_tensors() {
    let count_mismatch = [Tensor::vector([0.0])];
    assert!(matches!(
        EvalBaselinePlan::new_with_source_tensors(
            2,
            vec![EvalBaselineSystem::NearestNeighborRetrieval],
            0,
            &count_mismatch,
        ),
        Err(Error::Validation(_))
    ));

    let shape_mismatch = [Tensor::vector([0.0, 1.0]), Tensor::vector([2.0])];
    assert!(matches!(
        EvalBaselinePlan::new_with_source_tensors(
            2,
            vec![EvalBaselineSystem::NearestNeighborRetrieval],
            0,
            &shape_mismatch,
        ),
        Err(Error::Validation(_))
    ));

    let empty = [
        Tensor::new([0], Vec::<f32>::new()).unwrap(),
        Tensor::new([0], Vec::<f32>::new()).unwrap(),
    ];
    assert!(matches!(
        EvalBaselinePlan::new_with_source_tensors(
            2,
            vec![EvalBaselineSystem::NearestNeighborRetrieval],
            0,
            &empty,
        ),
        Err(Error::Validation(_))
    ));

    let non_finite = [Tensor::vector([0.0]), Tensor::vector([f32::NAN])];
    assert!(matches!(
        EvalBaselinePlan::new_with_source_tensors(
            2,
            vec![EvalBaselineSystem::NearestNeighborRetrieval],
            0,
            &non_finite,
        ),
        Err(Error::Validation(_))
    ));
}

#[test]
fn interpolated_control_does_not_oob_above_f32_exact_integer_range() {
    // Previously `((1 << 24) + 3) as f32` rounded up to `16_777_220.0`, making
    // `lo == controls.len()` and panicking on `controls[lo]`.
    let len = (1usize << 24) + 4;
    let mut controls = vec![0.25f32; len];
    controls[len - 1] = 0.75;
    assert_eq!(interpolated_control(&controls, 1, 2), 0.75);
}

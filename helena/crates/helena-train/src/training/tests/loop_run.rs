use super::*;

#[test]
fn loss_decreases_over_training() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut trainer = MlpTrainerConfig::new(2, 16, 2)
        .with_learning_rate(1e-2)
        .init(&device)
        .unwrap();

    let data = vec![batch(&[1.0, -1.0], &[0.5, -0.5, 0.25, 0.75], 2, 2)];

    let first = trainer.train_step(&data[0]).unwrap().loss();
    let metrics = Trainer::new(nz(200), nz(50))
        .run(&mut trainer, &data, "fit")
        .unwrap();
    let last = *metrics.loss_curve.last().map(|(_, l)| l).unwrap();

    assert!(first.is_finite() && last.is_finite());
    assert!(last < first, "loss did not decrease: {first} -> {last}");
}

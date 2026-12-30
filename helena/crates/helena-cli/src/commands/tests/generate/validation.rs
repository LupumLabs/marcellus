use super::*;

#[test]
fn generate_rejects_an_invalid_temperature() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    for bad in [-1.0, f32::INFINITY, f32::NAN, f32::MAX] {
        let args = GenerateArgs {
            temperature: Some(bad),
            ..generate_args(&config, checkpoint.clone(), dir.path().join("gen"))
        };
        let err = run(
            Cli {
                command: Command::Generate(args),
            },
            &mut Vec::new(),
        )
        .unwrap_err();
        assert!(
            matches!(err, helena::Error::Validation(_)),
            "temperature {bad} got {err:?}"
        );
    }
}

#[test]
fn generate_rejects_conditioning_width_mismatch() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");
    let checkpoint = train_mlp(dir.path(), &config);

    fs::write(dir.path().join("source/a.json"), b"[1.0, 2.0, 3.0]").unwrap();
    fs::write(dir.path().join("source/b.json"), b"[4.0, 5.0, 6.0]").unwrap();

    let err = run(
        Cli {
            command: Command::Generate(generate_args(&config, checkpoint, dir.path().join("gen"))),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Shape { .. }), "got {err:?}");
}

#[test]
fn generate_rejects_a_negative_guidance_scale() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);
    let args = GenerateArgs {
        guidance_scale: Some(-1.0),
        ..generate_args(&config, checkpoint, dir.path().join("gen"))
    };

    let err = run(
        Cli {
            command: Command::Generate(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn generate_rejects_a_guidance_schedule_for_the_mlp_baseline() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");
    let checkpoint = train_mlp(dir.path(), &config);
    let args = GenerateArgs {
        guidance_schedule: Some(helena::diffusion::GuidanceSchedule::Monotone),
        ..generate_args(&config, checkpoint, dir.path().join("gen"))
    };

    let err = run(
        Cli {
            command: Command::Generate(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

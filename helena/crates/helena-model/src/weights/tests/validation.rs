use super::*;

#[test]
fn declared_shape_rejects_a_transpose_before_a_row_weight_initializes() {
    let device = crate::cpu_device();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("col.helw");
    let column = || {
        LinearConfig::new(2, 3)
            .with_layout(burn::nn::LinearLayout::Col)
            .with_bias(false)
            .init(&device)
    };
    save_weights(&column(), &path).unwrap();

    // Both lazy weights declare [3, 2]. Only the column initializer transposes.
    let mut row = LinearConfig::new(3, 2).with_bias(false).init(&device);
    row.weight = Param::uninitialized(
        row.weight.id,
        |_, _| panic!("transposed row initialized"),
        device.clone(),
        false,
        [3, 2].into(),
    );
    assert!(
        matches!(load_declared_weights(row, &path), Err(Error::Checkpoint(e)) if e.contains("dims"))
    );
    let loaded = load_weights(column(), &path).unwrap();
    assert_eq!(encode(&loaded).unwrap(), std::fs::read(path).unwrap());
}

#[test]
fn lazy_weight_capacity_includes_exact_keyed_overhead() {
    let device = crate::cpu_device();
    let tiny = FrozenMarker::new([1.0, 2.0], &device);
    let header = encode(&tiny).unwrap().len() - size_of::<[f32; 2]>();
    let max_bytes = crate::MAX_WEIGHTS_BYTES.min(isize::MAX as u64);
    let limit = usize::try_from((max_bytes - header as u64) / 4).unwrap();
    let marker = |width: usize| FrozenMarker {
        value: Param::uninitialized(
            tiny.value.id,
            |_, _| panic!("capacity check initialized a lazy weight"),
            device.clone(),
            false,
            [width].into(),
        ),
    };
    validate_weight_capacity(&marker(limit)).unwrap();
    for width in [limit + 1, usize::MAX] {
        assert!(matches!(
            validate_weight_capacity(&marker(width)),
            Err(Error::Validation(message)) if message.contains("weight capacity")
        ));
    }
}

#[test]
fn writer_rejects_header_overflow_before_initialization() {
    // Seven rank-three records use 14 + 7 * 30 bytes of HELW v2 framing.
    let device = crate::cpu_device();
    let leaves = |elements: usize| {
        (0..7)
            .map(|i| {
                Param::<Tensor<3>>::uninitialized(
                    burn::module::ParamId::new(),
                    |_, _| panic!("writer initialized an oversized lazy weight"),
                    device.clone(),
                    false,
                    [1, 1, if i == 0 { elements - 6 } else { 1 }].into(),
                )
            })
            .collect::<Vec<_>>()
    };
    let limit = crate::MAX_WEIGHTS_BYTES.min(isize::MAX as u64) as usize;
    let fit = (limit - 224) / size_of::<f32>();
    super::super::visit::WeightCollector::for_module(&leaves(fit)).unwrap();

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.helw");
    std::fs::write(&path, b"previous").unwrap();
    for count in [fit + 1, limit / size_of::<f32>()] {
        let result = save_weights(&leaves(count), &path);
        assert!(matches!(result, Err(Error::Checkpoint(msg)) if msg.contains("weight capacity")));
        assert_eq!(std::fs::read(&path).unwrap(), b"previous");
    }
}

#[test]
fn writer_rejects_realized_shape_changes() {
    let marker = FrozenMarker {
        value: Param::uninitialized(
            burn::module::ParamId::new(),
            |device, _| Tensor::<1>::zeros([2], device),
            crate::cpu_device(),
            false,
            [1].into(),
        ),
    };
    assert!(matches!(encode(&marker), Err(Error::Checkpoint(msg)) if msg.contains("shape")));
}

#[test]
fn rejects_shape_mismatch_against_skeleton() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.hel");
    save_weights(&skeleton(3, 5, 2), &path).unwrap();

    for wrong in [skeleton(4, 5, 2), skeleton(3, 6, 2), skeleton(3, 5, 1)] {
        assert!(
            matches!(load_weights(wrong, &path), Err(Error::Checkpoint(_))),
            "expected a checkpoint error for a mismatched skeleton"
        );
    }
}

#[test]
fn missing_file_is_io_error() {
    let missing = Path::new("/nonexistent/helena/weights.hel");
    assert!(matches!(
        load_weights(skeleton(3, 5, 2), missing),
        Err(Error::Io(_))
    ));
}

#[test]
fn rejects_corrupt_files_without_panicking() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.hel");
    saved(&path);
    let good = std::fs::read(&path).unwrap();

    let reload = |bytes: &[u8]| -> Result<crate::mlp::Mlp> {
        std::fs::write(&path, bytes).unwrap();
        load_weights(skeleton(2, 4, 2), &path)
    };

    assert!(reload(&good).is_ok());

    let mut bad_magic = good.clone();
    bad_magic[0] ^= 0xFF;
    assert!(matches!(reload(&bad_magic), Err(Error::Checkpoint(_))));

    assert!(matches!(
        reload(&good[..good.len() - 4]),
        Err(Error::Checkpoint(_))
    ));

    let mut trailing = good.clone();
    trailing.extend_from_slice(&[0u8; 8]);
    assert!(matches!(reload(&trailing), Err(Error::Checkpoint(_))));

    let mut bad_dim = good.clone();
    bad_dim[WEIGHTS_MAGIC.len() + 1] ^= 0x01;
    assert!(matches!(reload(&bad_dim), Err(Error::Checkpoint(_))));
}

/// A blob with a spurious extra tensor the skeleton has no home for is refused:
/// the keyed format's *exact-coverage* check the positional format could not make.
#[test]
fn rejects_extra_tensor_with_no_matching_parameter() {
    use super::super::format::write_record;

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.hel");
    let model = skeleton(2, 4, 2); // 4 float params -> keys "0".."3"
    save_weights(&model, &path).unwrap();

    // Rebuild the blob with one more record than the skeleton has parameters.
    let good = std::fs::read(&path).unwrap();
    let mut records = super::super::format::parse(
        &good,
        super::super::format::WeightParseLimits::new(64, 8, 1 << 20),
    )
    .unwrap();
    let extra_key = records.len().to_string();
    let mut buf = WEIGHTS_MAGIC.to_vec();
    buf.extend_from_slice(&((records.len() + 1) as u64).to_le_bytes());
    for r in &records {
        write_record(&mut buf, &r.key, &r.dims, &r.values);
    }
    write_record(&mut buf, &extra_key, &[1], &[0.0]);
    std::fs::write(&path, &buf).unwrap();

    match load_weights(skeleton(2, 4, 2), &path) {
        Err(Error::Checkpoint(msg)) => assert!(
            msg.contains("no matching parameter"),
            "extra-tensor error should name the coverage failure: {msg}"
        ),
        other => panic!("expected an extra-tensor checkpoint error, got {other:?}"),
    }

    // And a blob *missing* a tensor the skeleton requires is refused too.
    records.pop();
    let mut short = WEIGHTS_MAGIC.to_vec();
    short.extend_from_slice(&(records.len() as u64).to_le_bytes());
    for r in &records {
        write_record(&mut short, &r.key, &r.dims, &r.values);
    }
    std::fs::write(&path, &short).unwrap();
    match load_weights(skeleton(2, 4, 2), &path) {
        Err(Error::Checkpoint(msg)) => assert!(
            msg.contains("missing tensor"),
            "missing-tensor error should name the absent key: {msg}"
        ),
        other => panic!("expected a missing-tensor checkpoint error, got {other:?}"),
    }
}

/// Two blobs whose keys are permuted (same set, different order) are rejected: the
/// installer matches by visit-order key, so a duplicate key is caught and a
/// wrong-key mapping surfaces as a missing/extra pair. Here a duplicate key is the
/// direct probe.
#[test]
fn rejects_duplicate_tensor_key() {
    use super::super::format::write_record;

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("dup.hel");
    // Two records both keyed "0": a malformed blob no encoder produces.
    let mut buf = WEIGHTS_MAGIC.to_vec();
    buf.extend_from_slice(&2u64.to_le_bytes());
    write_record(&mut buf, "0", &[1], &[0.0]);
    write_record(&mut buf, "0", &[1], &[0.0]);
    std::fs::write(&path, &buf).unwrap();

    assert!(matches!(
        load_weights(skeleton(2, 4, 2), &path),
        Err(Error::Checkpoint(_))
    ));
}

#[test]
fn parser_rejects_record_count_before_record_allocation() {
    use super::super::format::{WeightParseLimits, parse};

    let mut bytes = WEIGHTS_MAGIC.to_vec();
    bytes.extend_from_slice(&5u64.to_le_bytes());

    let error = parse(&bytes, WeightParseLimits::new(4, 3, 1_024)).unwrap_err();

    assert!(error.to_string().contains("tensor records"));
    assert!(error.to_string().contains("architecture limit"));

    // A truncated 14-byte blob declaring a huge count under a permissive record limit must
    // fail with truncation without pre-allocating the declared count.
    let mut huge = WEIGHTS_MAGIC.to_vec();
    huge.extend_from_slice(&(1u64 << 30).to_le_bytes());
    let trunc_err = parse(&huge, WeightParseLimits::new(usize::MAX, 3, 1_024)).unwrap_err();
    assert!(trunc_err.to_string().contains("truncated"), "{trunc_err}");
}

#[test]
fn parser_rejects_rank_and_cumulative_elements_before_payload_allocation() {
    use super::super::format::{WeightParseLimits, parse, write_record};

    let mut excessive_rank = WEIGHTS_MAGIC.to_vec();
    excessive_rank.extend_from_slice(&1u64.to_le_bytes());
    write_record(&mut excessive_rank, "0", &[1, 1], &[0.0]);
    assert!(
        parse(&excessive_rank, WeightParseLimits::new(1, 1, 1))
            .unwrap_err()
            .to_string()
            .contains("rank")
    );

    let mut excessive_elements = WEIGHTS_MAGIC.to_vec();
    excessive_elements.extend_from_slice(&1u64.to_le_bytes());
    write_record(&mut excessive_elements, "0", &[3], &[0.0; 3]);
    assert!(
        parse(&excessive_elements, WeightParseLimits::new(1, 1, 2))
            .unwrap_err()
            .to_string()
            .contains("tensor elements")
    );
}

#[test]
fn parser_rejects_non_finite_values_before_model_construction() {
    use super::super::format::{WeightParseLimits, parse, write_record};

    for value in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
        let mut bytes = WEIGHTS_MAGIC.to_vec();
        bytes.extend_from_slice(&1u64.to_le_bytes());
        write_record(&mut bytes, "latent", &[2], &[0.0, value]);

        let error = parse(&bytes, WeightParseLimits::new(1, 1, 2)).unwrap_err();
        let message = error.to_string();
        assert!(message.contains("tensor \"latent\""), "{message}");
        assert!(message.contains("value 1"), "{message}");
        assert!(message.contains("not finite"), "{message}");
    }
}

#[test]
fn save_rejects_non_finite_values_before_creating_a_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.hel");
    let model = FrozenMarker::new([0.0, f32::NAN], &crate::cpu_device());

    let error = save_weights(&model, &path).unwrap_err();

    let message = error.to_string();
    assert!(message.contains("tensor \"0\""), "{message}");
    assert!(message.contains("value 1"), "{message}");
    assert!(message.contains("not finite"), "{message}");
    assert!(!path.exists());
}

#[test]
fn checkpoint_rejects_non_f32_leaves_without_converting_values() {
    let model = FrozenMarker::new([1.0, 2.0], &crate::cpu_device());
    let bytes = encode(&model).unwrap();
    let other = FrozenMarker {
        value: model
            .value
            .map(|tensor| tensor.cast(burn::tensor::DType::F64)),
    };
    assert!(matches!(encode(&other), Err(Error::Checkpoint(msg)) if msg.contains("F32")));
    assert!(
        matches!(load_weights_from_bytes(other, &bytes), Err(Error::Checkpoint(msg)) if msg.contains("F32"))
    );
}

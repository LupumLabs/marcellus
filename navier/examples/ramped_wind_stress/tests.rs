use super::*;

#[test]
fn options_select_both_masks_and_vertical_order_independently() {
    let parse = |args: [&str; 2]| super::parse(args.map(OsString::from));
    let options = parse(["--mask-before", "5"]).unwrap().unwrap();
    assert_eq!(options.before_mask.retained(), [true, false, true]);
    assert_eq!(options.after_mask.retained(), [true, false, false]);
    assert_eq!(options.vertical, Vertical::Refine);
    let options = parse(["--mask-after", "2"]).unwrap().unwrap();
    assert_eq!(options.before_mask.retained(), [true; MODES]);
    assert_eq!(options.after_mask.retained(), [false, true, false]);
    assert_eq!(options.vertical, Vertical::Refine);
    let options = parse(["--vertical", "hold"]).unwrap().unwrap();
    assert_eq!(options.before_mask.retained(), [true; MODES]);
    assert_eq!(options.after_mask.retained(), [true, false, false]);
    assert_eq!(options.vertical, Vertical::Hold);
    let options = parse(["--vertical", "coarsen"]).unwrap().unwrap();
    assert_eq!(options.vertical, Vertical::Coarsen);
    assert!(!options.vertical_enstrophy);
    let options = super::parse([OsString::from("--vertical-enstrophy")])
        .unwrap()
        .unwrap();
    assert!(options.vertical_enstrophy);
    assert!(parse(["--mask-before", "8"]).is_err());
    assert!(parse(["--mask-after", "-1"]).is_err());
    assert!(parse(["--vertical", "coarse"]).is_err());
}

#[test]
fn enstrophy_output_exposes_the_signed_join_change_for_the_full_catalogue() {
    let options = Options {
        vertical_enstrophy: true,
        ..Options::default()
    };
    let zero = BigRational::from_integer(BigInt::ZERO);
    for vertical in [Vertical::Hold, Vertical::Refine, Vertical::Coarsen] {
        let options = Options {
            vertical,
            ..options
        };
        let report = run(options).unwrap();
        let z = report.enstrophy.as_ref().unwrap();
        for row in z.modes.iter().chain([&z.total]) {
            assert!(row.end_left > zero && row.start_right > zero);
            assert_eq!(row.change, &row.start_right - &row.end_left);
        }
        assert_eq!(z.total.change, z.modes.iter().map(|row| &row.change).sum());
        if vertical == Vertical::Coarsen {
            assert_eq!(
                report.orders,
                [VerticalOrder::new(4, 3).unwrap(), VerticalOrder::STARTING]
            );
            assert_ne!(z.total.change, zero);
            let unmasked = run(Options {
                after_mask: options.before_mask,
                ..options
            })
            .unwrap();
            assert_eq!(unmasked.enstrophy.as_ref().unwrap(), z);
        } else {
            assert_eq!(z.total.change, zero);
            assert!(z.modes.iter().all(|row| row.change == zero));
        }
    }

    let mut plain = Vec::new();
    run(Options::default()).unwrap().write(&mut plain).unwrap();
    let mut extended = Vec::new();
    run(options).unwrap().write(&mut extended).unwrap();
    assert!(extended.starts_with(&plain));
    let extra = std::str::from_utf8(&extended[plain.len()..]).unwrap();
    assert!(extra.contains("Full-area, depth-integrated vertical enstrophy"));
    assert!(extra.contains("\"(1,2)\","));
    assert!(extra.contains(",0.000000000000000\n"));
}

#[test]
fn mask_only_order_only_combined_and_unchanged_share_one_ramp() {
    let options = Options::default();
    let both = run(options).unwrap();
    let mask_only = run(Options {
        vertical: Vertical::Hold,
        ..options
    })
    .unwrap();
    let order_only = run(Options {
        after_mask: options.before_mask,
        ..options
    })
    .unwrap();
    let unchanged = run(Options {
        after_mask: options.before_mask,
        vertical: Vertical::Hold,
        ..options
    })
    .unwrap();

    for report in [&both, &mask_only, &order_only, &unchanged] {
        assert_eq!(report.cells, CELLS as u64);
        assert_eq!(report.end, CELLS as f64 * DURATION);
        assert_eq!(
            report.pressure.old_pa.to_bits(),
            both.pressure.old_pa.to_bits()
        );
        assert!(report.pressure.lower_q64 <= report.pressure.upper_q64);
        assert!(!report.pressure.load_words_changed);
    }
    assert_eq!(mask_only.orders, [VerticalOrder::STARTING; 2]);
    assert_eq!(unchanged.orders, mask_only.orders);
    assert_eq!(
        both.orders,
        [VerticalOrder::STARTING, VerticalOrder::new(4, 3).unwrap()]
    );
    assert_eq!(order_only.orders, both.orders);

    assert_eq!(both.cameras, mask_only.cameras);
    assert_eq!(order_only.cameras, unchanged.cameras);
    assert_eq!(both.cameras[0], order_only.cameras[0]);
    for camera in order_only.cameras.iter().flatten() {
        assert_eq!(camera.upper_q32, BigUint::ZERO);
        assert_eq!(camera.decision, CameraMeanNzOmissionDecision::Certified);
    }
    let [full, quarter] = &both.cameras[1];
    assert_eq!(full.density_q32, Q32_ONE as u128);
    assert_eq!(quarter.density_q32, 4 * full.density_q32);
    assert_ne!(full.upper_q32, BigUint::ZERO);
    assert_eq!(full.decision, CameraMeanNzOmissionDecision::Certified);
    assert_eq!(quarter.decision, CameraMeanNzOmissionDecision::Unresolved);
    let twice_full = &full.upper_q32 * 2_u8;
    assert!(quarter.upper_q32 <= twice_full);
    assert!(&quarter.upper_q32 + 1_u8 >= twice_full);

    assert_eq!(both.pressure, order_only.pressure);
    assert_eq!(mask_only.pressure, unchanged.pressure);
    assert_ne!(both.pressure.lower_q64, mask_only.pressure.lower_q64);
}

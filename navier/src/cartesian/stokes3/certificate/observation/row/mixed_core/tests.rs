use super::*;

#[test]
fn complete_fixture_maximum() {
    assert_eq!(BOX_POINTS, 7_657);
    assert_eq!(input_at(0), [-6, -9, -15]);
    assert_eq!(input_at(Z_COUNT), [-6, -8, -15]);
    assert_eq!(input_at(Y_COUNT * Z_COUNT), [-5, -9, -15]);
    assert_eq!(input_at(BOX_POINTS - 1), [6, 9, 15]);
    assert_eq!(
        fixture_maximum(),
        Ok(Maximum {
            count: 584,
            q40: 505_136_203_560,
        }),
    );
}

#[test]
fn rejects_outside_box_and_skips_other_inactive_inputs() {
    assert_eq!(mixed_core_q40([7, 0, 0]), Err(Refusal::OutsideBox));
    assert_eq!(mixed_core_q40([0, i32::MIN, 0]), Err(Refusal::OutsideBox));
    assert_eq!(mixed_core_q40([0, 0, i32::MAX]), Err(Refusal::OutsideBox));
    assert_eq!(mixed_core_q40([0, 0, 0]), Ok(None));
    assert_eq!(mixed_core_q40([1, 0, 0]), Ok(None)); // Outside the fixture lattice.
    assert_eq!(mixed_core_q40([6, 9, 15]), Ok(None)); // In the lattice but far.
}

#[test]
fn zero_output_skips_before_division_and_signs_both_contribute() {
    let first = CORE[0];
    let input = screen(first.mode).unwrap().unwrap();
    assert_eq!(term_ratio(input, first.reflected()), Ok(None));
    assert_eq!(term_q40(input, first.reflected()), Ok(0));
    assert!(term_ratio(input, first).unwrap().is_some());

    let input = screen(CORE[1].mode).unwrap().unwrap();
    let negative = term_q40(input, first.reflected()).unwrap();
    let positive = term_q40(input, first).unwrap();
    assert!(negative > 0 && positive > 0);
    assert_ne!(negative, positive);
    assert_eq!(pair_q40(input, first), Ok(negative + positive));
}

#[test]
fn positive_ceiling_preserves_exact_and_refuses_invalid_operands() {
    let ratio = |numerator, denominator| Ratio {
        numerator,
        denominator,
    };
    assert_eq!(ratio(0, 7).ceil(), Ok(0));
    assert_eq!(ratio(21, 7).ceil(), Ok(3));
    assert_eq!(ratio(22, 7).ceil(), Ok(4));
    assert_eq!(ratio(-1, 7).ceil(), Err(Refusal::Arithmetic));
    assert_eq!(ratio(1, 0).ceil(), Err(Refusal::Arithmetic));
    assert_eq!(ratio(1, -1).ceil(), Err(Refusal::Arithmetic));
    assert_eq!(ratio(i128::MAX, 2).ceil(), Err(Refusal::Arithmetic));
    assert_eq!(sinc_upper(0, 4, 15), Ok(ratio(1, 1)));
}

#[test]
fn archive_operand_width_and_ordered_costs() {
    let bits = |value: i128| 128 - value.leading_zeros();
    let mut max_bits = 0;
    let mut max_cost = 0;
    let mut count = 0;
    for index in 0..BOX_POINTS {
        let mode @ [x, y, z] = input_at(index);
        let total = mixed_core_q40(mode).unwrap();
        let Some(input) = screen(mode).unwrap() else {
            assert_eq!(total, None);
            continue;
        };
        count += 1;
        let mut prefix = 0;
        let mut row_bits = 0;
        for core in CORE {
            for signed in [core.reflected(), core] {
                let Some(ratio) = term_ratio(input, signed).unwrap() else {
                    continue;
                };
                let cost = ratio.ceil().unwrap();
                assert!(ratio.numerator <= cost * ratio.denominator);
                if cost > 0 {
                    assert!((cost - 1) * ratio.denominator < ratio.numerator);
                }
                prefix += cost;
                row_bits = row_bits
                    .max(bits(ratio.lifted_numerator().unwrap()))
                    .max(bits(ratio.denominator))
                    .max(bits(prefix));
            }
        }
        assert_eq!(total, Some(prefix));
        max_bits = max_bits.max(row_bits);
        max_cost = max_cost.max(prefix);
        println!("near\t{x}\t{y}\t{z}\t{prefix}\t{row_bits}");
    }
    assert_eq!(count, 584);
    assert_eq!(max_cost, 505_136_203_560);
    // Archive metric for final-division rounded numerator, denominator, or
    // running per-row sum. This is an observed width, not an all-operand bound.
    assert_eq!(max_bits, 121);
}

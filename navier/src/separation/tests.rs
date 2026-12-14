use super::*;
use proptest::prelude::*;

fn word(value: f64) -> Word {
    Word::from_bits(value.to_bits()).unwrap()
}

fn row(coefficient: f64, rhs: f64) -> Row {
    let terms = if coefficient == 0.0 {
        vec![]
    } else {
        vec![Term::new(0, word(coefficient))]
    };
    Row::new(terms, word(rhs)).unwrap()
}

fn combination(values: &[f64]) -> Combination {
    Combination::new(
        values
            .iter()
            .enumerate()
            .filter(|(_, value)| **value > 0.0)
            .map(|(row, value)| Weight::new(row as u16, word(*value)).unwrap())
            .collect(),
    )
    .unwrap()
}

fn interval(low: f64, high: f64, scale: f64, separating: &[f64]) -> (Problem, Witness) {
    (
        Problem::new(1, vec![row(1.0, high), row(-1.0, -low)]).unwrap(),
        Witness::new(
            vec![[combination(&[scale, 0.0]), combination(&[0.0, scale])]],
            combination(separating),
        )
        .unwrap(),
    )
}

#[test]
fn coordinate_bound_pays_for_the_actual_dual_residual() {
    let (problem, witness) = interval(4.0, 3.0, 0.5, &[0.0, 1.0]);
    let checked = verify(&problem, &witness, &mut Budget::new(1000).unwrap()).unwrap();
    assert!(std::ptr::eq(checked.problem(), &problem));
    assert_eq!(checked.norm_bound(), &arithmetic::integer(3));
    assert_eq!(checked.margin(), &arithmetic::integer(1));
    let (feasible, same_form) = interval(2.0, 3.0, 0.5, &[0.0, 1.0]);
    assert_eq!(
        verify(&feasible, &same_form, &mut Budget::new(1000).unwrap()).unwrap_err(),
        CheckError::NotSeparated
    );
}

#[test]
fn strict_separation_and_all_coordinate_directions_are_required() {
    let (problem, witness) = interval(3.0, 3.0, 1.0, &[1.0, 1.0]);
    assert_eq!(
        verify(&problem, &witness, &mut Budget::new(1000).unwrap()).unwrap_err(),
        CheckError::NotSeparated
    );
    let (problem, mut witness) = interval(4.0, 3.0, 1.0, &[1.0, 1.0]);
    witness.coordinates[0][1] = combination(&[]);
    assert_eq!(
        verify(&problem, &witness, &mut Budget::new(1000).unwrap()).unwrap_err(),
        CheckError::NormBound { column: 0 }
    );
    witness.coordinates.clear();
    let mut budget = Budget::new(1000).unwrap();
    assert_eq!(
        verify(&problem, &witness, &mut budget).unwrap_err(),
        CheckError::Coordinates
    );
    assert_eq!(budget.remaining(), 1000);
}

#[test]
fn canonical_input_and_cross_problem_row_references_are_checked() {
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            Word::from_bits(value.to_bits()).unwrap_err(),
            InputError::Nonfinite
        );
    }
    for value in [-1.0, 0.0, -0.0] {
        assert_eq!(
            Weight::new(0, word(value)).unwrap_err(),
            InputError::Weights
        );
    }
    assert_eq!(
        Row::new(vec![Term::new(0, word(0.0))], word(0.0)).unwrap_err(),
        InputError::Terms
    );
    assert_eq!(
        Row::new(
            vec![Term::new(1, word(1.0)), Term::new(1, word(2.0))],
            word(0.0)
        )
        .unwrap_err(),
        InputError::Terms
    );
    assert_eq!(
        Problem::new(
            1,
            vec![Row::new(vec![Term::new(1, word(1.0))], word(0.0)).unwrap()]
        )
        .unwrap_err(),
        InputError::Terms
    );
    for columns in [0, MAX_COLUMNS + 1] {
        assert_eq!(
            Problem::new(columns, vec![row(1.0, 0.0)]).unwrap_err(),
            InputError::Columns
        );
    }
    assert_eq!(Problem::new(1, vec![]).unwrap_err(), InputError::Rows);
    assert_eq!(
        Combination::new(vec![
            Weight::new(1, word(1.0)).unwrap(),
            Weight::new(0, word(1.0)).unwrap()
        ])
        .unwrap_err(),
        InputError::Weights
    );
    let (problem, mut witness) = interval(4.0, 3.0, 1.0, &[1.0, 1.0]);
    witness.separating = Combination::new(vec![Weight::new(2, word(1.0)).unwrap()]).unwrap();
    assert_eq!(
        verify(&problem, &witness, &mut Budget::new(1000).unwrap()).unwrap_err(),
        CheckError::Row
    );
}

#[test]
fn every_short_budget_refuses_and_retry_uses_unchanged_inputs() {
    let (problem, witness) = interval(4.0, 3.0, 0.5, &[1.0, 1.0]);
    let mut full = Budget::new(1000).unwrap();
    let expected = verify(&problem, &witness, &mut full).unwrap();
    let cost = 1000 - full.remaining();
    for allowance in 0..cost {
        let mut budget = Budget::new(allowance).unwrap();
        assert_eq!(
            verify(&problem, &witness, &mut budget).unwrap_err(),
            CheckError::Operations
        );
        assert_eq!(budget.remaining(), 0);
    }
    let mut exact = Budget::new(cost).unwrap();
    let repeated = verify(&problem, &witness, &mut exact).unwrap();
    assert_eq!(repeated.margin(), expected.margin());
    assert_eq!(exact.remaining(), 0);
    assert_eq!(
        Budget::new(MAX_OPERATIONS + 1).unwrap_err(),
        InputError::Work
    );
}

#[test]
fn extreme_finite_words_cannot_bypass_the_rational_capacity() {
    let smallest = f64::from_bits(1);
    assert_eq!(
        word(smallest).exact(),
        Rat::new(BigInt::from(1), BigInt::from(1) << 1074)
    );
    assert_eq!(word(-0.0).exact(), arithmetic::integer(0));
    let problem = Problem::new(1, vec![row(f64::MAX, 0.0), row(smallest, 0.0)]).unwrap();
    let witness = Witness::new(
        vec![[combination(&[f64::MAX, smallest]), combination(&[])]],
        combination(&[]),
    )
    .unwrap();
    assert_eq!(
        verify(&problem, &witness, &mut Budget::new(1000).unwrap()).unwrap_err(),
        CheckError::Arithmetic
    );
}

proptest! {
    #[test]
    fn cross_column_residuals_cannot_exclude_a_known_feasible_box(
        point in prop::array::uniform3(-30_i32..30),
        slack in prop::array::uniform6(0_u8..8),
        perturbation in prop::array::uniform6(0_u8..8),
        separating in prop::array::uniform6(0_u8..8),
    ) {
        let rows = (0..6).map(|i| {
            let sign = if i % 2 == 0 { 1 } else { -1 };
            Row::new(vec![Term::new((i / 2) as u16, word(f64::from(sign)))],
                word(f64::from(sign * point[i / 2]) + f64::from(slack[i]))).unwrap()
        }).collect();
        let problem = Problem::new(3, rows).unwrap();
        let cuts = (0..3).map(|column| std::array::from_fn(|direction| {
            let mut weights = perturbation.map(|v| f64::from(v) / 64.0);
            weights[column * 2 + direction] += 1.0;
            combination(&weights)
        })).collect();
        let witness = Witness::new(cuts, combination(&separating.map(f64::from))).unwrap();
        prop_assert_eq!(verify(&problem, &witness, &mut Budget::new(1000).unwrap()).unwrap_err(), CheckError::NotSeparated);
    }

    #[test]
    fn arbitrary_combinations_cannot_exclude_a_known_feasible_point(
        x in -30_i32..30,
        coefficients in prop::array::uniform3(-4_i32..5),
        slacks in prop::array::uniform3(0_i32..8),
        weights in prop::array::uniform9(0_u8..8),
    ) {
        let rows = coefficients.iter().zip(slacks).map(|(&a, slack)| row(f64::from(a), f64::from(a*x+slack))).collect();
        let problem = Problem::new(1, rows).unwrap();
        let cuts: Vec<_> = weights.as_chunks::<3>().0.iter()
            .map(|slice| combination(&slice.map(|v| f64::from(v) / 4.0)))
            .collect();
        let mut cuts = cuts.into_iter();
        let witness = Witness::new(vec![[cuts.next().unwrap(), cuts.next().unwrap()]], cuts.next().unwrap()).unwrap();
        prop_assert!(verify(&problem, &witness, &mut Budget::new(1000).unwrap()).is_err());
    }

    #[test]
    fn positive_rescaling_preserves_an_exact_separating_combination(high in 0_i32..100, gap in 1_i32..100, scale in 1_u8..8) {
        let scale = f64::from(scale)/4.0;
        let (problem, witness) = interval(f64::from(high+gap), f64::from(high), scale, &[scale, scale]);
        let mut budget = Budget::new(1000).unwrap();
        let verified = verify(&problem, &witness, &mut budget).unwrap();
        prop_assert_eq!(verified.margin(), &word(f64::from(gap)*scale).exact());
    }
}

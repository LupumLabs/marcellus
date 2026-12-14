use super::*;
use navier::reference::Register;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use proptest::prelude::*;

fn coordinate(word: u64) -> PiecewiseCoordinate {
    PiecewiseCoordinate::from_q32(word).unwrap()
}
fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}
fn natural<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, digit| (n << 64) + digit)
}
fn ratio(value: &PiecewiseRatio) -> Q {
    let n = natural(value.numerator());
    if n == BigInt::from(0) {
        assert!(!value.is_negative());
    }
    Q::new(
        if value.is_negative() { -n } else { n },
        natural(value.denominator().register()),
    )
}
fn decoded(word: u64) -> Q {
    let exponent = ((word >> 52) & 2047) as i32;
    assert!(exponent < 2047);
    let fraction = word & ((1 << 52) - 1);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), exponent - 1075)
    };
    let n = BigInt::from(mantissa) * if word >> 63 == 0 { 1 } else { -1 };
    if power < 0 {
        Q::new(n, BigInt::from(1) << (-power) as usize)
    } else {
        Q::from_integer(n << power as usize)
    }
}
fn field(mesh: PiecewiseMesh, degree: usize, nodes: &[f64], rows: &[[f64; 7]]) -> PiecewiseField {
    let nodes: Vec<_> = nodes.iter().map(|x| x.to_bits()).collect();
    let rows: Vec<_> = rows.iter().map(|row| row.map(f64::to_bits)).collect();
    PiecewiseField::from_words(mesh, degree, &nodes, &rows, &mut budget()).unwrap()
}
fn width(mesh: &PiecewiseMesh, e: usize) -> Q {
    Q::new(mesh.width_q32(e).unwrap().into(), PIECEWISE_Q32.into())
}
fn multiply(a: &[Q], b: &[Q]) -> Vec<Q> {
    let mut result = vec![q(0, 1); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            result[i + j] += x * y;
        }
    }
    result
}
// Oracle follows the chord-plus-bubble denotation with arbitrary-precision
// convolution, independently of native coefficient expansion/common charts.
fn coefficients(f: &PiecewiseField, e: usize) -> Vec<Q> {
    let left = decoded(f.nodal_words()[e]);
    let right = decoded(f.nodal_words()[e + 1]);
    let bubbles: Vec<_> = f.bubble_words()[e][..f.degree() - 1]
        .iter()
        .map(|w| decoded(*w))
        .collect();
    let mut result = multiply(&[q(0, 1), q(1, 1), q(-1, 1)], &bubbles);
    result[0] += &left;
    result[1] += right - left;
    result
}
fn integral(c: &[Q], power: usize) -> Q {
    c.iter()
        .enumerate()
        .map(|(i, x)| x / Q::from_integer((i + power + 1).into()))
        .sum()
}
fn primitive_coefficients(f: &PiecewiseField, e: usize) -> Vec<Q> {
    let prefix: Q = (0..e)
        .map(|k| width(f.mesh(), k) * integral(&coefficients(f, k), 0))
        .sum();
    let c = coefficients(f, e);
    let mut result = vec![prefix];
    result.extend(
        c.iter()
            .enumerate()
            .map(|(i, x)| width(f.mesh(), e) * x / Q::from_integer((i + 1).into())),
    );
    result
}
fn evaluate(c: &[Q], s: u64, derivative: usize, h: &Q) -> Q {
    let mut c = c.to_vec();
    for _ in 0..derivative {
        c = c
            .iter()
            .enumerate()
            .skip(1)
            .map(|(i, x)| x * Q::from_integer(i.into()))
            .collect();
    }
    let s = Q::new(s.into(), PIECEWISE_Q32.into());
    let value = c.iter().rev().fold(q(0, 1), |n, x| n * &s + x);
    value / h.pow(derivative as i32)
}

#[test]
fn literal_meshes_and_admission_enforce_bounded_original_word_contract() {
    for (mesh, count) in [
        (PiecewiseMesh::unit(), 1),
        (PiecewiseMesh::t9(), 9),
        (PiecewiseMesh::t11(), 11),
        (PiecewiseMesh::full13(), 13),
        (PiecewiseMesh::full15(), 15),
    ] {
        assert_eq!(mesh.elements(), count);
        assert_eq!(mesh.nodes_q32().first(), Some(&0));
        assert_eq!(mesh.nodes_q32().last(), Some(&PIECEWISE_Q32));
        assert!(mesh.nodes_q32().windows(2).all(|x| x[0] < x[1]));
    }
    for nodes in [vec![], vec![0], vec![0; 17]] {
        assert_eq!(PiecewiseMesh::new(&nodes), Err(PiecewiseRefusal::MeshSize));
    }
    for nodes in [
        vec![1, PIECEWISE_Q32],
        vec![0, 0, PIECEWISE_Q32],
        vec![0, PIECEWISE_Q32 - 1],
        vec![0, PIECEWISE_Q32 + 1],
    ] {
        assert!(matches!(
            PiecewiseMesh::new(&nodes),
            Err(PiecewiseRefusal::Node { .. })
        ));
    }
    assert_eq!(
        PiecewiseCoordinate::from_q32(PIECEWISE_Q32 + 1),
        Err(PiecewiseRefusal::Coordinate)
    );
    let mesh = PiecewiseMesh::unit();
    let mut work = Budget::new(PIECEWISE_ADMISSION_WORK);
    assert!(matches!(
        PiecewiseField::from_words(mesh, 1, &[0, 0], &[[0; 7]], &mut work),
        Err(PiecewiseRefusal::Degree)
    ));
    assert!(matches!(
        PiecewiseField::from_words(mesh, 9, &[0, 0], &[[0; 7]], &mut work),
        Err(PiecewiseRefusal::Degree)
    ));
    assert!(matches!(
        PiecewiseField::from_words(mesh, 2, &[0], &[[0; 7]], &mut work),
        Err(PiecewiseRefusal::Size)
    ));
    assert_eq!(work.remaining(), PIECEWISE_ADMISSION_WORK);
    for word in [
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        f64::NAN.to_bits(),
    ] {
        assert!(matches!(
            PiecewiseField::from_words(mesh, 2, &[0, word], &[[0; 7]], &mut budget()),
            Err(PiecewiseRefusal::Nonfinite {
                element: None,
                index: 1
            })
        ));
    }
    let mut row = [0; 7];
    row[1] = 1;
    assert!(matches!(
        PiecewiseField::from_words(mesh, 2, &[0, 0], &[row], &mut budget()),
        Err(PiecewiseRefusal::Inactive {
            element: 0,
            index: 1
        })
    ));
    row[1] = (-0.0_f64).to_bits();
    let stored =
        PiecewiseField::from_words(mesh, 2, &[(-0.0_f64).to_bits(), 0], &[row], &mut budget())
            .unwrap();
    assert_eq!(stored.bubble_words()[0][1], (-0.0_f64).to_bits());
    assert_eq!(stored.nodal_words()[0], (-0.0_f64).to_bits());
    assert!(stored.bottom_is_zero());
    assert_eq!(ratio(&stored.integral(&mut budget()).unwrap()), q(0, 1));
}

#[test]
fn hand_moments_bubbles_and_primitive_cross_terms_are_exact() {
    let mesh = PiecewiseMesh::unit();
    let constant = field(mesh, 2, &[3.0, 3.0], &[[0.0; 7]]);
    assert!(!constant.bottom_is_zero());
    assert_eq!(ratio(&constant.integral(&mut budget()).unwrap()), q(3, 1));
    assert_eq!(
        ratio(&constant.primitive().integral(&mut budget()).unwrap()),
        q(3, 2)
    );
    assert_eq!(
        ratio(
            &constant
                .primitive()
                .product_integral(&constant.primitive(), &mut budget())
                .unwrap()
        ),
        q(3, 1)
    );
    for j in 0..7 {
        let mut row = [0.0; 7];
        row[j] = 1.0;
        let bubble = field(mesh, j + 2, &[0.0, 0.0], &[row]);
        assert_eq!(
            ratio(&bubble.integral(&mut budget()).unwrap()),
            q(1, ((j + 2) * (j + 3)) as i64)
        );
    }
    let mut a = [0.0; 7];
    a[0] = 2.0;
    a[1] = -3.0;
    let mut b = [0.0; 7];
    b[0] = -1.0;
    b[1] = 0.5;
    b[2] = 4.0;
    let left = field(mesh, 3, &[1.0, -2.0], &[a]);
    let right = field(mesh, 4, &[0.5, 3.0], &[b]);
    assert_eq!(
        ratio(&left.product_integral(&right, &mut budget()).unwrap()),
        integral(
            &multiply(&coefficients(&left, 0), &coefficients(&right, 0)),
            0
        )
    );
    assert_eq!(
        ratio(
            &left
                .primitive()
                .product_integral(&right.primitive(), &mut budget())
                .unwrap()
        ),
        integral(
            &multiply(
                &primitive_coefficients(&left, 0),
                &primitive_coefficients(&right, 0)
            ),
            0
        )
    );
}

#[test]
fn widths_and_cumulative_primitive_preserve_global_polynomials_and_conformity() {
    for mesh in [
        PiecewiseMesh::unit(),
        PiecewiseMesh::t9(),
        PiecewiseMesh::full15(),
        PiecewiseMesh::new(&[0, 1, PIECEWISE_Q32]).unwrap(),
    ] {
        let nodes: Vec<_> = mesh
            .nodes_q32()
            .iter()
            .map(|x| *x as f64 / PIECEWISE_Q32 as f64)
            .collect();
        let rows = vec![[0.0; 7]; mesh.elements()];
        let f = field(mesh, 2, &nodes, &rows); // f(r)=r on every partition.
        assert!(f.bottom_is_zero());
        assert_eq!(ratio(&f.integral(&mut budget()).unwrap()), q(1, 2));
        assert_eq!(
            ratio(&f.product_integral(&f, &mut budget()).unwrap()),
            q(1, 3)
        );
        assert_eq!(
            ratio(&f.primitive().integral(&mut budget()).unwrap()),
            q(1, 6)
        );
        assert_eq!(
            ratio(
                &f.primitive()
                    .product_integral(&f.primitive(), &mut budget())
                    .unwrap()
            ),
            q(1, 20)
        );
        for e in 0..mesh.elements() {
            for s in [0, 1, PIECEWISE_Q32 / 2, PIECEWISE_Q32] {
                // Widen before multiplying: the unit endpoint product is2^64.
                let global = Q::new(
                    (BigInt::from(mesh.nodes_q32()[e]) << 32_usize)
                        + BigInt::from(mesh.width_q32(e).unwrap()) * s,
                    BigInt::from(1) << 64_usize,
                );
                assert_eq!(
                    ratio(&f.value(e, coordinate(s), &mut budget()).unwrap()),
                    global
                );
                assert_eq!(
                    ratio(&f.derivative(e, coordinate(s), 1, &mut budget()).unwrap()),
                    q(1, 1)
                );
                assert_eq!(
                    ratio(
                        &f.primitive()
                            .value(e, coordinate(s), &mut budget())
                            .unwrap()
                    ),
                    &global * &global / q(2, 1)
                );
                assert_eq!(
                    ratio(
                        &f.primitive()
                            .derivative(e, coordinate(s), 1, &mut budget())
                            .unwrap()
                    ),
                    global
                );
            }
            if e + 1 < mesh.elements() {
                for d in 0..=1 {
                    assert_eq!(
                        ratio(
                            &f.primitive()
                                .derivative(e, coordinate(PIECEWISE_Q32), d, &mut budget())
                                .unwrap()
                        ),
                        ratio(
                            &f.primitive()
                                .derivative(e + 1, coordinate(0), d, &mut budget())
                                .unwrap()
                        )
                    );
                }
            }
        }
    }
    // The field is C0, but its derivative is intentionally one-sided.
    let mesh = PiecewiseMesh::new(&[0, PIECEWISE_Q32 / 2, PIECEWISE_Q32]).unwrap();
    let f = field(mesh, 2, &[0.0, 1.0, 1.0], &[[0.0; 7]; 2]);
    assert_eq!(
        ratio(
            &f.derivative(0, coordinate(PIECEWISE_Q32), 1, &mut budget())
                .unwrap()
        ),
        q(2, 1)
    );
    assert_eq!(
        ratio(&f.derivative(1, coordinate(0), 1, &mut budget()).unwrap()),
        q(0, 1)
    );
}

#[test]
fn all_finite_word_extremes_and_minimum_width_stay_exact() {
    let mesh = PiecewiseMesh::new(&[0, 1, PIECEWISE_Q32]).unwrap();
    let nodes = [f64::MAX.to_bits(), (-f64::MAX).to_bits(), 1];
    let rows = [[f64::MAX.to_bits(); 7], [(-f64::MAX).to_bits(); 7]];
    let f = PiecewiseField::from_words(mesh, 8, &nodes, &rows, &mut budget()).unwrap();
    for e in 0..2 {
        let c = coefficients(&f, e);
        let primitive = primitive_coefficients(&f, e);
        for (s, d) in [(0, 0), (PIECEWISE_Q32, 0), (1, 8)] {
            assert_eq!(
                ratio(&f.derivative(e, coordinate(s), d, &mut budget()).unwrap()),
                evaluate(&c, s, d, &width(&mesh, e))
            );
            assert_eq!(
                ratio(
                    &f.primitive()
                        .derivative(e, coordinate(s), d + 1, &mut budget())
                        .unwrap()
                ),
                evaluate(&primitive, s, d + 1, &width(&mesh, e))
            );
        }
    }
    let expected: Q = (0..2)
        .map(|e| {
            width(&mesh, e)
                * integral(
                    &multiply(
                        &primitive_coefficients(&f, e),
                        &primitive_coefficients(&f, e),
                    ),
                    0,
                )
        })
        .sum();
    assert_eq!(
        ratio(
            &f.primitive()
                .product_integral(&f.primitive(), &mut budget())
                .unwrap()
        ),
        expected
    );
    let tiny =
        PiecewiseField::from_words(PiecewiseMesh::unit(), 2, &[1, 1], &[[0; 7]], &mut budget())
            .unwrap();
    assert_eq!(ratio(&tiny.integral(&mut budget()).unwrap()), decoded(1));
}

#[test]
fn one_element_agrees_with_represented_old_rational_basis() {
    for (index, nodes, bubble) in [(0, [0.0, 2.0], 0.0), (1, [0.0, 1.0], -3.0)] {
        let mut row = [0.0; 7];
        row[0] = bubble;
        let f = field(PiecewiseMesh::unit(), 2, &nodes, &[row]);
        let old: Vec<_> = (0..=3)
            .map(|power| {
                let c = poloidal_coefficient(index, power).unwrap();
                q(c.numerator, c.denominator.into())
            })
            .collect();
        for s in [0, 1, PIECEWISE_Q32 / 4, PIECEWISE_Q32] {
            for d in 0..=3 {
                assert_eq!(
                    ratio(
                        &f.primitive()
                            .derivative(0, coordinate(s), d, &mut budget())
                            .unwrap()
                    ),
                    evaluate(&old, s, d, &q(1, 1))
                );
            }
        }
    }
}

#[test]
fn maximum_size_primitive_product_uses_one_fixed_query_allowance() {
    let mesh = PiecewiseMesh::full15();
    let nodes = std::array::from_fn::<_, 16, _>(|i| (i + 1) as f64 / 32.0);
    let rows =
        std::array::from_fn::<_, 15, _>(|e| std::array::from_fn(|j| (e + j + 1) as f64 / 16.0));
    let f = field(mesh, 8, &nodes, &rows);
    let expected: Q = (0..15)
        .map(|e| {
            let c = primitive_coefficients(&f, e);
            width(&mesh, e) * integral(&multiply(&c, &c), 0)
        })
        .sum();
    let mut work = Budget::new(PIECEWISE_QUERY_WORK);
    let value = f
        .primitive()
        .product_integral(&f.primitive(), &mut work)
        .unwrap();
    assert_eq!(ratio(&value), expected);
    assert_eq!(work.remaining(), 0);
    assert_eq!(f.degree(), 8);
    assert_eq!(f.primitive().degree(), 9);
}

#[test]
fn refusal_debits_and_cancellation_never_mutate_inputs() {
    let mesh = PiecewiseMesh::unit();
    let nodes = [0, 1.0_f64.to_bits()];
    let rows = [[0; 7]];
    let mut short = Budget::new(PIECEWISE_ADMISSION_WORK - 1);
    assert!(matches!(
        PiecewiseField::from_words(mesh, 2, &nodes, &rows, &mut short),
        Err(PiecewiseRefusal::Budget)
    ));
    assert_eq!(short.remaining(), PIECEWISE_ADMISSION_WORK - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(PIECEWISE_ADMISSION_WORK, cancellation.clone());
    assert!(matches!(
        PiecewiseField::from_words(mesh, 2, &nodes, &rows, &mut cancelled),
        Err(PiecewiseRefusal::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
    let f = PiecewiseField::from_words(mesh, 2, &nodes, &rows, &mut budget()).unwrap();
    let mut malformed = rows;
    malformed[0][0] = f64::INFINITY.to_bits();
    let mut work = Budget::new(PIECEWISE_ADMISSION_WORK);
    assert!(matches!(
        PiecewiseField::from_words(mesh, 2, &nodes, &malformed, &mut work),
        Err(PiecewiseRefusal::Nonfinite {
            element: Some(0),
            index: 0
        })
    ));
    assert_eq!(work.remaining(), 0);
    let mut work = Budget::new(PIECEWISE_QUERY_WORK);
    assert!(matches!(
        f.value(1, coordinate(0), &mut work),
        Err(PiecewiseRefusal::Element)
    ));
    assert!(matches!(
        f.derivative(0, coordinate(0), 10, &mut work),
        Err(PiecewiseRefusal::Derivative)
    ));
    assert!(matches!(
        f.element_moment(0, 10, &mut work),
        Err(PiecewiseRefusal::Moment)
    ));
    let other = field(PiecewiseMesh::t9(), 2, &[0.0; 10], &[[0.0; 7]; 9]);
    assert!(matches!(
        f.product_integral(&other, &mut work),
        Err(PiecewiseRefusal::MeshMismatch)
    ));
    assert_eq!(work.remaining(), PIECEWISE_QUERY_WORK);
    let mut short = Budget::new(PIECEWISE_QUERY_WORK - 1);
    assert!(matches!(
        f.primitive().product_integral(&f.primitive(), &mut short),
        Err(PiecewiseRefusal::Budget)
    ));
    assert_eq!(short.remaining(), PIECEWISE_QUERY_WORK - 1);
    let mut cancelled = Budget::with_cancellation(PIECEWISE_QUERY_WORK, cancellation);
    assert!(matches!(
        f.primitive().integral(&mut cancelled),
        Err(PiecewiseRefusal::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
    assert_eq!(f.nodal_words(), nodes);
    assert_eq!(f.bubble_words(), rows);
    assert_eq!(ratio(&f.integral(&mut budget()).unwrap()), q(1, 2));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn exact_queries_match_independent_rational_polynomials(
        p in 2usize..=8, degree2 in 2usize..=8, cut in 1u32..u32::MAX,
        s in any::<u32>(), d in 0usize..=9, power in 0usize..=9,
        seeds in prop::collection::vec(-16i16..=16, 32),
    ) {
        let mesh = PiecewiseMesh::new(&[0, cut.into(), PIECEWISE_Q32]).unwrap();
        let make = |degree: usize, offset: usize| {
            let nodes = std::array::from_fn::<_,3,_>(|i| f64::from(seeds[offset + i]) / 8.0);
            let rows = std::array::from_fn::<_,2,_>(|e| std::array::from_fn(|j| if j < degree - 1 { f64::from(seeds[offset + 3 + e * 7 + j]) / 8.0 } else { 0.0 }));
            field(mesh, degree, &nodes, &rows)
        };
        let f = make(p, 0); let g = make(degree2, 7);
        let mut expected_product = q(0, 1); let mut expected_primitive_product = q(0, 1);
        for e in 0..2 {
            let c = coefficients(&f, e); let w = primitive_coefficients(&f, e);
            prop_assert_eq!(ratio(&f.derivative(e, coordinate(s.into()), d, &mut budget()).unwrap()), evaluate(&c, s.into(), d, &width(&mesh, e)));
            prop_assert_eq!(ratio(&f.primitive().derivative(e, coordinate(s.into()), d, &mut budget()).unwrap()), evaluate(&w, s.into(), d, &width(&mesh, e)));
            prop_assert_eq!(ratio(&f.element_moment(e, power, &mut budget()).unwrap()), width(&mesh, e) * integral(&c, power));
            prop_assert_eq!(ratio(&f.primitive().element_moment(e, power, &mut budget()).unwrap()), width(&mesh, e) * integral(&w, power));
            expected_product += width(&mesh, e) * integral(&multiply(&c, &coefficients(&g, e)), 0);
            expected_primitive_product += width(&mesh, e) * integral(&multiply(&w, &primitive_coefficients(&g, e)), 0);
        }
        prop_assert_eq!(ratio(&f.product_integral(&g, &mut budget()).unwrap()), expected_product);
        prop_assert_eq!(ratio(&f.primitive().product_integral(&g.primitive(), &mut budget()).unwrap()), expected_primitive_product);
    }

    #[test]
    fn finite_binary64_word_patterns_keep_their_exact_meaning(
        words in prop::array::uniform3(any::<u64>().prop_filter("finite word", |w| (w >> 52) & 2047 != 2047)),
        cut in 1u32..u32::MAX, s in any::<u32>(),
    ) {
        let mesh = PiecewiseMesh::new(&[0, cut.into(), PIECEWISE_Q32]).unwrap();
        let mut rows = [[0; 7]; 2]; rows[0][0] = words[2]; rows[1][0] = words[0];
        let f = PiecewiseField::from_words(mesh, 2, &words, &rows, &mut budget()).unwrap();
        for e in 0..2 {
            let c = coefficients(&f, e);
            prop_assert_eq!(ratio(&f.value(e, coordinate(s.into()), &mut budget()).unwrap()), evaluate(&c, s.into(), 0, &width(&mesh, e)));
            prop_assert_eq!(ratio(&f.derivative(e, coordinate(s.into()), 2, &mut budget()).unwrap()), evaluate(&c, s.into(), 2, &width(&mesh, e)));
            prop_assert_eq!(ratio(&f.primitive().element_moment(e, 3, &mut budget()).unwrap()), width(&mesh, e) * integral(&primitive_coefficients(&f, e), 3));
        }
    }
}

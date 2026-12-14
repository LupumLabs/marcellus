use super::*;
use crate::barrier::{Budget, MAX_OPERATIONS};
use num_bigint::BigInt;
use proptest::prelude::*;

fn budget() -> Budget {
    Budget::new(MAX_OPERATIONS, 0).unwrap()
}

fn ratio(numerator: i64, denominator: i64) -> Rat {
    Rat::new(numerator.into(), denominator.into())
}

fn interval(a: i64, b: i64, denominator: i64) -> Bounds {
    Bounds {
        lo: ratio(a.min(b), denominator),
        hi: ratio(a.max(b), denominator),
    }
}

// Retain the monomial expansion as an independent coefficient oracle.
fn expanded(p: &Poly, time: &Bounds, space: &Bounds, a: &mut Arithmetic<'_>) -> Poly {
    let t = Poly::constant(time.lo.clone())
        .add(
            &Poly::time()
                .scale(&a.sub(&time.hi, &time.lo).unwrap(), a)
                .unwrap(),
            a,
        )
        .unwrap();
    let y = Poly::constant(space.lo.clone())
        .add(
            &Poly::space()
                .scale(&a.sub(&space.hi, &space.lo).unwrap(), a)
                .unwrap(),
            a,
        )
        .unwrap();
    let n = p.0.keys().map(|p| p.0).max().unwrap_or(0);
    let m = p.0.keys().map(|p| p.1).max().unwrap_or(0);
    let time_powers = powers(&t, n, a).unwrap();
    let space_powers = powers(&y, m, a).unwrap();
    let mut result = Poly::zero();
    for (&(i, j), value) in &p.0 {
        let term = time_powers[i]
            .mul(&space_powers[j], a)
            .unwrap()
            .scale(value, a)
            .unwrap();
        result = result.add(&term, a).unwrap();
    }
    result
}

fn value(p: &Poly, time: &Rat, space: &Rat) -> Rat {
    p.0.iter()
        .map(|(&(i, j), coefficient)| coefficient * time.pow(i as i32) * space.pow(j as i32))
        .sum()
}

fn pascal(degree: usize) -> Vec<Vec<i64>> {
    let mut rows = vec![vec![1]];
    for n in 1..=degree {
        let mut row = vec![1; n + 1];
        for (i, value) in row.iter_mut().enumerate().take(n).skip(1) {
            *value = rows[n - 1][i - 1] + rows[n - 1][i];
        }
        rows.push(row);
    }
    rows
}

// Direct tensor formula, independent of the production recurrence and binomials.
fn direct_bernstein(p: &Poly) -> Vec<Vec<Rat>> {
    let n = p.0.keys().map(|p| p.0).max().unwrap_or(0);
    let m = p.0.keys().map(|p| p.1).max().unwrap_or(0);
    direct_bernstein_at(p, (n, m))
}

fn direct_bernstein_at(p: &Poly, (n, m): (usize, usize)) -> Vec<Vec<Rat>> {
    let binomial = pascal(n.max(m));
    (0..=n)
        .map(|k| {
            (0..=m)
                .map(|l| {
                    p.0.iter()
                        .filter(|((i, j), _)| *i <= k && *j <= l)
                        .map(|(&(i, j), c)| {
                            c * ratio(binomial[k][i], binomial[n][i])
                                * ratio(binomial[l][j], binomial[m][j])
                        })
                        .sum()
                })
                .collect()
        })
        .collect()
}

fn direct_coefficient_range(p: &Poly, q: &Poly, coefficients: &Bounds) -> Bounds {
    let mut values = Vec::new();
    for factor in [&coefficients.lo, &coefficients.hi] {
        let mut endpoint = p.0.clone();
        for (index, value) in &q.0 {
            *endpoint.entry(*index).or_insert_with(|| integer(0)) -= factor * value;
        }
        endpoint.retain(|_, value| value != &integer(0));
        values.extend(direct_bernstein(&Poly(endpoint)).into_iter().flatten());
    }
    Bounds {
        lo: values.iter().min().unwrap().clone(),
        hi: values.into_iter().max().unwrap(),
    }
}

#[test]
fn midpoint_children_match_every_monomial_in_the_maximum_basis() {
    let halves = [interval(0, 1, 2), interval(1, 2, 2)];
    let degrees = (MAX_TIME, MAX_SPACE);
    for i in 0..=MAX_TIME {
        for j in 0..=MAX_SPACE {
            let p = Poly(BTreeMap::from([((i, j), integer(1))]));
            for axis in [Axis::Time, Axis::Space] {
                let mut credit = budget();
                let mut a = Arithmetic(&mut credit);
                let children = p
                    .bernstein_at_degrees(degrees, &mut a)
                    .unwrap()
                    .bisect(axis, &mut a)
                    .unwrap();
                for (child, half) in children.into_iter().zip(&halves) {
                    let local = match axis {
                        Axis::Time => expanded(&p, half, &unit(), &mut a),
                        Axis::Space => expanded(&p, &unit(), half, &mut a),
                    };
                    assert_eq!(child.degrees, degrees);
                    assert_eq!(child.coefficients, direct_bernstein_at(&local, degrees));
                }
            }
        }
    }
}

#[test]
fn midpoint_children_refuse_every_insufficient_operation_allowance() {
    let p = Poly(BTreeMap::from([
        ((0, 2), ratio(3, 7)),
        ((2, 1), ratio(-4, 9)),
    ]));
    for axis in [Axis::Time, Axis::Space] {
        let grid = || {
            p.bernstein_coefficients(&mut Arithmetic(&mut budget()))
                .unwrap()
        };
        let mut credit = budget();
        let expected = grid().bisect(axis, &mut Arithmetic(&mut credit)).unwrap();
        let cost = MAX_OPERATIONS - credit.remaining_operations();
        assert!(cost > 0);
        for available in 0..cost {
            let mut credit = Budget::new(available, 0).unwrap();
            assert_eq!(
                grid().bisect(axis, &mut Arithmetic(&mut credit)),
                Err(CheckError::Operations)
            );
            assert_eq!(credit.remaining_operations(), 0);
        }
        let mut credit = Budget::new(cost, 0).unwrap();
        assert_eq!(
            grid().bisect(axis, &mut Arithmetic(&mut credit)),
            Ok(expected)
        );
        assert_eq!(credit.remaining_operations(), 0);
    }
}

#[test]
fn midpoint_arithmetic_checks_intermediate_capacity_and_copies_equal_controls() {
    let maximum = Rat::from_integer((BigInt::from(1) << 4096) - 1);
    let p = Poly(BTreeMap::from([
        ((0, 0), maximum.clone()),
        ((1, 0), integer(-2)),
    ]));
    let grid = p
        .bernstein_coefficients(&mut Arithmetic(&mut budget()))
        .unwrap();
    // Both controls and their midpoint fit; the intermediate sum does not.
    assert_eq!(
        grid.bisect(Axis::Time, &mut Arithmetic(&mut budget())),
        Err(CheckError::Arithmetic)
    );
    for axis in [Axis::Time, Axis::Space] {
        let grid = Poly::constant(maximum.clone())
            .bernstein_at_degrees((MAX_TIME, MAX_SPACE), &mut Arithmetic(&mut budget()))
            .unwrap();
        let mut credit = Budget::new(0, 0).unwrap();
        let children = grid.bisect(axis, &mut Arithmetic(&mut credit)).unwrap();
        for child in children {
            assert!(child.coefficients.iter().flatten().all(|v| v == &maximum));
        }
    }
    for values in [vec![], vec![integer(0); MAX_TIME + 2]] {
        let mut credit = budget();
        assert_eq!(
            bisect_controls(values, &mut Arithmetic(&mut credit)),
            Err(CheckError::Arithmetic)
        );
        assert_eq!(credit.remaining_operations(), MAX_OPERATIONS);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn recursive_midpoints_preserve_signed_rational_coefficients(
        terms in prop::collection::vec((0usize..=MAX_TIME, 0usize..=MAX_SPACE, -5i64..=5, 1i64..=9), 0..12),
        path in prop::collection::vec((any::<bool>(), any::<bool>()), 1..=6),
        ta in -3i64..=3, tb in -3i64..=3, ya in -3i64..=3, yb in -3i64..=3,
    ) {
        let p = Poly(terms.into_iter().filter(|(_,_,n,_)| *n != 0)
            .map(|(i,j,n,d)| ((i,j), ratio(n,d))).collect());
        let mut time = interval(ta,tb,5);
        let mut space = interval(ya,yb,7);
        let mut grid = p.restrict(&time,&space,&mut Arithmetic(&mut budget())).unwrap()
            .bernstein_coefficients(&mut Arithmetic(&mut budget())).unwrap();
        let degrees = grid.degrees;
        for (along_time, right) in path {
            let axis = if along_time { Axis::Time } else { Axis::Space };
            let [left_child,right_child] = grid.bisect(axis,&mut Arithmetic(&mut budget())).unwrap();
            grid = if right { right_child } else { left_child };
            let bounds = if along_time { &mut time } else { &mut space };
            let midpoint = (&bounds.lo + &bounds.hi) / integer(2);
            if right { bounds.lo = midpoint; } else { bounds.hi = midpoint; }
            let local = expanded(&p,&time,&space,&mut Arithmetic(&mut budget()));
            prop_assert_eq!(grid.degrees,degrees);
            prop_assert_eq!(&grid.coefficients,&direct_bernstein_at(&local,degrees));
        }
    }
}

#[test]
fn coefficient_endpoints_preserve_cancellation_degrees_and_zero_slots() {
    let q = Poly(BTreeMap::from([
        ((0, 0), integer(1)),
        ((2, 0), integer(1)),
        ((0, 2), integer(1)),
    ]));
    let p = Poly(BTreeMap::from([
        ((0, 0), integer(1)),
        ((1, 0), integer(-1)),
        ((2, 0), integer(1)),
        ((0, 2), integer(1)),
    ]));
    let s = Poly(BTreeMap::from([
        ((0, 0), integer(1)),
        ((1, 0), integer(-1)),
    ]));
    for (p, q, coefficients) in [
        (p.clone(), q.clone(), interval(1, 2, 1)),
        (p.clone(), q.clone(), interval(0, 1, 1)),
        (p.clone(), q.clone(), interval(1, 1, 1)),
        (q.clone(), q.clone(), interval(1, 1, 1)),
        (p, s, interval(-2, 3, 7)),
        (Poly::zero(), q.clone(), interval(-1, 0, 1)),
        (q, Poly::zero(), interval(-1, 2, 3)),
    ] {
        let expected = direct_coefficient_range(&p, &q, &coefficients);
        let actual = p
            .coefficient_range(&q, &coefficients, &mut Arithmetic(&mut budget()))
            .unwrap();
        assert_eq!((actual.lo, actual.hi), (expected.lo, expected.hi));
    }
    // Elevating 1-2t+2t² to degree three would raise its lower bound from 0 to 1/3.
    for (p, q, coefficients) in [
        (
            Poly(BTreeMap::from([
                ((1, 0), integer(-2)),
                ((2, 0), integer(2)),
                ((3, 0), integer(-1)),
            ])),
            Poly(BTreeMap::from([
                ((0, 0), integer(-1)),
                ((3, 0), integer(-1)),
            ])),
            interval(1, 2, 1),
        ),
        (
            Poly(BTreeMap::from([
                ((0, 0), integer(2)),
                ((1, 0), integer(-2)),
                ((2, 0), integer(2)),
                ((3, 0), integer(1)),
            ])),
            Poly(BTreeMap::from([((0, 0), integer(1)), ((3, 0), integer(1))])),
            interval(0, 1, 1),
        ),
    ] {
        for transpose in [false, true] {
            let orient = |p: &Poly| {
                Poly(
                    p.0.iter()
                        .map(|(&(i, j), c)| (if transpose { (j, i) } else { (i, j) }, c.clone()))
                        .collect(),
                )
            };
            let actual = orient(&p)
                .coefficient_range(&orient(&q), &coefficients, &mut Arithmetic(&mut budget()))
                .unwrap();
            assert_eq!((actual.lo, actual.hi), (integer(0), integer(3)));
        }
    }
}

#[test]
fn padded_bernstein_grids_preserve_the_declared_basis() {
    let p = Poly(BTreeMap::from([
        ((0, 0), ratio(-2, 3)),
        ((3, 1), ratio(4, 7)),
    ]));
    for degrees in [(3, 1), (8, 3), (MAX_TIME, MAX_SPACE)] {
        let grid = p
            .bernstein_at_degrees(degrees, &mut Arithmetic(&mut budget()))
            .unwrap();
        assert_eq!(grid.degrees, degrees);
        assert_eq!(grid.coefficients, direct_bernstein_at(&p, degrees));
    }
    for degrees in [(2, 1), (3, 0), (MAX_TIME + 1, 1), (3, MAX_SPACE + 1)] {
        let mut credit = budget();
        assert_eq!(
            p.bernstein_at_degrees(degrees, &mut Arithmetic(&mut credit)),
            Err(CheckError::Arithmetic)
        );
        assert_eq!(credit.remaining_operations(), MAX_OPERATIONS);
    }
    let left = p
        .bernstein_at_degrees((3, 1), &mut Arithmetic(&mut budget()))
        .unwrap();
    let right = p
        .bernstein_at_degrees((8, 3), &mut Arithmetic(&mut budget()))
        .unwrap();
    let mut credit = budget();
    assert!(matches!(
        left.coefficient_range(&right, &interval(0, 1, 1), &mut Arithmetic(&mut credit)),
        Err(CheckError::Arithmetic)
    ));
    assert_eq!(credit.remaining_operations(), MAX_OPERATIONS);
    assert!(matches!(
        left.difference_hull(right, &integer(1), &mut Arithmetic(&mut credit)),
        Err(CheckError::Arithmetic)
    ));
    assert_eq!(credit.remaining_operations(), MAX_OPERATIONS);
}

#[test]
fn shared_endpoint_hulls_refuse_exhaustion_without_mutating_inputs() {
    let q = Poly(BTreeMap::from([
        ((0, 0), ratio(3, 7)),
        ((1, 1), ratio(-4, 9)),
    ]));
    let p = q
        .add(
            &Poly::time().pow(3, &mut Arithmetic(&mut budget())).unwrap(),
            &mut Arithmetic(&mut budget()),
        )
        .unwrap();
    let before = (p.clone(), q.clone());
    let coefficients = interval(1, 3, 5);
    let mut credit = budget();
    let expected = p
        .coefficient_range(&q, &coefficients, &mut Arithmetic(&mut credit))
        .unwrap();
    let cost = MAX_OPERATIONS - credit.remaining_operations();
    assert!(cost > 0);
    for available in 0..cost {
        let mut credit = Budget::new(available, 0).unwrap();
        assert!(matches!(
            p.coefficient_range(&q, &coefficients, &mut Arithmetic(&mut credit)),
            Err(CheckError::Operations)
        ));
        assert_eq!(credit.remaining_operations(), 0);
        assert_eq!((&p, &q), (&before.0, &before.1));
    }
    let mut credit = Budget::new(cost, 0).unwrap();
    let actual = p
        .coefficient_range(&q, &coefficients, &mut Arithmetic(&mut credit))
        .unwrap();
    assert_eq!((actual.lo, actual.hi), (expected.lo, expected.hi));
    assert_eq!(credit.remaining_operations(), 0);
}

#[test]
fn endpoint_corrections_obey_intermediate_capacity() {
    let large = Rat::from_integer(BigInt::from(1) << 4095);
    let p = Poly::constant(integer(0));
    let q = Poly::constant(large);
    let coefficients = interval(-1, 1, 1);
    let expected = direct_coefficient_range(&p, &q, &coefficients);
    assert!(expected.lo.numer().bits() <= 4096 && expected.hi.numer().bits() <= 4096);
    let mut credit = budget();
    // The endpoint values fit, but their shared difference does not.
    assert!(matches!(
        p.coefficient_range(&q, &coefficients, &mut Arithmetic(&mut credit)),
        Err(CheckError::Arithmetic)
    ));
    assert!(credit.remaining_operations() < MAX_OPERATIONS);
}

#[test]
fn bernstein_transform_preserves_order_signs_and_zero_slots() {
    for (power, expected) in [
        (vec![integer(-2)], vec![integer(-2)]),
        (
            vec![integer(1), integer(2), integer(3)],
            vec![integer(1), integer(2), integer(6)],
        ),
        (
            vec![ratio(3, 7), ratio(-6, 7), ratio(3, 7)],
            vec![ratio(3, 7), integer(0), integer(0)],
        ),
    ] {
        assert_eq!(
            power_to_bernstein(power, &mut Arithmetic(&mut budget())),
            Ok(expected)
        );
    }
    for p in [
        Poly::zero(),
        Poly(BTreeMap::from([((MAX_TIME, MAX_SPACE), integer(1))])),
        Poly(BTreeMap::from([
            ((0, 0), integer(-1)),
            ((0, 2), ratio(1, 3)),
            ((3, 0), ratio(2, 7)),
            ((1, 1), ratio(-3, 5)),
        ])),
    ] {
        let expected = direct_bernstein(&p);
        assert_eq!(
            p.bernstein_coefficients(&mut Arithmetic(&mut budget()))
                .map(|grid| grid.coefficients),
            Ok(expected.clone())
        );
        let range = p
            .range(&unit(), &unit(), &mut Arithmetic(&mut budget()))
            .unwrap();
        assert_eq!(&range.lo, expected.iter().flatten().min().unwrap());
        assert_eq!(&range.hi, expected.iter().flatten().max().unwrap());
    }
}

#[test]
fn bernstein_conversion_refuses_every_insufficient_allowance() {
    let p = Poly(BTreeMap::from([
        ((0, 2), ratio(3, 7)),
        ((2, 1), ratio(-4, 9)),
    ]));
    let before = p.clone();
    let mut credit = budget();
    let expected = p
        .range(&unit(), &unit(), &mut Arithmetic(&mut credit))
        .unwrap();
    let cost = MAX_OPERATIONS - credit.remaining_operations();
    assert!(cost > 0);
    for available in 0..cost {
        let mut credit = Budget::new(available, 0).unwrap();
        assert!(matches!(
            p.range(&unit(), &unit(), &mut Arithmetic(&mut credit)),
            Err(CheckError::Operations)
        ));
        assert_eq!(credit.remaining_operations(), 0);
        assert_eq!(p, before);
    }
    let mut credit = Budget::new(cost, 0).unwrap();
    let actual = p
        .range(&unit(), &unit(), &mut Arithmetic(&mut credit))
        .unwrap();
    assert_eq!((actual.lo, actual.hi), (expected.lo, expected.hi));
    assert_eq!(credit.remaining_operations(), 0);
}

#[test]
fn bernstein_conversion_checks_normalized_and_accumulated_capacity() {
    let large = Rat::from_integer(BigInt::from(1) << 4095);
    for p in [
        Poly::constant(&large * integer(2)),
        Poly(BTreeMap::from([
            ((0, 0), large.clone()),
            ((1, 0), large.clone()),
        ])),
        Poly(BTreeMap::from([
            ((1, 0), large.recip()),
            ((3, 0), integer(1)),
        ])),
    ] {
        let before = p.clone();
        let mut credit = budget();
        assert!(matches!(
            p.range(&unit(), &unit(), &mut Arithmetic(&mut credit)),
            Err(CheckError::Arithmetic)
        ));
        assert_eq!(p, before);
        assert!(credit.remaining_operations() < MAX_OPERATIONS);
    }
}

#[test]
fn bernstein_dimensions_are_bounded_before_conversion() {
    for coefficients in [vec![], vec![integer(0); MAX_TIME.max(MAX_SPACE) + 2]] {
        let mut credit = budget();
        assert_eq!(
            power_to_bernstein(coefficients, &mut Arithmetic(&mut credit)),
            Err(CheckError::Arithmetic)
        );
        assert_eq!(credit.remaining_operations(), MAX_OPERATIONS);
    }
    for index in [(MAX_TIME + 1, 0), (0, MAX_SPACE + 1)] {
        let mut credit = budget();
        assert_eq!(
            Poly(BTreeMap::from([(index, integer(1))]))
                .bernstein_coefficients(&mut Arithmetic(&mut credit)),
            Err(CheckError::Arithmetic)
        );
        assert_eq!(credit.remaining_operations(), MAX_OPERATIONS);
    }
    let dense = Poly(
        (0..=MAX_TIME)
            .flat_map(|i| {
                (0..=MAX_SPACE).map(move |j| ((i, j), ratio(i as i64 - 3 * j as i64 + 1, 7)))
            })
            .filter(|(_, c)| c != &integer(0))
            .collect(),
    );
    assert_eq!(
        dense
            .bernstein_coefficients(&mut Arithmetic(&mut budget()))
            .map(|grid| grid.coefficients),
        Ok(direct_bernstein(&dense))
    );
}

#[test]
fn unit_point_and_cancelling_restrictions_remain_canonical() {
    let p = Poly(BTreeMap::from([
        ((0, 0), integer(-1)),
        ((0, 1), integer(1)),
        ((1, 0), integer(1)),
        ((1, 1), integer(-1)),
    ]));
    let mut empty = Budget::new(0, 0).unwrap();
    assert_eq!(
        p.restrict(&unit(), &unit(), &mut Arithmetic(&mut empty)),
        Ok(p.clone())
    );
    for (time, space) in [
        (interval(1, 1, 1), unit()),
        (unit(), interval(1, 1, 1)),
        (interval(1, 1, 1), interval(1, 1, 1)),
    ] {
        let mut credit = budget();
        assert_eq!(
            p.restrict(&time, &space, &mut Arithmetic(&mut credit)),
            Ok(Poly::zero())
        );
    }
    let mut credit = budget();
    assert_eq!(
        Poly::zero().restrict(
            &interval(-2, 3, 7),
            &interval(-1, 2, 9),
            &mut Arithmetic(&mut credit)
        ),
        Ok(Poly::zero())
    );
}

#[test]
fn separable_restriction_reduces_work_at_maximum_degrees() {
    let p = Poly(
        (0..=MAX_TIME)
            .flat_map(|i| (0..=MAX_SPACE).map(move |j| ((i, j), integer(1))))
            .collect(),
    );
    let time = interval(1, 6, 7);
    let space = interval(1, 8, 9);
    let mut old_credit = budget();
    let expected = expanded(&p, &time, &space, &mut Arithmetic(&mut old_credit));
    let mut new_credit = budget();
    let actual = p
        .restrict(&time, &space, &mut Arithmetic(&mut new_credit))
        .unwrap();
    assert_eq!(actual, expected);
    let old_cost = MAX_OPERATIONS - old_credit.remaining_operations();
    let new_cost = MAX_OPERATIONS - new_credit.remaining_operations();
    assert!(
        new_cost < old_cost,
        "restriction cost: {new_cost} >= {old_cost}"
    );
}

#[test]
fn point_restriction_does_not_expand_terms_that_vanish() {
    let p = Poly(
        (0..=MAX_TIME)
            .flat_map(|i| (0..=MAX_SPACE).map(move |j| ((i, j), integer(1))))
            .collect(),
    );
    for (time, space) in [
        (interval(1, 6, 7), interval(0, 0, 1)),
        (interval(0, 0, 1), interval(1, 8, 9)),
    ] {
        let mut old_credit = budget();
        let expected = expanded(&p, &time, &space, &mut Arithmetic(&mut old_credit));
        let mut new_credit = budget();
        let actual = p
            .restrict(&time, &space, &mut Arithmetic(&mut new_credit))
            .unwrap();
        assert_eq!(actual, expected);
        assert!(new_credit.remaining_operations() >= old_credit.remaining_operations());
    }
}

#[test]
fn every_insufficient_allowance_refuses_without_mutating_the_polynomial() {
    let p = Poly(BTreeMap::from([
        ((0, 2), ratio(3, 7)),
        ((2, 1), ratio(-4, 9)),
    ]));
    let before = p.clone();
    let time = interval(1, 3, 4);
    let space = interval(1, 2, 3);
    let mut credit = budget();
    let expected = p
        .restrict(&time, &space, &mut Arithmetic(&mut credit))
        .unwrap();
    let cost = MAX_OPERATIONS - credit.remaining_operations();
    assert!(cost > 0);
    for available in 0..cost {
        let mut credit = Budget::new(available, 0).unwrap();
        assert_eq!(
            p.restrict(&time, &space, &mut Arithmetic(&mut credit)),
            Err(CheckError::Operations)
        );
        assert_eq!(credit.remaining_operations(), 0);
        assert_eq!(p, before);
    }
    let mut credit = Budget::new(cost, 0).unwrap();
    assert_eq!(
        p.restrict(&time, &space, &mut Arithmetic(&mut credit)),
        Ok(expected)
    );
    assert_eq!(credit.remaining_operations(), 0);
}

#[test]
fn intermediate_coefficients_still_obey_the_arithmetic_capacity() {
    let large = Rat::from_integer(BigInt::from(1) << 4095);
    let p = Poly(BTreeMap::from([((0, 0), large.clone()), ((1, 0), large)]));
    let before = p.clone();
    let mut credit = budget();
    assert_eq!(
        p.restrict(&interval(1, 1, 1), &unit(), &mut Arithmetic(&mut credit)),
        Err(CheckError::Arithmetic)
    );
    assert_eq!(p, before);
    assert!(credit.remaining_operations() < MAX_OPERATIONS);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn shared_endpoint_hulls_match_independent_direct_formula(
        f in prop::collection::vec((-5i64..=5, 1i64..=9), (MAX_TIME+1)*(MAX_SPACE+1)),
        g in prop::collection::vec((-5i64..=5, 1i64..=9), (MAX_TIME+1)*(MAX_SPACE+1)),
        n in 0..=MAX_TIME, m in 0..=MAX_SPACE,
        qn in 0..=MAX_TIME, qm in 0..=MAX_SPACE,
        lo in -5i64..=5, hi in -5i64..=5,
    ) {
        let poly = |coefficients: Vec<(i64,i64)>, n, m| Poly(coefficients.into_iter().enumerate().filter_map(|(index,(num,den))| {
            let (i,j) = (index/(MAX_SPACE+1),index%(MAX_SPACE+1));
            (i <= n && j <= m && num != 0).then(|| ((i,j),ratio(num,den)))
        }).collect());
        let p = poly(f,n,m);
        let q = poly(g,qn,qm);
        let coefficients = interval(lo,hi,7);
        let before = (p.clone(),q.clone());
        let expected = direct_coefficient_range(&p,&q,&coefficients);
        let actual = p.coefficient_range(&q,&coefficients,&mut Arithmetic(&mut budget())).unwrap();
        prop_assert_eq!((actual.lo,actual.hi),(expected.lo,expected.hi));
        prop_assert_eq!((p,q),before);
    }

    #[test]
    fn coefficients_ranges_and_point_values_match_independent_composition(
        coefficients in prop::collection::vec((-5i64..=5, 1i64..=9), (MAX_TIME+1)*(MAX_SPACE+1)),
        n in 0..=MAX_TIME, m in 0..=MAX_SPACE,
        ta in -3i64..=9, tb in -3i64..=9,
        ya in -3i64..=9, yb in -3i64..=9,
        t in 0i64..=20, y in 0i64..=20,
    ) {
        let terms = coefficients.into_iter().enumerate().filter_map(|(index,(numerator,denominator))| {
            let (i,j) = (index/(MAX_SPACE+1),index%(MAX_SPACE+1));
            (i <= n && j <= m && numerator != 0).then(|| ((i,j),ratio(numerator,denominator)))
        }).collect();
        let p = Poly(terms);
        let before = p.clone();
        let time = interval(ta,tb,7);
        let space = interval(ya,yb,9);
        let mut credit = budget();
        let expected = expanded(&p,&time,&space,&mut Arithmetic(&mut credit));
        let mut credit = budget();
        let actual = p.restrict(&time,&space,&mut Arithmetic(&mut credit)).unwrap();
        prop_assert_eq!(&actual,&expected);
        prop_assert_eq!(&p,&before);
        let expected_grid = direct_bernstein(&expected);
        let mut credit = budget();
        let actual_grid = actual.bernstein_coefficients(&mut Arithmetic(&mut credit)).unwrap().coefficients;
        prop_assert_eq!(&actual_grid,&expected_grid);
        let mut credit = budget();
        let actual_range = p.range(&time,&space,&mut Arithmetic(&mut credit)).unwrap();
        prop_assert_eq!((&actual_range.lo,&actual_range.hi),
            (expected_grid.iter().flatten().min().unwrap(),expected_grid.iter().flatten().max().unwrap()));
        let local_t = ratio(t,20);
        let local_y = ratio(y,20);
        let physical_t = &time.lo + (&time.hi - &time.lo) * &local_t;
        let physical_y = &space.lo + (&space.hi - &space.lo) * &local_y;
        let physical_value = value(&p,&physical_t,&physical_y);
        prop_assert_eq!(value(&actual,&local_t,&local_y),physical_value.clone());
        prop_assert!(actual_range.lo <= physical_value && physical_value <= actual_range.hi);
    }
}

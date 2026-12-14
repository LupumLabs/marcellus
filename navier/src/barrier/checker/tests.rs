use super::*;
use crate::barrier::{Graph, MAX_BOXES, MAX_OPERATIONS, Scalar};
use proptest::prelude::*;

fn centred_square(axis: Axis) -> Poly {
    let mut budget = Budget::new(MAX_OPERATIONS, 0).unwrap();
    let mut a = Arithmetic(&mut budget);
    let variable = match axis {
        Axis::Time => Poly::time(),
        Axis::Space => Poly::space(),
    };
    variable
        .sub(&Poly::constant(Rat::new(1.into(), 2.into())), &mut a)
        .unwrap()
        .pow(2, &mut a)
        .unwrap()
}

#[test]
fn a_positive_polynomial_can_exhaust_enclosure_without_a_violation() {
    let location = Location {
        role: Role::UpperDeficit,
        slab: 0,
        patch: 0,
    };
    for sign in [Sign::Nonnegative, Sign::Nonpositive] {
        let mut setup = Budget::new(MAX_OPERATIONS, 0).unwrap();
        let mut a = Arithmetic(&mut setup);
        let square = Poly::time()
            .sub(&Poly::constant(Rat::new(1.into(), 3.into())), &mut a)
            .unwrap()
            .pow(2, &mut a)
            .unwrap();
        let p = square
            .add(
                &Poly::constant(Rat::new(1.into(), (1u64 << 40).into())),
                &mut a,
            )
            .unwrap();
        let p = if matches!(sign, Sign::Nonpositive) {
            p.scale(&integer(-1), &mut a).unwrap()
        } else {
            p
        };
        let mut work = Budget::new(MAX_OPERATIONS, MAX_BOXES).unwrap();
        assert_eq!(
            verify(
                Residual::Polynomial(&p),
                sign,
                unit(),
                location,
                Stage::Bulk,
                &mut Arithmetic(&mut work)
            ),
            Err(location.unresolved(Stage::Bulk))
        );
        assert!(work.remaining_operations() > 0);
        assert!(work.remaining_boxes() > 0);
    }
}

#[test]
fn a_final_point_can_disprove_a_sign_missed_by_uniform_samples() {
    let location = Location {
        role: Role::UpperDeficit,
        slab: 0,
        patch: 0,
    };
    let centre = Rat::new(17.into(), 32.into());
    let loss = Rat::new(1.into(), 4096.into());
    for sample in 0..=16 {
        let distance = Rat::new(sample.into(), 16.into()) - &centre;
        assert!(distance.pow(2) - &loss > integer(0));
    }
    for sign in [Sign::Nonnegative, Sign::Nonpositive] {
        let mut setup = Budget::new(MAX_OPERATIONS, 0).unwrap();
        let mut a = Arithmetic(&mut setup);
        let p = Poly::time()
            .sub(&Poly::constant(centre.clone()), &mut a)
            .unwrap()
            .pow(2, &mut a)
            .unwrap()
            .sub(&Poly::constant(loss.clone()), &mut a)
            .unwrap();
        let p = if matches!(sign, Sign::Nonpositive) {
            p.scale(&integer(-1), &mut a).unwrap()
        } else {
            p
        };
        let mut work = Budget::new(MAX_OPERATIONS, MAX_BOXES).unwrap();
        assert_eq!(
            verify(
                Residual::Polynomial(&p),
                sign,
                unit(),
                location,
                Stage::Bulk,
                &mut Arithmetic(&mut work)
            ),
            Err(location.violated(Stage::Bulk))
        );
    }
}

#[test]
fn one_axis_inequalities_do_not_spend_boxes_on_a_constant_axis() {
    let location = Location {
        role: Role::UpperDeficit,
        slab: 0,
        patch: 0,
    };
    for axis in [Axis::Time, Axis::Space] {
        let p = centred_square(axis);
        for (boxes, expected) in [(2, Err(CheckError::Boxes)), (3, Ok(()))] {
            let mut budget = Budget::new(MAX_OPERATIONS, boxes).unwrap();
            assert_eq!(
                verify(
                    Residual::Polynomial(&p),
                    Sign::Nonnegative,
                    unit(),
                    location,
                    Stage::Bulk,
                    &mut Arithmetic(&mut budget)
                ),
                expected
            );
            assert_eq!(budget.remaining_boxes(), 0);
        }
    }
}

#[test]
fn spatial_refinement_precedes_time_for_a_coupled_nonnegative_graph() {
    let location = Location {
        role: Role::UpperDeficit,
        slab: 0,
        patch: 0,
    };
    let mut setup = Budget::new(MAX_OPERATIONS, 0).unwrap();
    let mut a = Arithmetic(&mut setup);
    let p = centred_square(Axis::Space)
        .add(
            &Poly::time()
                .scale(&Rat::new(1.into(), 100.into()), &mut a)
                .unwrap(),
            &mut a,
        )
        .unwrap();
    let mut budget = Budget::new(MAX_OPERATIONS, 3).unwrap();
    assert_eq!(
        verify(
            Residual::Polynomial(&p),
            Sign::Nonnegative,
            unit(),
            location,
            Stage::Bulk,
            &mut Arithmetic(&mut budget)
        ),
        Ok(())
    );
    assert_eq!(budget.remaining_boxes(), 0);
}

#[test]
fn coupled_inequalities_keep_refining_both_axes() {
    let location = Location {
        role: Role::UpperDeficit,
        slab: 0,
        patch: 0,
    };
    let mut setup = Budget::new(MAX_OPERATIONS, 0).unwrap();
    let p = centred_square(Axis::Time)
        .add(&centred_square(Axis::Space), &mut Arithmetic(&mut setup))
        .unwrap();
    for (boxes, expected) in [(6, Err(CheckError::Boxes)), (7, Ok(()))] {
        let mut budget = Budget::new(MAX_OPERATIONS, boxes).unwrap();
        assert_eq!(
            verify(
                Residual::Polynomial(&p),
                Sign::Nonnegative,
                unit(),
                location,
                Stage::Bulk,
                &mut Arithmetic(&mut budget)
            ),
            expected
        );
        assert_eq!(budget.remaining_boxes(), 0);
    }
}

#[test]
fn bulk_axis_selection_keeps_every_component_dependency() {
    let minimum = integer(1);
    let maximum = integer(2);
    for axis in [Axis::Time, Axis::Space] {
        let variable = match axis {
            Axis::Time => Poly::time(),
            Axis::Space => Poly::space(),
        };
        for component in 0..3 {
            let mut budget = Budget::new(MAX_OPERATIONS, 0).unwrap();
            let mut a = Arithmetic(&mut budget);
            let mut f = Poly::constant(integer(2));
            let mut g = Poly::constant(integer(1));
            let mut x = Poly::constant(Rat::new(1.into(), 3.into()));
            match component {
                0 => f = variable.clone(),
                1 => g = variable.clone(),
                2 => {
                    x = Poly::constant(integer(1))
                        .add(&variable, &mut a)
                        .unwrap()
                        .pow(3, &mut a)
                        .unwrap()
                        .scale(&Rat::new(1.into(), 3.into()), &mut a)
                        .unwrap()
                }
                _ => unreachable!(),
            }
            let residual = Residual::Bulk {
                transport: &f,
                curvature: &g,
                x: &x,
                minimum_radius: &minimum,
                outer_radius: &maximum,
            };
            let cached = RestrictedResidual::new(residual, &unit(), &unit(), &mut a)
                .unwrap()
                .into_cached(&mut a)
                .unwrap();
            let cell = Cell {
                time: unit(),
                space: unit(),
                depth: 0,
                residual: cached,
            };
            for child in cell.bisect(&mut a).unwrap() {
                let (active, constant) = match axis {
                    Axis::Time => (child.time, child.space),
                    Axis::Space => (child.space, child.time),
                };
                assert_eq!(active.hi - active.lo, Rat::new(1.into(), 2.into()));
                assert_eq!((constant.lo, constant.hi), (integer(0), integer(1)));
            }
        }
    }
}

fn assert_cached_tree(residual: &Residual<'_>, cell: Cell<'_>, levels: u8) {
    let mut budget = Budget::new(MAX_OPERATIONS, 0).unwrap();
    let mut a = Arithmetic(&mut budget);
    let expected = residual.range(&cell.time, &cell.space, &mut a).unwrap();
    let actual = cell
        .residual
        .range(&cell.time, &cell.space, &mut a)
        .unwrap();
    assert_eq!((actual.lo, actual.hi), (expected.lo, expected.hi));
    if levels != 0 {
        for child in cell.bisect(&mut a).unwrap() {
            assert_cached_tree(residual, child, levels - 1);
        }
    }
}

#[test]
fn cached_bulk_children_recompute_their_diffusion_interval() {
    let mut budget = Budget::new(MAX_OPERATIONS, 0).unwrap();
    let mut a = Arithmetic(&mut budget);
    let radius = Poly::constant(integer(1))
        .add(
            &Poly::time()
                .add(&Poly::space(), &mut a)
                .unwrap()
                .scale(&Rat::new(1.into(), 2.into()), &mut a)
                .unwrap(),
            &mut a,
        )
        .unwrap();
    let x = radius
        .pow(3, &mut a)
        .unwrap()
        .scale(&Rat::new(1.into(), 3.into()), &mut a)
        .unwrap();
    let f = Poly::constant(integer(3))
        .add(&Poly::time().pow(2, &mut a).unwrap(), &mut a)
        .unwrap()
        .add(&Poly::time().mul(&Poly::space(), &mut a).unwrap(), &mut a)
        .unwrap();
    let g = Poly::constant(integer(1))
        .add(&Poly::time(), &mut a)
        .unwrap()
        .add(&Poly::space(), &mut a)
        .unwrap();
    let minimum = integer(1);
    let maximum = integer(2);
    let residual = || Residual::Bulk {
        transport: &f,
        curvature: &g,
        x: &x,
        minimum_radius: &minimum,
        outer_radius: &maximum,
    };
    let cached = || {
        RestrictedResidual::new(
            residual(),
            &unit(),
            &unit(),
            &mut Arithmetic(&mut Budget::new(MAX_OPERATIONS, 0).unwrap()),
        )
        .unwrap()
        .into_cached(&mut Arithmetic(
            &mut Budget::new(MAX_OPERATIONS, 0).unwrap(),
        ))
        .unwrap()
    };
    let parent = diffusion_bounds(
        x.range(&unit(), &unit(), &mut a).unwrap(),
        &minimum,
        &maximum,
        &mut a,
    )
    .unwrap();
    for axis in [Axis::Time, Axis::Space] {
        for child in cached().bisect(axis, &mut a).unwrap() {
            let CachedResidual::Bulk {
                coordinate_grid, ..
            } = child
            else {
                panic!("bulk grid expected")
            };
            let interval =
                diffusion_bounds(coordinate_grid.range().unwrap(), &minimum, &maximum, &mut a)
                    .unwrap();
            assert!(interval.lo > parent.lo || interval.hi < parent.hi);
        }
    }
    assert_cached_tree(
        &residual(),
        Cell {
            time: unit(),
            space: unit(),
            depth: 0,
            residual: cached(),
        },
        4,
    );
}

#[test]
fn cached_child_cancellation_preserves_the_actual_degree_hull() {
    let mut budget = Budget::new(MAX_OPERATIONS, 0).unwrap();
    let mut a = Arithmetic(&mut budget);
    let cubic = Poly::time().pow(3, &mut a).unwrap();
    let g = Poly::constant(integer(-1)).sub(&cubic, &mut a).unwrap();
    let f = Poly::time()
        .pow(2, &mut a)
        .unwrap()
        .scale(&integer(2), &mut a)
        .unwrap()
        .sub(&Poly::time().scale(&integer(2), &mut a).unwrap(), &mut a)
        .unwrap()
        .sub(&cubic, &mut a)
        .unwrap();
    let x = Poly::constant(integer(1))
        .add(&Poly::space(), &mut a)
        .unwrap()
        .pow(3, &mut a)
        .unwrap()
        .scale(&Rat::new(1.into(), 3.into()), &mut a)
        .unwrap();
    let minimum = integer(1);
    let maximum = integer(2);
    let residual = || Residual::Bulk {
        transport: &f,
        curvature: &g,
        x: &x,
        minimum_radius: &minimum,
        outer_radius: &maximum,
    };
    let cached = RestrictedResidual::new(residual(), &unit(), &unit(), &mut a)
        .unwrap()
        .into_cached(&mut a)
        .unwrap();
    let [left, _] = cached.bisect(Axis::Space, &mut a).unwrap();
    let space = Bounds {
        lo: integer(0),
        hi: Rat::new(1.into(), 2.into()),
    };
    let CachedResidual::Bulk {
        transport_grid,
        curvature_grid,
        coordinate_grid,
        ..
    } = &left
    else {
        panic!("bulk grid expected")
    };
    let coefficients =
        diffusion_bounds(coordinate_grid.range().unwrap(), &minimum, &maximum, &mut a).unwrap();
    assert_eq!(coefficients.lo, integer(1));
    assert_eq!(coefficients.hi, Rat::new(81.into(), 16.into()));
    let elevated = transport_grid
        .coefficient_range(curvature_grid, &coefficients, &mut a)
        .unwrap();
    let actual = left.range(&unit(), &space, &mut a).unwrap();
    assert_eq!(actual.lo, integer(0));
    assert!(elevated.lo > actual.lo);
    assert_cached_tree(
        &residual(),
        Cell {
            time: unit(),
            space,
            depth: 2,
            residual: left,
        },
        3,
    );
}

#[test]
fn cached_roots_preserve_degenerate_axes_and_zero_curvature() {
    let mut budget = Budget::new(MAX_OPERATIONS, 0).unwrap();
    let mut a = Arithmetic(&mut budget);
    let p = Poly::constant(integer(1))
        .add(&Poly::time(), &mut a)
        .unwrap()
        .mul(&Poly::space(), &mut a)
        .unwrap();
    let zero = Poly::zero();
    let x = Poly::constant(Rat::new(1.into(), 3.into()));
    let minimum = integer(1);
    let maximum = integer(2);
    let point = Bounds {
        lo: integer(0),
        hi: integer(0),
    };
    for curvature in [&zero, &p] {
        for (time, space) in [
            (point.clone(), unit()),
            (unit(), point.clone()),
            (point.clone(), point.clone()),
        ] {
            let residual = || Residual::Bulk {
                transport: &p,
                curvature,
                x: &x,
                minimum_radius: &minimum,
                outer_radius: &maximum,
            };
            let root = RestrictedResidual::new(residual(), &time, &space, &mut a).unwrap();
            let expected = residual().range(&time, &space, &mut a).unwrap();
            let actual = root.range(&mut a).unwrap();
            assert_eq!((actual.lo, actual.hi), (expected.lo, expected.hi));
            assert_cached_tree(
                &residual(),
                Cell {
                    time,
                    space,
                    depth: 0,
                    residual: root.into_cached(&mut a).unwrap(),
                },
                3,
            );
        }
    }
}

#[test]
fn cached_verification_admits_boxes_before_work_and_keeps_the_depth_limit() {
    let location = Location {
        role: Role::UpperDeficit,
        slab: 0,
        patch: 0,
    };
    let mut setup = Budget::new(MAX_OPERATIONS, 0).unwrap();
    let mut a = Arithmetic(&mut setup);
    let p = Poly::time()
        .pow(2, &mut a)
        .unwrap()
        .sub(
            &Poly::constant(Rat::new(1.into(), (1u64 << 24).into())),
            &mut a,
        )
        .unwrap();
    let mut empty = Budget::new(MAX_OPERATIONS, 0).unwrap();
    assert_eq!(
        verify(
            Residual::Polynomial(&p),
            Sign::Nonnegative,
            unit(),
            location,
            Stage::Bulk,
            &mut Arithmetic(&mut empty)
        ),
        Err(CheckError::Boxes)
    );
    assert_eq!(empty.remaining_operations(), MAX_OPERATIONS);
    for (boxes, expected) in [
        (12, CheckError::Boxes),
        (13, CheckError::Boxes),
        (14, location.violated(Stage::Bulk)),
    ] {
        let mut budget = Budget::new(MAX_OPERATIONS, boxes).unwrap();
        assert_eq!(
            verify(
                Residual::Polynomial(&p),
                Sign::Nonnegative,
                unit(),
                location,
                Stage::Bulk,
                &mut Arithmetic(&mut budget)
            ),
            Err(expected)
        );
        assert_eq!(budget.remaining_boxes(), 0);
    }
    let residual = RestrictedResidual::new(Residual::Polynomial(&p), &unit(), &unit(), &mut a)
        .unwrap()
        .into_cached(&mut a)
        .unwrap();
    let cell = Cell {
        time: unit(),
        space: unit(),
        depth: MAX_DEPTH,
        residual,
    };
    let before = a.0.remaining_operations();
    assert!(matches!(cell.bisect(&mut a), Err(CheckError::Arithmetic)));
    assert_eq!(a.0.remaining_operations(), before);
}

#[test]
fn correlated_bulk_terms_cancel_before_bounding() {
    let mut budget = Budget::new(10_000, 10).unwrap();
    let mut a = Arithmetic(&mut budget);
    let p = Poly::constant(integer(1))
        .add(&Poly::space(), &mut a)
        .unwrap();
    let x = Poly::constant(Rat::new(1.into(), 3.into()));
    let residual = Residual::Bulk {
        transport: &p,
        curvature: &p,
        x: &x,
        minimum_radius: &integer(1),
        outer_radius: &integer(2),
    };
    for (time, space) in [
        (unit(), unit()),
        (
            Bounds {
                lo: Rat::new(1.into(), 3.into()),
                hi: Rat::new(2.into(), 3.into()),
            },
            Bounds {
                lo: Rat::new(1.into(), 4.into()),
                hi: Rat::new(3.into(), 4.into()),
            },
        ),
    ] {
        let range = residual.range(&time, &space, &mut a).unwrap();
        assert_eq!(range.lo, integer(0));
        assert_eq!(range.hi, integer(0));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn shared_restrictions_preserve_both_coefficient_endpoint_bounds(
        f in prop::array::uniform16(-5i64..=5), g in prop::array::uniform16(-5i64..=5),
        lo in -5i64..=5, hi in -5i64..=5,
        ta in 0i64..=9, tb in 0i64..=9, ya in 0i64..=9, yb in 0i64..=9,
        time_shift in 0usize..=9, space_shift in 0usize..=3,
    ) {
        let graph = |values: [i64;16]| Poly::graph(&Graph::new(
            std::array::from_fn(|i| std::array::from_fn(|j| Scalar::integer(values[4*i+j])))));
        let mut budget = Budget::new(MAX_OPERATIONS, 0).unwrap();
        let mut a = Arithmetic(&mut budget);
        let factor = Poly::time().pow(time_shift,&mut a).unwrap()
            .mul(&Poly::space().pow(space_shift,&mut a).unwrap(),&mut a).unwrap();
        let transport = graph(f).mul(&factor,&mut a).unwrap();
        let curvature = graph(g).mul(&factor,&mut a).unwrap();
        let coefficients = Bounds { lo: integer(lo.min(hi)), hi: integer(lo.max(hi)) };
        let time = Bounds { lo: Rat::new(ta.min(tb).into(),9.into()), hi: Rat::new(ta.max(tb).into(),9.into()) };
        let space = Bounds { lo: Rat::new(ya.min(yb).into(),9.into()), hi: Rat::new(ya.max(yb).into(),9.into()) };
        let low = transport.sub(&curvature.scale(&coefficients.lo,&mut a).unwrap(),&mut a).unwrap()
            .range(&time,&space,&mut a).unwrap();
        let high = transport.sub(&curvature.scale(&coefficients.hi,&mut a).unwrap(),&mut a).unwrap()
            .range(&time,&space,&mut a).unwrap();
        let actual = coefficient_range(&transport,&curvature,&coefficients,&time,&space,&mut a).unwrap();
        prop_assert_eq!(actual.lo,low.lo.min(high.lo));
        prop_assert_eq!(actual.hi,low.hi.max(high.hi));
    }

    #[test]
    fn root_brackets_enclose_the_exact_cube(value in 1i64..=125000) {
        let value = Rat::new(value.into(), 1000.into());
        let mut budget = Budget::new(1000, 0).unwrap();
        let result = cube_root(&value, &integer(0), &integer(5), &mut Arithmetic(&mut budget)).unwrap();
        prop_assert!(result.lo.pow(3) <= value && value <= result.hi.pow(3));
        prop_assert!(result.hi - result.lo <= Rat::new(5.into(), (1u64 << ROOT_STEPS).into()));
    }

    #[test]
    fn coefficient_endpoint_polynomials_enclose_variable_diffusion(t in 0i64..=20, y in 0i64..=20) {
        let mut budget = Budget::new(100_000, 10).unwrap();
        let mut a = Arithmetic(&mut budget);
        let radius = Poly::constant(integer(1))
            .add(&Poly::time().scale(&Rat::new(1.into(),4.into()), &mut a).unwrap(), &mut a).unwrap()
            .add(&Poly::space().scale(&Rat::new(1.into(),8.into()), &mut a).unwrap(), &mut a).unwrap();
        let x = radius.pow(3,&mut a).unwrap().scale(&Rat::new(1.into(),3.into()), &mut a).unwrap();
        let f = Poly::constant(integer(2)).add(&Poly::time(),&mut a).unwrap().sub(&Poly::space(),&mut a).unwrap();
        let g = Poly::constant(integer(-1)).add(&Poly::time().scale(&integer(2),&mut a).unwrap(),&mut a).unwrap().sub(&Poly::space(),&mut a).unwrap();
        let residual = Residual::Bulk { transport: &f, curvature: &g, x: &x,
            minimum_radius: &integer(1), outer_radius: &integer(2) };
        let range = residual.range(&unit(), &unit(), &mut a).unwrap();
        let tt = Rat::new(t.into(),20.into());
        let yy = Rat::new(y.into(),20.into());
        let radius = integer(1)+&tt/integer(4)+&yy/integer(8);
        let actual = integer(2)+&tt-&yy-radius.pow(4)*(integer(-1)+integer(2)*tt-yy);
        prop_assert!(range.lo <= actual && actual <= range.hi);
    }
}

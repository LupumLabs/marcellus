use navier_core::staggered::{DragFace, drag_power_in, drag_work_rows};

use super::*;

/// Drags about a third of the faces, at rates up to 3 / s.
fn sparse<const D: usize>(layout: &Layout<D>, noise: &mut impl FnMut() -> f64) -> Drag<D> {
    let faces = (0..D).flat_map(|axis| indices(layout).map(move |index| (axis, index)));
    let moving = faces.filter(|&(axis, index)| index[axis] > 0 || !walled(layout, axis));
    let mut held: Vec<_> = moving
        .map(|(axis, index)| DragFace {
            axis,
            index,
            rate: 3.0 * noise(),
            velocity: noise(),
        })
        .collect();
    held[0].rate = 1.0;
    held.retain(|face| face.rate > 1.0 / 3.0);
    Drag::from_faces(layout, held).unwrap()
}

pub fn matches_plain_loops<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let velocity = rough(&layout, &mut noise);
    let u = |face: &DragFace<D>| velocity.faces().get(face.axis, face.index).unwrap();
    let drag = sparse(&layout, &mut noise);

    let mut before = zeros(&layout);
    scribble(&mut before, &mut noise);
    let mut after = before.clone();
    add_drag(&velocity, &drag, &mut after).unwrap();
    // The faces come in the order in which the rows hold them.
    let mut held = drag.faces().peekable();
    for (a, index) in (0..D).flat_map(|a| indices(&layout).map(move |index| (a, index))) {
        let [old, new] = [&before, &after].map(|faces| faces.get(a, index).unwrap());
        let expected = match held.next_if(|face| (face.axis, face.index) == (a, index)) {
            Some(face) => old + face.rate * (face.velocity - u(&face)),
            None => old,
        };
        assert_eq!(new, expected, "{a} at {index:?}");
    }
    assert_eq!(held.next(), None);

    let volume = layout.cell_volume();
    let (mut force, mut work) = ([Sum::default(); D], Sum::default());
    for face in drag.faces() {
        let (u, rate) = (u(&face), volume * face.rate);
        let size = rate * (u.abs() + face.velocity.abs());
        force[face.axis].add(rate * (u - face.velocity), size);
        work.add(0.5 * rate * (face.velocity - u) * u, 0.5 * size * u.abs());
    }
    let found = drag_force(&velocity, &drag).unwrap();
    assert!(
        force
            .iter()
            .zip(found)
            .all(|(sum, found)| sum.agrees(found))
    );
    assert!(work.agrees(drag_work(&velocity, &drag, 0.5).unwrap()));

    // At rest nothing it holds can gain.
    let rest = drag.faces().map(|face| DragFace {
        velocity: 0.0,
        ..face
    });
    let rest = Drag::from_faces(&layout, rest).unwrap();
    assert!(drag_work(&velocity, &rest, 1.0).unwrap() < 0.0);

    let highest = from_fn(|a| {
        let faces = drag.faces().filter(|face| face.axis == a);
        faces.fold(0.0, |most: f64, face| {
            most.max((face.rate * (face.velocity - u(&face))).abs())
        })
    });
    assert_eq!(highest_drag(&velocity, &drag), Ok(highest));
}

/// The highest of the rates of two drags, added up where both hold a face.
pub fn rates_add_up<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let mut noise = noise(seed);
    let drags = [(); 2].map(|()| sparse(&layout, &mut noise));
    let mut highest = 0.0_f64;
    for (a, index) in (0..D).flat_map(|a| indices(&layout).map(move |index| (a, index))) {
        let faces = drags.iter().flat_map(Drag::faces);
        let here = faces.filter(|face| (face.axis, face.index) == (a, index));
        highest = highest.max(here.map(|face| face.rate).sum());
    }
    assert_eq!(Drag::highest_rate(&drags), Ok(highest));
    assert_eq!(Drag::<D>::highest_rate(&[]), Ok(0.0));
}

/// Every face that moves is asked for a rate, and only those with one for a velocity.
pub fn sampling_asks_every_moving_face<const D: usize>((layout, seed): (Layout<D>, u64)) {
    let drag = sparse(&layout, &mut noise(seed));
    let place = |face: &DragFace<D>| (face.axis, layout.face_position(face.axis, face.index));
    let (mut held, mut asked) = (drag.faces().peekable(), 0);
    let mut velocities = drag.faces();
    let again = Drag::sample(
        &layout,
        |axis, position| {
            asked += 1;
            let face = held.next_if(|face| place(face) == (axis, position));
            face.map_or(0.0, |face| face.rate)
        },
        |axis, position| {
            let face = velocities.next().unwrap();
            assert_eq!(place(&face), (axis, position));
            face.velocity
        },
    );
    assert_eq!(again.unwrap(), drag);
    let cells = layout.cells();
    let moving = (0..D).map(|a| {
        let all: usize = cells.iter().product();
        all / cells[a] * (cells[a] - usize::from(walled(&layout, a)))
    });
    assert_eq!(asked, moving.sum::<usize>());
}

/// The old row-rounded force and work both vanished. The exact totals
/// retain the unit differences that the large velocities hide.
#[test]
fn sums_over_held_faces_add_each_row_first() {
    let layout = Layout::new([3, 4], [3.0, 4.0], [Ends::Periodic; 2]).unwrap();
    let ones = Faces::sample(&layout, |_, _| 1.0).unwrap().close();
    let held = [([0, 0], 1e16), ([1, 0], -1e16), ([1, 1], 2.0)];
    let held = held.map(|(index, velocity)| DragFace {
        axis: 0,
        index,
        rate: 1.0,
        velocity,
    });
    let drag = Drag::from_faces(&layout, held).unwrap();
    assert_eq!(drag_force(&ones, &drag), Ok([1.0, 0.0]));
    assert_eq!(drag_work(&ones, &drag, 1.0), Ok(-1.0));
    let rows: Vec<_> = drag_work_rows(&ones, &drag, 1.0, 0..3).unwrap().collect();
    assert_eq!(rows, [(0, 1e16), (1, -1e16)]);
    let mut power = drag_power_in(&ones, &drag, 1..3).unwrap();
    power.merge(&drag_power_in(&ones, &drag, 0..1).unwrap());
    assert_eq!(power.total(), -1.0);
}

/// A bad rate is refused before anything asks for the velocity there.
#[test]
fn a_velocity_is_asked_only_where_the_rate_is_sound() {
    let layout = Layout::new([3, 4], [1.0; 2], [Ends::Periodic; 2]).unwrap();
    for bad in [-1.0, f64::NEG_INFINITY, f64::INFINITY, f64::NAN] {
        let rate = |axis, _| [0.0, bad][axis];
        let refused = Drag::sample(&layout, rate, |_, _| panic!("asked"));
        assert!(matches!(refused, Err(DragError::Rate { axis: 1, .. })));
    }
}

/// The refusal comes at the first face too many, before anything asks for its velocity.
#[test]
fn a_drag_holds_no_more_faces_than_it_may() {
    let layout = Layout::new([3, 4], [1.0; 2], [Ends::Periodic; 2]).unwrap();
    // None on the first component, and all 12 faces of the second.
    let within = |most| {
        let (mut rates, mut velocities) = (0, 0);
        let rate = |axis, _| {
            rates += 1;
            [0.0, 1.0][axis]
        };
        let velocity = |_, _| {
            velocities += 1;
            0.0
        };
        let held = Drag::sample_within(&layout, most, rate, velocity);
        (held.map(|drag| drag.face_count()), rates, velocities)
    };
    assert_eq!(within(12), (Ok(12), 24, 12));
    assert_eq!(within(11), (Err(DragError::Full { most: 11 }), 24, 11));
    assert_eq!(within(0), (Err(DragError::Full { most: 0 }), 13, 0));
    let nowhere = Drag::sample_within(&layout, 0, |_, _| 0.0, |_, _| 0.0);
    assert_eq!(nowhere, Err(DragError::Empty));
}

#[test]
fn a_drag_takes_moving_faces_in_order_and_sound_numbers() {
    let wall = walls([0.0; 2], [0.0; 2]);
    let layout = Layout::new([3, 4], [1.0; 2], [Ends::Periodic, wall]).unwrap();
    let face = |axis, index| DragFace {
        axis,
        index,
        rate: 1.0,
        velocity: 0.0,
    };
    let made = |faces: &[DragFace<2>]| Drag::from_faces(&layout, faces.iter().copied());
    let (one, two, three) = (face(0, [0, 3]), face(0, [1, 0]), face(1, [0, 1]));
    assert_eq!(made(&[one, two, three]).unwrap().faces().count(), 3);

    let refused = |faces: &[DragFace<2>]| made(faces).unwrap_err();
    assert_eq!(refused(&[]), DragError::Empty);
    for (faces, axis) in [
        (&[two, one][..], 0),
        (&[one, one], 0),
        (&[three, one], 0),
        (&[face(1, [0, 0])], 1),
        (&[face(0, [3, 0])], 0),
        (&[face(0, [0, 4])], 0),
        (&[face(2, [0, 0])], 2),
    ] {
        assert_eq!(refused(faces), DragError::Face { axis }, "{faces:?}");
    }
    let idle = DragFace { rate: 0.0, ..three };
    assert_eq!(refused(&[one, idle]), DragError::Idle { axis: 1 });
    for rate in [-1.0, f64::INFINITY] {
        let error = DragError::Rate { axis: 1, rate };
        assert_eq!(refused(&[one, DragFace { rate, ..three }]), error);
    }
    let velocity = f64::NEG_INFINITY;
    let error = DragError::Velocity { axis: 0, velocity };
    assert_eq!(refused(&[DragFace { velocity, ..one }]), error);
    for nan in [
        DragFace {
            rate: f64::NAN,
            ..one
        },
        DragFace {
            velocity: f64::NAN,
            ..one
        },
    ] {
        made(&[nan]).unwrap_err();
    }
}

#[test]
fn highest_drag_keeps_nonfinite_pulls_on_their_own_axis() {
    let layout = Layout::new([3; 2], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let held = [0, 1, 2].map(|i| DragFace {
        axis: 0,
        index: [i, 1],
        rate: 2.0,
        velocity: 0.0,
    });
    let drag = Drag::from_faces(&layout, held).unwrap();
    for bad in [f64::NAN, f64::NEG_INFINITY, f64::MAX] {
        let field = Faces::sample(
            &layout,
            |a, [x, _]| {
                if a == 1 || x == 1.0 { bad } else { 3.0 }
            },
        )
        .unwrap()
        .close();
        assert_eq!(highest_drag(&field, &drag), Ok([f64::INFINITY, 0.0]));
    }
}

#[test]
fn finite_drag_products_survive_extreme_velocity_differences_and_scaling() {
    let layout = Layout::new([3; 2], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let one_face = |rate, velocity| {
        Drag::from_faces(
            &layout,
            [DragFace {
                axis: 0,
                index: [1, 1],
                rate,
                velocity,
            }],
        )
        .unwrap()
    };
    let field = |speed| Faces::sample(&layout, |_, _| speed).unwrap().close();
    let maximum = field(f64::MAX);
    let equal = one_face(f64::MAX, f64::MAX);
    assert_eq!(drag_force(&maximum, &equal), Ok([0.0; 2]));
    assert_eq!(drag_work(&maximum, &equal, f64::MAX), Ok(0.0));
    let opposite = one_face(0.25, -f64::MAX);
    assert_eq!(drag_force(&maximum, &opposite), Ok([f64::MAX / 2.0, 0.0]));
    let tiny = f64::from_bits(1);
    let passive = one_face(tiny, 0.0);
    let slow = field(0.5);
    assert_eq!(
        drag_work(&slow, &passive, 4.0).unwrap().to_bits(),
        (-tiny).to_bits()
    );
    assert_eq!(
        drag_work(&slow, &passive, 1.0).unwrap().to_bits(),
        (-0.0_f64).to_bits()
    );
    assert_eq!(drag_work(&maximum, &opposite, 0.0).unwrap(), 0.0);
}

proptest! {
    #[test]
    fn drag_force_power_and_rows_round_like_independent_integer_totals(
        values in proptest::array::uniform9((any::<i32>(), any::<i32>(), 1_u32..=u32::MAX)),
        split in 0usize..=3,
    ) {
        // All intermediate integer products and sums fit in i128.
        let layout = Layout::new([3; 2], [3.0, 1.5], [Ends::Periodic; 2]).unwrap();
        let field = Faces::sample(&layout, |axis, [x, y]| {
            if axis == 0 { f64::from(values[3 * x as usize + (2.0 * y) as usize].0) } else { 0.0 }
        }).unwrap().close();
        let held = values.iter().enumerate().map(|(i, &(_, velocity, rate))| DragFace {
            axis: 0,
            index: [i / 3, i % 3],
            rate: f64::from(rate),
            velocity: f64::from(velocity),
        });
        let drag = Drag::from_faces(&layout, held).unwrap();
        let mut force = 0i128;
        let mut power = [0i128; 3];
        for (i, (u, target, rate)) in values.into_iter().enumerate() {
            let pull = i128::from(rate) * (i128::from(target) - i128::from(u));
            force -= pull;
            power[i / 3] += pull * i128::from(u);
        }
        let span = 0.125;
        let work = power.iter().sum::<i128>() as f64 * (0.5 * span);
        prop_assert_eq!(drag_force(&field, &drag).unwrap(), [force as f64 * 0.5, 0.0]);
        prop_assert_eq!(drag_work(&field, &drag, span).unwrap().to_bits(), work.to_bits());
        let mut partial = drag_power_in(&field, &drag, split..usize::MAX).unwrap();
        partial.merge(&drag_power_in(&field, &drag, 0..split).unwrap());
        prop_assert_eq!(partial.scaled_total(span, 0.5).to_bits(), work.to_bits());
        let rows = drag_work_rows(&field, &drag, span, 0..3).unwrap().collect::<Vec<_>>();
        let expected = power.map(|value| value as f64 * span);
        prop_assert!(rows.iter().copied().eq(expected.into_iter().enumerate()));
    }
}

#[test]
fn drag_scales_the_unrounded_total_by_a_cell_volume_of_three() {
    let layout = Layout::new([3; 2], [9.0, 3.0], [Ends::Periodic; 2]).unwrap();
    let speed = Faces::sample(&layout, |_, _| 1.0).unwrap().close();
    let high = (1u64 << 53) as f64;
    let face = DragFace {
        axis: 0,
        index: [1, 1],
        rate: 1.0,
        velocity: -high,
    };
    let drag = Drag::from_faces(&layout, [face]).unwrap();
    // high + 1 rounds down. Its triple lies one unit below the next multiple of four.
    let scaled = 3.0 * high + 4.0;
    assert_eq!(drag_force(&speed, &drag), Ok([scaled, 0.0]));
    assert_eq!(drag_work(&speed, &drag, 1.0), Ok(-scaled));
}

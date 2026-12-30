use std::{array::from_fn, f64::consts::TAU};

use proptest::{
    array::uniform,
    collection::vec,
    option,
    prelude::*,
    sample::{Index, select},
};

use super::*;
use crate::flow::{LayoutError, ScalarError, TimeStep, WallSpeed};

/// Words of a header in two dimensions, without its checksum.
const HEADER: usize = header(2);

const fn header(dimension: usize) -> usize {
    held(dimension) + 1 + 2 + 5 * dimension
}

/// The word that declares the number of held faces. Those of the scalar follow it.
const fn held(dimension: usize) -> usize {
    7 + 4 * dimension + 2 * dimension * dimension
}

fn cavity<const D: usize>(cells: [usize; D]) -> Flow<D> {
    let domain = Domain::cavity([1.0; D], WallSpeed::new(1.0).unwrap()).unwrap();
    let mut flow = Flow::at_rest(domain, cells, Viscosity::new(0.1).unwrap()).unwrap();
    flow.step(TimeStep::Cfl(0.5)).unwrap();
    flow
}

/// The faces that the drags of [`dragged`] hold.
const HELD: usize = 5;

/// The smallest cavity, with a body on two faces of its middle cell and a stream
/// that holds the three faces on the left of the upper cells.
fn dragged() -> Flow<2> {
    let middle = |_, x: [f64; 2]| f64::from(x == [1.0 / 3.0, 0.5] || x == [0.5, 1.0 / 3.0]);
    let upper = |axis, [_, y]: [f64; 2]| if axis == 1 && y > 0.6 { 2.0 } else { 0.0 };
    let flow = cavity([3, 3]).with_drag(middle, |_, _| 0.0).unwrap();
    flow.with_drag(upper, |_, [x, _]| x).unwrap()
}

/// With a scalar that the lower side of axis 1 holds at 2 and the others insulate.
fn warmed() -> Flow<2> {
    let side = |axis, wall| match (axis, wall) {
        (1, Wall::Lower) => Side::Held(2.0),
        _ => Side::Insulated,
    };
    let flow = dragged().with_scalar(0.25, side, |[x, y]| x - y).unwrap();
    flow.with_buoyancy([0.0, 3.0]).unwrap()
}

fn saved<const D: usize>(flow: &Flow<D>) -> Vec<u8> {
    let mut bytes = Vec::new();
    write(flow, &mut bytes).unwrap();
    bytes
}

/// Limits that trust the file for the potential it declares.
fn most(cells: usize) -> Limits {
    Limits {
        cells,
        held: cells.saturating_mul(6),
        divergence: f64::INFINITY,
    }
}

fn load<const D: usize>(bytes: &[u8]) -> Result<Flow<D>, LoadError> {
    read(bytes, bytes.len() as u64, most(1000))
}

/// The largest magnitude of any velocity value.
fn fastest<const D: usize>(flow: &Flow<D>) -> f64 {
    let values = flow.velocity().faces().rows().flat_map(|(_, row)| row);
    values.fold(0.0, |most, u| most.max(u.abs()))
}

/// Asserts equal parameters, clocks, velocities, scalars and energies, all to the bit.
fn same<const D: usize>(one: &Flow<D>, other: &Flow<D>) {
    // `Debug` prints every parameter so that it reads back exactly.
    assert_eq!(format!("{one:?}"), format!("{other:?}"));
    assert_eq!(one.drags(), other.drags());
    let bits = |flow: &Flow<D>| -> Vec<u64> {
        let values = flow.velocity().faces().rows().flat_map(|(_, row)| row);
        let scalar = flow.scalar().map_or(&[][..], Cells::values);
        let source = flow.scalar_source().map_or(&[][..], Cells::values);
        let body = flow
            .body_force()
            .into_iter()
            .flat_map(Faces::rows)
            .flat_map(|(_, row)| row);
        let numbers = values
            .chain(scalar)
            .chain(source)
            .chain(body)
            .chain([&flow.energy]);
        numbers.map(|u| u.to_bits()).collect()
    };
    assert_eq!(bits(one), bits(other));
    assert_eq!(one.step_limit().to_bits(), other.step_limit().to_bits());
}

/// Writes a flow, reads it, and writes it again: the flow and the file are the
/// same.
fn copied<const D: usize>(flow: &Flow<D>) -> Flow<D> {
    let bytes = saved(flow);
    let cells = flow.velocity().layout().cells().iter().product();
    let copy = read(&bytes[..], bytes.len() as u64, most(cells)).unwrap();
    same(&copy, flow);
    assert!(saved(&copy) == bytes);
    copy
}

/// The smallest cavity as a faulty writer leaves it.
fn forged(change: impl FnOnce(&mut [u64])) -> Vec<u8> {
    forged_from(&cavity([3, 3]), change)
}

/// The file of `flow` with some words wrong and both checksums right.
fn forged_from<const D: usize>(flow: &Flow<D>, change: impl FnOnce(&mut [u64])) -> Vec<u8> {
    let bytes = saved(flow);
    let words = bytes
        .as_chunks()
        .0
        .iter()
        .map(|word| u64::from_le_bytes(*word));
    let mut words: Vec<_> = words.collect();
    change(&mut words);
    let mut out = Writer {
        out: Vec::new(),
        crc: Crc64::EMPTY,
    };
    let (header, faces) = words.split_at(header(D));
    header.iter().for_each(|&w| out.integers([w]).unwrap());
    out.seal().unwrap();
    let faces = &faces[1..faces.len() - 1];
    faces.iter().for_each(|&w| out.integers([w]).unwrap());
    out.seal().unwrap();
    out.out
}

/// Worked out from the docs of the format, not by this writer. The checksums come
/// from another program.
#[test]
fn version_1_has_exactly_these_bytes() {
    let ends = [
        Ends::Periodic,
        Ends::Walls {
            lower: [0.25, 0.0],
            upper: [-0.5, 0.0],
        },
    ];
    let domain = Domain::new([1.0, 2.0], ends).unwrap();
    // 1, 2, 3 and 4 across the channel.
    let shear = |axis: usize, x: [f64; 2]| if axis == 0 { 2.0 * x[1] + 0.5 } else { 0.0 };
    let flow = Flow::new(domain, [3, 4], Viscosity::new(0.125).unwrap(), shear).unwrap();
    let flow = flow.with_force([0.5, 0.0]).unwrap();
    // On the face at [1, 2] of the first component.
    let held = |axis: usize, x: [f64; 2]| {
        if (axis, x) == (0, [1.0 / 3.0, 1.25]) {
            3.0
        } else {
            0.0
        }
    };
    let flow = flow.with_drag(held, |_, _| -0.75).unwrap();
    let side = |_, wall| match wall {
        Wall::Lower => Side::Held(-1.5),
        Wall::Upper => Side::Insulated,
    };
    let flow = flow.with_scalar(0.0625, side, |[_, y]| y).unwrap();
    let flow = flow.with_buoyancy([0.0, 2.0]).unwrap();

    let number = f64::to_bits;
    let header = [
        [1, 2, 3, 4].to_vec(),
        [1.0, 2.0].map(number).to_vec(),
        [0; 5].to_vec(),
        [1, number(0.25), 0, number(-0.5), 0].to_vec(),
        [0.125, 0.5, 0.0].map(number).to_vec(),
        // The time, the step number and the potential.
        [0; 3].to_vec(),
        // The held faces and the scalar, which has no sides along the periodic axis.
        [1, 1, number(0.0625), 0, number(2.0)].to_vec(),
        [0, 0, 0, 0, 1, number(-1.5), 2, 0].to_vec(),
        [0xb6ce_1f0f_ae66_7314].to_vec(),
    ];
    let drag = [0, 6, number(3.0), number(-0.75)];
    let across = [1.0, 2.0, 3.0, 4.0].map(number);
    let faces = [
        drag.to_vec(),
        across.repeat(3),
        [0; 12].to_vec(),
        [0.25, 0.75, 1.25, 1.75].map(number).repeat(3),
        [0x8b7e_4555_2303_dd19].to_vec(),
    ];
    let words = [header.concat(), faces.concat()].concat();
    let words = words.iter().flat_map(|word| word.to_le_bytes());
    let bytes: Vec<u8> = b"\x89NAVIER\n".iter().copied().chain(words).collect();
    assert!(saved(&flow) == bytes);
    same(&load::<2>(&bytes).unwrap(), &flow);
}

#[test]
fn every_cut_and_every_changed_byte_is_refused() {
    let bytes = saved(&warmed());
    assert_eq!(bytes.len(), 8 * (HEADER + 1 + 4 * HELD + 3 * 9 + 1));
    assert_eq!(saved(&load::<2>(&bytes).unwrap()), bytes);
    for cut in 0..bytes.len() {
        load::<2>(&bytes[..cut]).unwrap_err();
        // The file shrinks after its length was read.
        let shrunk = read::<2>(&bytes[..cut], bytes.len() as u64, most(1000));
        assert!(matches!(shrunk, Err(LoadError::Truncated)), "{cut}");
    }
    let mut changed = bytes.clone();
    for at in 0..bytes.len() {
        for flip in 1..=u8::MAX {
            changed[at] = bytes[at] ^ flip;
            let refused = load::<2>(&changed).unwrap_err();
            let expected = match at / 8 {
                0 => matches!(refused, LoadError::Magic),
                1 => matches!(refused, LoadError::Version(_)),
                2 => matches!(refused, LoadError::Dimension { .. }),
                3..=HEADER => matches!(refused, LoadError::HeaderChecksum),
                _ => matches!(refused, LoadError::Checksum),
            };
            assert!(expected, "byte {at} ^ {flip}: {refused:?}");
        }
        changed[at] = bytes[at];
    }
}

/// Steps on in memory and from a copy, and asserts equal reports and states.
fn resumes<const D: usize>(mut flow: Flow<D>, size: TimeStep) {
    for _ in 0..3 {
        flow.step(size).unwrap();
    }
    let mut resumed = copied(&flow);
    for _ in 0..4 {
        let reports = [&mut resumed, &mut flow].map(|flow| flow.step(size).unwrap());
        assert_eq!(reports[0], reports[1]);
        same(&resumed, &flow);
    }
    assert_eq!(resumed.steps(), 7);
}

fn every_domain_resumes<const D: usize>(cells: [usize; D]) {
    let lengths = from_fn(|axis| 1.0 + 0.3 * axis as f64);
    let force = from_fn(|axis| 2.0 - 0.7 * axis as f64);
    let lid = WallSpeed::new(-1.5).unwrap();
    for (domain, force) in [
        (Domain::periodic(lengths), [0.0; D]),
        (Domain::channel(lengths), force),
        (Domain::half_channel(lengths), force),
        (Domain::free_slip_channel(lengths), force),
        (Domain::couette(lengths, lid), [0.0; D]),
        (Domain::cavity(lengths, lid), [0.0; D]),
    ] {
        let viscosity = Viscosity::new(0.01).unwrap();
        let flow = Flow::new(domain.unwrap(), cells, viscosity, rough).unwrap();
        let flow = flow.with_force(force).unwrap();
        let flow = flow
            .with_body(5.0, |x| x[0].hypot(x[1] - 0.6) - 0.4)
            .unwrap();
        let flow = flow.with_drag(|_, _| 0.5, |axis, x| x[axis]).unwrap();
        let fixed = TimeStep::Fixed(0.3 * flow.step_limit());
        resumes(flow.clone(), fixed);
        let side = |axis, _| {
            if axis == 1 {
                Side::Held(-0.4)
            } else {
                Side::Insulated
            }
        };
        let flow = flow.with_scalar(0.02, side, |x| rough(0, x)).unwrap();
        let flow = flow.with_buoyancy([0.9; D]).unwrap();
        let fixed = TimeStep::Fixed(0.3 * flow.step_limit());
        resumes(flow.clone(), fixed);
        resumes(flow, TimeStep::Cfl(0.9));
    }
}

#[test]
fn a_resumed_run_repeats_the_bits_of_one_that_never_stopped() {
    every_domain_resumes([12, 7]);
    every_domain_resumes([6, 9, 5]);
}

/// Values in `[-1, 1]` that differ widely between neighbours.
fn rough<const D: usize>(axis: usize, position: [f64; D]) -> f64 {
    let phase = position.iter().fold(axis as f64, |sum, x| 7.0 * sum + x);
    (1e3 * phase).sin()
}

fn flows<const D: usize>() -> impl Strategy<Value = Flow<D>> {
    let walls = uniform::<_, D>(option::of((uniform(uniform(-2.0_f64..2.0)), 1_u8..=5)));
    let side = prop_oneof![
        Just(Side::Insulated),
        (-2.0_f64..2.0).prop_map(Side::Held),
        (-2.0_f64..2.0).prop_map(Side::Flux),
    ];
    (
        uniform(3_usize..14),
        uniform(0.2_f64..5.0),
        walls,
        prop_oneof![Just(0.0), 1e-4_f64..1.0],
        uniform(-3.0_f64..3.0),
        prop_oneof![Just(0.0), 0.01_f64..10.0],
        vec(0.1_f64..100.0, 0..3),
        any::<bool>(),
        option::of((
            prop_oneof![Just(0.0), 1e-4_f64..1.0],
            uniform::<_, 2>(side),
            any::<bool>(),
            uniform(-3.0_f64..3.0),
        )),
    )
        .prop_map(
            |(cells, lengths, walls, viscosity, force, scale, drags, body, scalar)| {
                let ends = from_fn(|axis| match walls[axis] {
                    None => Ends::Periodic,
                    Some((slides, kind)) => {
                        // A wall slides in its own plane.
                        let slide =
                            |wall: [f64; D]| from_fn(|a| if a == axis { 0.0 } else { wall[a] });
                        let [lower, upper] = slides.map(slide);
                        let slip = Boundary::FreeSlip;
                        let lo = Boundary::NoSlip(lower);
                        let hi = Boundary::NoSlip(upper);
                        match kind {
                            1 => Ends::Walls { lower, upper },
                            2 => Ends::Mixed {
                                lower: lo,
                                upper: hi,
                            },
                            3 => Ends::Mixed {
                                lower: slip,
                                upper: hi,
                            },
                            4 => Ends::Mixed {
                                lower: lo,
                                upper: slip,
                            },
                            _ => Ends::Mixed {
                                lower: slip,
                                upper: slip,
                            },
                        }
                    }
                });
                let domain = Domain::new(lengths, ends).unwrap();
                let viscosity = Viscosity::new(viscosity).unwrap();
                let flow = Flow::new(domain, cells, viscosity, |a, x| scale * rough(a, x));
                let flow = flow.unwrap().with_force(force).unwrap();
                let flow = drags.iter().fold(flow, |flow, rate| {
                    let every = |a, x| (rate * rough(a, x)).abs();
                    flow.with_drag(every, |a, x| -rough(a, x)).unwrap()
                });
                let flow = if body {
                    flow.with_body_force(rough).unwrap()
                } else {
                    flow
                };
                let Some((diffusivity, sides, source, buoyancy)) = scalar else {
                    return flow;
                };
                let side = |axis: usize, wall: Wall| sides[(axis + wall as usize) % 2];
                let start = |x| scale * rough(D, x);
                let flow = flow.with_scalar(diffusivity, side, start).unwrap();
                let flow = flow.with_buoyancy(buoyancy).unwrap();
                if source {
                    flow.with_scalar_source(|x| rough(D, x)).unwrap()
                } else {
                    flow
                }
            },
        )
}

fn every_step_can_be_copied<const D: usize>(mut flow: Flow<D>, steps: usize, size: f64) {
    copied(&flow);
    for _ in 0..steps {
        if flow.step_limit().is_finite() {
            flow.step(TimeStep::Cfl(size)).unwrap();
            copied(&flow);
        }
    }
}

proptest! {
    #[test]
    fn framing_uses_the_full_counts_and_both_checksums(
        dimension in 2_u8..=3, cells in words(), held in words(),
        mask in select(vec![0_u64, 1, 2, 3, 5, 7]), limit in words(),
    ) {
        let frame = Frame {
            dimension, held, body: mask & BODY != 0, scalar: mask & SCALAR != 0,
            source: mask & SOURCE != 0,
        };
        let d = u128::from(dimension);
        let vectors = if frame.body { 2 * d } else { d };
        let scalars = match mask { 0 | 2 => 0, 1 | 3 => 1, _ => 2 };
        let header = header(usize::from(dimension)) as u128;
        let bytes = 8 * (header + 2 + (vectors + scalars) * u128::from(cells)) + 32 * u128::from(held);
        let length = u64::try_from(bytes).unwrap_or(u64::MAX);
        let accepts = |c, h, n| frame.admit(Some(u128::from(cells)), c, h, n).is_ok();
        let fits = bytes <= u128::from(u64::MAX);
        prop_assert_eq!(accepts(limit, held, length), fits && cells <= limit);
        prop_assert_eq!(accepts(cells, limit, length), fits && held <= limit);
        prop_assert_eq!(accepts(cells, held, length), fits);
        prop_assert!(!accepts(cells, held, length - 1));
    }

    #[test]
    fn any_flow_comes_back_from_its_file(
        flat in flows::<2>(),
        deep in flows::<3>(),
        steps in 0_usize..5,
        size in 0.01_f64..=1.0,
    ) {
        every_step_can_be_copied(flat, steps, size);
        every_step_can_be_copied(deep, steps, size);
    }

    #[test]
    fn a_cut_a_longer_file_and_a_changed_byte_are_refused(
        cells in [3_usize..7, 3_usize..7, 3_usize..7],
        at: Index,
        flip in 1..=u8::MAX,
        more in vec(any::<u8>(), 1..40),
    ) {
        let bytes = saved(&cavity(cells));
        prop_assert!(load::<3>(&bytes).is_ok());
        let at = at.index(bytes.len());
        prop_assert!(load::<3>(&bytes[..at]).is_err());
        prop_assert!(load::<3>(&[&bytes[..], &more].concat()).is_err());
        let mut changed = bytes;
        changed[at] ^= flip;
        prop_assert!(load::<3>(&changed).is_err());
    }

    #[test]
    fn no_bytes_make_the_reader_panic(noise in vec(any::<u8>(), 0..600)) {
        let start = saved(&cavity([3, 3]));
        for kept in [0, 24, 8 * (HEADER + 1)] {
            prop_assert!(load::<2>(&[&start[..kept], &noise].concat()).is_err());
        }
    }

    /// Checksums that fit let any value through to the checks behind them.
    #[test]
    fn no_words_make_the_reader_or_the_next_step_panic(
        changes in vec((3..HEADER + 1 + 4 * HELD + 6 * 9, words()), 1..4),
    ) {
        let change = |words: &mut [u64]| changes.iter().for_each(|&(at, word)| words[at] = word);
        let flow = warmed().with_body_force(|_, [x, y]| x - y).unwrap()
            .with_scalar_source(|[x, y]| x + y).unwrap();
        let bytes = forged_from(&flow, change);
        if let Ok(mut flow) = load::<2>(&bytes) {
            prop_assert_eq!(saved(&flow), bytes);
            let _ = flow.step(TimeStep::Cfl(1.0));
        }
    }
}

fn words() -> impl Strategy<Value = u64> {
    let numbers = [0.0, -0.0, 1.0, -1.0, 1e-160, 1e160, f64::MAX, f64::NAN];
    prop_oneof![
        any::<u64>(),
        0_u64..12,
        select(vec![u64::MAX - 1, u64::MAX]),
        select(numbers.map(f64::to_bits).to_vec()),
    ]
}

#[test]
fn a_header_before_the_faces_of_another_flow_is_refused() {
    let mut flow = cavity([3, 3]);
    let one = saved(&flow);
    flow.step(TimeStep::Cfl(0.5)).unwrap();
    let other = saved(&flow);
    let (header, _) = one.split_at(8 * (HEADER + 1));
    let mixed = [header, &other[header.len()..]].concat();
    assert!(matches!(load::<2>(&mixed), Err(LoadError::Checksum)));
}

#[test]
fn each_faulty_word_has_its_own_error() {
    let refused = |at: usize, word: u64| {
        let error = load::<2>(&forged(|words| words[at] = word)).unwrap_err();
        format!("{error:?}")
    };
    let number = |at, value: f64| refused(at, value.to_bits());
    let (nan, infinite) = (f64::NAN, f64::INFINITY);

    assert_eq!(refused(0, 1), "Magic");
    assert_eq!(refused(1, 2), "Version(2)");
    assert_eq!(refused(2, 3), "Dimension { expected: 2, found: 3 }");
    assert_eq!(refused(3, 1000), "Cells { cells: 3000, max_cells: 1000 }");
    assert_eq!(refused(4, 4), "Length { expected: 496, found: 448 }");
    assert_eq!(number(5, 0.0), "Flow(Layout(Length { axis: 0 }))");
    // An unknown tag, and a periodic axis with the velocity of a lid.
    assert_eq!(refused(7, 6), "Ends { axis: 0 }");
    assert_eq!(refused(12, 0), "Ends { axis: 1 }");
    assert_eq!(number(8, 1.0), "Flow(Layout(Wall { axis: 0 }))");
    assert_eq!(number(17, -1.0), "Flow(Viscosity(-1.0))");
    assert_eq!(number(19, nan), "Flow(Force { axis: 1, value: NaN })");
    for time in [-1.0, 0.0, infinite, nan] {
        let expected = format!("Clock {{ time: {time:?}, steps: 1 }}");
        assert_eq!(number(20, time), expected);
    }
    let time = cavity([3, 3]).time();
    for steps in [0, time.to_bits() + 1, u64::MAX] {
        let expected = format!("Clock {{ time: {time:?}, steps: {steps} }}");
        assert_eq!(refused(21, steps), expected);
    }
    for potential in [-1.0, -0.0, infinite, nan] {
        let expected = format!("Potential({potential:?})");
        assert_eq!(number(22, potential), expected);
    }

    // Faces, by component and index.
    let face = |axis: usize, [i, j]: [usize; 2]| HEADER + 1 + 9 * axis + 3 * i + j;
    for bad in [nan, -infinite] {
        assert_eq!(number(face(0, [1, 1]), bad), "Nonfinite { axis: 0 }");
        assert_eq!(number(face(1, [2, 2]), bad), "Nonfinite { axis: 1 }");
    }
    assert_eq!(number(face(0, [1, 1]), 1e200), "Flow(Energy)");

    // No wall slides along a periodic axis, not even at a speed of `-0.0`.
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let periodic = Flow::at_rest(domain, [3, 3], Viscosity::ZERO).unwrap();
    for wall in 8..12 {
        let bytes = forged_from(&periodic, |words| words[wall] = (-0.0_f64).to_bits());
        let refused = load::<2>(&bytes).unwrap_err();
        assert!(matches!(refused, LoadError::Ends { axis: 0 }));
    }
}

#[test]
fn each_faulty_word_of_a_drag_has_its_own_error() {
    // The number, the place, the rate and the velocity of each held face.
    let refused = |changes: &[(usize, u64)]| {
        let change = |words: &mut [u64]| {
            for &(at, word) in changes {
                words[HEADER + 1 + at] = word;
            }
        };
        let bytes = forged_from(&dragged(), change);
        format!("{:?}", load::<2>(&bytes).unwrap_err())
    };
    let number = |at, value: f64| refused(&[(at, value.to_bits())]);

    // Five faces of two drags, at 4 and 13, then at 11, 14 and 17.
    assert_eq!(refused(&[(0, 1)]), "Drag { expected: 0, found: 1 }");
    assert_eq!(refused(&[(4, 2)]), "Drag { expected: 1, found: 2 }");
    assert_eq!(refused(&[(12, 0)]), "Drag { expected: 2, found: 0 }");
    // Beyond the last face, twice the same, out of order, and in a wall.
    for (at, place, axis) in [(17, 18, 2), (17, 14, 1), (17, 2, 0), (1, 0, 0), (9, 9, 1)] {
        let expected = format!("Flow(Drag(Face {{ axis: {axis} }}))");
        assert_eq!(refused(&[(at, place)]), expected, "{at} {place}");
    }
    assert!(refused(&[(17, u64::MAX)]).starts_with("Flow(Drag(Face"));
    assert_eq!(number(2, 0.0), "Flow(Drag(Idle { axis: 0 }))");
    for rate in [-1.0, f64::NAN, f64::INFINITY] {
        let expected = format!("Flow(Drag(Rate {{ axis: 0, rate: {rate:?} }}))");
        assert_eq!(number(2, rate), expected);
    }
    for velocity in [f64::NAN, f64::NEG_INFINITY] {
        let expected = format!("Flow(Drag(Velocity {{ axis: 1, velocity: {velocity:?} }}))");
        assert_eq!(number(7, velocity), expected);
    }
}

#[test]
fn each_faulty_word_of_a_scalar_has_its_own_error() {
    // One, the diffusivity, the buoyancy, and the kind and value of each side.
    const FIRST: usize = held(2) + 1;
    let error = |flow: &Flow<2>, at: usize, word: u64| {
        let bytes = forged_from(flow, |words| words[at] = word);
        format!("{:?}", load::<2>(&bytes).unwrap_err())
    };
    let refused = |at, word| error(&warmed(), FIRST + at, word);
    let number = |at, value: f64| refused(at, value.to_bits());
    assert_eq!(refused(0, 2), "Scalar");
    assert_eq!(number(1, -1.0), "Flow(Diffusivity(-1.0))");
    assert_eq!(
        number(2, f64::NAN),
        "Flow(Buoyancy { axis: 0, value: NaN })"
    );
    // Unknown or missing sides and nonzero padding on an insulated side.
    for (at, word, axis) in [(4, 4, 0), (6, 0, 0), (8, 0, 1), (5, 1, 0), (11, 1, 1)] {
        assert_eq!(refused(at, word), format!("Side {{ axis: {axis} }}"));
    }
    let expected = "Flow(Scalar(Held { axis: 1, value: inf }))";
    assert_eq!(number(9, f64::INFINITY), expected);
    let cell = HEADER + 1 + 4 * HELD + 2 * 9 + 5;
    let infinite = error(&warmed(), cell, f64::NEG_INFINITY.to_bits());
    assert_eq!(infinite, "Flow(InitialScalar(-inf))");

    // Without a scalar each of the words is zero, and `-0.0` is not.
    for at in 1..12 {
        let word = (-0.0_f64).to_bits();
        assert_eq!(error(&dragged(), FIRST + at, word), "Scalar", "{at}");
    }
    // Nor has a periodic axis a side.
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let open = Flow::at_rest(domain, [3, 3], Viscosity::ZERO).unwrap();
    let open = open
        .with_scalar(0.0, |_, _| Side::Insulated, |_| 1.0)
        .unwrap();
    assert_eq!(error(&open, FIRST + 4, 2), "Side { axis: 0 }");
    // A file that hides its scalar is too long.
    let hidden = forged_from(&open, |words| words[FIRST] = 0);
    assert!(matches!(load::<2>(&hidden), Err(LoadError::Length { .. })));
}

/// The number of held faces is refused before it reserves or reads anything.
#[test]
fn held_faces_are_limited_apart_from_the_cells() {
    let bytes = saved(&dragged());
    let limited = |bytes: &[u8], held| {
        let limits = Limits { held, ..most(9) };
        read::<2>(bytes, bytes.len() as u64, limits)
    };
    same(&limited(&bytes, HELD).unwrap(), &dragged());
    let refused = limited(&bytes, HELD - 1).unwrap_err();
    let message = "the drags of the checkpoint hold 5 faces, more than 4";
    assert_eq!(refused.to_string(), message);
    // More than the file has, up to the most that memory could.
    let declared = |held| forged_from(&dragged(), |words| words[self::held(2)] = held);
    for held in [HELD as u64 - 1, HELD as u64 + 1, usize::MAX as u64] {
        let refused = limited(&declared(held), usize::MAX).unwrap_err();
        let words = (HEADER + 1 + 2 * 9 + 1) as u128 + 4 * u128::from(held);
        assert!(matches!(refused, LoadError::Length { expected, .. } if expected == 8 * words));
    }
    if usize::BITS < u64::BITS {
        let refused = limited(&declared(u64::MAX), usize::MAX).unwrap_err();
        assert!(matches!(refused, LoadError::Held { held: u64::MAX, .. }));
    }
}

/// The step that would overflow the count is out of reach of the clock.
#[test]
fn a_flow_with_the_most_steps_for_its_time_steps_on() {
    let most = cavity([3, 3]).time().to_bits();
    let mut flow = load::<2>(&forged(|words| words[21] = most)).unwrap();
    let report = flow.step(TimeStep::Cfl(0.5)).unwrap();
    assert_eq!(report.step, most + 1);
    copied(&flow);
}

fn no_wall_leaks<const D: usize>(cells: [usize; D]) {
    let flow = cavity(cells);
    for axis in 0..D {
        for index in indices(cells).filter(|index| index[axis] == 0) {
            let row = index.iter().zip(cells).fold(0, |at, (i, n)| n * at + i);
            let face = axis * cells.iter().product::<usize>() + row;
            let leaking = forged_from(&flow, |words| {
                words[header(D) + 1 + face] = 1e-300_f64.to_bits();
            });
            let refused = load::<D>(&leaking).unwrap_err();
            assert!(matches!(refused, LoadError::Leak { axis: a } if a == axis));
        }
    }
}

#[test]
fn fluid_through_any_face_of_a_wall_is_refused() {
    no_wall_leaks([3, 4]);
    no_wall_leaks([3, 4, 5]);
}

/// A face that is wrong in its twelfth digit, and a flow stored in `f32`.
#[test]
fn a_velocity_with_divergence_is_refused() {
    let nudge = |words: &mut [u64]| {
        let face = &mut words[HEADER + 1 + 4];
        *face = (f64::from_bits(*face) * (1.0 + 1e-11)).to_bits();
    };
    let nudged = forged(nudge);
    let rounded = forged(|words| {
        for face in &mut words[HEADER + 1..][..18] {
            *face = f64::from(f64::from_bits(*face) as f32).to_bits();
        }
    });
    for bytes in [nudged, rounded] {
        let refused = load::<2>(&bytes).unwrap_err();
        let LoadError::Divergence { largest, bound } = refused else {
            panic!("{refused:?}");
        };
        assert!(largest > bound && bound > 0.0);
    }
    // The file is trusted for the potential that its writer removed.
    let trusted = forged(|words| {
        nudge(words);
        words[22] = 1e3_f64.to_bits();
    });
    load::<2>(&trusted).unwrap();
}

/// The rates of this potential overflow, but the rounding in them does not.
#[test]
fn a_divergence_is_refused_whatever_the_size_of_the_grid() {
    let domain = Domain::periodic([3e-145; 2]).unwrap();
    let still = Flow::at_rest(domain, [3, 3], Viscosity::ZERO).unwrap();
    let jet = forged_from(&still, |words| {
        words[22] = 1e18_f64.to_bits();
        words[HEADER + 1 + 4] = 1e153_f64.to_bits();
    });
    let refused = load::<2>(&jet).unwrap_err();
    let LoadError::Divergence { largest, bound } = refused else {
        panic!("{refused:?}");
    };
    assert!((largest / 1e298 - 1.0).abs() < 1e-9, "{largest:e}");
    // 256 units of rounding in `8 potential / h²`.
    assert!((bound / 4.547e295 - 1.0).abs() < 1e-3, "{bound:e}");
}

#[test]
fn opposite_overflows_do_not_hide_a_nonfinite_divergence() {
    let h = 2.0_f64.powi(-300);
    let domain = Domain::periodic([4.0 * h; 2]).unwrap();
    let mut flow = Flow::at_rest(domain, [4, 4], Viscosity::ZERO).unwrap();
    // The volume keeps the energy finite while the two products
    // in every cell overflow with opposite signs.
    flow.velocity.update(|faces| {
        for (i, (a, row)) in faces.rows_mut().enumerate() {
            let speed = [2.0_f64.powi(800), -2.0_f64.powi(799)][a];
            for (j, u) in row.iter_mut().enumerate() {
                *u = if (i + j) % 2 == 0 { speed } else { -speed };
            }
        }
    });
    flow.energy = kinetic_energy(&flow.velocity);
    assert!(flow.energy.is_finite());
    let mut cells = Cells::zeros(flow.velocity.layout()).unwrap();
    divergence(&flow.velocity, &mut cells).unwrap();
    assert!(cells.values().iter().all(|x| x.is_nan()));
    assert_eq!(flow.max_divergence().unwrap(), f64::INFINITY);

    let bytes = saved(&flow);
    let limits = Limits {
        divergence: f64::MAX,
        ..most(16)
    };
    let refused = read::<2>(&bytes[..], bytes.len() as u64, limits).unwrap_err();
    let LoadError::Divergence { largest, bound } = refused else {
        panic!("{refused:?}");
    };
    assert_eq!(largest, f64::INFINITY);
    assert!(bound.is_finite());
}

/// Nothing moves yet, so the lid cannot have left a divergence.
#[test]
fn a_fast_lid_excuses_no_divergence() {
    for speed in [0.0, 1e14] {
        let domain = Domain::cavity([1.0; 2], WallSpeed::new(speed).unwrap()).unwrap();
        let still = Flow::at_rest(domain, [3, 3], Viscosity::new(0.1).unwrap()).unwrap();
        copied(&still);
        let jet = forged_from(&still, |words| {
            words[HEADER + 1 + 4] = 1.0_f64.to_bits();
        });
        let refused = load::<2>(&jet).unwrap_err();
        assert!(matches!(refused, LoadError::Divergence { bound, .. } if bound < 1e-12));
    }
}

/// One face moves, and the file claims that rounding did it.
#[test]
fn no_declared_potential_excuses_more_than_the_caller_does() {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    let still = Flow::at_rest(domain, [3, 3], Viscosity::ZERO).unwrap();
    for potential in [1e12, 1e300, f64::MAX] {
        let jet = forged_from(&still, |words| {
            words[22] = potential.to_bits();
            words[HEADER + 1 + 4] = 1.0_f64.to_bits();
        });
        load::<2>(&jet).unwrap();
        let limited = |divergence| {
            let limits = Limits {
                cells: 9,
                held: 0,
                divergence,
            };
            read::<2>(&jet[..], jet.len() as u64, limits)
        };
        limited(3.0).unwrap();
        for limit in [0.0, 1e-9, 2.9] {
            let refused = limited(limit).unwrap_err();
            let LoadError::Divergence { largest, bound } = refused else {
                panic!("{refused:?}");
            };
            assert_eq!((largest, bound), (3.0, limit));
        }
    }
}

/// The limit is the divergence that the flow has, to the bit.
#[test]
fn a_flow_comes_back_within_its_own_divergence_and_not_below() {
    let flow = cavity([5, 4]);
    let bytes = saved(&flow);
    let limited = |divergence| {
        let limits = Limits {
            cells: 20,
            held: 0,
            divergence,
        };
        read::<2>(&bytes[..], bytes.len() as u64, limits)
    };
    let own = flow.max_divergence().unwrap();
    assert!(own > 0.0);
    same(&limited(own).unwrap(), &flow);
    let refused = limited(own.next_down()).unwrap_err();
    assert!(matches!(refused, LoadError::Divergence { largest, .. } if largest == own));
    for limit in [-1.0, f64::NEG_INFINITY, f64::NAN] {
        let refused = limited(limit).unwrap_err();
        assert!(matches!(refused, LoadError::Limit(l) if l.to_bits() == limit.to_bits()));
    }
}

/// The velocity is only what rounding left of a pure gradient that is gone, so its
/// size says nothing about its divergence.
#[test]
fn a_flow_that_is_only_rounding_comes_back() {
    let domain = Domain::periodic([1.0, 1.0]).unwrap();
    let wave = |axis: usize, x: [f64; 2]| if axis == 0 { (TAU * x[0]).cos() } else { 0.0 };
    for cells in [[8, 8], [211, 3], [7681, 3]] {
        let flow = Flow::new(domain, cells, Viscosity::ZERO, wave).unwrap();
        assert!(fastest(&flow) < 1e-9);
        copied(&flow);
    }
}

/// A step may remove a potential that is the same all along an axis. A transform
/// that gathers the rounding of it in one cell, as some do for a large prime, would
/// leave a divergence there that the reader refuses.
#[test]
fn a_step_along_a_large_prime_count_of_cells_comes_back() {
    let lengths = [7681.0 / 3.0, 1.0];
    let still = WallSpeed::new(0.0).unwrap();
    for domain in [Domain::periodic(lengths), Domain::cavity(lengths, still)] {
        let mut flow = Flow::new(domain.unwrap(), [7681, 3], Viscosity::ZERO, rough).unwrap();
        for _ in 0..3 {
            flow.step(TimeStep::Cfl(0.9)).unwrap();
            copied(&flow);
        }
    }
}

fn every_size_loads<const D: usize>(cells: [usize; D], length: f64) {
    let domain = Domain::cavity([length; D], WallSpeed::new(0.0).unwrap()).unwrap();
    let start =
        |axis: usize, x: [f64; D]| 1e-290 * (7.0 * (x[0] - x[1]) / length).sin() * axis as f64;
    let viscosity = Viscosity::new(1e-3 * length * length).unwrap();
    let mut flow = Flow::new(domain, cells, viscosity, start).unwrap();
    let mut sizes = Vec::new();
    for _ in 0..400 {
        flow.step(TimeStep::Cfl(0.9)).unwrap();
        copied(&flow);
        sizes.push(fastest(&flow));
    }
    let ends = [sizes[0], sizes[399]];
    assert!(ends[0] > 1e-292 && ends[1] < 1e-320, "{ends:?}");
}

/// Subnormal numbers carry fewer digits, down to one.
#[test]
fn a_flow_that_decays_loads_at_every_size() {
    for length in [1.0, 1e100, 1e-100] {
        every_size_loads([4, 5], length);
    }
    // Here the products with `1 / h` are subnormal too, those with `1 / h²` zero.
    every_size_loads([4, 5, 3], 4e3);
}

/// Past the header the source is empty, so whatever is read is a truncation.
#[test]
fn a_huge_shape_is_refused_before_anything_is_reserved_or_read() {
    let shape = |cells: [u64; 2]| {
        let mut bytes = forged(|words| {
            words[3..5].copy_from_slice(&cells);
            words[5] = 1e-9_f64.to_bits();
        });
        bytes.truncate(8 * (HEADER + 1));
        bytes
    };
    let error = |bytes: &[u8], length, cells| read::<2>(bytes, length, most(cells)).unwrap_err();
    // The layout can count these cells. A 64-bit machine could not hold their faces.
    let long = usize::MAX / 128 + 1;
    let bytes = shape([3, long as u64]);
    let length = bytes.len() as u64 + 8 * (6 * long as u64 + 1);
    for limit in [1000, 3 * long - 1] {
        let refused = error(&bytes, length, limit);
        let cells = 3 * long as u128;
        assert!(
            matches!(refused, LoadError::Cells { cells: c, max_cells: m } if (c, m) == (cells, limit))
        );
    }
    let all = usize::MAX;
    for length in [352, length - 1, length + 1, u64::MAX] {
        let refused = error(&bytes, length, all);
        assert!(matches!(refused, LoadError::Length { found, .. } if found == length));
    }
    // A sparse file can have the length. The solver then refuses the grid, on a
    // machine of any size, as one axis is so much shorter than the other.
    let refused = error(&bytes, length, all);
    assert!(matches!(refused, LoadError::Flow(FlowError::Spacing)));
    for cells in [[1 << 33, 1 << 33], [u64::MAX; 2]] {
        let refused = error(&shape(cells), u64::MAX, all);
        let expected = u128::from(cells[0]) * u128::from(cells[1]);
        assert!(matches!(refused, LoadError::Cells { cells: c, .. } if c == expected));
    }
    let endless = forged_from(&cavity([3; 3]), |words| words[3..6].fill(u64::MAX));
    let refused = load::<3>(&endless).unwrap_err();
    assert!(matches!(refused, LoadError::Cells { cells, .. } if cells == u128::MAX));
    let thin = load::<2>(&forged(|words| words[3..5].copy_from_slice(&[1, 9])));
    let expected = LayoutError::Cells { axis: 0, cells: 1 };
    assert!(matches!(thin, Err(LoadError::Flow(FlowError::Layout(e))) if e == expected));
}

/// Invalid header parameters (force, diffusivity, buoyancy, held scalar walls) are refused
/// before reading body bytes or allocating grid buffers.
#[test]
fn invalid_header_parameters_fail_before_reading_body() {
    const FIRST: usize = held(2) + 1;
    let base = warmed();
    let full_len = saved(&base).len() as u64;
    let check = |at: usize, value: f64, expected: &str| {
        let mut bytes = forged_from(&base, |words| words[at] = value.to_bits());
        // Truncate right after the header; if the reader tried to read body bytes it would
        // return `LoadError::Truncated` instead of the header parameter error.
        bytes.truncate(8 * (HEADER + 1));
        let refused = read::<2>(&bytes[..], full_len, most(1000)).unwrap_err();
        assert_eq!(format!("{refused:?}"), expected);
    };

    check(18, f64::NAN, "Flow(Force { axis: 0, value: NaN })");
    check(19, f64::INFINITY, "Flow(Force { axis: 1, value: inf })");
    check(FIRST + 1, -1.0, "Flow(Diffusivity(-1.0))");
    check(FIRST + 1, f64::NAN, "Flow(Diffusivity(NaN))");
    check(
        FIRST + 2,
        f64::NAN,
        "Flow(Buoyancy { axis: 0, value: NaN })",
    );
    check(
        FIRST + 3,
        f64::NEG_INFINITY,
        "Flow(Buoyancy { axis: 1, value: -inf })",
    );
    check(
        FIRST + 9,
        f64::INFINITY,
        "Flow(Scalar(Held { axis: 1, value: inf }))",
    );
}

#[test]
fn v1_distinguishes_absent_fields_from_attached_zero_fields() {
    let bare = cavity([3, 3]);
    let scalar = bare
        .clone()
        .with_scalar(0.0, |_, _| Side::Insulated, |_| 1.0)
        .unwrap();
    let body = |flow: Flow<2>| flow.with_body_force(|_, _| -0.0).unwrap();
    let sourced = scalar.clone().with_scalar_source(|_| -0.0).unwrap();
    for (mask, width, flow) in [
        (0, 2, bare.clone()),
        (1, 3, scalar.clone()),
        (2, 4, body(bare.clone())),
        (3, 5, body(scalar.clone())),
        (5, 4, sourced.clone()),
        (7, 6, body(sourced)),
    ] {
        let bytes = saved(&flow);
        assert_eq!(bytes.len(), (HEADER + 2 + 9 * width) * 8);
        assert_eq!(&bytes[24 * 8..25 * 8], &u64::to_le_bytes(mask));
        let mut restored = copied(&flow);
        assert_eq!(restored.body_force().is_some(), mask & 2 != 0);
        assert_eq!(restored.scalar_source().is_some(), mask & 4 != 0);
        restored.clear_body_force();
        restored.clear_scalar_source();
        assert_eq!(
            saved(&restored),
            saved(if mask & 1 == 0 { &bare } else { &scalar })
        );
    }
}

#[test]
fn unknown_or_orphaned_fields_and_wrong_lengths_fail_before_the_body() {
    let flow = cavity([3, 3]);
    let refused = |mask| {
        let bytes = forged_from(&flow, |words| words[24] = mask);
        read::<2>(&bytes[..8 * (HEADER + 1)], bytes.len() as u64, most(9)).unwrap_err()
    };
    for mask in [4, 6, 8, 15, 1 << 63, u64::MAX] {
        assert!(matches!(refused(mask), LoadError::Fields(bad) if bad == mask));
    }
    assert!(matches!(
        refused(2),
        LoadError::Length {
            expected: 592,
            found: 448
        }
    ));
}

#[test]
fn a_valid_checksum_does_not_admit_invalid_forcing() {
    let flow = warmed()
        .with_scalar_source(|_| 0.125)
        .unwrap()
        .with_body_force(|axis, _| 0.25 + axis as f64)
        .unwrap();
    let source = HEADER + 1 + 4 * HELD + 3 * 9;
    let body = source + 9;
    let bytes = saved(&flow);
    let word = |i: usize| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap());
    assert_eq!(word(source), 0.125_f64.to_bits());
    assert_eq!(word(body + 3), 0.25_f64.to_bits());
    assert_eq!(word(body + 9 + 1), 1.25_f64.to_bits());
    let refused = |at, x: f64| {
        let bytes = forged_from(&flow, |words| words[at] = x.to_bits());
        load::<2>(&bytes).unwrap_err()
    };
    for x in [-0.0, 1.0, f64::NAN] {
        for (at, a) in [(body, 0), (body + 9 + 6, 1)] {
            assert!(matches!(refused(at, x), LoadError::BodyWall { axis } if axis == a));
        }
    }
    for x in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert!(matches!(
            refused(source + 8, x),
            LoadError::Flow(FlowError::ScalarSource(_))
        ));
        assert!(matches!(
            refused(body + 17, x),
            LoadError::Flow(FlowError::Force { axis: 1, .. })
        ));
    }
    let steady = Flow::at_rest(
        Domain::channel([2.0, 1.0]).unwrap(),
        [3, 3],
        Viscosity::ZERO,
    )
    .unwrap()
    .with_scalar(0.0, |_, _| Side::Insulated, |_| 0.0)
    .unwrap()
    .with_scalar_source(|_| 0.0)
    .unwrap();
    let source = HEADER + 1 + 3 * 9;
    let huge = forged_from(&steady, |words| {
        words[source..source + 9].fill(f64::MAX.to_bits());
    });
    assert!(matches!(
        load::<2>(&huge),
        Err(LoadError::Flow(FlowError::ScalarSource(_)))
    ));
}

#[test]
fn sampled_forces_restore_offsets_drag_cursors_and_parallel_steps() {
    fn check<const D: usize>(cells: [usize; D]) {
        let domain = Domain::half_channel([1.0; D]).unwrap();
        let mut flow = Flow::at_rest(domain, cells, Viscosity::new(0.01).unwrap())
            .unwrap()
            .with_force([0.125; D])
            .unwrap()
            .with_drag(|_, _| 0.5, rough)
            .unwrap()
            .with_drag(|_, x| x[0], |_, _| -0.05)
            .unwrap()
            .with_body_force(|a, x| if a == 1 { 1e200 } else { rough(a, x) })
            .unwrap()
            .with_scalar(0.02, |_, _| Side::Flux(-0.01), |x| x[1])
            .unwrap()
            .with_buoyancy([0.25; D])
            .unwrap()
            .with_scalar_source(|x| x[0] - 0.25)
            .unwrap();
        let size = TimeStep::Cfl(0.55);
        flow.step(size).unwrap();
        let mut resumed = copied(&flow);
        resumed.set_threads(3.try_into().unwrap()).unwrap();
        for _ in 0..4 {
            assert_eq!(flow.step(size).unwrap(), resumed.step(size).unwrap());
            assert_eq!(saved(&flow), saved(&resumed));
        }
    }
    check([24, 7]);
    check([16, 5, 6]);
}

#[test]
fn mixed_wall_tags_preserve_the_variant_and_signed_flux_bits() {
    let moving = Boundary::NoSlip([-0.25, -0.0]);
    let slip = Boundary::FreeSlip;
    for (tag, lower, upper) in [
        (2, moving, moving),
        (3, slip, moving),
        (4, moving, slip),
        (5, slip, slip),
    ] {
        let ends = [Ends::Periodic, Ends::Mixed { lower, upper }];
        let domain = Domain::new([1.0; 2], ends).unwrap();
        let side = |_, wall| Side::Flux(if wall == Wall::Lower { -0.0 } else { -0.125 });
        let flow = Flow::at_rest(domain, [4, 5], Viscosity::ZERO)
            .unwrap()
            .with_scalar(0.0, side, |_| 0.5)
            .unwrap();
        let bytes = saved(&flow);
        let word = |i: usize| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap());
        assert_eq!(word(12), tag);
        assert_eq!(word(32), 3);
        assert_eq!(word(33), (-0.0_f64).to_bits());
        assert_eq!(word(34), 3);
        assert_eq!(word(35), (-0.125_f64).to_bits());
        resumes(flow, TimeStep::Fixed(0.01));
    }
}

#[test]
fn unused_free_slip_velocities_and_invalid_fluxes_fail_before_the_body() {
    let domain = Domain::free_slip_channel([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [4, 5], Viscosity::ZERO)
        .unwrap()
        .with_scalar(0.0, |_, _| Side::Flux(0.0), |_| 0.0)
        .unwrap();
    let invalid = |index, value: f64| {
        let bytes = forged_from(&flow, |words| words[index] = value.to_bits());
        read::<2>(&bytes[..8 * (HEADER + 1)], bytes.len() as u64, most(20)).unwrap_err()
    };
    for i in 13..17 {
        for x in [-0.0, 1.0, f64::NAN] {
            assert!(matches!(invalid(i, x), LoadError::Ends { axis: 1 }));
        }
    }
    for i in [33, 35] {
        for x in [f64::NEG_INFINITY, f64::INFINITY, f64::NAN] {
            assert!(matches!(
                invalid(i, x),
                LoadError::Flow(FlowError::Scalar(ScalarError::Flux { axis: 1, .. }))
            ));
        }
    }
}

proptest! {
    #[test]
    fn checksum_verdict_matches_reflected_bits_across_chunks(
        chunks in vec(vec(any::<u8>(), 0..80), 0..12),
        flipped in 0..64_u32,
    ) {
        let mut state = u64::MAX;
        let mut crc = Crc64::EMPTY;
        for chunk in chunks {
            crc.add(&chunk);
            for byte in chunk {
                state ^= u64::from(byte);
                for _ in 0..8 {
                    state = (state >> 1) ^ if state & 1 == 0 { 0 } else { 0xc96c_5795_d787_0f42 };
                }
            }
            prop_assert_eq!(crc.sum(), !state);
        }
        prop_assert!(crc.accepts(!state));
        prop_assert!(!crc.accepts(!state ^ (1 << flipped)));
    }
}

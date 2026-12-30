use std::array::from_fn;

use super::*;
use crate::Axis;
use crate::field::{Initial, StepError};

/// Words of a header in two dimensions, without its checksum.
const HEADER: usize = 15;

const LIMITS: Limits = Limits::new(1000);

/// Values in `[-1, 1]` that differ widely between neighbours.
fn rough<const D: usize>(axis: usize, position: [f64; D]) -> f64 {
    let phase = position.iter().fold(axis as f64, |sum, x| 7.0 * sum + x);
    (1e3 * phase).sin()
}

fn insulator<const D: usize>(_: [f64; D]) -> Medium {
    Medium::new(1.0, 2.0).unwrap()
}

/// Different in every cell.
fn metal<const D: usize>(position: [f64; D]) -> Medium {
    let vary = rough(3, position);
    let medium = Medium::new(1.0 + 0.2 * vary, 2.0 + vary).unwrap();
    medium.with_conductivity(0.1 + 0.1 * vary).unwrap()
}

/// Solvers with every kind of ends, time step and media. `size` gives the largest
/// electric field along each axis from that where a step may just start.
fn solvers<const D: usize>(
    cells: [usize; D],
    electric: [bool; 3],
    size: fn(f64) -> f64,
) -> Vec<Maxwell<D>> {
    let kinds = [Ends::Periodic, Ends::Conducting, Ends::Open];
    let mut solvers = Vec::new();
    for shift in 0..6 {
        // The first three have the same ends on every axis.
        let mixed = usize::from(shift >= 3);
        let setup = Setup::new(
            Domain::new(
                from_fn(|b| 1.0 + 0.3 * b as f64),
                from_fn(|b| kinds[(shift + b * mixed) % 3]),
            ),
            cells,
            [TimeStep::Cfl(0.9), TimeStep::Fixed(0.05)][shift % 2],
            64.0,
            LIMITS,
        )
        .unwrap();
        for media in [insulator as fn([f64; D]) -> Medium, metal] {
            let make = |scale: [f64; 3]| {
                let initial = Initial {
                    electric: |axis: Axis, x| scale[axis.index()] * rough(axis.index(), x),
                    potential: |axis: Axis, x| 0.1 * rough(axis.index() + 3, x),
                };
                Maxwell::with_components(&setup, electric, media, initial).unwrap()
            };
            let limit = make([0.0; 3]).scheme.max_electric;
            solvers.push(make(limit.map(size)));
        }
    }
    solvers
}

/// Runs a check on solvers of all three kinds.
fn every(size: fn(f64) -> f64, mut flat: impl FnMut(Maxwell<2>), deep: impl FnMut(Maxwell<3>)) {
    let (tm, te) = ([false, false, true], [true, true, false]);
    solvers([5, 6], tm, size).into_iter().for_each(&mut flat);
    solvers([5, 6], te, size).into_iter().for_each(&mut flat);
    // Conducting walls one cell apart leave no edge between them.
    solvers([1, 1], te, size).into_iter().for_each(&mut flat);
    solvers([3, 4, 5], [true; 3], size)
        .into_iter()
        .for_each(deep);
}

fn saved<const D: usize>(solver: &Maxwell<D>) -> Vec<u8> {
    let mut bytes = Vec::new();
    write(solver, &mut bytes).unwrap();
    bytes
}

fn load<const D: usize>(bytes: &[u8]) -> Result<Maxwell<D>, LoadError> {
    read(bytes, bytes.len() as u64, LIMITS)
}

/// Asserts equal setups, media, clocks, fields and energies, all to the bit.
fn same<const D: usize>(one: &Maxwell<D>, other: &Maxwell<D>) {
    // `Debug` prints every parameter so that it reads back exactly.
    assert_eq!(format!("{one:?}"), format!("{other:?}"));
    assert_eq!(one.energy.to_bits(), other.energy.to_bits());
    assert_eq!(one.ready, other.ready);
    assert!(saved(one) == saved(other));
}

/// With 1, 2 and 4 V/m on the edges halfway between two walls.
fn small() -> Maxwell<2> {
    let setup = Setup::new(
        Domain::new([2.0, 3.0], [Ends::Conducting, Ends::Periodic]),
        [2, 3],
        TimeStep::Fixed(0.5),
        8.0,
        LIMITS,
    )
    .unwrap();
    let initial = Initial {
        electric: |_, [_, y]: [f64; 2]| 2_f64.powi(y as i32),
        potential: |_, _| 0.0,
    };
    Maxwell::tm(&setup, |_| Medium::new(1.0, 4.0).unwrap(), initial).unwrap()
}

fn words(bytes: &[u8]) -> Vec<u64> {
    let words = bytes.as_chunks().0.iter().copied();
    words.map(u64::from_le_bytes).collect()
}

/// `small()` as a faulty writer leaves it: some words are wrong and all checksums
/// right. Words count without checksums, so the medium follows the header.
fn forged(change: impl FnOnce(&mut Vec<u64>)) -> Vec<u8> {
    let mut words = words(&saved(&small()));
    for checksum in [words.len() - 1, HEADER + 4, HEADER] {
        words.remove(checksum);
    }
    change(&mut words);
    let mut out = Writer {
        out: Vec::new(),
        crc: Crc64::EMPTY,
    };
    for (at, &word) in words.iter().enumerate() {
        if [HEADER, HEADER + 3].contains(&at) {
            out.seal().unwrap();
        }
        out.integers([word]).unwrap();
    }
    out.seal().unwrap();
    out.out
}

/// Worked out from the docs of the format and from Faraday's law, not by this
/// writer. The checksums come from another program.
#[test]
fn the_format_has_exactly_these_bytes() {
    let number = f64::to_bits;
    let header = [
        [1, 2, 4, 2, 3].to_vec(),
        [2.0, 3.0].map(number).to_vec(),
        [1, 0, 0].to_vec(),
        [0.5, 8.0].map(number).to_vec(),
        [0, 1, 0x0e54_edd8_4267_fab1].to_vec(),
    ];
    let medium = [
        [1.0, 4.0, 0.0].map(number).to_vec(),
        [0x6cef_07db_3046_f74f].to_vec(),
    ];
    // The flux after a quarter of a second, from the differences along y and x.
    let fields = [
        [1.0, 2.0, 4.0].map(number).to_vec(),
        [-0.25, -0.5, 0.75].map(number).to_vec(),
        [0.25, 0.5, 1.0, -0.25, -0.5, -1.0].map(number).to_vec(),
        [0x4f63_cadd_f378_9c77].to_vec(),
    ];
    let expected = [header.concat(), medium.concat(), fields.concat()].concat();
    let bytes = saved(&small());
    assert_eq!(bytes[..8], *b"\x89MAXWEL\n");
    assert_eq!(words(&bytes)[1..], expected);
    same(&load::<2>(&bytes).unwrap(), &small());
}

#[test]
fn every_number_bit_reaches_the_wire_and_the_next_checksum() {
    let bits = [(-0.0_f64).to_bits(), 1, 0x7ff0_0000_0000_0001, u64::MAX];
    let mut output = Writer {
        out: Vec::new(),
        crc: Crc64::EMPTY,
    };
    output.numbers(bits.map(f64::from_bits)).unwrap();
    output.seal().unwrap();
    output.seal().unwrap();
    output.integers([0]).unwrap();
    output.seal().unwrap();

    let wire = output.out.as_slice();
    assert_eq!(&wire[..32], &bits.map(u64::to_le_bytes).concat());
    assert_eq!(wire[32..40], wire[40..48]);
    let mut crc = Crc64::EMPTY;
    crc.add(&wire[..32]);
    crc.add(&wire[48..56]);
    assert_eq!(wire[56..], crc.sum().to_le_bytes());

    let mut input = Reader {
        source: wire,
        crc: Crc64::EMPTY,
    };
    assert_eq!(input.numbers::<4>().unwrap().map(f64::to_bits), bits);
    input.check().unwrap();
    input.check().unwrap();
    assert_eq!(input.integers::<1>().unwrap(), [0]);
    input.check().unwrap();
    assert!(input.source.is_empty());
}

#[test]
fn a_loaded_solver_steps_to_the_bits_of_one_that_never_stopped() {
    fn resumes<const D: usize>(mut solver: Maxwell<D>) {
        let antenna = solver.antenna(|axis, x| rough(axis.index(), x)).unwrap();
        for stops in 0..3 {
            assert_eq!(solver.steps(), 6 * stops);
            let mut copy = load::<D>(&saved(&solver)).unwrap();
            same(&copy, &solver);
            for _ in 0..3 {
                assert_eq!(copy.step().unwrap(), solver.step().unwrap());
                let driven = [&mut copy, &mut solver].map(|s| s.drive(&antenna, 0.3).unwrap());
                assert_eq!(driven[0], driven[1]);
            }
            same(&copy, &solver);
            assert_eq!(copy.max_net_flux(), 0.0);
        }
    }
    every(|_| 1.0, resumes, resumes);
}

/// A step may leave fields from which no other starts.
#[test]
fn the_largest_fields_that_a_step_leaves_come_back_with_its_refusal() {
    let mut refused = 0;
    let mut count = |error| refused += i32::from(error);
    fn resumes<const D: usize>(mut solver: Maxwell<D>) -> bool {
        for _ in 0..4 {
            let done = solver.step();
            let mut copy = load::<D>(&saved(&solver)).unwrap();
            same(&copy, &solver);
            if let Err(error) = done {
                assert_eq!(copy.step().unwrap_err(), error);
                return true;
            }
        }
        false
    }
    let mut errors = Vec::new();
    every(
        |limit| limit,
        |s| errors.push(resumes(s)),
        |s| count(resumes(s)),
    );
    errors.into_iter().for_each(count);
    assert!(refused > 10, "{refused}");
}

#[test]
fn a_step_can_triple_the_largest_electric_field_and_still_be_saved() {
    // The electric field is uniform at its limit. The four fluxes around one edge are
    // at theirs too, all in the direction in which they add to it.
    let make = |field: f64, potential: f64| {
        let setup = Setup::new(
            Domain::periodic([4.0, 4.0]),
            [4, 4],
            TimeStep::Cfl(1.0_f64.next_down()),
            1.0,
            LIMITS,
        )
        .unwrap();
        let initial = Initial {
            electric: |_, _| field,
            potential: |_, x| if x == [2.0, 2.0] { potential } else { 0.0 },
        };
        Maxwell::tm(&setup, insulator, initial).unwrap()
    };
    let limit = make(0.0, 0.0).scheme.max_electric[2];
    let mut solver = make(0.999 * limit, 0.999);
    solver.step().unwrap();
    let largest = solver.electric(Axis::Z, [2, 2]).unwrap();
    assert!(largest > 2.99 * limit, "{largest} {limit}");
    let mut back = load::<2>(&saved(&solver)).unwrap();
    same(&back, &solver);
    assert_eq!(back.step(), solver.step());
    assert!(back.step().is_err());

    // The largest current adds a half to that.
    let mut driven = make(limit, 1.0);
    let antenna = driven.antenna(|_, _| -1.0).unwrap();
    let Err(StepError::Current { limit: most, .. }) = driven.drive(&antenna, f64::MAX) else {
        panic!("the current has no limit");
    };
    driven.drive(&antenna, most).unwrap();
    let largest = driven.electric(Axis::Z, [2, 2]).unwrap();
    assert!((largest / limit - 3.5).abs() < 1e-12, "{largest} {limit}");
    same(&load::<2>(&saved(&driven)).unwrap(), &driven);
}

#[test]
fn every_cut_and_every_changed_byte_is_refused() {
    let bytes = saved(&small());
    assert_eq!(bytes.len(), 8 * (HEADER + 1 + 4 + 12 + 1));
    for cut in 0..bytes.len() {
        load::<2>(&bytes[..cut]).unwrap_err();
        // The file shrinks after its length was read.
        let shrunk = read::<2>(&bytes[..cut], bytes.len() as u64, LIMITS);
        assert!(matches!(shrunk, Err(LoadError::Truncated)), "{cut}");
    }
    let longer = [&bytes[..], &[0]].concat();
    assert!(matches!(load::<2>(&longer), Err(LoadError::Length { .. })));
    let mut changed = bytes.clone();
    for at in 0..bytes.len() {
        for flip in 1..=u8::MAX {
            changed[at] = bytes[at] ^ flip;
            let refused = load::<2>(&changed).unwrap_err();
            let expected = match at / 8 {
                0 => matches!(refused, LoadError::Magic),
                1 => matches!(refused, LoadError::Format(_)),
                2 => matches!(refused, LoadError::Dimension { .. }),
                _ => matches!(refused, LoadError::Checksum),
            };
            assert!(expected, "byte {at} ^ {flip}: {refused:?}");
        }
        changed[at] = bytes[at];
    }
}

#[test]
fn the_header_alone_decides_the_length_before_reading_any_medium() {
    fn check<const D: usize>(solver: Maxwell<D>) {
        let bytes = saved(&solver);
        let header = &bytes[..8 * (10 + 3 * D)];
        let size = bytes.len() as u64;
        for length in [0, size - 1, size + 1, size + 8, u64::MAX] {
            let result = read::<D>(header, length, LIMITS);
            assert!(matches!(
                result,
                Err(LoadError::Length { expected, found })
                    if expected == u128::from(size) && found == length
            ));
        }
        let truncated = read::<D>(header, size, LIMITS);
        assert!(matches!(truncated, Err(LoadError::Truncated)));
    }
    every(|_| 0.0, check, check);
}

#[cfg(target_pointer_width = "64")]
#[test]
fn a_periodic_frame_larger_than_a_u64_does_not_wrap() {
    // Six fields and three medium words per cell. The padded grid fits, the file does not.
    let cells = 1_u64 << 58;
    let mut header = Writer {
        out: Vec::new(),
        crc: Crc64::EMPTY,
    };
    header
        .integers([MAGIC, FORMAT, 3, 7, 1 << 20, 1 << 19, 1 << 19])
        .unwrap();
    header.numbers([1.0; 3]).unwrap();
    header.integers([0, 0, 0, 1]).unwrap();
    header.numbers([0.5, 1.0]).unwrap();
    header.integers([0, cells]).unwrap();
    header.seal().unwrap();

    let size = 8 * (21 + 9 * u128::from(cells));
    let length = size as u64;
    let limits = Limits::new(cells as usize);
    let result = read::<3>(&header.out[..], length, limits);
    assert!(matches!(
        result,
        Err(LoadError::Length { expected, found }) if expected == size && found == length
    ));
}

#[test]
fn high_bits_cannot_alias_a_valid_header_word() {
    for bit in 3..64 {
        let high = 1_u64 << bit;
        for at in [3, 8, 10, 14] {
            let bytes = forged(|words| words[at] |= high);
            let error = load::<2>(&bytes).unwrap_err();
            let rejected = match at {
                3 => matches!(error, LoadError::Components(word) if word == high | 4),
                8 => matches!(error, LoadError::Ends { axis: Axis::X }),
                10 => matches!(error, LoadError::TimeStep(word) if word == high),
                _ => matches!(error, LoadError::Media(word) if word == high | 1),
            };
            assert!(rejected, "word {at}, bit {bit}: {error:?}");
        }
    }
}

#[test]
fn each_faulty_word_has_its_own_error() {
    let refused = |at: usize, word: u64| {
        let error = load::<2>(&forged(|words| words[at] = word)).unwrap_err();
        format!("{error:?}")
    };
    let number = |at, value: f64| refused(at, value.to_bits());
    let field = |error: FieldError| format!("{:?}", LoadError::Field(error));
    let nan = f64::NAN;

    assert_eq!(refused(3, 3), "Length { expected: 288, found: 264 }");
    assert_eq!(refused(3, 7), "Components(7)");
    assert_eq!(refused(3, 1 << 63 | 4), "Components(9223372036854775812)");
    assert_eq!(refused(4, 0), field(FieldError::Cells { axis: Axis::X }));
    let limit = LIMITS.cells();
    for cells in [334, 1 << 32, 1 << 62, u64::MAX] {
        assert_eq!(refused(4, cells), field(FieldError::Capacity { limit }));
    }
    assert_eq!(number(7, nan), field(FieldError::Length { axis: Axis::Y }));
    assert_eq!(refused(8, 3), "Ends { axis: X }");
    assert_eq!(refused(10, 2), "TimeStep(2)");
    assert!(number(11, 2.0).starts_with("Field(TimeStep"));
    assert!(number(11, nan).starts_with("Field(TimeStep"));
    assert_eq!(number(12, nan), field(FieldError::MaxInduction));
    assert_eq!(refused(13, MOST_STEPS + 1), "Steps(9007199254740993)");
    assert_eq!(refused(14, 0), "Media(0)");
    assert_eq!(refused(14, 2), "Media(2)");
    assert_eq!(refused(14, 6), "Length { expected: 384, found: 264 }");
    let conductivities = [-1.0, -0.0, 1e-310].map(|value| (17, value));
    for (at, value) in [(15, 0.0), (16, nan)].into_iter().chain(conductivities) {
        assert_eq!(number(at, value), field(FieldError::Medium));
    }
    for value in [nan, f64::INFINITY, -1e3] {
        assert_eq!(number(18, value), "Electric { axis: Z }");
    }
    // The bound of 8 T makes a quantum of 2^-45 Wb and an exact range of 128 Wb.
    for value in [nan, -0.0, 0.25 + 2_f64.powi(-46), 128.5, -1e300] {
        assert_eq!(number(21, value), "Flux { axis: X }", "{value}");
        assert_eq!(number(24, value), "Flux { axis: Y }", "{value}");
    }
    let net = number(24, 0.25 + 2_f64.powi(-45));
    assert_eq!(net, format!("NetFlux {{ largest: {:?} }}", 2_f64.powi(-45)));
}

/// The step back also has to end where fluxes add exactly, up to 128 Wb here.
/// The bound of 8 T has to hold before the last step, or at time zero if there was none.
#[test]
fn a_field_that_no_step_leaves_is_refused() {
    let quantum = 2_f64.powi(-45);
    // Both fluxes across y close in themselves. The field between them has added a half of
    // itself to the first one in a step, and a quarter in the half step from time zero.
    let through = |steps: u64, flux: f64, electric: f64| {
        let bytes = forged(|words| {
            words[13] = steps;
            words[18..21].fill(electric.to_bits());
            words[21..24].fill(0);
            words[24..27].fill(flux.to_bits());
            words[27..30].fill((-flux).to_bits());
        });
        load::<2>(&bytes).map(|solver| {
            assert_eq!(saved(&solver), bytes);
            solver.max_net_flux()
        })
    };
    for (steps, most, electric) in [
        (0, 8.0, 0.0),
        (0, 8.25, 1.0),
        (0, 7.75, -1.0),
        (1, 8.0, 0.0),
        (1, 8.5, 1.0),
        (1, 7.5, -1.0),
        (MOST_STEPS, 8.5, 1.0),
        // The largest electric fields.
        (0, 12.0, 16.0),
        (1, 36.0, 56.0),
    ] {
        assert_eq!(through(steps, most, electric).unwrap(), 0.0);
        let refused = through(steps, most + quantum, electric).unwrap_err();
        assert!(
            matches!(refused, LoadError::Flux { axis: Axis::Y }),
            "{refused:?}"
        );
    }
    for (steps, electric) in [(0, 16.0_f64.next_up()), (1, 56.000_001), (1, 64.0)] {
        let refused = through(steps, 0.0, electric).unwrap_err();
        assert!(
            matches!(refused, LoadError::Electric { axis: Axis::Z }),
            "{refused:?}"
        );
    }
}

/// Loads a copy of a solver with these values on its edges and then its faces.
fn refilled<const D: usize>(
    mut solver: Maxwell<D>,
    steps: u64,
    values: impl IntoIterator<Item = f64>,
) -> Result<Maxwell<D>, LoadError> {
    let mut values = values.into_iter();
    let fill = |row: &mut [f64]| {
        row.fill_with(|| values.next().unwrap());
        Ok::<(), LoadError>(())
    };
    solver.fields.fill(&solver.setup.grid, fill).unwrap();
    assert!(values.next().is_none());
    solver.steps = steps;
    let bytes = saved(&solver);
    let restored = load::<D>(&bytes)?;
    assert_eq!(saved(&restored), bytes);
    Ok(restored)
}

/// Every edge adds to the flux around which it runs. A step may start from 2 V/m and
/// 1 Wb, and leaves at most 7 V/m and 15 Wb.
#[test]
fn a_checkerboard_beyond_what_a_step_leaves_is_refused() {
    let board = |electric: f64, flux: f64| {
        let setup = Setup::new(
            Domain::periodic([2.0; 2]),
            [2; 2],
            TimeStep::Fixed(0.5),
            1.0,
            LIMITS,
        )
        .unwrap();
        let still = Initial {
            electric: |_, _| 0.0,
            potential: |_, _| 0.0,
        };
        let vacuum = |_| Medium::new(1.0, 1.0).unwrap();
        let solver = Maxwell::te(&setup, vacuum, still).unwrap();
        let sizes = [-electric, electric, flux];
        let values = sizes.map(|size| [size, -size, -size, size]);
        refilled(solver, 1, values.into_iter().flatten())
    };
    board(7.0, 15.0).unwrap();
    // Of the last the electric field is within its margin for rounding, and the flux
    // before the step was 1 Wb.
    let little = 2_f64.powi(-38);
    for (electric, flux) in [(7.0, 15.0 + little), (7.0 + little, 15.0 + 2.0 * little)] {
        let error = board(electric, flux).unwrap_err();
        assert!(
            matches!(error, LoadError::Flux { axis: Axis::Z }),
            "{error:?}"
        );
    }
    for (electric, flux) in [(8.0, 16.0), (8.0, 15.0), (7.000_001, 14.0)] {
        let error = board(electric, flux).unwrap_err();
        assert!(
            matches!(error, LoadError::Electric { axis: Axis::X }),
            "{error:?}"
        );
    }
}

/// Flux across `axis` alone, one quantum through every face, in a box with these ends.
fn constant<const D: usize>(
    cells: [usize; D],
    ends: [Ends; D],
    electric: [bool; 3],
    axis: usize,
) -> Result<Maxwell<D>, LoadError> {
    let setup = Setup::new(
        Domain::new([1.0; D], ends),
        cells,
        TimeStep::Cfl(0.5),
        1.0,
        LIMITS,
    )
    .unwrap();
    let still = Initial {
        electric: |_, _| 0.0,
        potential: |_, _| 0.0,
    };
    let solver = Maxwell::with_components(&setup, electric, insulator, still).unwrap();
    let grid = solver.setup.grid;
    let edges = solver.fields.edges(&grid).map(|(_, row)| row.len()).sum();
    let unit = solver.scheme.quantum.unit();
    let faces = solver.fields.faces(&grid);
    let fluxes = faces.flat_map(|(across, row)| {
        let flux = if across == axis { unit } else { 0.0 };
        vec![flux; row.len()]
    });
    let values: Vec<f64> = vec![0.0; edges].into_iter().chain(fluxes).collect();
    refilled(solver, 0, values)
}

#[test]
fn thin_sections_preserve_the_flux_constraints_across_restart() {
    fn check(axes: [(Ends, usize); 3]) {
        let setup = Setup::new(
            Domain::new([0.5, 1.0, 2.0], axes.map(|(ends, _)| ends)),
            axes.map(|(_, cells)| cells),
            TimeStep::Cfl(0.75),
            64.0,
            LIMITS,
        )
        .unwrap();
        let initial = Initial {
            electric: |axis: Axis, x| rough(axis.index(), x),
            potential: |axis: Axis, x| 0.1 * rough(axis.index() + 3, x),
        };
        let mut solver = Maxwell::new(&setup, metal, initial).unwrap();
        // Enumerate physical plane identities independently of the grid predicates.
        // The two walls have the same fixed value, and a periodic seam is one plane.
        let planes = axes.map(|(ends, n)| {
            (0..=n)
                .map(|i| match ends {
                    Ends::Periodic => Some(i % n),
                    Ends::Conducting if i == 0 || i == n => None,
                    _ => Some(i),
                })
                .collect::<Vec<_>>()
        });
        let closes = AXES.map(|normal| {
            AXES.into_iter()
                .all(|a| a == normal || planes[a].first() == planes[a].last())
        });
        let carries = AXES.map(|normal| {
            planes[normal].iter().any(Option::is_some)
                && AXES
                    .into_iter()
                    .any(|a| a != normal && planes[a].windows(2).any(|pair| pair[0] != pair[1]))
        });
        for axis in AXES {
            assert_eq!(
                solver.setup.grid.closes_flux(axis),
                closes[axis],
                "{axes:?} {axis}"
            );
            assert_eq!(
                solver.setup.grid.carries_flux(axis),
                carries[axis],
                "{axes:?} {axis}"
            );
        }
        for _ in 0..3 {
            assert_eq!(solver.max_net_flux(), 0.0, "{axes:?}");
            let grid = &solver.setup.grid;
            let totals = solver.fields.total_flux(grid, &solver.scheme);
            for (axis, total) in totals.into_iter().enumerate() {
                if closes[axis] {
                    assert_eq!(total, 0, "{axes:?} {axis}");
                }
            }
            for (axis, row) in solver.fields.faces(grid) {
                if !carries[axis] {
                    assert!(row.iter().all(|&f| f == 0.0), "{axes:?} {axis}");
                }
            }
            let mut copy = load::<3>(&saved(&solver)).unwrap();
            assert_eq!(copy.step().unwrap(), solver.step().unwrap());
            same(&copy, &solver);
        }
    }

    let choices = [Ends::Open, Ends::Conducting, Ends::Periodic]
        .map(|e| [(e, 1), (e, 2)])
        .concat();
    for &x in &choices {
        for &y in &choices {
            for &z in &choices {
                check([x, y, z]);
            }
        }
    }
}

#[test]
fn a_flux_that_no_potential_has_is_refused() {
    let (tm, te) = ([false, false, true], [true, true, false]);
    let refused = |loaded: Option<LoadError>, axis| {
        let error = loaded.unwrap();
        assert!(
            matches!(error, LoadError::TotalFlux { axis: a } if a.index() == axis),
            "{error:?}"
        );
    };
    for n in [1, 3] {
        for (electric, axis) in [(tm, 0), (tm, 1), (te, 2)] {
            let through = |ends| constant([n, 4], ends, electric, axis);
            refused(through([Ends::Periodic; 2]).err(), axis);
            // An opening beside the flux takes up the potential around it.
            let mut ends = [Ends::Periodic; 2];
            ends[(axis + 1) % 3 % 2] = Ends::Open;
            through(ends).unwrap();
        }
        for axis in 0..3 {
            let through = |ends| constant([n, 2, 3], ends, [true; 3], axis);
            refused(through([Ends::Periodic; 3]).err(), axis);
            let mut ends = [Ends::Conducting; 3];
            ends[axis] = Ends::Periodic;
            refused(through(ends).err(), axis);
            ends[(axis + 1) % 3] = Ends::Open;
            through(ends).unwrap();
        }
    }
}

#[test]
fn a_flux_far_below_one_quantum_is_not_zero() {
    // A bound of `2^49` Wb makes a quantum of 2 Wb, of which this rounds to none.
    for flux in [f64::from_bits(1), f64::MIN_POSITIVE, 1.0] {
        let bytes = forged(|words| {
            words[12] = 2_f64.powi(49).to_bits();
            words[18..30].fill(0);
            words[21] = flux.to_bits();
        });
        let refused = load::<2>(&bytes).unwrap_err();
        assert!(
            matches!(refused, LoadError::Flux { axis: Axis::X }),
            "{refused:?}"
        );
    }
}

/// Checksums that fit let any value through to the checks behind them.
#[test]
fn no_words_make_the_reader_or_the_next_step_panic() {
    let special = [0.0, -0.0, 1.0, -1.0, 1e-160, 1e160, f64::MAX, f64::NAN];
    let mut state = 1_u64;
    let mut random = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state.rotate_left(17)
    };
    let mut loaded = 0;
    for _ in 0..50_000 {
        let bytes = forged(|words| {
            for _ in 0..1 + random() % 3 {
                let at = 3 + random() as usize % (words.len() - 3);
                words[at] = match random() % 4 {
                    0 => random(),
                    1 => random() % 12,
                    2 => u64::MAX - random() % 2,
                    _ => special[random() as usize % 8].to_bits(),
                };
            }
        });
        if let Ok(mut solver) = load::<2>(&bytes) {
            loaded += 1;
            assert_eq!(saved(&solver), bytes);
            assert_eq!(solver.max_net_flux(), 0.0);
            assert!(solver.energy().is_finite());
            if let Ok(report) = solver.step() {
                assert!(report.energy().residual().is_finite());
                assert_eq!(solver.max_net_flux(), 0.0);
            }
        }
    }
    assert!(loaded > 100, "{loaded}");
}

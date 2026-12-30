use std::array::from_fn;

use max::Axis;
use max::field::{Domain, Ends, FieldError, Initial, Limits, Maxwell, Medium, Setup, TimeStep};

use crate::{bits, driven, indices, noise, setup, uniform};

/// One value for every axis and every edge of a grid of at most 8 cells a side.
fn table() -> impl Fn(usize, [usize; 3]) -> f64 {
    let mut value = noise(1.0);
    let values: Vec<f64> = (0..3 * 512).map(|_| value()).collect();
    move |axis, [i, j, k]| values[axis + 3 * (i + 8 * (j + 8 * k))]
}

/// The cell of an edge, from its centre.
fn index<const D: usize>(setup: &Setup<D>, position: [f64; D]) -> [usize; D] {
    // Positions along an axis are whole or halfway between.
    from_fn(|b| (position[b] / setup.domain().lengths[b] * setup.cells()[b] as f64 + 0.25) as usize)
}

#[test]
fn reduced_modes_sample_the_same_components_for_fields_and_sources() {
    let setup = setup(Domain::cavity([1.0; 2]), [4, 4]);
    for (tm, expected) in [(true, [false, false, true]), (false, [true, true, false])] {
        let mut electric = [false; 3];
        let mut potential = [false; 3];
        let mut current = [false; 3];
        let initial = Initial {
            electric: |axis: Axis, _| {
                electric[axis.index()] = true;
                0.0
            },
            potential: |axis: Axis, _| {
                potential[axis.index()] = true;
                0.0
            },
        };
        let solver = if tm {
            Maxwell::tm(&setup, uniform, initial)
        } else {
            Maxwell::te(&setup, uniform, initial)
        }
        .unwrap();
        solver
            .antenna(|axis, _| {
                current[axis.index()] = true;
                0.0
            })
            .unwrap();
        assert_eq!([electric, potential, current], [expected; 3]);
    }
}

#[test]
fn turning_the_axes_turns_the_fields_and_nothing_else() {
    let table = table();
    let (lengths, cells) = ([1.0, 0.7, 2.3], [4, 5, 6]);
    let ends = [Ends::Periodic, Ends::Conducting, Ends::Open];
    let run = |turn: usize| {
        let domain = Domain::new(
            from_fn(|b| lengths[(b + turn) % 3]),
            from_fn(|b| ends[(b + turn) % 3]),
        );
        let setup =
            setup(domain, from_fn(|b| cells[(b + turn) % 3])).with_step(TimeStep::Fixed(0.1));
        // Back to where the edge was before the turn.
        let old = |index: [usize; 3]| from_fn(|b| index[(b + 3 - turn) % 3]);
        let initial = driven(|axis, x| table((axis.index() + turn) % 3, old(index(&setup, x))));
        let mut solver = Maxwell::new(&setup, uniform, initial).unwrap();
        for _ in 0..100 {
            solver.step().unwrap();
        }
        let mut fields = Vec::new();
        for cell in indices(cells) {
            let turned = from_fn(|b| cell[(b + turn) % 3]);
            for axis in Axis::ALL {
                let axis = Axis::ALL[(axis.index() + 3 - turn) % 3];
                fields.push(solver.electric(axis, turned).unwrap());
                fields.push(solver.induction(axis, turned).unwrap());
            }
        }
        bits(&fields)
    };
    let still = run(0);
    assert_eq!(still, run(1));
    assert_eq!(still, run(2));
}

#[test]
fn a_box_one_cell_deep_is_a_tm_and_a_te_solver() {
    let table = table();
    // Spacings of 1.1 and 1.3, so that the largest faces of all three solvers lie
    // within the same power of two and the fluxes on one lattice.
    let lengths = [6.6, 9.1];
    for ends in [Ends::Periodic, Ends::Conducting, Ends::Open] {
        let flat = setup(Domain::new(lengths, [ends; 2]), [6, 7]).with_step(TimeStep::Fixed(1.1));
        let deep = Setup::new(
            Domain::new([lengths[0], lengths[1], 1.0], [ends, ends, Ends::Periodic]),
            [6, 7, 1],
            flat.step(),
            flat.max_induction(),
            flat.limits(),
        )
        .unwrap();
        let sample = |axis: Axis, x| {
            let [i, j] = index(&flat, x);
            table(axis.index(), [i, j, 0])
        };
        let mut tm = Maxwell::tm(&flat, uniform, driven(sample)).unwrap();
        let mut te = Maxwell::te(&flat, uniform, driven(sample)).unwrap();
        let mut whole = Maxwell::new(
            &deep,
            uniform,
            driven(|axis, [x, y, _]| sample(axis, [x, y])),
        )
        .unwrap();
        for _ in 0..100 {
            let parts = tm.step().unwrap().energy().after() + te.step().unwrap().energy().after();
            let energy = whole.step().unwrap().energy().after();
            assert!((parts - energy).abs() < 1e-13 * energy);
        }
        for [i, j] in indices([6, 7]) {
            for axis in Axis::ALL {
                let (e, b) = if axis == Axis::Z {
                    (&tm, &te)
                } else {
                    (&te, &tm)
                };
                let electric = whole.electric(axis, [i, j, 0]).unwrap();
                assert_eq!(e.electric(axis, [i, j]), Some(electric));
                assert_eq!(b.electric(axis, [i, j]), Some(0.0));
                let induction = whole.induction(axis, [i, j, 0]).unwrap();
                assert_eq!(b.induction(axis, [i, j]), Some(induction));
                assert_eq!(e.induction(axis, [i, j]), Some(0.0));
            }
        }
    }
}

#[test]
fn faces_that_can_carry_no_flux_leave_its_unit_alone() {
    // A box one cell thick between walls, whose large faces are the walls. In it the
    // field across is that of a plane one metre deep.
    let table = table();
    let (lengths, cells) = ([6.0e6, 4.1e6], [5, 4]);
    let plane = setup(Domain::periodic(lengths), cells).with_step(TimeStep::Fixed(1.0));
    let thin = setup(
        Domain::new(
            [1.0, lengths[0], lengths[1]],
            [Ends::Conducting, Ends::Periodic, Ends::Periodic],
        ),
        [1, cells[0], cells[1]],
    )
    .with_step(plane.step());
    let sample = |x| {
        let [i, j] = index(&plane, x);
        table(2, [i, j, 0])
    };
    let mut tm = Maxwell::tm(&plane, uniform, driven(|_, x| sample(x))).unwrap();
    let across = |axis, [_, y, z]: [f64; 3]| if axis == Axis::X { sample([y, z]) } else { 0.0 };
    let mut whole = Maxwell::new(&thin, uniform, driven(across)).unwrap();
    let mut most = 0.0_f64;
    for _ in 0..100 {
        tm.step().unwrap();
        whole.step().unwrap();
    }
    for [i, j] in indices(cells) {
        let cell = [0, i, j];
        assert_eq!(whole.electric(Axis::X, cell), tm.electric(Axis::Z, [i, j]));
        assert_eq!(
            whole.induction(Axis::Y, cell),
            tm.induction(Axis::X, [i, j])
        );
        assert_eq!(
            whole.induction(Axis::Z, cell),
            tm.induction(Axis::Y, [i, j])
        );
        most = most.max(tm.induction(Axis::X, [i, j]).unwrap().abs());
    }
    assert!(most > 1e-6, "{most}");
}

/// Powers of two by which to scale a problem.
#[derive(Debug, Clone, Copy)]
struct Scale {
    length: i32,
    permittivity: i32,
    permeability: i32,
    induction: i32,
}

/// Of an axis and a position.
type Sample<'a, const D: usize> = &'a dyn Fn(Axis, [f64; D]) -> f64;

/// From a position to the medium there.
type Media<'a, const D: usize> = &'a dyn Fn([f64; D]) -> Medium;

/// One of the constructors.
type Make<const D: usize> =
    fn(&Setup<D>, Media<D>, Initial<Sample<D>, Sample<D>>) -> Result<Maxwell<D>, FieldError>;

/// What stays the same at any scale.
#[derive(Debug, Clone, Copy)]
struct Problem {
    ends: Ends,
    /// Whether the medium differs from cell to cell, and whether some conduct.
    varied: bool,
    conducts: bool,
    /// Of the fields, from the most that a step starts from.
    size: f64,
    /// The time step in powers of two from the stability limit.
    slow: i32,
}

/// What a few steps of a small problem compute, scaled back.
#[derive(Debug)]
struct Outcome {
    fields: Vec<f64>,
    energies: Vec<f64>,
    losses: Vec<f64>,
    /// Whether the energies are so small that `f64` may not hold them.
    faint: bool,
}

fn scaled<const D: usize>(
    make: Make<D>,
    scale: Scale,
    problem: Problem,
) -> Result<Outcome, FieldError> {
    let Problem {
        ends, size, slow, ..
    } = problem;
    let two = |exponent: i32| 2_f64.powi(exponent / 2) * 2_f64.powi(exponent - exponent / 2);
    let time = scale.length + (scale.permittivity + scale.permeability) / 2;
    // A slow step starts from a field that is as much larger.
    let electric = scale.induction + scale.length - time - slow;
    // In two dimensions the depth of one metre stays.
    let energy = scale.permittivity + 2 * electric + D as i32 * scale.length;

    let table = table();
    let setup = Setup::new(
        Domain::new(
            from_fn(|b| [2.0, 3.3, 1.7][b] * two(scale.length)),
            [ends; D],
        ),
        from_fn(|b| [2, 3, 2][b]),
        TimeStep::Cfl(0.9 * two(slow)),
        1.3 * two(scale.induction),
        Limits::new(1 << 16),
    )?;
    // Conductors lose much of the field in a step, however slow.
    let conductivity = scale.permittivity - time - slow;
    // Openings conduct as well.
    let opening = (ends == Ends::Open).then_some(scale.permittivity - time);
    let conductor = problem.conducts.then_some(conductivity);
    // Changes the electric field by a small part of its own scale.
    let current = conductivity + electric;
    let least = [opening, conductor, Some(current)]
        .into_iter()
        .flatten()
        .min();
    if least < Some(-950) {
        // These lose digits when this small, though only below the rounding of the rest.
        return Err(FieldError::Range);
    }
    let mut media = Vec::new();
    for [e, m, c] in [[0.8, 5.0, 0.0], [2.1, 3.0, 0.3], [1.1, 7.0, 1.2]] {
        let medium = Medium::new(e * two(scale.permittivity), m * two(scale.permeability))?;
        let conductivity = c * two(conductivity);
        media.push(if problem.conducts {
            medium.with_conductivity(conductivity)?
        } else {
            medium
        });
    }
    let medium = |x| {
        let cell = index(&setup, x).iter().sum::<usize>() % 3;
        media[if problem.varied { cell } else { 1 }]
    };
    let sample = |salt: usize, size: f64| {
        let (table, setup) = (&table, &setup);
        move |axis: Axis, x: [f64; D]| {
            let mut cell = [salt; 3];
            cell[..D].copy_from_slice(&index(setup, x));
            size * table(axis.index(), cell)
        }
    };
    let initial = Initial {
        electric: &sample(5, 0.06 * size * two(electric)) as Sample<D>,
        potential: &sample(6, 0.03 * size * two(scale.induction + scale.length)) as Sample<D>,
    };
    let mut solver = make(&setup, &medium, initial)?;
    let faint = solver.energy() < two(-900);
    let antenna = solver.antenna(sample(7, 0.01 * two(current)))?;
    // A current that leaves no flux may be too small for an `f64` where fields are not.
    let amplitude = if size < 2_f64.powi(-100) { 0.0 } else { size };
    let mut losses = Vec::new();
    let mut energies = vec![solver.energy() / two(energy)];
    for _ in 0..3 {
        let ledger = solver.drive(&antenna, amplitude).unwrap().energy();
        energies.push(ledger.after() / two(energy));
        losses.extend(
            [ledger.heat(), ledger.outflow(), ledger.work()].map(|part| part / two(energy)),
        );
    }
    let mut fields = vec![solver.dt() / two(time)];
    for cell in indices(setup.cells()) {
        for axis in Axis::ALL {
            fields.push(solver.electric(axis, cell).unwrap() / two(electric));
            fields.push(solver.induction(axis, cell).unwrap() / two(scale.induction));
        }
    }
    Ok(Outcome {
        fields,
        energies,
        losses,
        faint,
    })
}

/// Of one of three kinds of solvers.
fn outcome(kind: usize, scale: Scale, problem: Problem) -> Result<Outcome, FieldError> {
    let deep: Make<3> = |setup, media, initial| Maxwell::new(setup, media, initial);
    let tm: Make<2> = |setup, media, initial| Maxwell::tm(setup, media, initial);
    let te: Make<2> = |setup, media, initial| Maxwell::te(setup, media, initial);
    match kind % 3 {
        0 => scaled(deep, scale, problem),
        1 => scaled(tm, scale, problem),
        _ => scaled(te, scale, problem),
    }
}

#[test]
fn scaling_by_powers_of_two_changes_no_bit_up_to_the_last_scale_that_is_admitted() {
    // Only a product or quotient that leaves the range of `f64` could tell the scales
    // apart, and each has to be refused. So from a scale that is admitted go on in
    // some direction to the last one that is.
    let mut random = noise(1.0);
    let mut integer = |most: f64| (most * random()).round() as i32;
    let mut edges = 0;
    for sample in 0..432 {
        let mut rest = sample;
        let mut pick = |count: usize| {
            let picked = rest % count;
            rest /= count;
            picked
        };
        let ends = [Ends::Periodic, Ends::Conducting, Ends::Open][pick(3)];
        let [varied, conducts] = [pick(2) == 1, pick(2) == 1];
        // One insulator keeps even fields far below one unit of flux, which stays zero.
        let least = if varied || conducts || ends == Ends::Open {
            -40
        } else {
            -400
        };
        let size = 2_f64.powi([0, -20, least][pick(3)]);
        let slow = [0, -integer(750.0).abs()][pick(2)];
        let kind = pick(3);
        let problem = Problem {
            ends,
            varied,
            conducts,
            size,
            slow,
        };
        // Step, flux and length are what comes close to the ends of the range.
        let mut start = || {
            let (step, flux, length) = (integer(1060.0), integer(500.0), integer(330.0));
            let (speed, ratio) = (step - problem.slow - length, integer(700.0));
            Scale {
                length,
                permittivity: speed + ratio,
                permeability: speed - ratio,
                induction: flux - 2 * length,
            }
        };
        let Some((start, first)) = (0..5000).find_map(|_| {
            let start = start();
            Some((start, outcome(kind, start, problem).ok()?))
        }) else {
            continue;
        };
        for _ in 0..8 {
            let [length, speed, ratio, induction] = [(); 4].map(|()| integer(1.49));
            let at = |far: i32| Scale {
                length: start.length + far * length,
                permittivity: start.permittivity + far * (speed + ratio),
                permeability: start.permeability + far * (speed - ratio),
                induction: start.induction + far * induction,
            };
            let mut far = 0;
            for more in (0..11).rev().map(|bit| 1 << bit) {
                if outcome(kind, at(far + more), problem).is_ok() {
                    far += more;
                }
            }
            let last = outcome(kind, at(far), problem).unwrap();
            let context = || format!("{:?} {start:?} {problem:?} {kind}", at(far));
            assert_eq!(bits(&first.fields), bits(&last.fields), "{}", context());
            if !(first.faint || last.faint) {
                edges += 1;
                assert_eq!(bits(&first.energies), bits(&last.energies), "{}", context());
                // These may lose digits, but none that the energies have.
                let rounding =
                    8.0 * f64::EPSILON * first.energies.iter().fold(0.0, |a, b| b.max(a));
                for (one, other) in first.losses.iter().zip(&last.losses) {
                    assert!((one - other).abs() <= rounding, "{}", context());
                }
            }
        }
    }
    assert!(edges > 4 * 432, "{edges}");
}

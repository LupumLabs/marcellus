//! The enclosure ledger on the continuum tube: R1 readings of the state,
//! rate and point height radii over two cells of a continuous ramp from
//! rest, the unbounded rate of a supplied start without a rate premise, the
//! unbounded R2 reading without a gap supplier, and windows on the tube's
//! exact chart where the recorded clocks round.
use super::*;
use navier::free_surface::response::enclosure::*;

const DT: f64 = 1.0 / 32.0;

fn load(join: usize) -> Loads {
    let mut loads = [Traction::ZERO; MODES];
    loads[0].normal = [0.01 * join as f64, 0.0];
    loads
}

fn tube(start: TubeStart) -> ResponseTube {
    chain(start, DT, 2)
}

fn chain(start: TubeStart, dt: f64, cells: usize) -> ResponseTube {
    chart(start, 0.0, &vec![dt; cells])
}

/// The tube of cells of `durations` from rest at the clock `origin`.
fn chart(start: TubeStart, origin: f64, durations: &[f64]) -> ResponseTube {
    medium_chart(parameters(), start, origin, durations)
}

fn medium_chart(
    parameters: Parameters,
    start: TubeStart,
    origin: f64,
    durations: &[f64],
) -> ResponseTube {
    let operator = Operator::new(parameters, VerticalOrder::new(4, 4).unwrap()).unwrap();
    let mut work = Budget::new(u64::MAX);
    let mut tube = ResponseTube::new(start).unwrap();
    let mut state = operator.rest(origin).unwrap();
    for (cell, dt) in durations.iter().enumerate() {
        let traction = operator
            .traction_cell(state.time(), *dt, load(cell), load(cell + 1))
            .unwrap();
        let receipt = state
            .prepare(
                &traction,
                Method::RadauIIA,
                Limits::default(),
                &mut budget(),
            )
            .unwrap()
            .commit();
        tube.extend(receipt.continuum_defect(&mut work).unwrap(), &mut work)
            .unwrap();
    }
    tube
}

#[test]
fn tube_radii_read_at_the_prescribed_traction_rung() {
    let rest = tube(TubeStart::Rest);
    let state = Reading::tube_state(&rest, 1).unwrap();
    let rate = Reading::tube_rate(&rest, 1).unwrap();
    let height = Reading::tube_height(&rest, 1, 0.5_f64.to_bits()).unwrap();
    let lines = [state.to_string(), rate.to_string(), height.to_string()];
    for line in &lines {
        eprintln!("{line}");
    }
    assert_eq!(
        lines,
        [
            "tube state error root (h, rho, mu, g, gamma, k0 = 1, 1, 0.1, 1, 0.2, 0.7) on [0.03125, 0.0625] s: <= 2.105e-5 sqrt(J/m^2) \
             | R1 continuum slab under prescribed traction \
             | certified computation (written continuum linear-slab tube derivation) \
             | premises: strong regularity; rest start",
            "tube rate error root (h, rho, mu, g, gamma, k0 = 1, 1, 0.1, 1, 0.2, 0.7) on [0.03125, 0.0625] s: <= 6.727e-4 sqrt(J/m^2)/s \
             | R1 continuum slab under prescribed traction \
             | certified computation (written continuum linear-slab tube derivation) \
             | premises: strong regularity; rest start",
            "point height error (h, rho, mu, g, gamma, k0 = 1, 1, 0.1, 1, 0.2, 0.7) on theta 0.5 of [0.03125, 0.0625] s: <= 4.017e-5 m \
             | R1 continuum slab under prescribed traction \
             | certified computation (written continuum linear-slab tube derivation) \
             | premises: strong regularity; rest start",
        ]
    );
    let closure = WindClosure::new(Closure::Port(WindSpeed::new(10.0).unwrap()));
    assert_eq!(
        state.raised(closure).to_string(),
        "tube state error root (h, rho, mu, g, gamma, k0 = 1, 1, 0.1, 1, 0.2, 0.7) on [0.03125, 0.0625] s: unbounded \
         | R2 port law at U10 = 10 m/s | no gap supplier reaches this rung"
    );
    assert_eq!(
        Reading::tube_state(&rest, 2),
        Err(TubeReadingRefusal::Tube(TubeRefusal::Cell))
    );
    // A supplied start without a rate premise leaves the rate unbounded.
    let supplied = tube(TubeStart::Supplied {
        state: ExactRational::from_integer(0.into()),
        rate: None,
    });
    let rate = Reading::tube_rate(&supplied, 1).unwrap();
    assert_eq!(rate.unbounded_by(), Some(Unbounded::RateChannel));
    let premises = Reading::tube_state(&supplied, 1).unwrap().premises();
    assert!(premises.contains(Premise::SuppliedState) && !premises.contains(Premise::RestStart));
}

/// Cells of 0.1 s: the chart starts are `0`, `0.1`, `0.2` and three times
/// the word of 0.1, which is no binary64 word; the recorded clock rounds it
/// to 0.30000000000000004. The windows follow the chart, and the fourth cell
/// has no reading.
#[test]
fn tube_windows_lie_on_the_exact_chart() {
    let tenths = chain(TubeStart::Rest, 0.1, 4);
    let recorded = tenths.cells()[3].defect().clock_words()[0];
    assert_eq!(f64::from_bits(recorded), 0.30000000000000004);
    let windows = [0, 1, 2].map(|cell| Reading::tube_state(&tenths, cell).unwrap().window());
    assert_eq!(
        windows.map(|window| window.to_string()),
        ["[0, 0.1] s", "[0.1, 0.2] s", "[0.2, 0.2 + 0.1] s"]
    );
    assert_eq!(
        Reading::tube_state(&tenths, 3),
        Err(TubeReadingRefusal::Chart { cell: 3 })
    );
    assert_eq!(
        Reading::tube_height(&tenths, 3, 0.5_f64.to_bits()),
        Err(TubeReadingRefusal::Chart { cell: 3 })
    );
}

/// The chart is summed exactly whatever the spread of its words: from
/// `2^-64`, cells of `2^-11 - 2^-64` and 1 s put the third cell at
/// `2049/2048`, a binary64 value.
#[test]
fn chart_starts_are_exact_across_scales() {
    let tiny = 2f64.powi(-64);
    let spread = chart(TubeStart::Rest, tiny, &[2f64.powi(-11) - tiny, 1.0, DT]);
    let window = Reading::tube_state(&spread, 2).unwrap().window();
    assert_eq!(
        window,
        Window::Cell {
            start: (2049.0_f64 / 2048.0).to_bits(),
            duration: DT.to_bits(),
        }
    );
    let first = Reading::tube_state(&spread, 0).unwrap().window();
    assert_eq!(
        first,
        Window::Cell {
            start: tiny.to_bits(),
            duration: (2f64.powi(-11) - tiny).to_bits(),
        }
    );
}

/// A tube from `-0` keeps its start word: its readings share no window with
/// those of a tube from `+0`, and do not add to them.
#[test]
fn a_signed_zero_start_is_its_own_window() {
    let positive = chart(TubeStart::Rest, 0.0, &[DT]);
    let negative = chart(TubeStart::Rest, -0.0, &[DT]);
    let [a, b] = [&positive, &negative].map(|tube| Reading::tube_state(tube, 0).unwrap());
    assert_eq!(
        b.window(),
        Window::Cell {
            start: (-0.0_f64).to_bits(),
            duration: DT.to_bits(),
        }
    );
    assert_ne!(a.window(), b.window());
    assert_eq!(a.sum(&b), Err(KeyMismatch::Window));
}

/// Tubes of two media measure their errors in two norms: equal windows do
/// not make their readings one key.
#[test]
fn readings_of_two_media_do_not_add() {
    let shallow = chart(TubeStart::Rest, 0.0, &[DT]);
    let deeper = Parameters::new([2.0, 1.0, 0.1, 1.0, 0.2, 0.7]).unwrap();
    let deep = medium_chart(deeper, TubeStart::Rest, 0.0, &[DT]);
    let [a, b] = [&shallow, &deep].map(|tube| Reading::tube_state(tube, 0).unwrap());
    assert_eq!(a.window(), b.window());
    assert_eq!(b.medium(), Medium::new(deeper.bits()));
    assert_eq!(a.sum(&b), Err(KeyMismatch::Medium));
    assert!(a.sum(&a).is_ok());
}

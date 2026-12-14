//! The continuum tube across a vertical detail switch with continuous load.
use super::*;
use navier::free_surface::response::DetailDepth;
use navier::reference::Register;
use num_bigint::BigInt;
use num_rational::BigRational as Q;

const CELLS: usize = 24;
const SWITCH: usize = 12;
const DT: f64 = 1.0 / 32.0;

/// A continuous triangle pulse: zero at rest, peak at 1/4 s, zero from 1/2 s.
fn load(join: usize) -> Loads {
    let a = if join <= 8 {
        join as f64 / 8.0
    } else if join <= 16 {
        (16 - join) as f64 / 8.0
    } else {
        0.0
    };
    let mut loads = [Traction::ZERO; MODES];
    loads[0].normal = [0.01 * a, 0.02 * a];
    loads[0].shear[0] = [0.002 * a, -0.001 * a];
    loads[2].shear = [[-0.002 * a, 0.0], [0.001 * a, 0.0]];
    loads
}

fn natural<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, digit| (n << 64) + digit)
}

fn signed(value: DetailSignedPressureRatio<'_>) -> Q {
    let magnitude = value.magnitude();
    let q = Q::new(
        natural(magnitude.numerator()),
        natural(magnitude.denominator().register()),
    );
    if value.is_negative() { -q } else { q }
}

fn abs(value: Q) -> Q {
    if value < Q::from_integer(0.into()) {
        -value
    } else {
        value
    }
}

/// `floor(sqrt(floor(x 4^128)))/2^128 <= sqrt(x)`: a lower root, so a chain
/// replayed with it stays below the chain of upper roots.
fn root_below(value: &Q) -> Q {
    let scaled = (value.numer() << 256_usize) / value.denom();
    Q::new(scaled.sqrt(), BigInt::from(1) << 128_usize)
}

/// Start, join, envelope and global envelope of one channel, exactly.
fn uppers<O>(cell: &ChannelCell<O>) -> [Q; 4] {
    [cell.start(), cell.join(), cell.envelope(), cell.global()].map(|r| r.upper().clone())
}

fn float(value: &Q) -> f64 {
    let scale = BigInt::from(1) << 80;
    let scaled = value * Q::from_integer(scale);
    let integer = scaled.to_integer();
    integer.to_string().parse::<f64>().unwrap() / 2f64.powi(80)
}

#[test]
fn the_envelope_absorbs_a_detail_switch_and_dominates_the_pressure_jump() {
    let fine = Operator::new(parameters(), VerticalOrder::new(6, 6).unwrap()).unwrap();
    let coarse = Operator::new(parameters(), VerticalOrder::new(4, 4).unwrap()).unwrap();
    let mut work = Budget::new(u64::MAX);
    let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
    let mut state = fine.rest(0.0).unwrap();
    let mut previous = None;
    for cell in 0..SWITCH {
        let traction = fine
            .traction_cell(state.time(), DT, load(cell), load(cell + 1))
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
        if cell + 2 >= SWITCH {
            let energy = fine.energy(receipt.endpoint()).unwrap().total();
            eprintln!("cell {cell}: solution energy root {:.3e}", energy.sqrt());
        }
        previous = Some(receipt);
    }
    let previous = previous.unwrap();
    let (mut next, transfer) = state.transfer(&coarse, &previous).unwrap();
    let mut successor = None;
    for cell in SWITCH..CELLS {
        let traction = coarse
            .traction_cell(next.time(), DT, load(cell), load(cell + 1))
            .unwrap();
        let receipt = next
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
        if cell == SWITCH {
            successor = Some(receipt);
        }
    }
    let successor = successor.unwrap();
    let cells = tube.cells();
    let rate = |cell: &TubeCell| match cell.rate() {
        RateCell::Bounded(rate) => rate.clone(),
        RateCell::Unbounded(loss) => panic!("{loss:?}"),
    };
    // The coarsening discards a tail: the state join is positive at the switch only.
    for (index, cell) in cells.iter().enumerate() {
        let join = cell.state().join().upper();
        assert_eq!(
            *join == Q::from_integer(0.into()),
            index != SWITCH,
            "{index}"
        );
        assert!(cell.state().envelope().upper() >= cell.state().start().upper());
    }
    // The adopted dual charge is never above the L^2 charge, cell by cell,
    // so neither is the envelope: the old chain is replayed in binary64 with
    // its outward square roots, which suffices for a ratio.
    let mut old = [0.0_f64; 2];
    let mut cauchy = [Q::from_integer(0.into()), Q::from_integer(0.into())];
    let two = Q::from_integer(2.into());
    let four = Q::from_integer(4.into());
    for (index, cell) in cells.iter().enumerate() {
        let defect = cell.defect();
        let duration = float(defect.duration());
        for (slot, channel) in [TubeChannel::State, TubeChannel::Rate]
            .into_iter()
            .enumerate()
        {
            let mut lebesgue = Q::from_integer(0.into());
            for mode in 0..MODES {
                for phase in 0..2 {
                    let parts = defect.integrals(channel, mode, phase).unwrap();
                    assert!(parts.dual() <= parts.lebesgue());
                    lebesgue += parts.lebesgue();
                }
            }
            let lebesgue = lebesgue * defect.duration();
            assert!(defect.momentum(channel) <= &lebesgue);
            let radii = match channel {
                TubeChannel::State => uppers(cell.state()),
                TubeChannel::Rate => uppers(&rate(cell)),
            };
            let [start, join, envelope, global] = radii.each_ref().map(float);
            // The block radii only lower the global recursion.
            assert!(radii[2] <= radii[3], "{index} {channel:?}");
            // The former recursion `up((X^2 + I/4)^(1/2)) + up((2 D K)^(1/2))`
            // on the same charges, replayed exactly with lower roots: the
            // supersolution envelope is below it, strictly where `K > 0`.
            let (momentum, kinematic) = (defect.momentum(channel), defect.kinematic(channel));
            cauchy[slot] = if index == 0 {
                radii[0].clone()
            } else {
                &cauchy[slot] + &radii[1]
            };
            let start_cauchy = cauchy[slot].clone();
            cauchy[slot] = root_below(&(&start_cauchy * &start_cauchy + momentum / &four))
                + root_below(&(&two * defect.duration() * kinematic));
            let zero = Q::from_integer(0.into());
            if *kinematic > zero {
                assert!(radii[2] < cauchy[slot], "{index} {channel:?}");
            } else {
                assert!(radii[2] <= cauchy[slot], "{index} {channel:?}");
            }
            // The increment split: absorbed momentum defect, kinematic coupling, join.
            let x = start;
            let absorbed = (x * x + float(momentum) / 4.0).sqrt() - x;
            let coupling = (float(defect.duration()) * float(kinematic) / 2.0).sqrt();
            eprintln!(
                "cell {index} {channel:?}: momentum {absorbed:.3e} kinematic {coupling:.3e} join {join:.3e}; envelope {envelope:.4e} (global {global:.4e}, cauchy {:.4e})",
                float(&cauchy[slot])
            );
            old[slot] = if index == 0 { start } else { old[slot] + join };
            let coupling = 2.0 * duration * float(defect.kinematic(channel));
            old[slot] = (old[slot].powi(2) + float(&lebesgue) / 4.0).sqrt() + coupling.sqrt();
            assert!(envelope <= old[slot] * (1.0 + 1e-9), "{index} {channel:?}");
            if channel == TubeChannel::State {
                eprintln!(
                    "cell {index}: momentum new/old {:.3e}, state envelope {:.4e} (old {:.4e})",
                    float(defect.momentum(channel)) / float(&lebesgue),
                    envelope,
                    old[slot]
                );
            } else if [SWITCH - 1, SWITCH, CELLS - 1].contains(&index) {
                eprintln!(
                    "cell {index}: rate envelope {envelope:.4e} (old {:.4e})",
                    old[slot]
                );
            }
        }
    }
    let before = cells[SWITCH - 1].state().envelope().upper().clone();
    let at = cells[SWITCH].state().start().upper().clone();
    assert!(at >= &before + cells[SWITCH].state().join().upper());
    for index in [SWITCH - 2, SWITCH - 1, SWITCH, SWITCH + 1, CELLS - 1] {
        let cell = &cells[index];
        eprintln!(
            "cell {index}: state start {:.6e} join {:.6e} envelope {:.6e}; rate start {:.6e} join {:.6e} envelope {:.6e}",
            cell.state().start().upper_f64(),
            cell.state().join().upper_f64(),
            cell.state().envelope().upper_f64(),
            rate(cell).start().upper_f64(),
            rate(cell).join().upper_f64(),
            rate(cell).envelope().upper_f64(),
        );
    }
    // The continuum pressure is continuous at the switch under continuous
    // load, so the reference jump is at most the radii on both sides.
    let mut tightest: f64 = 0.0;
    for depth in [0.25, 0.5, 1.0] {
        for mode in 0..MODES {
            for phase in 0..2 {
                let bounds = transfer
                    .pressure_bounds(
                        &successor,
                        mode,
                        phase,
                        DetailDepth::new(depth).unwrap(),
                        &mut budget(),
                    )
                    .unwrap();
                assert!(!bounds.load_words_changed());
                let jump = tube
                    .join_stress(SWITCH, mode, phase, depth.to_bits())
                    .unwrap();
                let window = TubeWindow::JoinDepth {
                    cell: SWITCH,
                    depth: depth.to_bits(),
                };
                assert_eq!(jump.pressure().window(), window);
                assert_eq!(jump.normal_stress().window(), window);
                let pressure = abs(signed(bounds.pressure_jump()));
                let stress = abs(signed(bounds.normal_stress_jump()));
                let pressure_radius = jump.pressure().upper();
                let stress_radius = jump.normal_stress().upper();
                assert!(&pressure <= pressure_radius, "{depth} {mode} {phase}");
                assert!(&stress <= stress_radius, "{depth} {mode} {phase}");
                tightest = tightest.max(float(&pressure) / float(pressure_radius));
                if mode == 0 && phase == 1 {
                    eprintln!(
                        "r={depth}: |pressure jump| {:.6e} Pa <= radius {:.6e} Pa; |T_zz jump| {:.6e} Pa <= {:.6e} Pa",
                        float(&pressure),
                        float(pressure_radius),
                        float(&stress),
                        float(stress_radius)
                    );
                }
            }
        }
    }
    eprintln!("largest jump/radius ratio {tightest:.3e}");
    let certificate = tube.certificate().unwrap();
    assert_eq!(certificate.cells(), CELLS);
    assert!(certificate.rate().is_ok());
    assert_eq!(certificate.evidence(), EvidenceTier::CertifiedComputation);
}

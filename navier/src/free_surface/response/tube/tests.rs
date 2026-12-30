#![allow(clippy::needless_range_loop)] // Parallel mode, phase and slot arrays.
use super::defect::{assess, basis_coefficient, in_time};
use super::exact::{self, Exact, Rational as Q, is_zero};
use super::*;
use crate::free_surface::response::*;
use proptest::prelude::*;

fn operator(poloidal: usize, transverse: usize) -> Operator {
    // R and the wave squares are dyadic: k0 = 1/2, so q^2 = 1/4, 1, 5/4.
    Operator::new(
        Parameters::new([2.0, 3.0, 0.125, 1.25, 0.5, 0.5]).unwrap(),
        VerticalOrder::new(poloidal, transverse).unwrap(),
    )
    .unwrap()
}

/// A committed cell whose stored words are then replaced: a private control
/// that isolates the defect from a solve, as the detail-transfer tests do.
fn receipt<'o>(op: &'o Operator, method: Method, duration: f64) -> Receipt<'o> {
    let mut state = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(
            0.0,
            duration,
            [Traction::ZERO; MODES],
            [Traction::ZERO; MODES],
        )
        .unwrap();
    state
        .prepare(
            &cell,
            method,
            Limits::default(),
            &mut Budget::new(10_000_000),
        )
        .unwrap()
        .commit()
}

fn solved<'o>(op: &'o Operator, method: Method, loads: [Loads; 2]) -> Receipt<'o> {
    let mut state = op.rest(0.0).unwrap();
    let cell = op.traction_cell(0.0, 0.125, loads[0], loads[1]).unwrap();
    state
        .prepare(
            &cell,
            method,
            Limits::default(),
            &mut Budget::new(10_000_000),
        )
        .unwrap()
        .commit()
}

fn loads(scale: f64) -> [Loads; 2] {
    let mut start = [Traction::ZERO; MODES];
    let mut end = [Traction::ZERO; MODES];
    for m in 0..MODES {
        start[m].normal = [0.01 * scale, -0.005 * scale];
        end[m].normal = [0.02 * scale, 0.004 * scale];
        start[m].shear = [[0.003 * scale, -0.001 * scale], [0.002 * scale, 0.0]];
        end[m].shear = [[-0.001 * scale, 0.002 * scale], [0.0, 0.003 * scale]];
    }
    [start, end]
}

fn defect(receipt: &Receipt<'_>) -> ResponseDefect {
    receipt
        .continuum_defect(&mut Budget::new(DEFECT_WORK_BOUND))
        .unwrap()
}

fn all_zero(defect: &ResponseDefect) -> bool {
    [TubeChannel::State, TubeChannel::Rate]
        .into_iter()
        .all(|channel| is_zero(defect.momentum(channel)) && is_zero(defect.kinematic(channel)))
}

fn value(x: &Q) -> f64 {
    exact::upper_f64(x)
}

/// `eta = N/R` with `u = 0` and constant `N`: an exact nonzero solution of
/// the continuum problem, held in the finite space.
fn hydrostatic<'o>(op: &'o Operator, method: Method) -> Receipt<'o> {
    let mut held = receipt(op, method, 0.125);
    let restoring = [3.875, 4.25, 4.375]; // rho g + gamma q^2, exactly.
    for m in 0..MODES {
        let height = [0.25 * (m as f64 + 1.0), -0.125];
        for load in [&mut held.start_load, &mut held.end_load] {
            load[m].normal = height.map(|e| e * restoring[m]);
        }
        held.source[m].height = height;
        for stage in &mut held.stages {
            stage[m].height = height;
        }
    }
    held
}

#[test]
fn rest_and_hydrostatic_equilibrium_have_zero_defect() {
    let op = operator(4, 3);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        assert!(all_zero(&defect(&receipt(&op, method, 0.125))));
        let mut held = hydrostatic(&op, method);
        assert!(all_zero(&defect(&held)), "{method:?}");
        // A load change alone leaves a normal-stress defect, not a kinematic one.
        held.end_load[1].normal[0] += 0.5;
        let changed = defect(&held);
        assert!(!is_zero(changed.momentum(TubeChannel::State)));
        assert!(!is_zero(changed.momentum(TubeChannel::Rate)));
        assert!(is_zero(changed.kinematic(TubeChannel::State)));
        // G_n = theta/2 on D = 1/8 with h/mu = 16: the L^2 charge is
        // D (h/mu) int G_n^2 = 1/6; the certificate with alpha = G_n alone
        // already gives a quarter of it, the minimiser less. The rate
        // G_n' = 4 costs exactly 192 times the state, both being J_1 G^2.
        let parts = changed.integrals(TubeChannel::State, 1, 0).unwrap();
        assert_eq!(parts.lebesgue() * exact::ratio(1, 8), exact::ratio(1, 6));
        let state = changed.momentum(TubeChannel::State);
        assert!(!is_zero(state) && state < &exact::ratio(1, 24));
        assert_eq!(
            changed.momentum(TubeChannel::Rate),
            &(state * exact::integer(192))
        );
        assert!(!is_zero(parts.normal()));
        assert!(is_zero(parts.vertical()) && is_zero(parts.shear()));
        assert!(is_zero(
            changed.integrals(TubeChannel::State, 1, 1).unwrap().dual()
        ));
    }
}

/// `rho(beta_i) = -int F beta_i + G_n beta_i(1) + G_s beta_i'(1)` must be
/// minus the finite row of `Operator::measure` at each stage instant.
#[test]
fn defect_functional_on_the_basis_matches_the_finite_rows() {
    let op = operator(5, 4);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = solved(&op, method, loads(1.0));
        let defect = defect(&receipt);
        let thetas: &[(i64, u64)] = match method {
            Method::BackwardEuler => &[(1, 1)],
            Method::RadauIIA => &[(1, 3), (1, 1)],
        };
        let mut exact = Exact::new(exact::CAPACITY_BITS);
        for (stage, &(numerator, denominator)) in thetas.iter().enumerate() {
            let theta = exact::ratio(numerator, denominator);
            let rows = &receipt.diagnostics().stages[stage].residual;
            for m in 0..MODES {
                for p in 0..2 {
                    let parts = &defect.phases[m][p];
                    let profile = in_time(&mut exact, &parts.vertical, &theta).unwrap();
                    let normal = exact::evaluate(&mut exact, &parts.normal, &theta).unwrap();
                    let shear = exact::evaluate(&mut exact, &parts.shear, &theta).unwrap();
                    for i in 0..op.order().poloidal() {
                        let mut functional = Q::from_integer(0.into());
                        let mut top = Q::from_integer(0.into());
                        let mut slope = Q::from_integer(0.into());
                        for k in 0..=MAX_VERTICAL + 1 {
                            let shape = basis_coefficient(i, k, false);
                            top += &shape;
                            slope += &shape * Q::from_integer((k as i64).into());
                            for (l, f) in profile.iter().enumerate() {
                                functional -=
                                    &shape * f / Q::from_integer(((k + l + 1) as i64).into());
                            }
                        }
                        functional += &normal * top + &shear * slope;
                        let row = rows[m].poloidal[i][p];
                        let scale = 1e-9 * (1.0 + row.abs());
                        assert!(
                            (value(&functional) + row).abs() < scale,
                            "{method:?} {m} {p} {i}"
                        );
                    }
                    let transverse_profile =
                        in_time(&mut exact, &parts.transverse, &theta).unwrap();
                    let transverse_top =
                        exact::evaluate(&mut exact, &parts.transverse_shear, &theta).unwrap();
                    for i in 0..op.order().transverse() {
                        let mut functional = Q::from_integer(0.into());
                        let mut top = Q::from_integer(0.into());
                        for k in 0..=MAX_VERTICAL {
                            let shape = basis_coefficient(i, k, true);
                            top += &shape;
                            for (l, f) in transverse_profile.iter().enumerate() {
                                functional -=
                                    &shape * f / Q::from_integer(((k + l + 1) as i64).into());
                            }
                        }
                        functional += &transverse_top * top;
                        let row = rows[m].transverse[i][p];
                        assert!((value(&functional) + row).abs() < 1e-9 * (1.0 + row.abs()));
                    }
                    let kinematic = exact::evaluate(&mut exact, &parts.kinematic, &theta).unwrap();
                    let row = rows[m].height[p];
                    assert!((value(&kinematic) + row).abs() < 1e-12);
                }
            }
        }
        // The instant API agrees with the stored polynomials at the endpoint.
        let instant = defect.at(1.0_f64.to_bits(), 2, 1).unwrap();
        let parts = &defect.phases[2][1];
        let end = exact::integer(1);
        assert_eq!(
            instant.normal,
            exact::evaluate(&mut exact, &parts.normal, &end).unwrap()
        );
        assert!(matches!(
            defect.at(1.5_f64.to_bits(), 0, 0),
            Err(DefectRefusal::Theta)
        ));
        assert!(matches!(
            defect.at(f64::NAN.to_bits(), 0, 0),
            Err(DefectRefusal::Theta)
        ));
        assert!(matches!(defect.at(0, MODES, 0), Err(DefectRefusal::Mode)));
        assert!(matches!(defect.at(0, 0, 2), Err(DefectRefusal::Phase)));
    }
}

#[test]
fn traces_are_the_exact_receipt_polynomial_and_its_rate() {
    let op = operator(4, 3);
    let receipt = solved(&op, Method::RadauIIA, loads(1.0));
    let defect = defect(&receipt);
    for (end, theta) in [(false, 0.0), (true, 1.0)] {
        let value_words = receipt.sample(theta).unwrap();
        let rate_words = receipt.derivative(theta).unwrap();
        for m in 0..MODES {
            for p in 0..2 {
                let state = defect.trace(TubeChannel::State, end, m, p).unwrap();
                let rate = defect.trace(TubeChannel::Rate, end, m, p).unwrap();
                for i in 0..MAX_VERTICAL {
                    let close = |exact: &Q, float: f64| {
                        (value(exact) - float).abs() <= 1e-12 * (1.0 + float.abs())
                    };
                    assert!(close(&state[i], value_words[m].poloidal[i][p]));
                    assert!(close(
                        &state[MAX_VERTICAL + i],
                        value_words[m].transverse[i][p]
                    ));
                    assert!(close(&rate[i], rate_words[m].poloidal[i][p]));
                }
                assert!(close_height(
                    &state[2 * MAX_VERTICAL],
                    value_words[m].height[p]
                ));
            }
        }
    }
    assert!(defect.trace(TubeChannel::State, false, MODES, 0).is_none());
    assert_eq!(defect.clock_words(), [0, 0.125_f64.to_bits()]);
    assert_eq!(defect.order(), [4, 3]);
}

fn close_height(exact: &Q, float: f64) -> bool {
    (value(exact) - float).abs() <= 1e-12 * (1.0 + float.abs())
}

#[test]
fn work_bound_dominates_the_largest_receipt_and_refusals_keep_the_budget() {
    let op = operator(MAX_VERTICAL, MAX_VERTICAL);
    let mut receipt = solved(&op, Method::RadauIIA, loads(1.0));
    for m in 0..MODES {
        for p in 0..2 {
            for i in 0..MAX_VERTICAL {
                receipt.source[m].poloidal[i][p] = f64::MAX / 4.0;
                receipt.stages[1][m].transverse[i][p] = -f64::from_bits(1);
            }
        }
    }
    let (_, ops) = assess(&receipt, exact::CAPACITY_BITS).unwrap();
    assert!(ops <= DEFECT_WORK_BOUND, "{ops}");
    let mut short = Budget::new(DEFECT_WORK_BOUND - 1);
    assert_eq!(
        receipt.continuum_defect(&mut short).unwrap_err(),
        DefectRefusal::Budget
    );
    assert_eq!(short.remaining(), DEFECT_WORK_BOUND - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(DEFECT_WORK_BOUND, cancellation);
    assert_eq!(
        receipt.continuum_defect(&mut cancelled).unwrap_err(),
        DefectRefusal::Cancelled
    );
    assert_eq!(cancelled.remaining(), 0);
    assert_eq!(
        assess(&receipt, 512).unwrap_err(),
        DefectRefusal::ArithmeticCapacity
    );
}

fn word() -> impl Strategy<Value = f64> {
    prop_oneof![
        (-1.0e3_f64..1.0e3).prop_map(|x| x),
        Just(0.0),
        Just(-0.0),
        (any::<u64>()).prop_map(|bits| f64::from_bits(bits & 0x800f_ffff_ffff_ffff)),
        (-60_i32..60, -1.0_f64..1.0).prop_map(|(e, m)| m * 2f64.powi(e)),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]

    /// Linearity in the stored words: doubling every word quadruples every
    /// squared integral, and negating it changes none, exactly.
    #[test]
    fn squared_defects_scale_and_ignore_sign_exactly(
        values in proptest::collection::vec(word(), 2 * 3 * 17 + 12),
        radau in any::<bool>(),
    ) {
        let op = operator(3, 2);
        let method = if radau { Method::RadauIIA } else { Method::BackwardEuler };
        let mut base = receipt(&op, method, 0.0625);
        let mut index = 0;
        let mut next = || { index += 1; values[index - 1] };
        for m in 0..MODES {
            for p in 0..2 {
                for i in 0..3 { base.stages[0][m].poloidal[i][p] = next(); }
                for i in 0..2 { base.source[m].transverse[i][p] = next(); }
                base.source[m].poloidal[0][p] = next();
                base.stages[0][m].height[p] = next();
                if radau { base.stages[1][m].poloidal[1][p] = next(); } else { next(); }
                base.start_load[m].shear[p][0] = next();
                base.end_load[m].normal[p] = next();
            }
        }
        let scaled_field = |factor: f64, receipt: &mut Receipt<'_>, from: &Receipt<'_>| {
            for m in 0..MODES {
                for p in 0..2 {
                    for i in 0..MAX_VERTICAL {
                        receipt.source[m].poloidal[i][p] = factor * from.source[m].poloidal[i][p];
                        receipt.source[m].transverse[i][p] = factor * from.source[m].transverse[i][p];
                        for s in 0..2 {
                            receipt.stages[s][m].poloidal[i][p] = factor * from.stages[s][m].poloidal[i][p];
                            receipt.stages[s][m].transverse[i][p] = factor * from.stages[s][m].transverse[i][p];
                        }
                    }
                    receipt.source[m].height[p] = factor * from.source[m].height[p];
                    for s in 0..2 {
                        receipt.stages[s][m].height[p] = factor * from.stages[s][m].height[p];
                    }
                    receipt.start_load[m].normal[p] = factor * from.start_load[m].normal[p];
                    receipt.end_load[m].normal[p] = factor * from.end_load[m].normal[p];
                    for j in 0..2 {
                        receipt.start_load[m].shear[j][p] = factor * from.start_load[m].shear[j][p];
                        receipt.end_load[m].shear[j][p] = factor * from.end_load[m].shear[j][p];
                    }
                }
            }
        };
        let mut doubled = receipt(&op, method, 0.0625);
        scaled_field(2.0, &mut doubled, &base);
        let mut negated = receipt(&op, method, 0.0625);
        scaled_field(-1.0, &mut negated, &base);
        let (a, _) = assess(&base, exact::CAPACITY_BITS).unwrap();
        let (b, _) = assess(&doubled, exact::CAPACITY_BITS).unwrap();
        let (c, _) = assess(&negated, exact::CAPACITY_BITS).unwrap();
        let four = exact::integer(4);
        for channel in [TubeChannel::State, TubeChannel::Rate] {
            prop_assert_eq!(&(a.momentum(channel) * &four), b.momentum(channel));
            prop_assert_eq!(&(a.kinematic(channel) * &four), b.kinematic(channel));
            prop_assert_eq!(a.momentum(channel), c.momentum(channel));
            prop_assert_eq!(a.kinematic(channel), c.kinematic(channel));
            prop_assert!(!exact::is_negative(a.momentum(channel)));
        }
    }

    /// Capacity refusal is monotone: success at a capacity implies success
    /// above it, with the same exact defect.
    #[test]
    fn capacity_refusal_is_monotone(exponent in -1074_i32..1023, capacity in 256_u64..4096) {
        let op = operator(2, 1);
        let mut receipt = receipt(&op, Method::BackwardEuler, 0.5);
        receipt.stages[0][0].poloidal[1][0] = 2f64.powi(exponent.max(-1022));
        receipt.stages[0][1].height[1] = -2f64.powi(exponent.max(-1022));
        match assess(&receipt, capacity) {
            Ok((low, _)) => {
                let (high, _) = assess(&receipt, capacity * 2).unwrap();
                prop_assert_eq!(low.momentum(TubeChannel::State), high.momentum(TubeChannel::State));
            }
            Err(refusal) => prop_assert_eq!(refusal, DefectRefusal::ArithmeticCapacity),
        }
        prop_assert!(assess(&receipt, exact::CAPACITY_BITS).is_ok());
    }

    /// Exact cancellation: a field minus itself, through the receipt words,
    /// leaves an exact zero, never a rounding residue.
    #[test]
    fn words_decode_exactly_with_sign(bits in any::<u64>()) {
        let value = f64::from_bits(bits);
        match exact::word(bits) {
            None => prop_assert!(!value.is_finite()),
            Some(decoded) => {
                prop_assert!(value.is_finite());
                prop_assert_eq!(exact::is_negative(&decoded), value < 0.0);
                let back = -decoded.clone();
                prop_assert!(is_zero(&(&decoded + &back)));
                prop_assert_eq!(exact::upper_f64(&decoded), if value == 0.0 { 0.0 } else { value });
            }
        }
    }
}

/// `-inf` lies below every rational, so it bounds none from above.
#[test]
fn the_upper_word_below_the_binary64_range_is_the_least_finite_one() {
    let least = exact::word(f64::MIN.to_bits()).unwrap();
    assert_eq!(exact::upper_f64(&least), f64::MIN);
    assert_eq!(exact::upper_f64(&(&least - exact::integer(1))), f64::MIN);
    for power in [1024, 1100, 1160, 1161, 4096] {
        let beyond = Q::from_integer(num_bigint::BigInt::from(-1) << power);
        assert_eq!(exact::upper_f64(&beyond), f64::MIN, "-2^{power}");
        assert_eq!(exact::upper_f64(&-beyond), f64::INFINITY, "2^{power}");
    }
}

mod envelope {
    use super::super::envelope::{advance, advance_cauchy, block_energies, energy};
    use super::*;

    fn chain_receipts(op: &Operator, cells: usize, ramp: bool) -> Vec<Receipt<'_>> {
        let mut state = op.rest(0.0).unwrap();
        let load = |n: usize| {
            let mut loads = [Traction::ZERO; MODES];
            if ramp {
                let a = n as f64 / 8.0;
                loads[0].normal = [0.01 * a, 0.02 * a];
                loads[1].shear[0] = [0.002 * a, -0.001 * a];
            }
            loads
        };
        (0..cells)
            .map(|n| {
                let cell = op
                    .traction_cell(state.time(), 0.0625, load(n), load(n + 1))
                    .unwrap();
                state
                    .prepare(
                        &cell,
                        Method::RadauIIA,
                        Limits::default(),
                        &mut Budget::new(10_000_000),
                    )
                    .unwrap()
                    .commit()
            })
            .collect()
    }

    fn tube(receipts: &[Receipt<'_>]) -> ResponseTube {
        let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
        let mut budget = Budget::new(u64::MAX);
        for receipt in receipts {
            let defect = receipt.continuum_defect(&mut budget).unwrap();
            tube.extend(defect, &mut budget).unwrap();
        }
        tube
    }

    fn bounded(cell: &TubeCell) -> &ChannelCell<RateEnergy> {
        match cell.rate() {
            RateCell::Bounded(cell) => cell,
            RateCell::Unbounded(loss) => panic!("rate unbounded: {loss:?}"),
        }
    }

    #[test]
    fn rest_chain_stays_at_zero_and_a_forced_chain_grows_monotonically() {
        let op = operator(3, 2);
        let rest = tube(&chain_receipts(&op, 3, false));
        for cell in rest.cells() {
            assert!(is_zero(cell.state().envelope().upper()));
            assert!(is_zero(bounded(cell).envelope().upper()));
        }
        let forced = tube(&chain_receipts(&op, 4, true));
        let mut previous = Q::from_integer(0.into());
        for (index, cell) in forced.cells().iter().enumerate() {
            let envelope = cell.state().envelope();
            assert_eq!(envelope.window(), TubeWindow::Cell(index));
            assert_eq!(cell.state().start().window(), TubeWindow::Join(index));
            assert!(envelope.upper() >= cell.state().start().upper());
            assert!(cell.state().start().upper() >= &previous);
            // Ordinary joins copy the endpoint words, so the state jump is zero.
            assert!(is_zero(cell.state().join().upper()));
            previous = envelope.upper().clone();
            // A ramp from zero load at rest keeps the rate channel bounded.
            bounded(cell);
        }
        assert!(!is_zero(&previous));
        let certificate = forced.certificate().unwrap();
        assert_eq!(certificate.cells(), 4);
        assert_eq!(certificate.evidence(), EvidenceTier::CertifiedComputation);
        assert!(certificate.premises().contains(&TubePremise::RestStart));
        assert!(certificate.rate().is_ok());
        assert!(
            ResponseTube::new(TubeStart::Rest)
                .unwrap()
                .certificate()
                .is_none()
        );
    }

    /// The per-block invariants of one channel cell.
    fn check_blocks<O>(cell: &ChannelCell<O>, defect: &ResponseDefect, channel: TubeChannel) {
        let mut e = Exact::new(exact::CAPACITY_BITS);
        let (mut momentum, mut kinematic) = (exact::zero(), exact::zero());
        let mut square = exact::zero();
        let mut joins = exact::zero();
        assert_eq!(cell.blocks().len(), TUBE_BLOCKS);
        for (block, radii) in TubeBlock::all().zip(cell.blocks()) {
            assert!(std::ptr::eq(cell.block(block).unwrap(), radii));
            let (i, k) = defect.block_charges(&mut e, channel, block).unwrap();
            if block.part == TubePart::Transverse {
                assert!(is_zero(&k));
            }
            let next = advance(&mut e, radii.start().upper(), &i, defect.duration(), &k).unwrap();
            assert_eq!(radii.envelope().upper(), &next);
            assert_eq!(radii.envelope().window(), cell.envelope().window());
            assert_eq!(radii.start().window(), cell.start().window());
            momentum += &i;
            kinematic += &k;
            square += radii.envelope().upper() * radii.envelope().upper();
            joins += radii.join().upper() * radii.join().upper();
        }
        // The block charges split the cell's exactly.
        assert_eq!(&momentum, defect.momentum(channel));
        assert_eq!(&kinematic, defect.kinematic(channel));
        let global = cell.global().upper();
        let combined = exact::sqrt_upper(&square);
        assert_eq!(
            cell.envelope().upper(),
            if &combined < global {
                &combined
            } else {
                global
            }
        );
        // Block joins never sum in square above the global join, up to their roundings.
        let join = cell.join().upper();
        assert!(joins <= join * join * exact::ratio(1 + (1 << 20), 1 << 20) || is_zero(join));
        for (mode, phase) in [(MODES, 0), (0, 2), (usize::MAX, 0), (0, usize::MAX)] {
            let part = TubePart::Poloidal;
            assert!(cell.block(TubeBlock { mode, phase, part }).is_none());
        }
    }

    #[test]
    fn block_radii_split_the_charges_and_never_raise_the_envelope() {
        let op = operator(3, 2);
        let receipts = chain_receipts(&op, 4, true);
        let forced = tube(&receipts);
        for cell in forced.cells() {
            check_blocks(cell.state(), cell.defect(), TubeChannel::State);
            check_blocks(bounded(cell), cell.defect(), TubeChannel::Rate);
            assert!(cell.state().envelope().upper() <= cell.state().global().upper());
        }
        // A rest start's rate blocks start at the roots of the initial rate's block energies.
        let first = &forced.cells()[0];
        let mut e = Exact::new(exact::CAPACITY_BITS);
        let blank = vec![vec![vec![exact::zero(); 2 * MAX_VERTICAL + 1]; 2]; MODES];
        let squares = block_energies(
            &mut e,
            &first.defect().constants,
            &first.defect().traces[1][0],
            &blank,
        )
        .unwrap();
        for (square, radii) in squares.iter().zip(bounded(first).blocks()) {
            assert_eq!(radii.start().upper(), &exact::sqrt_upper(square));
        }
        let total = energy(
            &mut e,
            &first.defect().constants,
            &first.defect().traces[1][0],
            &blank,
        )
        .unwrap();
        assert_eq!(&squares.iter().sum::<Q>(), &total);
        // Transverse blocks of an unsheared mode stay at zero.
        let quiet = TubeBlock {
            mode: 2,
            phase: 0,
            part: TubePart::Transverse,
        };
        for cell in forced.cells() {
            assert!(is_zero(
                cell.state().block(quiet).unwrap().envelope().upper()
            ));
        }
        // A supplied radius bounds every block: each block starts there.
        let mut supplied = ResponseTube::new(TubeStart::Supplied {
            state: exact::ratio(1, 1000),
            rate: Some(exact::ratio(1, 100)),
        })
        .unwrap();
        let mut budget = Budget::new(u64::MAX);
        let cell = supplied
            .extend(
                receipts[1].continuum_defect(&mut budget).unwrap(),
                &mut budget,
            )
            .unwrap();
        for radii in cell.state().blocks() {
            assert_eq!(radii.start().upper(), &exact::ratio(1, 1000));
        }
        for radii in bounded(cell).blocks() {
            assert_eq!(radii.start().upper(), &exact::ratio(1, 100));
        }
        // Twelve blocks at the supplied radius: the global recursion wins.
        assert_eq!(cell.state().envelope(), cell.state().global());
        check_blocks(cell.state(), cell.defect(), TubeChannel::State);
    }

    #[test]
    fn joins_absorb_reference_jumps_and_refusals_leave_the_tube_unchanged() {
        let op = operator(3, 2);
        let receipts = chain_receipts(&op, 2, true);
        let mut budget = Budget::new(u64::MAX);
        let first = receipts[0].continuum_defect(&mut budget).unwrap();
        let mut jumped = receipts[1].continuum_defect(&mut budget).unwrap();
        // A successor that starts away from the endpoint: the join pays its energy.
        let mut moved = receipt(&op, Method::RadauIIA, 0.0625);
        moved.start = receipts[1].start;
        moved.source = receipts[1].source;
        moved.source[0].height[0] += 0.001;
        moved.stages = receipts[1].stages;
        moved.start_load = receipts[1].start_load;
        moved.end_load = receipts[1].end_load;
        let moved = moved.continuum_defect(&mut budget).unwrap();
        let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
        tube.extend(first.clone(), &mut budget).unwrap();
        let before = tube.cells()[0].state().envelope().upper().clone();
        let cell = tube.clone().extend(moved, &mut budget).unwrap().clone();
        // ||J||^2 = R eta^2/2 for a pure height jump of 1/1000 in mode 0.
        let restoring = exact::ratio(31, 8);
        let jump = exact::word(0.001_f64.to_bits()).unwrap();
        let expected = &restoring * &jump * &jump / exact::integer(2);
        assert!(cell.state().join().upper() * cell.state().join().upper() >= expected);
        assert!(cell.state().start().upper() >= &before);
        assert!(cell.state().start().upper() > &before);
        // Refusals: clock, parameters, rest start, premise, budget.
        jumped.identity.start ^= 1;
        let snapshot = tube.cells().len();
        assert_eq!(
            tube.extend(jumped, &mut budget).unwrap_err(),
            TubeRefusal::Clock { cell: 1 }
        );
        let other = operator(4, 2);
        let mut foreign = receipt(&other, Method::RadauIIA, 0.0625);
        foreign.start = receipts[1].start;
        let mut foreign = foreign.continuum_defect(&mut budget).unwrap();
        foreign.identity.parameters[2] ^= 1;
        assert_eq!(
            tube.extend(foreign, &mut budget).unwrap_err(),
            TubeRefusal::Parameters
        );
        let mut short = Budget::new(TUBE_EXTEND_WORK - 1);
        let next = receipts[1].continuum_defect(&mut budget).unwrap();
        assert_eq!(
            tube.extend(next, &mut short).unwrap_err(),
            TubeRefusal::Budget
        );
        assert_eq!(short.remaining(), TUBE_EXTEND_WORK - 1);
        assert_eq!(tube.cells().len(), snapshot);
        let mut not_rest = ResponseTube::new(TubeStart::Rest).unwrap();
        assert_eq!(
            not_rest
                .extend(
                    receipts[1].continuum_defect(&mut budget).unwrap(),
                    &mut budget
                )
                .unwrap_err(),
            TubeRefusal::NotRest
        );
        assert_eq!(
            ResponseTube::new(TubeStart::Supplied {
                state: exact::integer(-1),
                rate: None
            })
            .unwrap_err(),
            TubeRefusal::Premise
        );
        let mut supplied = ResponseTube::new(TubeStart::Supplied {
            state: exact::ratio(1, 1000),
            rate: None,
        })
        .unwrap();
        let cell = supplied
            .extend(
                receipts[1].continuum_defect(&mut budget).unwrap(),
                &mut budget,
            )
            .unwrap();
        assert!(cell.state().start().upper() >= &exact::ratio(1, 1000));
        assert_eq!(cell.rate(), &RateCell::Unbounded(RateLoss::InitialRate));
        assert_eq!(
            supplied.stress(0, 0, 0, 0, 0).unwrap_err(),
            TubeRefusal::Rate(RateLoss::InitialRate)
        );
        assert!(supplied.surface_normal_stress(0, 0, 0, 0).is_ok());
        assert_eq!(
            supplied.surface_normal_stress(1, 0, 0, 0).unwrap_err(),
            TubeRefusal::Cell
        );
    }

    #[test]
    fn load_steps_unbound_the_rate_channel_with_their_reason() {
        let op = operator(2, 1);
        let mut state = op.rest(0.0).unwrap();
        let mut step = [Traction::ZERO; MODES];
        step[0].normal = [0.01, 0.0];
        let mut budget = Budget::new(u64::MAX);
        let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
        let mut rest = ResponseTube::new(TubeStart::Rest).unwrap();
        for (index, loads) in [
            ([Traction::ZERO; MODES], [Traction::ZERO; MODES]),
            (step, step),
        ]
        .into_iter()
        .enumerate()
        {
            let cell = op
                .traction_cell(state.time(), 0.0625, loads.0, loads.1)
                .unwrap();
            let receipt = state
                .prepare(
                    &cell,
                    Method::BackwardEuler,
                    Limits::default(),
                    &mut Budget::new(10_000_000),
                )
                .unwrap()
                .commit();
            let defect = receipt.continuum_defect(&mut budget).unwrap();
            if index == 0 {
                rest.extend(defect.clone(), &mut budget).unwrap();
            }
            tube.extend(defect, &mut budget).unwrap();
        }
        assert!(matches!(tube.cells()[0].rate(), RateCell::Bounded(_)));
        assert_eq!(
            tube.cells()[1].rate(),
            &RateCell::Unbounded(RateLoss::LoadJump { cell: 1 })
        );
        assert_eq!(
            tube.stress(1, 0, 0, 0, 1.0_f64.to_bits()).unwrap_err(),
            TubeRefusal::Rate(RateLoss::LoadJump { cell: 1 })
        );
        let stress = tube.stress(0, 0, 0, 0, 1.0_f64.to_bits()).unwrap();
        let surface = tube.surface_normal_stress(0, 0, 0, 0).unwrap();
        assert!(stress.normal_stress().upper() <= surface.upper());
        assert_eq!(surface.window(), TubeWindow::Instant { cell: 0, theta: 0 });
        assert_eq!(
            tube.stress(0, 0, 0, 0, 2.0_f64.to_bits()).unwrap_err(),
            TubeRefusal::Depth
        );
        // A rest start under load is singular for the rate from the first cell.
        let mut loaded = receipt(&op, Method::BackwardEuler, 0.0625);
        loaded.start_load = step;
        let mut singular = ResponseTube::new(TubeStart::Rest).unwrap();
        let cell = singular
            .extend(loaded.continuum_defect(&mut budget).unwrap(), &mut budget)
            .unwrap();
        assert_eq!(cell.rate(), &RateCell::Unbounded(RateLoss::InitialLoad));
    }

    #[test]
    fn join_energy_matches_the_floating_energy_and_work_is_bounded() {
        let op = operator(MAX_VERTICAL, MAX_VERTICAL);
        let receipt = solved(&op, Method::RadauIIA, loads(1.0));
        let defect = defect(&receipt);
        let mut e = Exact::new(exact::CAPACITY_BITS);
        let blank = vec![vec![vec![exact::zero(); 2 * MAX_VERTICAL + 1]; 2]; MODES];
        let value = energy(&mut e, &defect.constants, &defect.traces[0][1], &blank).unwrap();
        let float = op.energy(receipt.endpoint()).unwrap().total();
        assert!((exact::upper_f64(&value) - float).abs() <= 1e-10 * float);
        assert!(e.ops * 2 <= TUBE_EXTEND_WORK, "{}", e.ops);
    }

    /// The join map bounds the reference's jump by the one-sided radii of
    /// one output at one depth, and refuses every other pairing.
    #[test]
    fn join_stress_sums_the_one_sided_radii_and_refuses_other_pairs() {
        let op = operator(3, 2);
        let ramp = tube(&chain_receipts(&op, 3, true));
        let (start, end, half) = (0, 1.0_f64.to_bits(), 0.5_f64.to_bits());
        for depth in [0.0_f64, 0.5, 1.0].map(f64::to_bits) {
            let left = ramp.stress(0, end, 1, 0, depth).unwrap();
            let right = ramp.stress(1, start, 1, 0, depth).unwrap();
            let jump = ramp.join_stress(1, 1, 0, depth).unwrap();
            let window = TubeWindow::JoinDepth { cell: 1, depth };
            for (radius, sides) in [
                (
                    jump.pressure().upper(),
                    [left.pressure(), right.pressure()].map(|r| r.upper()),
                ),
                (
                    jump.normal_stress().upper(),
                    [left.normal_stress(), right.normal_stress()].map(|r| r.upper()),
                ),
            ] {
                assert_eq!(radius, &(sides[0] + sides[1]));
            }
            assert_eq!(jump.pressure().window(), window);
            assert_eq!(jump.normal_stress().axis(), TubeAxis::Join);
        }
        assert_eq!(
            ramp.join_stress(0, 0, 0, half).unwrap_err(),
            TubeRefusal::Cell
        );
        assert_eq!(
            ramp.join_stress(3, 0, 0, half).unwrap_err(),
            TubeRefusal::Cell
        );
        let side = |cell, theta, depth| ramp.stress(cell, theta, 0, 0, depth).unwrap();
        let (left, right) = (side(0, end, half), side(1, start, half));
        for (a, b) in [
            (&right, &left),
            (&left, &left),
            (&side(0, half, half), &right),
            (&left, &side(1, half, half)),
            (&left, &side(1, start, end)),
            (&left, &side(2, start, half)),
        ] {
            assert_eq!(
                ramp.join(a.pressure(), b.pressure()).unwrap_err(),
                TubeRefusal::Key
            );
        }
        let surface = ramp.surface_normal_stress(0, end, 0, 0).unwrap();
        assert_eq!(ramp.join(&surface, &surface).unwrap_err(), TubeRefusal::Key);
        // A load step at the join: the continuum pressure may jump there.
        let mut state = op.rest(0.0).unwrap();
        let mut step = [Traction::ZERO; MODES];
        step[0].normal = [0.01, 0.0];
        let receipts: Vec<_> = [[Traction::ZERO; MODES], step]
            .into_iter()
            .map(|loads| {
                let cell = op
                    .traction_cell(state.time(), 0.0625, loads, loads)
                    .unwrap();
                state
                    .prepare(
                        &cell,
                        Method::RadauIIA,
                        Limits::default(),
                        &mut Budget::new(10_000_000),
                    )
                    .unwrap()
                    .commit()
            })
            .collect();
        let stepped = tube(&receipts);
        let jump = TubeRefusal::Rate(RateLoss::LoadJump { cell: 1 });
        assert_eq!(stepped.join_stress(1, 0, 0, half).unwrap_err(), jump);
        let one_sided = |cell, theta| {
            let window = TubeWindow::Depth {
                cell,
                theta,
                depth: half,
            };
            Radius::<PhasePressure>::new(window, TubeAxis::Envelope, exact::zero())
        };
        assert_eq!(
            stepped
                .join(&one_sided(0, end), &one_sided(1, start))
                .unwrap_err(),
            jump
        );
    }

    #[test]
    fn a_cell_without_momentum_defect_adds_half_the_kinematic_charge() {
        // Constant kappa on every mode and phase over D = 1/16 s: K = D sum R kappa^2.
        let duration = exact::ratio(1, 16);
        let kappa = exact::ratio(3, 1000);
        let restoring = [
            exact::ratio(31, 8),
            exact::ratio(17, 4),
            exact::ratio(35, 8),
        ];
        let total: Q = restoring.iter().map(|r| r * &kappa * &kappa).sum();
        let kinematic = &duration * total * exact::integer(2);
        // A dyadic start on the root's grid, so its own root is exact.
        for start in [exact::zero(), exact::ratio(5, 8)] {
            let mut e = Exact::new(exact::CAPACITY_BITS);
            let next = advance(&mut e, &start, &exact::zero(), &duration, &kinematic).unwrap();
            let half = exact::sqrt_upper(&(&duration * &kinematic / exact::integer(2)));
            assert_eq!(next, &start + &half);
            let old = advance_cauchy(&mut e, &start, &exact::zero(), &duration, &kinematic);
            assert!(next < old.unwrap());
        }
    }

    fn small() -> impl Strategy<Value = Q> {
        (0_i64..1_000_000, 1_u64..1_000_000).prop_map(|(n, d)| exact::ratio(n, d))
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn envelope_step_is_monotone_in_every_defect(
            x in small(), i in small(), d in small(), k in small(),
            dx in small(), di in small(), dd in small(), dk in small(),
        ) {
            let mut e = Exact::new(exact::CAPACITY_BITS);
            let base = advance(&mut e, &x, &i, &d, &k).unwrap();
            prop_assert!(base >= x);
            for (x2, i2, d2, k2) in [
                (&x + &dx, i.clone(), d.clone(), k.clone()),
                (x.clone(), &i + &di, d.clone(), k.clone()),
                (x.clone(), i.clone(), &d + &dd, k.clone()),
                (x.clone(), i.clone(), d.clone(), &k + &dk),
            ] {
                prop_assert!(advance(&mut e, &x2, &i2, &d2, &k2).unwrap() >= base);
            }
        }

        #[test]
        fn the_supersolution_step_is_never_above_the_cauchy_step(
            x in small(), i in small(), d in small(), k in small(),
        ) {
            let mut e = Exact::new(exact::CAPACITY_BITS);
            let new = advance(&mut e, &x, &i, &d, &k).unwrap();
            let old = advance_cauchy(&mut e, &x, &i, &d, &k).unwrap();
            prop_assert!(new <= old);
            prop_assert_eq!(new == old, is_zero(&(&d * &k)));
        }

        #[test]
        fn square_root_is_monotone_across_grids(x in small(), n in 0_u32..100) {
            // Neighbours within 2^-n relative, down to below the root's grid.
            let tiny = (0..n).fold(exact::integer(1), |t, _| t / exact::integer(2));
            let y = &x + &x * tiny;
            prop_assert!(exact::sqrt_upper(&x) <= exact::sqrt_upper(&y));
        }

        #[test]
        fn square_root_is_an_upper_bound_within_two_to_the_minus_sixty(x in small()) {
            let s = exact::sqrt_upper(&x);
            prop_assert!(&s * &s >= x);
            let shrunk = &s * exact::ratio((1_i64 << 60) - 1, 1_u64 << 60);
            prop_assert!(exact::is_zero(&x) || &shrunk * &shrunk < x);
        }
    }
}

mod point {
    use super::*;

    #[test]
    fn point_radii_follow_the_state_envelope_and_the_exact_surface_defect() {
        let op = operator(3, 2);
        let mut budget = Budget::new(u64::MAX);
        let rest = receipt(&op, Method::RadauIIA, 0.0625);
        let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
        tube.extend(rest.continuum_defect(&mut budget).unwrap(), &mut budget)
            .unwrap();
        let zero = tube.point_radii(0, 0.5_f64.to_bits()).unwrap();
        assert!(is_zero(zero.height().upper()) && is_zero(zero.surface_shear().upper()));
        let stress = tube.point_stress(0, 0, 1.0_f64.to_bits()).unwrap();
        assert!(is_zero(stress.pressure().upper()) && is_zero(stress.normal_stress().upper()));
        let solved = solved(
            &op,
            Method::RadauIIA,
            [[Traction::ZERO; MODES], loads(1.0)[1]],
        );
        let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
        tube.extend(solved.continuum_defect(&mut budget).unwrap(), &mut budget)
            .unwrap();
        let radii = tube.point_radii(0, 1.0_f64.to_bits()).unwrap();
        let x = tube.cells()[0].state().envelope().upper();
        // 4 sum 1/R_m with R = 31/8, 17/4, 35/8, or the poloidal blocks per mode.
        let restoring = [
            exact::ratio(31, 8),
            exact::ratio(17, 4),
            exact::ratio(35, 8),
        ];
        let inverse: Q = restoring.iter().map(|r| exact::integer(4) / r).sum();
        let global = exact::sqrt_upper(&inverse) * x;
        let state = tube.cells()[0].state();
        let blocks: Q = restoring
            .iter()
            .enumerate()
            .map(|(mode, r)| {
                let square: Q = (0..2)
                    .map(|phase| {
                        let block = TubeBlock {
                            mode,
                            phase,
                            part: TubePart::Poloidal,
                        };
                        let upper = state.block(block).unwrap().envelope().upper();
                        upper * upper
                    })
                    .sum();
                exact::sqrt_upper(&(exact::integer(4) * square / r))
            })
            .sum();
        let height = if blocks < global {
            blocks
        } else {
            global.clone()
        };
        assert_eq!(radii.height().upper(), &height);
        assert!(radii.height().upper() <= &global);
        assert!(radii.surface_normal_stress().upper() >= radii.candidate_normal().upper());
        assert!(!is_zero(radii.surface_shear().upper()));
        let instant = TubeWindow::Instant {
            cell: 0,
            theta: 1.0_f64.to_bits(),
        };
        assert_eq!(radii.height().window(), instant);
        assert_eq!(radii.surface_normal_stress().window(), instant);
        let surface = tube
            .point_stress(0, 1.0_f64.to_bits(), 1.0_f64.to_bits())
            .unwrap();
        assert!(surface.normal_stress().upper() <= radii.surface_normal_stress().upper());
        assert_eq!(tube.point_radii(1, 0).unwrap_err(), TubeRefusal::Cell);
    }

    /// Radii of one output at different instants or depths carry different
    /// windows, which every sum and named map refuses.
    #[test]
    fn radii_of_other_instants_or_depths_refuse_to_combine() {
        use super::super::point::{at_surface, surface_normal_stress};
        let op = operator(3, 2);
        let mut budget = Budget::new(u64::MAX);
        let solved = solved(
            &op,
            Method::RadauIIA,
            [[Traction::ZERO; MODES], loads(1.0)[1]],
        );
        let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
        tube.extend(solved.continuum_defect(&mut budget).unwrap(), &mut budget)
            .unwrap();
        let mut exact = Exact::new(exact::CAPACITY_BITS);
        let (half, one) = (0.5_f64.to_bits(), 1.0_f64.to_bits());
        let [early, late, signed] =
            [half, one, (-0.0_f64).to_bits()].map(|theta| tube.point_radii(0, theta).unwrap());
        let zero = tube.point_radii(0, 0).unwrap();
        // Words, not values: `-0` and `0` are different instants.
        assert_eq!(signed.height().upper(), zero.height().upper());
        for (a, b) in [(&early, &late), (&signed, &zero)] {
            assert_ne!(a.height().window(), b.height().window());
            assert_eq!(
                a.height().sum(b.height(), &mut exact).unwrap_err(),
                TubeRefusal::Key
            );
        }
        let same = early.height().sum(early.height(), &mut exact).unwrap();
        assert_eq!(same.window(), early.height().window());
        // The named surface map: one instant only, value the sum.
        assert_eq!(
            surface_normal_stress(early.candidate_normal(), late.restoring()).unwrap_err(),
            TubeRefusal::Key
        );
        let surface = surface_normal_stress(early.candidate_normal(), early.restoring()).unwrap();
        assert_eq!(&surface, early.surface_normal_stress());
        assert_eq!(
            surface.upper(),
            &(early.candidate_normal().upper() + early.restoring().upper())
        );
        let [shallow, deep] = [half, one].map(|depth| tube.stress(0, half, 0, 1, depth).unwrap());
        assert_ne!(shallow.pressure().window(), deep.pressure().window());
        assert_eq!(
            shallow
                .pressure()
                .sum(deep.pressure(), &mut exact)
                .unwrap_err(),
            TubeRefusal::Key
        );
        let [interior, top] = [half, one].map(|depth| tube.point_stress(0, half, depth).unwrap());
        assert_eq!(
            interior
                .normal_stress()
                .sum(top.normal_stress(), &mut exact)
                .unwrap_err(),
            TubeRefusal::Key
        );
        // The surface bound reaches only `r = 1` of its own instant.
        for (stress, radii) in [(&interior, &early), (&top, &late)] {
            assert_eq!(
                at_surface(
                    stress.normal_stress().clone(),
                    radii.surface_normal_stress()
                )
                .unwrap_err(),
                TubeRefusal::Key
            );
        }
        let kept = at_surface(top.normal_stress().clone(), early.surface_normal_stress()).unwrap();
        assert_eq!(&kept, top.normal_stress());
    }
}

mod dual {
    use super::super::dual::{DualMap, poloidal_pair, reflect, solve, systems, transverse_pair};
    use super::super::envelope::advance;
    use super::*;

    fn integral(p: &[Q]) -> Q {
        p.iter()
            .enumerate()
            .map(|(i, c)| c / Q::from_integer(((i + 1) as i64).into()))
            .sum()
    }

    fn product(a: &[Q], b: &[Q]) -> Vec<Q> {
        let mut out = vec![exact::zero(); a.len() + b.len() - 1];
        for (i, x) in a.iter().enumerate() {
            for (j, y) in b.iter().enumerate() {
                out[i + j] += x * y;
            }
        }
        out
    }

    fn square(p: &[Q]) -> Q {
        integral(&product(p, p))
    }

    fn monomial(n: usize, scale: Q) -> Vec<Q> {
        let mut p = vec![exact::zero(); n + 1];
        p[n] = scale;
        p
    }

    fn int(n: usize) -> Q {
        exact::integer(n as i64)
    }

    /// On `phi = r^n` and `psi = r^n`, the certificates reproduce the defect
    /// functionals exactly and satisfy `res^2 <= bound a`; the instant dual
    /// is never above either bound.
    #[test]
    fn certificates_represent_the_defect_and_dominate_its_dual_norm() {
        let op = operator(5, 4);
        let receipt = solved(&op, Method::RadauIIA, loads(1.0));
        let defect = defect(&receipt);
        let c = &defect.constants;
        let (h, mu) = (&c.depth, &c.viscosity);
        let mut e = Exact::new(exact::CAPACITY_BITS);
        for word in [0.0_f64, 0.25, 0.5, 1.0] {
            let theta = exact::word(word.to_bits()).unwrap();
            for m in 0..MODES {
                let mode = &c.modes[m];
                let (q, square_q) = (&mode.relative, &mode.square);
                for p in 0..2 {
                    let parts = &defect.phases[m][p];
                    let f = in_time(&mut e, &parts.vertical, &theta).unwrap();
                    let g_n = exact::evaluate(&mut e, &parts.normal, &theta).unwrap();
                    let g_s = exact::evaluate(&mut e, &parts.shear, &theta).unwrap();
                    let (alpha, beta) = poloidal_pair(
                        &mut e,
                        &mode.dual,
                        q,
                        &vec![f.clone()],
                        &vec![g_n.clone()],
                        &vec![g_s.clone()],
                    )
                    .unwrap();
                    let alpha = reflect(&mut e, &alpha[0]).unwrap();
                    let beta = reflect(&mut e, &beta[0]).unwrap();
                    let bound = h / mu * (square(&alpha) / int(4) + q * square(&beta));
                    let instant = defect.at(word.to_bits(), m, p).unwrap();
                    assert!(instant.poloidal_dual <= bound);
                    let lebesgue = h / mu
                        * ((&instant.vertical + int(2) * &g_n * &g_n) / int(2)
                            + int(2) * &mode.shear_factor * &g_s * &g_s);
                    assert!(instant.poloidal_dual <= lebesgue);
                    assert!(bound < lebesgue, "{word} {m} {p}");
                    for n in 2..=12 {
                        let phi = monomial(n, exact::integer(1));
                        let slope = monomial(n - 1, int(n));
                        let mut strain = monomial(n, q.clone());
                        strain[n - 2] = int(n * (n - 1));
                        let res = -integral(&product(&f, &phi)) + &g_n + int(n) * &g_s;
                        let represented =
                            integral(&product(&alpha, &slope)) + integral(&product(&beta, &strain));
                        assert_eq!(res, represented, "{word} {m} {p} {n}");
                        let a = mu / h * (int(4) * square(&slope) + square(&strain) / q);
                        assert!(&res * &res <= &bound * a);
                    }
                    let f_t = in_time(&mut e, &parts.transverse, &theta).unwrap();
                    let g_t = exact::evaluate(&mut e, &parts.transverse_shear, &theta).unwrap();
                    let (value, slope) =
                        transverse_pair(&mut e, &mode.dual, &vec![f_t.clone()], &vec![g_t.clone()])
                            .unwrap();
                    let value = reflect(&mut e, &value[0]).unwrap();
                    let slope = reflect(&mut e, &slope[0]).unwrap();
                    let bound = h / (mu * square_q) * (square(&value) + square(&slope) / q);
                    let lebesgue = h / (mu * square_q) * (square(&f_t) + int(2) * &g_t * &g_t);
                    assert!(bound < lebesgue, "{word} {m} {p}");
                    for n in 1..=12 {
                        let psi = monomial(n, exact::integer(1));
                        let derivative = monomial(n - 1, int(n));
                        let res = -integral(&product(&f_t, &psi)) + &g_t;
                        let represented = integral(&product(&value, &derivative))
                            + integral(&product(&slope, &psi));
                        assert_eq!(res, represented, "{word} {m} {p} {n}");
                        let a = mu / h * square_q * (square(&derivative) + q * square(&psi));
                        assert!(&res * &res <= &bound * a);
                    }
                }
            }
        }
    }

    /// The binary64 map is admissible by construction; against the exact
    /// minimiser it loses less than one part in a million, and never wins.
    #[test]
    fn the_binary64_map_nearly_attains_the_exact_minimum() {
        let op = operator(6, 5);
        let receipt = solved(&op, Method::RadauIIA, loads(1.0));
        let defect = defect(&receipt);
        let mut e = Exact::new(exact::CAPACITY_BITS);
        for (m, mode) in defect.constants.modes.iter().enumerate() {
            let q = &mode.relative;
            let [poloidal, transverse] = systems(&mut e, q).unwrap();
            let reference = DualMap::from_maps(
                solve(&mut e, poloidal).unwrap(),
                solve(&mut e, transverse).unwrap(),
            );
            for p in 0..2 {
                let parts = &defect.phases[m][p];
                let bound = |map: &DualMap, e: &mut Exact| {
                    let poloidal = super::super::dual::poloidal(
                        e,
                        map,
                        q,
                        &parts.vertical,
                        &parts.normal,
                        &parts.shear,
                    )
                    .unwrap();
                    let transverse = super::super::dual::transverse(
                        e,
                        map,
                        q,
                        &parts.transverse,
                        &parts.transverse_shear,
                    )
                    .unwrap();
                    [poloidal, transverse]
                };
                let used = bound(&mode.dual, &mut e);
                let best = bound(&reference, &mut e);
                for (used, best) in used.iter().zip(&best) {
                    assert!(used >= best, "{m} {p}");
                    assert!(
                        used <= &(best * exact::ratio(1_000_001, 1_000_000)),
                        "{m} {p}"
                    );
                }
            }
        }
    }

    fn lebesgue(defect: &ResponseDefect, channel: TubeChannel) -> Q {
        let mut sum = exact::zero();
        for m in 0..MODES {
            for p in 0..2 {
                let parts = defect.integrals(channel, m, p).unwrap();
                assert!(parts.dual() <= parts.lebesgue());
                sum += parts.lebesgue();
            }
        }
        sum * defect.duration()
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(6))]

        /// Perturbing an exact finite solution: the adopted charge is never
        /// above the L^2 charge, per part and summed, and neither is the
        /// envelope it propagates; the unperturbed solution costs nothing.
        #[test]
        fn the_certificate_never_raises_the_envelope_near_an_exact_solution(
            values in proptest::collection::vec(-1.0_f64..1.0, MODES * 2 * 4),
            radau in any::<bool>(),
        ) {
            let op = operator(3, 2);
            let method = if radau { Method::RadauIIA } else { Method::BackwardEuler };
            let mut held = hydrostatic(&op, method);
            prop_assert!(all_zero(&defect(&held)));
            let stages = method.stages();
            let mut next = values.iter();
            for m in 0..MODES {
                for p in 0..2 {
                    held.stages[0][m].poloidal[0][p] += 1e-3 * next.next().unwrap();
                    held.source[m].transverse[1][p] += 1e-3 * next.next().unwrap();
                    held.stages[stages - 1][m].height[p] += 1e-4 * next.next().unwrap();
                    held.end_load[m].shear[p][0] += 1e-3 * next.next().unwrap();
                }
            }
            let perturbed = defect(&held);
            let start = exact::ratio(1, 1000);
            let mut tube = ResponseTube::new(TubeStart::Supplied {
                state: start.clone(),
                rate: Some(start.clone()),
            })
            .unwrap();
            let cell = tube.extend(perturbed.clone(), &mut Budget::new(u64::MAX)).unwrap();
            let mut e = Exact::new(exact::CAPACITY_BITS);
            for channel in [TubeChannel::State, TubeChannel::Rate] {
                let old = lebesgue(&perturbed, channel);
                prop_assert!(perturbed.momentum(channel) <= &old);
                let new = advance(
                    &mut e,
                    &start,
                    perturbed.momentum(channel),
                    perturbed.duration(),
                    perturbed.kinematic(channel),
                )
                .unwrap();
                let before = advance(&mut e, &start, &old, perturbed.duration(), perturbed.kinematic(channel))
                    .unwrap();
                prop_assert!(new <= before);
                let uppers = |r: [&Radius<_>; 2]| r.map(|radius| radius.upper().clone());
                let [global, envelope] = match channel {
                    TubeChannel::State => [cell.state().global(), cell.state().envelope()]
                        .map(|radius| radius.upper().clone()),
                    TubeChannel::Rate => match cell.rate() {
                        RateCell::Bounded(rate) => uppers([rate.global(), rate.envelope()]),
                        RateCell::Unbounded(loss) => panic!("{loss:?}"),
                    },
                };
                // The blocks may only lower the global recursion.
                prop_assert_eq!(global, new.clone());
                prop_assert!(envelope <= new);
            }
        }
    }
}

mod independent {
    use super::*;

    fn word(value: f64) -> Q {
        exact::word(value.to_bits()).unwrap()
    }

    fn padded(mut p: Vec<Q>, width: usize) -> Vec<Q> {
        p.resize(width, exact::zero());
        p
    }

    /// `int_0^1 p^2` by expanding the square term by term.
    fn square(p: &[Q]) -> Q {
        let mut sum = exact::zero();
        for (i, a) in p.iter().enumerate() {
            for (j, b) in p.iter().enumerate() {
                sum += a * b / exact::integer((i + j + 1) as i64);
            }
        }
        sum
    }

    /// `int_0^1 int_0^1 p^2` for `p[theta power][r power]`.
    fn square2(p: &[Vec<Q>]) -> Q {
        let mut sum = exact::zero();
        for (t, a) in p.iter().enumerate() {
            for (u, b) in p.iter().enumerate() {
                for (i, x) in a.iter().enumerate() {
                    for (j, y) in b.iter().enumerate() {
                        sum += x * y / exact::integer(((t + u + 1) * (i + j + 1)) as i64);
                    }
                }
            }
        }
        sum
    }

    /// A hand-built backward-Euler cell, not a solve: `W = w theta r^2`,
    /// `B = b theta r`, `eta` affine, affine normal and shear loads, in mode
    /// 0 phase 0 only. Its defect is written out from the formulas of the
    /// design note in closed form and must match `ResponseDefect` exactly.
    #[test]
    fn a_constructed_nonzero_cell_has_its_closed_form_defect() {
        let op = operator(3, 2);
        let mut cell = receipt(&op, Method::BackwardEuler, 0.125);
        let (w, b, e0, e1) = (0.5, 0.25, 0.25, 0.375);
        let (n0, n1, sx0, sx1, ty0, ty1) = (1.0, 1.5, 0.5, 0.25, 0.125, 0.5);
        cell.stages[0][0].poloidal[0][0] = w;
        cell.stages[0][0].transverse[0][0] = b;
        cell.source[0].height[0] = e0;
        cell.stages[0][0].height[0] = e1;
        cell.start_load[0].normal[0] = n0;
        cell.end_load[0].normal[0] = n1;
        cell.start_load[0].shear[0][1] = sx0;
        cell.end_load[0].shear[0][1] = sx1;
        cell.start_load[0].shear[1][0] = ty0;
        cell.end_load[0].shear[1][0] = ty1;
        let defect = defect(&cell);
        // h = 2, rho = 3, mu = 1/8, g = 5/4, gamma = 1/2, k = (1/2, 0):
        // q^2 = 1/4, Q = 1, R = 31/8, D = 1/8.
        let (h, rho, mu) = (exact::integer(2), exact::integer(3), exact::ratio(1, 8));
        let (q2, big_q, restoring, d) = (
            exact::ratio(1, 4),
            exact::integer(1),
            exact::ratio(31, 8),
            exact::ratio(1, 8),
        );
        let (k_x, mass, viscous) = (exact::ratio(1, 2), &rho * &h, &mu / &h);
        let (w, b, e0, e1) = (word(w), word(b), word(e0), word(e1));
        let affine = |a: f64, z: f64| vec![word(a), word(z) - word(a)];
        let zero = exact::zero;
        // F = rho h (W_t - W_t''/Q) + (mu/h)(W''''/Q - 2 W'' + Q W),
        // W_t = (w/D) r^2, W'' = 2 w theta, W'''' = 0.
        let rate = &w / &d;
        let vertical = vec![
            padded(
                vec![
                    -(&mass * &rate * exact::integer(2) / &big_q),
                    zero(),
                    &mass * &rate,
                ],
                10,
            ),
            padded(
                vec![
                    -(&viscous * &w * exact::integer(4)),
                    zero(),
                    &viscous * &big_q * &w,
                ],
                10,
            ),
        ];
        // G_n = N - R eta - (rho h/Q) W_t'(1) - (mu/h)(3 W'(1) - W'''(1)/Q),
        // W_t'(1) = 2 w/D, W'(1) = 2 w theta, W''' = 0.
        let normal_load = affine(n0, n1);
        let normal = vec![
            &normal_load[0] - &restoring * &e0 - &mass / &big_q * exact::integer(2) * &rate,
            &normal_load[1] - &restoring * (&e1 - &e0) - &viscous * exact::integer(6) * &w,
        ];
        // G_s = S - (mu/(h Q))(W''(1) + Q W(1)), S = -(k_x tau_x,1)/(q^2 h).
        let tau = affine(sx0, sx1);
        let s = |t: usize| -(&k_x * &tau[t]) / (&q2 * &h);
        let shear = vec![
            s(0),
            s(1) - &viscous / &big_q * (exact::integer(2) + &big_q) * &w,
        ];
        // F_t = q^2 (rho h B_t + (mu/h)(Q B - B'')), B = b theta r.
        let transverse = vec![
            padded(vec![zero(), &q2 * &mass * &b / &d], 9),
            padded(vec![zero(), &q2 * &viscous * &big_q * &b], 9),
        ];
        // G_t = k_perp . tau_0 - (mu/h) q^2 B'(1), k_perp = (0, k_x).
        let t_y = affine(ty0, ty1);
        let transverse_shear = vec![&k_x * &t_y[0], &k_x * &t_y[1] - &viscous * &q2 * &b];
        // kappa = W(1) - eta_t.
        let kinematic = vec![-(&e1 - &e0) / &d, w.clone()];
        let parts = &defect.phases[0][0];
        let trim = |p: &Vec<Vec<Q>>| p.iter().take(2).cloned().collect::<Vec<_>>();
        let trim1 = |p: &Vec<Q>| padded(p.clone(), 2);
        assert_eq!(trim(&parts.vertical), vertical);
        assert!(parts.vertical.iter().skip(2).flatten().all(is_zero));
        assert_eq!(trim(&parts.transverse), transverse);
        assert_eq!(trim1(&parts.normal), normal);
        assert_eq!(trim1(&parts.shear), shear);
        assert_eq!(trim1(&parts.transverse_shear), transverse_shear);
        assert_eq!(trim1(&parts.kinematic), kinematic);
        // The squared integrals and both L^2 charges, independently.
        let integrals = defect.integrals(TubeChannel::State, 0, 0).unwrap();
        assert_eq!(integrals.vertical(), &square2(&vertical));
        assert_eq!(integrals.normal(), &square(&normal));
        assert_eq!(integrals.kinematic(), &square(&kinematic));
        let c_q = exact::integer(2); // max(2 Q, Q^2/4) at Q = 1.
        let lebesgue = &h / &mu
            * ((square2(&vertical) + exact::integer(2) * square(&normal)) / exact::integer(2)
                + exact::integer(2) * &c_q * square(&shear))
            + &h / (&mu * &q2)
                * (square2(&transverse) + exact::integer(2) * square(&transverse_shear));
        assert_eq!(integrals.lebesgue(), &lebesgue);
        assert!(integrals.dual() < integrals.lebesgue());
        assert_eq!(
            defect.kinematic(TubeChannel::State),
            &(&d * &restoring * square(&kinematic))
        );
        // Every other mode and phase is untouched and costs nothing.
        for (m, p) in [(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] {
            let other = defect.integrals(TubeChannel::State, m, p).unwrap();
            assert!(
                is_zero(other.lebesgue()) && is_zero(other.dual()),
                "{m} {p}"
            );
        }
    }

    /// `point_stress` reads each phase pair `(a_0, a_1)` as
    /// `sqrt(2)(a_0 cos + a_1 sin)`: per mode the root of both phases'
    /// squared radii, summed over modes, outward. Both phases are loaded, so
    /// neither alone gives the radius.
    #[test]
    fn point_stress_reconstructs_both_phases_of_every_mode() {
        let op = operator(3, 2);
        let mut start = [Traction::ZERO; MODES];
        let mut end = [Traction::ZERO; MODES];
        for m in 0..MODES {
            start[m].normal = [0.0, 0.0];
            end[m].normal = [0.01 * (m as f64 + 1.0), -0.02];
            end[m].shear = [[0.0, 0.003], [-0.002, 0.0]];
        }
        let receipt = solved(&op, Method::RadauIIA, [start, end]);
        let mut budget = Budget::new(u64::MAX);
        let mut tube = ResponseTube::new(TubeStart::Rest).unwrap();
        tube.extend(receipt.continuum_defect(&mut budget).unwrap(), &mut budget)
            .unwrap();
        let theta = 0.75_f64.to_bits();
        for depth in [0.0_f64, 0.5, 1.0] {
            let mut radii = vec![
                vec![
                    [exact::zero(), exact::zero()],
                    [exact::zero(), exact::zero()]
                ];
                MODES
            ];
            for m in 0..MODES {
                for p in 0..2 {
                    let phase = tube.stress(0, theta, m, p, depth.to_bits()).unwrap();
                    radii[m][p] = [
                        phase.pressure().upper().clone(),
                        phase.normal_stress().upper().clone(),
                    ];
                    assert!(!is_zero(&radii[m][p][0]), "{m} {p}");
                }
            }
            let combined = tube.point_stress(0, theta, depth.to_bits()).unwrap();
            let window = TubeWindow::Depth {
                cell: 0,
                theta,
                depth: depth.to_bits(),
            };
            assert_eq!(combined.pressure().window(), window);
            assert_eq!(combined.normal_stress().window(), window);
            let root_two = exact::sqrt_upper(&exact::integer(2));
            for (slot, total) in [
                (0, combined.pressure().upper()),
                (1, combined.normal_stress().upper()),
            ] {
                let mut sum = exact::zero();
                let mut single = exact::zero();
                for m in 0..MODES {
                    let [a, b] = [&radii[m][0][slot], &radii[m][1][slot]];
                    sum += exact::sqrt_upper(&(a * a + b * b));
                    single += if a > b { a.clone() } else { b.clone() };
                }
                let expected = &root_two * sum;
                if slot == 1 && depth == 1.0 {
                    let surface = tube.point_radii(0, theta).unwrap();
                    let surface = surface.surface_normal_stress().upper().clone();
                    let lesser = if surface < expected {
                        surface
                    } else {
                        expected.clone()
                    };
                    assert_eq!(total, &lesser);
                } else {
                    assert_eq!(total, &expected, "{depth} {slot}");
                    assert!(total > &(&root_two * single));
                }
                // Each mode at its own worst sampled phase, worst signs: inside
                // the phase reconstruction.
                let point: f64 = (0..MODES)
                    .map(|m| {
                        (0..256)
                            .map(|step| {
                                let angle = f64::from(step) * std::f64::consts::TAU / 256.0;
                                2f64.sqrt()
                                    * (value(&radii[m][0][slot]) * angle.cos().abs()
                                        + value(&radii[m][1][slot]) * angle.sin().abs())
                            })
                            .fold(0.0, f64::max)
                    })
                    .sum();
                assert!(point <= value(&expected) * (1.0 + 1e-12), "{depth} {slot}");
            }
        }
    }
}

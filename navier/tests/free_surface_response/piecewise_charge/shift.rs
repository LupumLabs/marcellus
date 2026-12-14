//! The shift of a cell and its price (Lean `DeclaredShift`). The reference
//! is shifted by a time primitive of its own defect, `U = C + D P(theta)
//! psi`, `P = theta (theta - 1)^2 / 3`, along the skew shift
//! `psi = (-R c_eta beta_0, k2)` with the restoring words `beta_0 =
//! M^-1 tr` of the stepper. The kernel builds the words of `psi`, its
//! constant packet and the exact functionals the shifted rows read; the
//! stored packet and the charge kernels are unchanged.
//!
//! Tests: the words and functionals of the shift against a rational
//! transcription of Lean on a synthetic packet and a stepper cell, with the
//! refusals of the builder; the shifted price against the rational price of
//! `Lambda + (beta / 3, 0, 0)`.
use super::declared::{Words, large, synthetic};
use super::defect::{Cholesky, PRIMAL};
use super::port::BENCHMARK;
use super::port_allowance::ratio_to_f64;
use super::sharp_allowance::benchmark_operator;
use super::sharp_radius::WATER;
use super::*;
use navier::free_surface::response::MODES;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use navier::free_surface::response::piecewise_flow::{PiecewiseOperator, T9_DOF};
use std::time::Instant;

fn pow2(k: i64) -> Q {
    let one = BigInt::from(1);
    if k >= 0 {
        Q::from_integer(one << k as usize)
    } else {
        Q::new(one.clone(), one << (-k) as usize)
    }
}

/// The words of mode `m` of declared words at `node`.
pub(super) fn of(load: &DeclaredLoadWordsV1, node: usize, m: usize) -> &DeclaredModeWordsV1 {
    if m == CROSSWIND {
        &load.crosswind[node]
    } else {
        &load.values[node][SHARP_MODES.iter().position(|&k| k == m).unwrap()]
    }
}

/// The restoring words `beta_0 = M^-1 tr` of every mode, the same on both
/// phases: `m(beta_0, phi) = phi_W(1)` in the stepper's mass.
pub(super) fn restoring_choice(operator: &PiecewiseOperator) -> ShiftChoiceV1 {
    let top = operator.top_w_trace();
    ShiftChoiceV1 {
        modes: std::array::from_fn(|m| {
            let mass = Cholesky::new(operator.matrices(m).unwrap().mass(), PRIMAL);
            let beta = mass.solve(top);
            let mut words = [[0; 2]; T9_DOF];
            for i in 0..T9_DOF {
                words[i] = [beta[i].to_bits(); 2];
            }
            ModeShiftV1::Restoring(words)
        }),
    }
}

// Rational transcription of Lean.

/// Fractional bits of a binary64 word.
fn fractional(bits: u64) -> i64 {
    let field = ((bits >> 52) & 0x7ff) as i64;
    let mut mantissa = bits & ((1_u64 << 52) - 1);
    let mut power = -1074;
    if field != 0 {
        mantissa |= 1_u64 << 52;
        power = field - 1075;
    }
    if mantissa == 0 {
        return 0;
    }
    while mantissa & 1 == 0 {
        mantissa >>= 1;
        power += 1;
    }
    (-power).max(0)
}

/// The finest fractional bit of the words the declared charge admits for
/// `packet` with no dual or declared words.
fn finest(packet: &PiecewiseCellWordsV1) -> i64 {
    let mut out = 0;
    let mut see = |w: u64| out = out.max(fractional(w));
    packet.parameters.iter().for_each(|&w| see(w));
    see(packet.duration);
    for node in 0..3 {
        let states = if node == 0 {
            &packet.source
        } else {
            &packet.stages[node - 1]
        };
        for state in states {
            state.poloidal.iter().flatten().for_each(|&w| see(w));
            state.transverse.iter().flatten().for_each(|&w| see(w));
            state.height.iter().for_each(|&w| see(w));
        }
    }
    packet
        .endpoint_load
        .iter()
        .flatten()
        .flatten()
        .flatten()
        .for_each(|&w| see(w));
    out
}

/// The binary64 word nearest to `x`, ties to even, among `k 2^j` with
/// `|k| < 2^53` and `j >= -floor`.
fn nearest(x: &Q, floor: i64) -> u64 {
    if *x == q(0) {
        return 0;
    }
    let negative = *x < q(0);
    let a = if negative { -x } else { x.clone() };
    let mut t = a.numer().bits() as i64 - a.denom().bits() as i64;
    while pow2(t) > a {
        t -= 1;
    }
    while pow2(t + 1) <= a {
        t += 1;
    }
    let mut j = (t - 52).max(-floor);
    let scaled = &a / pow2(j);
    let whole = scaled.floor();
    let rest = &scaled - &whole;
    let mut k: u64 = whole.to_integer().try_into().unwrap();
    let half = Q::new(BigInt::from(1), BigInt::from(2));
    if rest > half || (rest == half && k & 1 == 1) {
        k += 1;
    }
    if k == 1 << 53 {
        k >>= 1;
        j += 1;
    }
    if k == 0 {
        return 0;
    }
    let value = k as f64 * 2f64.powi(j as i32);
    (if negative { -value } else { value }).to_bits()
}

/// `W(1)` of the poloidal words of block `(m, p)` per time power, Lean
/// `sum_e increments (b.V i)`, and the height curve, `scalarPowers b.eta`.
fn block_oracle(packet: &PiecewiseCellWordsV1, m: usize, p: usize) -> ([Q; 3], [Q; 3]) {
    let mut top: [Q; 3] = std::array::from_fn(|_| q(0));
    for e in 0..9 {
        let v = oracle_field(packet, &DualNodeWords::ZERO, [m, p], e, [false, false]);
        let w = space_integral(&v, &exact_width(e), &top);
        top = space_top(&w);
    }
    let eta = curve([
        packet.source[m].height[p],
        packet.stages[0][m].height[p],
        packet.stages[1][m].height[p],
    ]);
    (top, eta)
}

/// Lean `(parameterScales c.parameters m).R`.
fn restoring_q(packet: &PiecewiseCellWordsV1, m: usize) -> Q {
    let [_, rho, _, g, gamma, k0] = packet.parameters.map(word);
    let n = q(i64::from(
        WAVES[m][0] * WAVES[m][0] + WAVES[m][1] * WAVES[m][1],
    ));
    &rho * &g + &gamma * &k0 * &k0 * n
}

/// Lean `scalarTimeMoment`.
fn time_moment(a: &[Q; 3]) -> Q {
    let mut sum = q(0);
    for i in 0..3 {
        for j in 0..3 {
            sum += &a[i] * &a[j] / q((i + j + 1) as i64);
        }
    }
    sum
}

/// The shift of a cell by the transcription: the state words of the shift
/// packet, the load words, and `KH`, `Q`, `Hh`.
struct ShiftOracle {
    states: [PiecewiseModeWords; MODES],
    load: [[[u64; 2]; T9_DOF]; MODES],
    kinematic: Q,
    profile: Q,
    readout: Q,
}

fn shift_oracle(packet: &PiecewiseCellWordsV1, choice: &ShiftChoiceV1) -> ShiftOracle {
    let floor = finest(packet);
    let d = word(packet.duration);
    let mut states = empty(BENCHMARK, 1.0).source;
    let mut load = [[[0; 2]; T9_DOF]; MODES];
    let mut kinematic = q(0);
    let mut readout = q(0);
    for m in 0..MODES {
        let r = restoring_q(packet, m);
        for p in 0..2 {
            let (top, eta) = block_oracle(packet, m, p);
            let h = match &choice.modes[m] {
                ModeShiftV1::Unshifted => 0,
                ModeShiftV1::Restoring(words) => {
                    for i in 0..T9_DOF {
                        let b0 = word(words[i][p]);
                        states[m].poloidal[i][p] = nearest(&(-&r * &eta[2] * &b0), floor);
                        load[m][i][p] = nearest(&(&r * &top[2] * &b0), floor);
                    }
                    nearest(&top[2], floor)
                }
            };
            states[m].height[p] = h;
            let h = word(h);
            // Lean `shiftedKappa`: `b.kappa - h (1/3, -4/3, 1)`.
            let kappa = [
                &top[0] - &eta[1] / &d - &h / q(3),
                &top[1] - q(2) * &eta[2] / &d + q(4) * &h / q(3),
                &top[2] - &h,
            ];
            kinematic += &d * &r * time_moment(&kappa);
            readout += &r * &h * &h;
        }
    }
    let mut shift = empty(BENCHMARK, 1.0);
    shift.source = states;
    shift.stages = [states; 2];
    let mut profile = q(0);
    for m in 0..MODES {
        for p in 0..2 {
            let (tau, _) = block_oracle(&shift, m, p);
            profile += restoring_q(packet, m) * &tau[0] * &tau[0];
        }
    }
    ShiftOracle {
        states,
        load,
        kinematic,
        profile,
        readout,
    }
}

/// Newton divided differences at `0, 1/3, 1` of rational node values.
fn rational_curve(y: [Q; 3]) -> [Q; 3] {
    let first = (&y[1] - &y[0]) * q(3);
    let second = (&y[2] - &y[1]) * q(3) / q(2) - &first;
    [y[0].clone(), first - &second / q(3), second]
}

/// The slope on element `e` of rational node values `value(i, node)` in the
/// T9 primal coordinates.
fn rational_field(value: &dyn Fn(usize, usize) -> Q, e: usize) -> Tensor {
    let mut out = zero_tensor();
    for side in 0..2 {
        let node = e + side;
        if node > 0 {
            let values = rational_curve(std::array::from_fn(|t| value(node - 1, t)));
            let shape = if side == 0 {
                [q(1), q(-1)]
            } else {
                [q(0), q(1)]
            };
            add_tensor(&mut out, &outer(&values, &shape), q(1));
        }
    }
    for j in 0..5 {
        let values = rational_curve(std::array::from_fn(|t| value(9 + e * 5 + j, t)));
        add_tensor(&mut out, &outer(&values, &integrated_legendre(j + 1)), q(1));
    }
    out
}

/// Lean `D * declaredKinetic c m words` of rational words `value(p, i,
/// node)`: `D^2 rho h sum_p sum_e width (T(W, W) + T(V, V) / Q)`.
fn rational_price(
    packet: &PiecewiseCellWordsV1,
    m: usize,
    value: &dyn Fn(usize, usize, usize) -> Q,
) -> Q {
    let [h, rho, _, _, _, k0] = packet.parameters.map(word);
    let d = word(packet.duration);
    let [nx, ny] = WAVES[m].map(|v| q(i64::from(v)));
    let big_q = &k0 * &k0 * (&nx * &nx + &ny * &ny) * &h * &h;
    let mut sum = q(0);
    for p in 0..2 {
        let mut prefix: [Q; 3] = std::array::from_fn(|_| q(0));
        for e in 0..9 {
            let width = exact_width(e);
            let v = rational_field(&|i, node| value(p, i, node), e);
            let w = space_integral(&v, &width, &prefix);
            prefix = space_top(&w);
            sum += &width * (tensor_square(&w) + tensor_square(&v) / &big_q);
        }
    }
    &d * &d * &rho * &h * sum
}

/// Dyadic restoring words of every mode.
fn dyadic_choice(seed: u64) -> ShiftChoiceV1 {
    let mut words = Words(seed);
    ShiftChoiceV1 {
        modes: std::array::from_fn(|_| {
            let mut out = [[0; 2]; T9_DOF];
            for coordinate in out.iter_mut() {
                *coordinate = [words.next(3), words.next(3)];
            }
            ModeShiftV1::Restoring(out)
        }),
    }
}

fn assert_shift(packet: &PiecewiseCellWordsV1, choice: &ShiftChoiceV1) -> CellShift {
    let started = Instant::now();
    let shift = evaluate_cell_shift(packet, choice).unwrap();
    let elapsed = started.elapsed();
    let oracle = shift_oracle(packet, choice);
    for m in 0..MODES {
        let mine = &shift.packet().source[m];
        assert_eq!(mine.poloidal, oracle.states[m].poloidal, "beta of mode {m}");
        assert_eq!(mine.height, oracle.states[m].height, "h of mode {m}");
        assert_eq!(mine.transverse, [[0; 2]; T9_DOF]);
        assert_eq!(shift.rate()[m].poloidal, oracle.states[m].poloidal);
        for node in 0..3 {
            assert_eq!(
                of(shift.load(), node, m).poloidal,
                oracle.load[m],
                "mu of {m}"
            );
        }
    }
    assert_eq!(shift.packet().stages, [shift.packet().source; 2]);
    assert!(
        shift
            .packet()
            .endpoint_load
            .iter()
            .flatten()
            .flatten()
            .flatten()
            .all(|&w| w == 0)
    );
    assert_eq!(shift.packet().parameters, packet.parameters);
    assert_eq!(shift.packet().duration, packet.duration);
    assert_eq!(ratio(shift.kinematic()), oracle.kinematic, "KH");
    assert_eq!(ratio(shift.profile()), oracle.profile, "Q");
    assert_eq!(ratio(shift.readout()), oracle.readout, "Hh");
    eprintln!(
        "shift: {elapsed:.2?}, bits {}, KH {:.4e}, Q {:.4e}, Hh {:.4e}",
        shift.statistics().maximum_intermediate_bits,
        ratio_to_f64(&oracle.kinematic),
        ratio_to_f64(&oracle.profile),
        ratio_to_f64(&oracle.readout)
    );
    shift
}

/// The words and functionals of the shift against the transcription, on a
/// synthetic packet with dyadic restoring words and on a stepper cell with
/// the restoring words of the stepper; with no shift every word is zero,
/// `Q = Hh = 0` and `KH` is the declared charge's kinematic charge.
#[test]
fn shift_words_and_functionals_match_the_rational_transcription_of_lean() {
    large(functionals);
}

fn functionals() {
    let (packet, dual) = synthetic(17);
    let shift = assert_shift(&packet, &dyadic_choice(5));
    assert!(ratio(shift.profile()) > q(0) && ratio(shift.readout()) > q(0));
    let mut partly = dyadic_choice(9);
    partly.modes[CROSSWIND] = ModeShiftV1::Unshifted;
    assert_shift(&packet, &partly);
    let none = assert_shift(&packet, &ShiftChoiceV1::NONE);
    let charge = evaluate_declared_charge(&packet, &dual, &DeclaredLoadWordsV1::ZERO).unwrap();
    assert_eq!(ratio(none.kinematic()), ratio(charge.kinematic()));
    assert_eq!(ratio(none.profile()), q(0));
    assert_eq!(ratio(none.readout()), q(0));
    assert_eq!(none.packet().source, empty(BENCHMARK, 1.0).source);
    let solved = &WATER[1];
    let choice = restoring_choice(&benchmark_operator());
    let shift = assert_shift(&solved.packet, &choice);
    let charge =
        evaluate_declared_charge(&solved.packet, &solved.dual, &DeclaredLoadWordsV1::ZERO).unwrap();
    let k = ratio(charge.kinematic());
    eprintln!(
        "stepper cell: K {:.4e}, KH {:.4e} ({:.2e} of K)",
        ratio_to_f64(&k),
        ratio_to_f64(&ratio(shift.kinematic())),
        ratio_to_f64(&(ratio(shift.kinematic()) / &k))
    );
    assert!(ratio(shift.kinematic()) * q(100) < k);
    let mut nan = choice;
    if let ModeShiftV1::Restoring(words) = &mut nan.modes[2] {
        words[7][1] = f64::NAN.to_bits();
    }
    assert!(matches!(
        evaluate_cell_shift(&solved.packet, &nan),
        Err(ChargeRefusal::Nonfinite)
    ));
    let mut fine = choice;
    if let ModeShiftV1::Restoring(words) = &mut fine.modes[0] {
        words[3][0] = 5e-324_f64.to_bits();
    }
    assert!(matches!(
        evaluate_cell_shift(&solved.packet, &fine),
        Err(ChargeRefusal::InputCapacity)
    ));
    let mut swapped = solved.packet.clone();
    swapped.integer_waves.swap(0, 2);
    assert!(matches!(
        evaluate_cell_shift(&swapped, &choice),
        Err(ChargeRefusal::Descriptor)
    ));
}

/// The shifted price of every mode against the rational price of the words
/// `Lambda + (beta / 3, 0, 0)`; zero rate words give the declared price.
#[test]
fn shifted_price_matches_the_rational_transcription_of_lean() {
    large(shifted_price);
}

fn shifted_price() {
    let (packet, _) = synthetic(23);
    let declared = super::declared::declared_words(5, 1);
    let shift = evaluate_cell_shift(&packet, &dyadic_choice(3)).unwrap();
    let rate = shift.rate();
    let price = evaluate_shifted_price(&packet, &declared, rate).unwrap();
    for (m, beta) in rate.iter().enumerate() {
        let exact = rational_price(&packet, m, &|p, i, node| {
            let base = word(of(&declared, node, m).poloidal[i][p]);
            if node == 0 {
                base + word(beta.poloidal[i][p]) / q(3)
            } else {
                base
            }
        });
        assert_eq!(ratio(&price.modes()[m]), exact, "mode {m}");
    }
    let zero = [DeclaredModeWordsV1 {
        poloidal: [[0; 2]; T9_DOF],
    }; MODES];
    let plain = evaluate_declared_price(&packet, &declared).unwrap();
    let shifted = evaluate_shifted_price(&packet, &declared, &zero).unwrap();
    for m in 0..MODES {
        assert_eq!(ratio(&plain.modes()[m]), ratio(&shifted.modes()[m]));
    }
    let structured = {
        let mut out = DeclaredLoadWordsV1::ZERO;
        for (position, &m) in SHARP_MODES.iter().enumerate() {
            out.values[0][position].poloidal = rate[m].poloidal;
        }
        out.crosswind[0].poloidal = rate[CROSSWIND].poloidal;
        out
    };
    // `(beta, 0, 0)` declared and shifted along `beta` is `(4 beta / 3, 0,
    // 0)`: 16/9 of the price of `(beta, 0, 0)`.
    let doubled = evaluate_shifted_price(&packet, &structured, rate).unwrap();
    let single = evaluate_declared_price(&packet, &structured).unwrap();
    for m in 0..MODES {
        assert_eq!(
            ratio(&doubled.modes()[m]),
            ratio(&single.modes()[m]) * q(16) / q(9)
        );
    }
    let mut nan = *rate;
    nan[1].poloidal[4][0] = f64::NAN.to_bits();
    assert!(matches!(
        evaluate_shifted_price(&packet, &declared, &nan),
        Err(ChargeRefusal::Nonfinite)
    ));
}

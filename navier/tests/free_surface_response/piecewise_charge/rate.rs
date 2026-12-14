use super::*;
use navier::free_surface::response::piecewise_flow::charge::kernel::{
    mixed::evaluate_cell as mixed_cell,
    rate::{self, PiecewiseRateError, RateEndpoint, RateField, RateRadius, RateRefusal},
};
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
};
use navier::free_surface::response::piecewise_flow::{
    PiecewiseFlowError, PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
};
use navier::free_surface::response::{Budget, Cancellation, Loads, MODES, Traction};

#[derive(Debug, Default, PartialEq)]
struct Oracle {
    i: Q,
    k: Q,
    e: Q,
    i_mix: Q,
    j: Q,
    i_rate: Q,
    k_rate: Q,
    i_mix_rate: Q,
    j_rate: Q,
    e_start: Q,
    e_end: Q,
}

fn scalar_square(value: &[Q; 3]) -> Q {
    (0..3)
        .map(|t| {
            (0..3)
                .map(|u| &value[t] * &value[u] / q((t + u + 1) as i64))
                .sum::<Q>()
        })
        .sum()
}
fn scalar_rate(value: &[Q; 3], duration: &Q) -> [Q; 3] {
    [&value[1] / duration, q(2) * &value[2] / duration, q(0)]
}
/// D^-1 dU/dtheta at theta=0 or 1, as a theta-constant tensor.
fn endpoint_rate(value: &Tensor, duration: &Q, end: bool) -> Tensor {
    let mut out = zero_tensor();
    for i in 0..10 {
        let slope = if end {
            &value[1][i] + q(2) * &value[2][i]
        } else {
            value[1][i].clone()
        };
        out[0][i] = slope / duration;
    }
    out
}
fn scalar_endpoint_rate(value: &[Q; 3], duration: &Q, end: bool) -> Q {
    let slope = if end {
        &value[1] + q(2) * &value[2]
    } else {
        value[1].clone()
    };
    slope / duration
}

/// The parent's full signed monomial moment, with one common denominator so
/// the 900 cross terms accumulate as integers.
fn square(value: &Tensor) -> Q {
    let one = BigInt::from(1);
    let den = value.iter().flatten().fold(one.clone(), |acc, x| {
        let reduced = Q::new(acc.clone(), x.denom().clone());
        acc * reduced.denom()
    });
    let ints: Vec<Vec<BigInt>> = value
        .iter()
        .map(|row| row.iter().map(|x| x.numer() * (&den / x.denom())).collect())
        .collect();
    // lcm over (t+u+1)(i+j+1), t,u<3 and i,j<10.
    let lcm = 60_i64 * 232_792_560;
    let mut sum = BigInt::from(0);
    for (t, a) in ints.iter().enumerate() {
        for (u, b) in ints.iter().enumerate() {
            for (i, x) in a.iter().enumerate() {
                for (j, y) in b.iter().enumerate() {
                    let weight = lcm / ((t + u + 1) * (i + j + 1)) as i64;
                    sum += x * y * weight;
                }
            }
        }
    }
    Q::new(sum, &den * &den * lcm)
}

/// Rate rows at theta=1 for one element: V_t, W_t, B_t.
type EndRows = Vec<((usize, usize, usize), [Tensor; 3])>;

// Independent Newton interpolation, Legendre recurrence and full signed
// monomial moments with affine loads. Rates differentiate the final flux
// tensors in theta, not the native differentiated inputs.
fn block_oracle(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    m: usize,
    p: usize,
    out: &mut Oracle,
    rows: &mut EndRows,
) {
    let [h, rho, mu, g, gamma, k0] = packet.parameters.map(word);
    let d = word(packet.duration);
    let n = q(i64::from(
        WAVES[m][0] * WAVES[m][0] + WAVES[m][1] * WAVES[m][1],
    ));
    let q2 = &k0 * &k0 * n;
    let relative = &q2 * &h * &h;
    let restoring = &rho * g + gamma * &q2;
    let cbar2 = &q2 * &h / &rho;
    let eta = curve([
        packet.source[m].height[p],
        packet.stages[0][m].height[p],
        packet.stages[1][m].height[p],
    ]);
    let delta = [&eta[2] / q(3), -q(4) * &eta[2] / q(3), eta[2].clone()];
    let load = |component: usize, phase: usize| {
        let [a, b] = affine(
            packet.endpoint_load[0][m][component][phase],
            packet.endpoint_load[1][m][component][phase],
        );
        [a, b, q(0)]
    };
    let normal = load(0, p);
    let (sx, sy, tx, ty) = (load(1, 1 - p), load(2, 1 - p), load(1, p), load(2, p));
    let nx = q(i64::from(WAVES[m][0]));
    let ny = q(i64::from(WAVES[m][1]));
    let sign = if p == 0 { q(-1) } else { q(1) };
    let shear = std::array::from_fn(|t| &sign * &k0 * (&nx * &sx[t] + &ny * &sy[t]) / (&q2 * &h));
    let transverse = std::array::from_fn(|t| &k0 * (-&ny * &tx[t] + &nx * &ty[t]));
    let mut shapes = Vec::new();
    let (mut wp, mut iwp, mut zp) = (
        std::array::from_fn(|_| q(0)),
        std::array::from_fn(|_| q(0)),
        std::array::from_fn(|_| q(0)),
    );
    for e in 0..9 {
        let width = exact_width(e);
        let v = oracle_field(packet, dual, [m, p], e, [false, false]);
        let w = space_integral(&v, &width, &wp);
        wp = space_top(&w);
        let iw = space_integral(&w, &width, &iwp);
        iwp = space_top(&iw);
        let z = oracle_field(packet, dual, [m, p], e, [false, true]);
        let iz = space_integral(&z, &width, &zp);
        zp = space_top(&iz);
        shapes.push((v, w, iw, z, iz));
    }
    let charge = |alpha: &Q, others: &[Q; 3]| {
        &h / &mu * (alpha / q(4) + &relative * &others[0])
            + &h / (&mu * &q2) * (&others[1] + &others[2] / &relative)
    };
    let energy = |w: &Tensor, v: &Tensor, b: &Tensor| {
        &rho * &h / q(2) * (square(w) + square(v) / &relative + &q2 * square(b))
    };
    for (e, (v, w, iw, z, iz)) in shapes.iter().enumerate() {
        let width = exact_width(e);
        let b = oracle_field(packet, dual, [m, p], e, [true, false]);
        let zb = oracle_field(packet, dual, [m, p], e, [true, true]);
        let tail_w = tail_integral(iw, &iwp);
        let tail_z = tail_integral(iz, &zp);
        let left = q(DepthDescriptorV1::NODES_Q32[e] as i64) / q(1_i64 << 32);
        let mut alpha = outer(&normal, &[q(1)]);
        add_tensor(&mut alpha, &outer(&eta, &[q(1)]), -&restoring);
        add_tensor(&mut alpha, &time_derivative(v, &d), -&rho * &h / &relative);
        add_tensor(&mut alpha, v, -q(4) * &mu / &h);
        add_tensor(&mut alpha, &time_derivative(&tail_w, &d), -&rho * &h);
        let one_minus_r = [q(1) - left, -&width];
        add_tensor(&mut alpha, &outer(&shear, &one_minus_r), -&relative);
        add_tensor(&mut alpha, &space_derivative(z, &width), q(1));
        add_tensor(&mut alpha, &tail_z, -&relative);
        let mut alpha_mix = alpha.clone();
        add_tensor(&mut alpha_mix, &outer(&delta, &[q(1)]), restoring.clone());
        let mut beta = outer(&shear, &[q(1)]);
        add_tensor(
            &mut beta,
            &space_derivative(v, &width),
            -&mu / (&h * &relative),
        );
        add_tensor(&mut beta, w, -&mu / &h);
        add_tensor(&mut beta, z, q(1));
        let mut a = outer(&transverse, &[q(1)]);
        add_tensor(&mut a, &space_derivative(&b, &width), -&mu / &h * &q2);
        add_tensor(&mut a, &zb, q(1));
        let mut bb = zero_tensor();
        add_tensor(&mut bb, &time_derivative(&b, &d), -&q2 * &rho * &h);
        add_tensor(&mut bb, &b, -&q2 * &mu / &h * &relative);
        add_tensor(&mut bb, &space_derivative(&zb, &width), q(1));
        if (m, p, e) == (0, 0, 0) {
            assert_eq!(square(&alpha), tensor_square(&alpha));
        }
        let rate = |t: &Tensor| square(&time_derivative(t, &d));
        let others = [square(&beta), square(&a), square(&bb)];
        let rates = [rate(&beta), rate(&a), rate(&bb)];
        let dw = &d * &width;
        out.i += &dw * charge(&square(&alpha), &others);
        out.i_mix += &dw * charge(&square(&alpha_mix), &others);
        out.i_rate += &dw * charge(&rate(&alpha), &rates);
        out.i_mix_rate += &dw * charge(&rate(&alpha_mix), &rates);
        out.e += &width
            * energy(
                &endpoint_tensor(w),
                &endpoint_tensor(v),
                &endpoint_tensor(&b),
            );
        let at = |t: &Tensor, end: bool| endpoint_rate(t, &d, end);
        out.e_start += &width * energy(&at(w, false), &at(v, false), &at(&b, false));
        out.e_end += &width * energy(&at(w, true), &at(v, true), &at(&b, true));
        rows.push(((m, p, e), [at(v, true), at(w, true), at(&b, true)]));
    }
    let eta_rate = scalar_rate(&eta, &d);
    let kappa = std::array::from_fn(|t| &wp[t] - &eta_rate[t]);
    let kappa_rate = scalar_rate(&kappa, &d);
    let delta_rate = scalar_rate(&delta, &d);
    let r2 = &restoring * &restoring;
    out.k += &d * &restoring * scalar_square(&kappa);
    out.k_rate += &d * &restoring * scalar_square(&kappa_rate);
    out.j += &d * (&restoring * scalar_square(&kappa) + &cbar2 * &r2 * scalar_square(&delta));
    out.j_rate +=
        &d * (&restoring * scalar_square(&kappa_rate) + &cbar2 * &r2 * scalar_square(&delta_rate));
    let eta_end: Q = eta.iter().sum();
    out.e += &restoring * &eta_end * &eta_end / q(2);
    for (end, sum) in [(false, &mut out.e_start), (true, &mut out.e_end)] {
        let rate = scalar_endpoint_rate(&eta, &d, end);
        *sum += &restoring * &rate * &rate / q(2);
    }
}

fn oracle(packet: &PiecewiseCellWordsV1, dual: &DualNodeWords) -> (Oracle, EndRows) {
    let mut out = Oracle::default();
    let mut rows = Vec::new();
    for m in 0..3 {
        for p in 0..2 {
            block_oracle(packet, dual, m, p, &mut out, &mut rows);
        }
    }
    (out, rows)
}

struct Native {
    charge: rate::ExactRateCellCharge,
    mixed: rate::ExactMixedRateCellCharge,
    start: rate::ExactEndpointRate,
    end: rate::ExactEndpointRate,
}

fn native(packet: &PiecewiseCellWordsV1, dual: &DualNodeWords) -> Native {
    Native {
        charge: rate::evaluate_cell(packet, dual).unwrap(),
        mixed: rate::evaluate_mixed_cell(packet, dual).unwrap(),
        start: rate::evaluate_endpoint(packet, RateEndpoint::Start).unwrap(),
        end: rate::evaluate_endpoint(packet, RateEndpoint::End).unwrap(),
    }
}

fn rates(value: &Native) -> [Q; 6] {
    [
        ratio(value.charge.momentum()),
        ratio(value.charge.kinematic()),
        ratio(value.mixed.strain_dual()),
        ratio(value.mixed.hilbert()),
        ratio(value.start.energy()),
        ratio(value.end.energy()),
    ]
}

fn expected_rates(value: &Oracle) -> [Q; 6] {
    [
        value.i_rate.clone(),
        value.k_rate.clone(),
        value.i_mix_rate.clone(),
        value.j_rate.clone(),
        value.e_start.clone(),
        value.e_end.clone(),
    ]
}

/// State charges validate the oracle against both pinned kernels.
fn assert_oracle(packet: &PiecewiseCellWordsV1, dual: &DualNodeWords) -> (Oracle, Native) {
    let before = (packet.clone(), dual.clone());
    let (expected, rows) = oracle(packet, dual);
    let state = evaluate_cell(packet, dual).unwrap();
    assert_eq!(ratio(state.momentum()), expected.i);
    assert_eq!(ratio(state.kinematic()), expected.k);
    assert_eq!(ratio(state.endpoint_energy()), expected.e);
    let mixed = mixed_cell(packet, dual).unwrap();
    assert_eq!(ratio(mixed.strain_dual()), expected.i_mix);
    assert_eq!(ratio(mixed.hilbert()), expected.j);
    let actual = native(packet, dual);
    assert_eq!(rates(&actual), expected_rates(&expected));
    let scale = Q::from_integer(natural(actual.end.scale().register()));
    let signed = |c: rate::RateCoefficient<'_>| {
        let value = Q::from_integer(natural(c.magnitude)) / &scale;
        if c.negative { -value } else { value }
    };
    for ((m, p, e), fields) in &rows {
        for (field, tensor) in [
            RateField::Poloidal,
            RateField::Vertical,
            RateField::Transverse,
        ]
        .into_iter()
        .zip(fields)
        {
            for (i, value) in tensor[0].iter().enumerate() {
                let c = actual.end.coefficient(*m, *p, field, *e, i).unwrap();
                assert_eq!(&signed(c), value);
            }
        }
    }
    assert!(
        actual
            .end
            .coefficient(3, 0, RateField::Poloidal, 0, 0)
            .is_none()
    );
    assert!(
        actual
            .end
            .coefficient(0, 0, RateField::Poloidal, 9, 0)
            .is_none()
    );
    assert_eq!(before, (packet.clone(), dual.clone()));
    (expected, actual)
}

fn sixteenth(k: i64) -> u64 {
    (k as f64 / 16.0).to_bits()
}

/// Every state, dual and load word is a small signed sixteenth; sums of two
/// such cells are exact.
fn signed_cell(seed: i64) -> (PiecewiseCellWordsV1, DualNodeWords) {
    let mut packet = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    let mut dual = DualNodeWords::ZERO;
    let value = |a: usize, b: usize, c: usize| ((seed + (a * 7 + b * 3 + c * 5) as i64) % 9) - 4;
    for node in 0..3 {
        let states = if node == 0 {
            &mut packet.source
        } else {
            &mut packet.stages[node - 1]
        };
        for (m, state) in states.iter_mut().enumerate() {
            for p in 0..2 {
                state.height[p] = sixteenth(value(node, m, p));
                for (j, index) in [0, 4, 8, 9, 33, 53].into_iter().enumerate() {
                    state.poloidal[index][p] = sixteenth(value(node + j, m, p + 1));
                    state.transverse[index][p] = sixteenth(value(node, m + j, p + 2));
                }
                for (j, index) in [0, 3, 8, 9, 43, 71].into_iter().enumerate() {
                    dual.values[node][m].poloidal[index][p] = sixteenth(value(node + j, m + 1, p));
                    dual.values[node][m].transverse[index][p] =
                        sixteenth(value(node, m + 2, p + j));
                }
            }
        }
    }
    for (side, loads) in packet.endpoint_load.iter_mut().enumerate() {
        for (m, components) in loads.iter_mut().enumerate() {
            for (component, phases) in components.iter_mut().enumerate() {
                for (p, word) in phases.iter_mut().enumerate() {
                    *word = sixteenth(value(side + 3, m + component, p));
                }
            }
        }
    }
    (packet, dual)
}

fn map_words(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    other: Option<(&PiecewiseCellWordsV1, &DualNodeWords)>,
    f: impl Fn(f64, f64) -> f64,
) -> (PiecewiseCellWordsV1, DualNodeWords) {
    // Operands are small sixteenths, so every combination is exact.
    let combine = |a: u64, b: u64| f(f64::from_bits(a), f64::from_bits(b)).to_bits();
    let (other_packet, other_dual) = other.unwrap_or((packet, dual));
    let mut out = (packet.clone(), dual.clone());
    let states = |s: &mut PiecewiseModeWords, o: &PiecewiseModeWords| {
        for i in 0..54 {
            for p in 0..2 {
                s.poloidal[i][p] = combine(s.poloidal[i][p], o.poloidal[i][p]);
                s.transverse[i][p] = combine(s.transverse[i][p], o.transverse[i][p]);
            }
        }
        for p in 0..2 {
            s.height[p] = combine(s.height[p], o.height[p]);
        }
    };
    for m in 0..3 {
        states(&mut out.0.source[m], &other_packet.source[m]);
        for k in 0..2 {
            states(&mut out.0.stages[k][m], &other_packet.stages[k][m]);
        }
        for node in 0..3 {
            let (s, o) = (&mut out.1.values[node][m], &other_dual.values[node][m]);
            for i in 0..72 {
                for p in 0..2 {
                    s.poloidal[i][p] = combine(s.poloidal[i][p], o.poloidal[i][p]);
                    s.transverse[i][p] = combine(s.transverse[i][p], o.transverse[i][p]);
                }
            }
        }
        for side in 0..2 {
            for c in 0..3 {
                for p in 0..2 {
                    let o = other_packet.endpoint_load[side][m][c][p];
                    let s = &mut out.0.endpoint_load[side][m][c][p];
                    *s = combine(*s, o);
                }
            }
        }
    }
    out
}

#[test]
fn rate_charges_endpoint_rates_and_state_charges_match_independent_oracle() {
    let (packet, dual) = signed_cell(0);
    let (expected, actual) = assert_oracle(&packet, &dual);
    assert!(expected.i_rate > q(0) && expected.k_rate > q(0));
    assert!(expected.j_rate > expected.k_rate && expected.e_end > q(0));
    eprintln!(
        "signed all-six rate stats: base {:?}; mixed {:?}; end {:?}",
        actual.charge.statistics(),
        actual.mixed.statistics(),
        actual.end.statistics()
    );
}

#[test]
fn rest_and_hydrostatic_equilibrium_carry_zero_rate_charge() {
    let rest = empty([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7], 1.0 / 256.0);
    let zero = native(&rest, &DualNodeWords::ZERO);
    assert!(rates(&zero).iter().all(|v| *v == q(0)));
    // R=1+n for unit parameters; eta=1/2 balanced by the normal traction R/2.
    let mut packet = empty([1.0; 6], 0.25);
    for (m, wave) in WAVES.iter().enumerate() {
        let restoring = 1 + wave[0] * wave[0] + wave[1] * wave[1];
        for p in 0..2 {
            packet.source[m].height[p] = 0.5_f64.to_bits();
            for stage in &mut packet.stages {
                stage[m].height[p] = 0.5_f64.to_bits();
            }
            for side in &mut packet.endpoint_load {
                side[m][0][p] = (f64::from(restoring) / 2.0).to_bits();
            }
        }
    }
    let state = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    assert!(state.momentum().is_zero() && state.kinematic().is_zero());
    assert!(!state.endpoint_energy().is_zero());
    let (_, equilibrium) = assert_oracle(&packet, &DualNodeWords::ZERO);
    assert!(rates(&equilibrium).iter().all(|v| *v == q(0)));
    // A theta-constant cell off equilibrium has a state defect but no rate.
    let (mut constant, mut dual) = signed_cell(3);
    for m in 0..3 {
        constant.stages[0][m] = constant.source[m];
        constant.stages[1][m] = constant.source[m];
        constant.endpoint_load[1][m] = constant.endpoint_load[0][m];
        dual.values[1][m] = dual.values[0][m];
        dual.values[2][m] = dual.values[0][m];
    }
    let (expected, actual) = assert_oracle(&constant, &dual);
    assert!(expected.i > q(0) && expected.k > q(0));
    assert!(rates(&actual).iter().all(|v| *v == q(0)));
}

#[test]
fn affine_defects_have_constant_rates_with_closed_forms() {
    // alpha = N(theta) one with N affine 0 -> 1: I_rate*D^2 = 3*I.
    let mut packet = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    packet.endpoint_load[1][1][0][1] = 1.0_f64.to_bits();
    let (expected, actual) = assert_oracle(&packet, &DualNodeWords::ZERO);
    let d = word(packet.duration);
    assert!(expected.i > q(0));
    assert_eq!(&expected.i_rate * &d * &d, q(3) * &expected.i);
    assert_eq!(ratio(actual.charge.kinematic()), q(0));
    assert_eq!(ratio(actual.mixed.strain_dual()), expected.i_rate);
    // eta = 4 theta - 3 theta^2 at rest: kappa' and lambda' are constant.
    let mut packet = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    packet.stages[0][0].height[0] = 1.0_f64.to_bits();
    packet.stages[1][0].height[0] = 1.0_f64.to_bits();
    let (expected, _) = assert_oracle(&packet, &DualNodeWords::ZERO);
    let [h, rho, mu, g, gamma, k0] = packet.parameters.map(word);
    let q2 = &k0 * &k0;
    let restoring = &rho * g + gamma * &q2;
    let cbar2 = &q2 * &h / &rho;
    let d3 = &d * &d * &d;
    assert_eq!(expected.k_rate, q(36) * &restoring / &d3);
    assert_eq!(expected.i_rate, &h / &mu * &restoring * &restoring / &d);
    assert_eq!(expected.i_mix_rate, q(0));
    assert_eq!(
        expected.j_rate,
        (q(4) * cbar2 * &restoring * &restoring + q(36) * &restoring / (&d * &d)) / &d
    );
}

#[test]
fn rate_charges_are_even_quadratic_forms_that_polarize_exactly() {
    let (x, xd) = signed_cell(1);
    let (y, yd) = signed_cell(5);
    let base = rates(&native(&x, &xd));
    let (negated, nd) = map_words(&x, &xd, None, |a, _| -a);
    assert_eq!(rates(&native(&negated, &nd)), base);
    let (doubled, dd) = map_words(&x, &xd, None, |a, _| 2.0 * a);
    let quadruple = base.clone().map(|v| q(4) * v);
    assert_eq!(rates(&native(&doubled, &dd)), quadruple);
    let (sum, sd) = map_words(&x, &xd, Some((&y, &yd)), |a, b| a + b);
    let (difference, fd) = map_words(&x, &xd, Some((&y, &yd)), |a, b| a - b);
    let other = rates(&native(&y, &yd));
    let left = rates(&native(&sum, &sd));
    let right = rates(&native(&difference, &fd));
    for i in 0..6 {
        assert_eq!(
            &left[i] + &right[i],
            q(2) * (&base[i] + &other[i]),
            "polarization {i}"
        );
    }
}

fn operator(budget: &mut Budget) -> PiecewiseOperator {
    PiecewiseOperator::new(
        Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]).unwrap(),
        PiecewiseFlowLimits::default(),
        budget,
    )
    .unwrap()
}

fn triangle(t: f64) -> Loads {
    let mut loads = [Traction::ZERO; MODES];
    loads[0].normal[0] = if t <= 0.5 {
        20.0 * t
    } else if t <= 1.0 {
        20.0 * (1.0 - t)
    } else {
        0.0
    };
    loads
}

type Cell = (PiecewiseCellWordsV1, DualNodeWords, DualNodeWords);

/// Actual water-scene cells with their baseline and mixed proposals.
fn water_cells(selected: &[usize], duration: f64) -> Vec<Cell> {
    let mut budget = Budget::new(1 << 62);
    let op = operator(&mut budget);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let plan = PiecewiseRadauPlan::new(&op, duration, limits, &mut budget).unwrap();
    let dual_plan = PiecewiseDualPlan::new(&op, cl, &mut budget).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let last = selected.iter().copied().max().unwrap_or(0);
    let mut out = Vec::new();
    for index in 0..=last {
        let start = state.time();
        let cell = op
            .traction_cell(start, duration, triangle(start), triangle(start + duration))
            .unwrap();
        let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
        if selected.contains(&index) {
            let receipt = pending.receipt();
            let dual = dual_plan.propose(receipt, cl, &mut budget).unwrap();
            let mixed = dual_plan.propose_mixed(receipt, cl, &mut budget).unwrap();
            out.push((receipt.capture(), dual, mixed));
        }
        let _receipt = pending.commit();
    }
    out
}

fn exact(words: RadiusWordsV1) -> Q {
    let m = BigInt::from(words.significand);
    if words.exponent >= 0 {
        Q::from_integer(m << words.exponent as usize)
    } else {
        Q::new(m, BigInt::from(1) << (-words.exponent) as usize)
    }
}

fn assert_step(prior: &Q, strain: &Q, second: &Q, d: &Q, words: [RadiusWordsV1; 3]) -> Q {
    let [a, b, next] = words.map(exact);
    assert!(&a * &a >= prior * prior + strain / q(4));
    assert!(&b * &b >= d * second / q(2));
    assert!(next >= &a + &b);
    next
}

#[test]
fn actual_water_cells_match_oracle_and_rest_start_bounds_the_first_rate() {
    let duration = 1.0 / 256.0;
    // Cell 128 starts at the load peak, where the traction rate reverses.
    let cells = water_cells(&[0, 1, 128], duration);
    let d = word(duration.to_bits());
    let mut budget = Budget::new(1 << 62);
    let cl = PiecewiseChargeLimits::default();
    for (index, (packet, dual, mixed)) in cells.iter().enumerate().filter(|(i, _)| *i != 1) {
        let (expected, actual) = assert_oracle(packet, dual);
        let (mixed_expected, mixed_actual) = assert_oracle(packet, mixed);
        assert!(expected.i_rate > q(0) && mixed_expected.i_mix_rate > q(0));
        eprintln!(
            "water cell {index}: I_rate={:e}, K_rate={:e}, Imix_rate={:e}, J_rate={:e}; stats {:?} {:?}",
            f64_of(&expected.i_rate),
            f64_of(&expected.k_rate),
            f64_of(&mixed_expected.i_mix_rate),
            f64_of(&mixed_expected.j_rate),
            actual.charge.statistics(),
            mixed_actual.mixed.statistics()
        );
    }
    let (first, dual, mixed) = &cells[0];
    let rest = rate::assess_rest_start(first, cl, &mut budget).unwrap();
    let (expected, _) = oracle(first, dual);
    assert_eq!(ratio(rest.rest().energy()), expected.e_start);
    let x0 = exact(rest.radius().radius().words());
    assert!(&x0 * &x0 >= expected.e_start && expected.e_start > q(0));
    assert_eq!(rest.candidate(), rest.radius().radius().words());
    let prior = rest.radius().radius();
    let step = rate::assess_rate_step(&prior, first, dual, cl, &mut budget).unwrap();
    let c = step.candidates();
    let words = [c.combined_root, c.kinematic_root, c.next];
    let next = assert_step(&x0, &expected.i_rate, &expected.k_rate, &d, words);
    assert_eq!(next, exact(step.radius().radius().words()));
    let (mixed_expected, _) = oracle(first, mixed);
    let step = rate::assess_mixed_rate_step(&prior, first, mixed, cl, &mut budget).unwrap();
    let c = step.candidates();
    let words = [c.combined_root, c.hilbert_root, c.next];
    let (strain, second) = (&mixed_expected.i_mix_rate, &mixed_expected.j_rate);
    assert_step(&x0, strain, second, &d, words);
    // The second cell starts under a nonzero traction: no rest-start bound.
    assert!(matches!(
        rate::evaluate_rest_start(&cells[1].0),
        Err(RateRefusal::LoadedRestStart)
    ));
    eprintln!(
        "rest start X0={:e}, E0={:e}, rest stats {:?}, radius stats {:?}",
        rest.radius().radius().approximate().unwrap(),
        f64_of(&expected.e_start),
        rest.rest().rate().statistics(),
        rest.radius().statistics()
    );
}

/// Display only: floor(value*2^256) as binary64, then scaled back.
fn f64_of(value: &Q) -> f64 {
    let scaled = (value.numer() << 256_usize) / value.denom();
    scaled.to_string().parse::<f64>().unwrap_or(f64::NAN) * 2.0_f64.powi(-256)
}

fn radius_words(significand: u64, exponent: i32) -> RadiusWordsV1 {
    RadiusWordsV1 {
        significand,
        exponent,
    }
}

#[test]
fn rate_radius_checks_refuse_insufficient_zero_mismatched_and_noncanonical_words() {
    let (packet, dual) = signed_cell(2);
    let charge = rate::evaluate_cell(&packet, &dual).unwrap();
    let prior = RateRadius::admit(radius_words(1 << 63, -70)).unwrap();
    let c = rate::propose_rate_radius(&prior, &charge).unwrap();
    rate::evaluate_rate_radius(&prior, &charge, &c).unwrap();
    assert!(c.kinematic_root.significand != 0 && c.combined_root.significand != 0);
    let lower = |w: RadiusWordsV1| match w.significand {
        s if s == 1 << 63 => radius_words(u64::MAX, w.exponent - 1),
        s => radius_words(s - 1, w.exponent),
    };
    let mut low = [c; 3];
    low[0].combined_root = lower(c.combined_root);
    low[1].kinematic_root = lower(c.kinematic_root);
    low[2].next = lower(c.next);
    for (candidates, refusal) in
        low.iter()
            .zip(["InsufficientRoot", "InsufficientRoot", "InsufficientSum"])
    {
        let error = rate::evaluate_rate_radius(&prior, &charge, candidates).unwrap_err();
        assert_eq!(format!("{error:?}"), refusal);
    }
    let rest = empty([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7], 1.0 / 256.0);
    let zero = rate::evaluate_cell(&rest, &DualNodeWords::ZERO).unwrap();
    let z = rate::propose_rate_radius(&RateRadius::ZERO, &zero).unwrap();
    assert!([z.combined_root, z.kinematic_root, z.next] == [RadiusWordsV1::ZERO; 3]);
    let loose = rate::RateRadiusCandidates { next: c.next, ..z };
    assert!(matches!(
        rate::evaluate_rate_radius(&RateRadius::ZERO, &zero, &loose),
        Err(RadiusRefusal::NonzeroForZero)
    ));
    let start = rate::evaluate_rest_start(&rest).unwrap();
    assert!(start.energy().is_zero());
    let zero_root = rate::propose_rest_start_radius(&start).unwrap();
    assert_eq!(zero_root, RadiusWordsV1::ZERO);
    assert!(matches!(
        rate::evaluate_rest_start_radius(&start, c.next),
        Err(RadiusRefusal::NonzeroForZero)
    ));
    for (words, expected) in [
        (radius_words(0, 1), "Noncanonical"),
        (radius_words(1, 0), "Noncanonical"),
        (radius_words(1 << 63, 1025), "Range"),
    ] {
        let error = RateRadius::admit(words).unwrap_err();
        assert_eq!(format!("{error:?}"), expected);
        let bad = rate::RateRadiusCandidates { next: words, ..c };
        let error = rate::evaluate_rate_radius(&prior, &charge, &bad).unwrap_err();
        assert_eq!(format!("{error:?}"), expected);
    }
    let mut invalid = packet;
    for (duration, expected) in [
        (0_u64, "Nonpositive"),
        ((-1.0_f64).to_bits(), "Nonpositive"),
        (f64::NAN.to_bits(), "Nonfinite"),
    ] {
        invalid.duration = duration;
        let baseline_error = rate::evaluate_cell(&invalid, &dual).unwrap_err();
        let mixed_error = rate::evaluate_mixed_cell(&invalid, &dual).unwrap_err();
        assert_eq!(format!("{baseline_error:?}"), expected);
        assert_eq!(format!("{mixed_error:?}"), expected);
    }
}

#[test]
fn rate_radius_uses_the_checked_cell_duration() {
    let (packet, dual) = signed_cell(2);
    let duration = word(packet.duration);
    let prior = RateRadius::ZERO;
    let shorter_root = |root: RadiusWordsV1, charge: &ExactChargeRatio| {
        let target = &duration * ratio(charge) / q(2);
        assert!(target > q(0));
        let shorter = radius_words(root.significand, root.exponent - 1);
        let shorter_bound = exact(shorter).pow(2);
        // Halving the root produces a candidate for one quarter of the duration.
        assert!(shorter_bound >= &target / q(4));
        assert!(shorter_bound < target);
        shorter
    };

    let charge = rate::evaluate_cell(&packet, &dual).unwrap();
    let candidates = rate::propose_rate_radius(&prior, &charge).unwrap();
    let next = assert_step(
        &q(0),
        &ratio(charge.momentum()),
        &ratio(charge.kinematic()),
        &duration,
        [
            candidates.combined_root,
            candidates.kinematic_root,
            candidates.next,
        ],
    );
    let accepted = rate::evaluate_rate_radius(&prior, &charge, &candidates).unwrap();
    assert_eq!(exact(accepted.radius().words()), next);
    let shorter = rate::RateRadiusCandidates {
        kinematic_root: shorter_root(candidates.kinematic_root, charge.kinematic()),
        ..candidates
    };
    assert!(matches!(
        rate::evaluate_rate_radius(&prior, &charge, &shorter),
        Err(RadiusRefusal::InsufficientRoot)
    ));

    let charge = rate::evaluate_mixed_cell(&packet, &dual).unwrap();
    let candidates = rate::propose_mixed_rate_radius(&prior, &charge).unwrap();
    let next = assert_step(
        &q(0),
        &ratio(charge.strain_dual()),
        &ratio(charge.hilbert()),
        &duration,
        [
            candidates.combined_root,
            candidates.hilbert_root,
            candidates.next,
        ],
    );
    let accepted = rate::evaluate_mixed_rate_radius(&prior, &charge, &candidates).unwrap();
    assert_eq!(exact(accepted.radius().words()), next);
    let shorter = rate::MixedRateRadiusCandidates {
        hilbert_root: shorter_root(candidates.hilbert_root, charge.hilbert()),
        ..candidates
    };
    assert!(matches!(
        rate::evaluate_mixed_rate_radius(&prior, &charge, &shorter),
        Err(RadiusRefusal::InsufficientRoot)
    ));
}

#[test]
fn capacity_budget_cancellation_and_loaded_start_refusals_publish_nothing() {
    let cl = PiecewiseChargeLimits::default();
    let (packet, dual) = signed_cell(4);
    let before = (packet.clone(), dual.clone());
    // A subnormal word needs 1074 fractional bits, beyond the 256-bit chart.
    let mut wide = packet.clone();
    wide.source[1].poloidal[3][0] = 1;
    assert!(matches!(
        rate::evaluate_cell(&wide, &dual),
        Err(ChargeRefusal::InputCapacity)
    ));
    assert!(matches!(
        rate::evaluate_mixed_cell(&wide, &dual),
        Err(ChargeRefusal::InputCapacity)
    ));
    assert!(matches!(
        rate::evaluate_endpoint(&wide, RateEndpoint::End),
        Err(ChargeRefusal::InputCapacity)
    ));
    let mut budget = Budget::new(1 << 62);
    let initial = budget.remaining();
    let refused = rate::assess_rate_step(&RateRadius::ZERO, &wide, &dual, cl, &mut budget);
    assert!(matches!(
        refused,
        Err(PiecewiseRateError::Charge(PiecewiseChargeError::Charge(
            ChargeRefusal::InputCapacity
        )))
    ));
    assert_eq!(budget.remaining(), initial - rate::PIECEWISE_RATE_CELL_WORK);
    let mut short = Budget::new(rate::PIECEWISE_RATE_CELL_WORK - 1);
    let refused = rate::assess_rate_step(&RateRadius::ZERO, &packet, &dual, cl, &mut short);
    assert!(matches!(
        refused,
        Err(PiecewiseRateError::Charge(PiecewiseChargeError::Flow(
            PiecewiseFlowError::Budget
        )))
    ));
    assert_eq!(short.remaining(), rate::PIECEWISE_RATE_CELL_WORK - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(1 << 40, cancellation);
    let refused =
        rate::assess_mixed_rate_step(&RateRadius::ZERO, &packet, &dual, cl, &mut cancelled);
    assert!(matches!(
        refused,
        Err(PiecewiseRateError::Charge(PiecewiseChargeError::Flow(
            PiecewiseFlowError::Cancelled
        )))
    ));
    assert_eq!(
        cancelled.remaining(),
        (1 << 40) - rate::PIECEWISE_RATE_CELL_WORK
    );
    let small = PiecewiseChargeLimits { workspace_bytes: 1 };
    assert!(matches!(
        rate::assess_rest_start(&packet, small, &mut budget),
        Err(PiecewiseRateError::Charge(
            PiecewiseChargeError::Storage { .. }
        ))
    ));
    let mut loaded = Budget::new(1 << 62);
    assert!(matches!(
        rate::assess_rest_start(&packet, cl, &mut loaded),
        Err(PiecewiseRateError::LoadedRestStart)
    ));
    assert_eq!(
        loaded.remaining(),
        (1 << 62) - rate::PIECEWISE_RATE_ENDPOINT_WORK
    );
    let mut subnormal = empty([1.0; 6], 0.5);
    subnormal.endpoint_load[0][2][1][1] = (1_u64 << 63) | 1;
    subnormal.endpoint_load[1][2][1][1] = (1_u64 << 63) | 1;
    assert!(matches!(
        rate::evaluate_rest_start(&subnormal),
        Err(RateRefusal::Charge(ChargeRefusal::InputCapacity))
    ));
    let mut negative_zero = empty([1.0; 6], 0.5);
    negative_zero.endpoint_load[0][0][0][0] = (-0.0_f64).to_bits();
    negative_zero.endpoint_load[1][0][0][0] = 1.0_f64.to_bits();
    assert!(rate::evaluate_rest_start(&negative_zero).is_ok());
    assert_eq!(before, (packet, dual));
}

/// Full-scene rate maxima for precharge headroom; run in release.
#[test]
#[ignore = "full 2048-cell measurement; run with --release --ignored"]
fn water_scene_rate_capacity_and_work_measurement() {
    use std::time::Instant;
    let duration = 1.0 / 256.0;
    let mut budget = Budget::new(1 << 62);
    let op = operator(&mut budget);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let plan = PiecewiseRadauPlan::new(&op, duration, limits, &mut budget).unwrap();
    let dual_plan = PiecewiseDualPlan::new(&op, cl, &mut budget).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let mut max = [0_u64; 8];
    let mut times = [0_u128; 3];
    let mut prior = None;
    for index in 0..2048 {
        let start = state.time();
        let cell = op
            .traction_cell(start, duration, triangle(start), triangle(start + duration))
            .unwrap();
        let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
        let receipt = pending.receipt();
        let packet = receipt.capture();
        let dual = dual_plan.propose(receipt, cl, &mut budget).unwrap();
        let mixed = dual_plan.propose_mixed(receipt, cl, &mut budget).unwrap();
        if index == 0 {
            let rest = rate::assess_rest_start(&packet, cl, &mut budget).unwrap();
            prior = Some(rest.radius().radius());
            eprintln!(
                "rest start {:?} {:?}",
                rest.rest().rate().statistics(),
                rest.radius()
            );
        }
        let prior = prior.unwrap();
        let clock = Instant::now();
        let base = rate::assess_rate_step(&prior, &packet, &dual, cl, &mut budget).unwrap();
        times[0] = times[0].max(clock.elapsed().as_nanos());
        let clock = Instant::now();
        let mixed = rate::assess_mixed_rate_step(&prior, &packet, &mixed, cl, &mut budget).unwrap();
        times[1] = times[1].max(clock.elapsed().as_nanos());
        let clock = Instant::now();
        let end = rate::evaluate_endpoint(&packet, RateEndpoint::End).unwrap();
        times[2] = times[2].max(clock.elapsed().as_nanos());
        let (b, m, e) = (
            base.charge().statistics(),
            mixed.charge().statistics(),
            end.statistics(),
        );
        let r = base.radius().statistics();
        for (slot, value) in max.iter_mut().zip([
            u64::from(b.maximum_intermediate_bits.max(m.maximum_intermediate_bits)),
            b.limb_work.max(m.limb_work),
            b.arithmetic_operations.max(m.arithmetic_operations),
            u64::from(e.maximum_intermediate_bits),
            e.limb_work,
            u64::from(r.maximum_intermediate_bits),
            r.limb_work,
            u64::from(b.fractional_bits),
        ]) {
            *slot = (*slot).max(value);
        }
        let _receipt = pending.commit();
    }
    eprintln!(
        "scene maxima: cell bits {}, cell limb work {}, cell ops {}, endpoint bits {}, endpoint work {}, radius bits {}, radius work {}, F {}; max ns base {}, mixed {}, endpoint {}",
        max[0],
        max[1],
        max[2],
        max[3],
        max[4],
        max[5],
        max[6],
        max[7],
        times[0],
        times[1],
        times[2]
    );
    assert!(max[1] <= rate::PIECEWISE_RATE_CELL_WORK / 16);
    assert!(max[4] <= rate::PIECEWISE_RATE_ENDPOINT_WORK / 16);
}

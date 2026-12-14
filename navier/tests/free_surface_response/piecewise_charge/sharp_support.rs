//! Proposer of the sharp drift cells, outside the kernel, using floats for the
//! finite top and the factor, exact rationals for the least binary64 word
//! that passes each scalar row. Its moment premises are enclosures of
//! `F_m(x_k)` computed with a 300-term series, Machin pi and `2^-160`,
//! rounded outward to binary64.
use super::definite::{
    Complex, Enclosure, above, arctan_inverse, below, empty_box, factor, inverse_root_pi,
    primitive, propose, unit160,
};
use super::port_allowance::ratio_to_f64;
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::definite::{
    ComplexIntervalV1, DefiniteCandidatesV1, HermitianBoxV1, IntervalWordsV1,
};
use navier::free_surface::response::piecewise_flow::charge::radius::kernel::drift::sharp::*;
use std::time::{Duration, Instant};

/// Grid of the proposed finite tops, in 1/s.
pub(super) const UNIT: f64 = 1.0 / 68_719_476_736.0;
/// 10 m/s: `S = 1.47 U^2`.
pub(super) const WIND_10: f64 = 147.0;

pub(super) fn exact(x: f64) -> Q {
    Q::from_float(x).unwrap()
}

pub(super) fn value(bits: u64) -> Q {
    word(bits)
}

/// Least positive binary64 `x` with `holds(x)`, for a predicate monotone in
/// `x`: bracket from `guess` by halving or doubling, then bisect the bits.
pub(super) fn least(guess: f64, holds: impl Fn(&Q) -> bool) -> f64 {
    let ok = |x: f64| holds(&exact(x));
    assert!(guess.is_finite() && guess > 0.0, "guess {guess}");
    let (mut fail, mut pass) = (guess, guess);
    if ok(guess) {
        while ok(fail) {
            fail /= 2.0;
        }
    } else {
        while !ok(pass) {
            pass *= 2.0;
        }
    }
    let (mut lo, mut hi) = (fail.to_bits(), pass.to_bits());
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if ok(f64::from_bits(mid)) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    f64::from_bits(hi)
}

/// Exact values of one mode: `|n|^2`, `q^2 = k0^2 |n|^2`, `R = rho g + gamma q^2`.
pub(super) struct ModeModel {
    pub(super) count: i64,
    pub(super) q2: Q,
    pub(super) restoring: Q,
}

/// The basis words and their exact values.
pub(super) struct Model {
    pub(super) basis: SharpBasisV1,
    pub(super) h: Q,
    pub(super) rho: Q,
    pub(super) mu: Q,
    pub(super) g: Q,
    pub(super) gamma: Q,
    pub(super) nu: Q,
    /// `alpha = k0`.
    pub(super) alpha: Q,
    pub(super) shear: Q,
    pub(super) pi_lo: Q,
    pub(super) pi_hi: Q,
    pub(super) d: Q,
    pub(super) theta: Q,
    pub(super) e2: Q,
    pub(super) psi: Q,
    pub(super) g0: Q,
    pub(super) f0: Q,
    pub(super) aa: Q,
    pub(super) a2: Q,
    pub(super) s3: Q,
    pub(super) s15: Q,
    pub(super) eta: Q,
    pub(super) modes: [ModeModel; 2],
    /// Interval of `20 B_ij`, `j < i`, over the moment words.
    pub(super) shape: Vec<Vec<[Q; 2]>>,
    /// Midpoint of `B_ij`, `j < i`, as a float.
    pub(super) middle: Vec<Vec<f64>>,
}

/// The package's `F_m(x_k)` enclosures over `2^-160`, `m = 0, 1, 2`.
pub(super) fn package_moments() -> Vec<Vec<[Q; 2]>> {
    let inverse_root = inverse_root_pi();
    (0..81_u64)
        .map(|k| {
            (0..3)
                .map(|m| {
                    let e: Enclosure = primitive(k, m, &inverse_root);
                    [
                        Q::new(e[0].clone(), unit160()),
                        Q::new(e[1].clone(), unit160()),
                    ]
                })
                .collect()
        })
        .collect()
}

/// Integer coefficients of `20 B_ij` on `F_m(x_k)`, from the doc formulas of
/// the enclosure row, written independently here.
pub(super) fn form(i: usize, j: usize) -> Vec<(usize, usize, i64)> {
    let mut terms: Vec<(usize, usize, i64)> = vec![];
    let mut delta = |e: usize, m: usize, c: i64| {
        terms.push((e + 1, m, c));
        terms.push((e, m, -c));
    };
    let j0 = |delta: &mut dyn FnMut(usize, usize, i64), i: usize, w: i64| {
        if i < 80 {
            delta(i, 0, w * (i as i64 + 1));
            delta(i, 1, -5 * w);
        }
    };
    if j + 1 == i {
        let e = i - 1;
        let s = if e == 0 { 0 } else { 1 };
        let ei = e as i64;
        delta(e, 2, 25);
        delta(e, 1, 5 * s - 10 * ei);
        delta(e, 0, ei * ei - s * ei);
        j0(&mut delta, i, 1 + s);
    } else {
        let w = if j == 0 { 1 } else { 2 };
        j0(&mut delta, i, w);
        delta(i - 1, 1, 5 * w);
        delta(i - 1, 0, -w * (i as i64 - 1));
    }
    terms
}

/// Interval of a form over interval data.
pub(super) fn form_interval(data: &[Vec<[Q; 2]>], terms: &[(usize, usize, i64)]) -> [Q; 2] {
    let mut out = [q(0), q(0)];
    for &(k, m, c) in terms {
        let c = q(c);
        let [lo, hi] = &data[k][m];
        if c > q(0) {
            out[0] += &c * lo;
            out[1] += &c * hi;
        } else {
            out[0] += &c * hi;
            out[1] += &c * lo;
        }
    }
    out
}

fn pi_bounds() -> [Q; 2] {
    let a = arctan_inverse(5);
    let b = arctan_inverse(239);
    [q(16) * &a[0] - q(4) * &b[1], q(16) * &a[1] - q(4) * &b[0]]
}

/// The benchmark medium `h, rho, mu, g, gamma, k0`.
pub(super) const BENCHMARK: [f64; 6] = [1.0, 1000.0, 0.001, 9.81, 0.072, 0.7];

pub(super) fn model(shear: f64) -> Model {
    model_with(BENCHMARK, shear)
}

pub(super) fn model_with(medium: [f64; 6], shear: f64) -> Model {
    let parameters = navier::free_surface::response::Parameters::new(medium)
        .unwrap()
        .bits();
    let [h, rho, mu, g, gamma, k0] = parameters.map(word);
    let nu = &mu / &rho;
    let pi = pi_bounds();
    let pi_lo_word = std::f64::consts::PI;
    let pi_hi_word = pi_lo_word.next_up();
    assert!(exact(pi_lo_word) < pi[0] && pi[1] < exact(pi_hi_word));
    let (pi_lo, pi_hi) = (exact(pi_lo_word), exact(pi_hi_word));
    let pf = std::f64::consts::PI;
    let psi = least(1.0 / pf.sqrt(), |x| x * x * &pi_lo >= q(1));
    let psi_q = exact(psi);
    let g0 = least((pf / 2.0).powf(0.25), |x| q(2) * x * x * x * x >= pi_hi);
    let f0 = least((4.0 / (3.0 * pf.sqrt())).sqrt(), |x| {
        q(3) * x * x >= q(4) * &psi_q
    });
    let aa = least(12.0 * (3.0 * pf.sqrt() / 8.0).sqrt() / pf, |x| {
        x * x >= q(54) * &psi_q * &psi_q * &psi_q
    });
    let a2 = least(8.0 * (2f64.sqrt() - 1.0) / (3.0 * pf.sqrt()), |x| {
        let shifted = q(3) * x + q(8) * &psi_q;
        &shifted * &shifted >= q(128) * &psi_q * &psi_q
    });
    let root = |n: i64| least((n as f64).sqrt(), |x| x * x >= q(n));
    let (s3, s15) = (root(3), root(15));
    let eta = least(medium[0].sqrt(), |x| x * x >= h);
    let modes: [ModeModel; 2] = std::array::from_fn(|position| {
        let n = WAVES[SHARP_MODES[position]];
        let count = (n[0] * n[0] + n[1] * n[1]) as i64;
        let q2 = &k0 * &k0 * q(count);
        let restoring = &rho * &g + &gamma * &q2;
        ModeModel {
            count,
            q2,
            restoring,
        }
    });
    let moments: [[IntervalWordsV1; 3]; 81] = {
        let data = &*PACKAGE_MOMENTS;
        std::array::from_fn(|k| {
            std::array::from_fn(|m| IntervalWordsV1 {
                lower: below(&data[k][m][0]),
                upper: above(&data[k][m][1]),
            })
        })
    };
    let words: Vec<Vec<[Q; 2]>> = (0..81)
        .map(|k| {
            (0..3)
                .map(|m| [word(moments[k][m].lower), word(moments[k][m].upper)])
                .collect()
        })
        .collect();
    let shape: Vec<Vec<[Q; 2]>> = (0..81)
        .map(|i| (0..i).map(|j| form_interval(&words, &form(i, j))).collect())
        .collect();
    let middle = shape
        .iter()
        .map(|row| {
            row.iter()
                .map(|[lo, hi]| ratio_to_f64(&((lo + hi) / q(40))))
                .collect()
        })
        .collect();
    let split = SharpSplitV1 {
        budget: 0.49_f64.to_bits(),
        young: 0.01_f64.to_bits(),
        surface: 0.005_f64.to_bits(),
        spent: 0.4999_f64.to_bits(),
    };
    let basis = SharpBasisV1 {
        premises: SharpPremisesV1 {
            parameters,
            shear: shear.to_bits(),
            pi: IntervalWordsV1 {
                lower: pi_lo_word.to_bits(),
                upper: pi_hi_word.to_bits(),
            },
            moments,
        },
        split,
        constants: SharpConstantsV1 {
            inverse_root_pi: psi.to_bits(),
            g0: g0.to_bits(),
            f0: f0.to_bits(),
            aa: aa.to_bits(),
            a2: a2.to_bits(),
            root_three: s3.to_bits(),
            root_fifteen: s15.to_bits(),
            root_depth: eta.to_bits(),
        },
    };
    Model {
        h,
        rho,
        mu,
        g,
        gamma,
        nu,
        alpha: k0,
        shear: exact(shear),
        pi_lo,
        pi_hi,
        d: value(split.budget),
        theta: value(split.young),
        e2: value(split.surface),
        psi: psi_q,
        g0: exact(g0),
        f0: exact(f0),
        aa: exact(aa),
        a2: exact(a2),
        s3: exact(s3),
        s15: exact(s15),
        eta: exact(eta),
        modes,
        shape,
        middle,
        basis,
    }
}

pub(super) static PACKAGE_MOMENTS: std::sync::LazyLock<Vec<Vec<[Q; 2]>>> =
    std::sync::LazyLock::new(package_moments);
pub(super) static MODEL_10: std::sync::LazyLock<Model> =
    std::sync::LazyLock::new(|| model(WIND_10));

/// `t0`, `t1` of a cell.
pub(super) fn times(index: usize) -> (f64, f64) {
    (index as f64 / 8.0, (index + 1) as f64 / 8.0)
}

/// `X = alpha^2 S^2 nu t1`.
pub(super) fn drive(model: &Model, t1: &Q) -> Q {
    &model.alpha * &model.alpha * &model.shear * &model.shear * &model.nu * t1
}

/// Real part `lambda M_ij + b K_ij`, `j <= i`.
pub(super) fn real_part(i: usize, j: usize, lambda: &Q, b: &Q) -> Q {
    let ends = i == 0 || i == 80;
    if i == j {
        let (m, k) = if ends { (2, 150) } else { (4, 300) };
        (lambda * q(m) + b * q(k)) / q(30)
    } else if i == j + 1 {
        (lambda + b * q(-150)) / q(30)
    } else {
        q(0)
    }
}

/// The box of the pencil at `lambda`, `a1`, `b`.
pub(super) fn pencil_box(model: &Model, lambda: &Q, a1: &Q, b: &Q) -> Box<HermitianBoxV1<81>> {
    let mut matrix = empty_box::<81>();
    for i in 0..81 {
        matrix.floor[i] = below(&real_part(i, i, lambda, b));
        for j in 0..i {
            let re = real_part(i, j, lambda, b);
            let [lo, hi] = &model.shape[i][j];
            matrix.lower[i][j] = ComplexIntervalV1 {
                real: IntervalWordsV1 {
                    lower: below(&re),
                    upper: above(&re),
                },
                imaginary: IntervalWordsV1 {
                    lower: below(&(a1 * lo / q(20))),
                    upper: above(&(a1 * hi / q(20))),
                },
            };
        }
    }
    matrix
}

/// Floating pencil `lambda M + b K + i a1 B` at the shape midpoints.
fn float_pencil(model: &Model, lambda: f64, a1: f64, b: f64) -> Vec<Vec<Complex>> {
    let mut h = vec![vec![(0.0, 0.0); 81]; 81];
    for (i, middle) in model.middle[..81].iter().enumerate() {
        let (m, k) = if i == 0 || i == 80 {
            (2.0, 150.0)
        } else {
            (4.0, 300.0)
        };
        let (before, after) = h.split_at_mut(i);
        let row = &mut after[0];
        row[i] = ((lambda * m + b * k) / 30.0, 0.0);
        for (j, earlier) in before.iter_mut().enumerate() {
            let im = middle[j] * a1;
            let re = if i == j + 1 {
                (lambda - 150.0 * b) / 30.0
            } else {
                0.0
            };
            row[j] = (re, im);
            earlier[i] = (re, -im);
        }
    }
    h
}

/// Floating finite top: least `lambda` with a positive floating factor.
pub(super) fn float_top(model: &Model, a1: f64, b: f64) -> f64 {
    let (mut lo, mut hi) = (0.0, 1.0);
    while !factor(&float_pencil(model, hi, a1, b), 0.0).positive {
        hi *= 2.0;
    }
    for _ in 0..64 {
        let mid = (lo + hi) / 2.0;
        if factor(&float_pencil(model, mid, a1, b), 0.0).positive {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}

/// Exact power-sum majorants of one mode at `t1` (report Q1 section 2.5,
/// `delta^(j/2) <= sigma^j`, `sqrt(h) <= eta`, `1 / sqrt(pi) <= psi`), written
/// from the report: `jet = Jp >= ||j - q^2 F_f||_2`,
/// `lift = Cp >= (q / alpha) ||K_C||_2`, `speed = s^2 = 4 S^2 psi^2 nu t1 >= U_s^2`,
/// and the strain term.
pub(super) struct Ports {
    pub(super) jet: Q,
    pub(super) lift: Q,
    pub(super) speed: Q,
    pub(super) strain: Q,
}

pub(super) fn ports(model: &Model, position: usize, t1: &Q, sigma: &Q) -> Ports {
    let m = &model.modes[position];
    let s = |n: i32| sigma.pow(n);
    let h3 = model.h.pow(3);
    let aj = &model.g0 * (&model.s15 + q(6) * &model.s3 * &model.psi);
    let aa_lift = &model.g0 * (q(6) * &model.s3 * &model.psi + q(18) + q(12) * &model.psi);
    let (alpha, shear, nu, q2) = (&model.alpha, &model.shear, &model.nu, &m.q2);
    let jet = shear * (&aj * s(7) / &h3 + q2 * &model.f0 * s(5));
    let a_c = nu * shear * (q2 * &model.g0 * s(1) + (&aa_lift * s(3) + q2 * &aj * s(7)) / &h3);
    let b_c = nu * shear * (q2 * s(4) + q(24) * &model.psi * s(6) / &h3);
    let a = shear * shear * &model.aa * s(9) / &h3;
    let c = &model.a2 * shear * shear * s(6);
    let lift = a_c + q2 * &model.eta * b_c + alpha * a + alpha * q2 * &model.eta * c;
    let speed = q(4) * shear * shear * &model.psi * &model.psi * nu * t1;
    let strain = &model.d * (q(1) + &model.theta) * nu * q2 * q2 * &model.h * &model.h
        / (q(2) * &model.theta);
    Ports {
        jet,
        lift,
        speed,
        strain,
    }
}

/// The three port rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Row {
    Jet,
    Lift,
    Surface,
}

pub(super) const ROWS: [Row; 3] = [Row::Jet, Row::Lift, Row::Surface];

/// The port rows in the physical form the kernel checks, at word `k`.
pub(super) fn physical(model: &Model, position: usize, ports: &Ports, row: Row, k: &Q) -> bool {
    let m = &model.modes[position];
    let alpha2 = &model.alpha * &model.alpha;
    match row {
        Row::Jet => {
            let lead = &alpha2 * &ports.jet * &ports.jet;
            &lead * &lead <= k.pow(4) * &m.q2
        }
        Row::Lift => {
            &alpha2 * &model.rho * ports.lift.pow(2) <= q(4) * k * k * &m.q2 * &m.restoring
        }
        Row::Surface => {
            model.mu.pow(2) * alpha2.pow(2) * &m.q2 * ports.speed.pow(2)
                <= q(64) * model.e2.pow(2) * m.restoring.pow(2) * k * k
        }
    }
}

/// A unit trap of the meaning step: Lean's native `J` and `C` read as
/// physical norms, the trace word `k0 |n|` in place of `|n|`, or the model
/// surface speed read as the physical one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Trap {
    None,
    Native,
    Trace,
    Speed,
}

/// Lean `jet`, `lift` and `surface` of `DriftRows.SuppliedRows`, transcribed,
/// at the model point of the mode (depth `k0 h`, density `rho / k0`,
/// viscosity `k0 mu`, gravity `k0 g`, tension `k0^2 gamma`, integer
/// wavevector `n`), at trace word `Tw = |n|`, `J = Jp / sqrt(h)`,
/// `C = Cp / sqrt(h)` and `s = k0 sqrt(speed)`, unless `trap` replaces one.
/// `Tw` is irrational for `(1, 2)`: with `a, b >= 0`, `a Tw <= b` is decided
/// as `a^2 Tw^2 <= b^2`.
pub(super) fn lean(
    model: &Model,
    position: usize,
    ports: &Ports,
    row: Row,
    k: &Q,
    trap: Trap,
) -> bool {
    let n = WAVES[SHARP_MODES[position]];
    let k0 = &model.alpha;
    let wind = q(n[0] as i64);
    let wave_square = q(model.modes[position].count);
    let depth = k0 * &model.h;
    let density = &model.rho / k0;
    let viscosity = k0 * &model.mu;
    let gravity = k0 * &model.g;
    let tension = k0 * k0 * &model.gamma;
    let restoring = &density * &gravity + &tension * &wave_square;
    let native = if trap == Trap::Native {
        q(1)
    } else {
        q(1) / &model.h
    };
    match row {
        Row::Jet => {
            let trace_square = if trap == Trap::Trace {
                k0 * k0 * &wave_square
            } else {
                wave_square.clone()
            };
            let j2 = ports.jet.pow(2) * &native;
            let a = wind.pow(2) * &depth * j2;
            let b = k * k * &wave_square;
            &a * &a * trace_square <= &b * &b
        }
        Row::Lift => {
            let c2 = ports.lift.pow(2) * &native;
            wind.pow(2) * &density * &depth * c2 <= q(4) * k * k * &wave_square * &restoring
        }
        Row::Surface => {
            let s2 = if trap == Trap::Speed {
                ports.speed.clone()
            } else {
                k0 * k0 * &ports.speed
            };
            viscosity.pow(2) * wind.pow(4) * &wave_square * s2.pow(2)
                <= q(64) * model.e2.pow(2) * restoring.pow(2) * k * k
        }
    }
}

/// Floating guess of the least word of a row.
fn guess(model: &Model, position: usize, ports: &Ports, row: Row) -> f64 {
    let m = &model.modes[position];
    let wave = ratio_to_f64(&m.q2).sqrt();
    let alpha = ratio_to_f64(&model.alpha);
    match row {
        Row::Jet => alpha * ratio_to_f64(&ports.jet) / wave.sqrt(),
        Row::Lift => {
            let impedance = (ratio_to_f64(&model.rho) / ratio_to_f64(&m.restoring)).sqrt();
            impedance * alpha * ratio_to_f64(&ports.lift) / (2.0 * wave)
        }
        Row::Surface => {
            ratio_to_f64(&model.mu) * alpha * alpha * wave * ratio_to_f64(&ports.speed)
                / (8.0 * ratio_to_f64(&model.e2) * ratio_to_f64(&m.restoring))
        }
    }
}

/// Least binary64 word that passes the physical row.
pub(super) fn port_word(model: &Model, position: usize, ports: &Ports, row: Row) -> f64 {
    least(guess(model, position, ports, row), |k| {
        physical(model, position, ports, row, k)
    })
}

/// Least binary64 word that passes the transcribed Lean row.
pub(super) fn lean_word(
    model: &Model,
    position: usize,
    ports: &Ports,
    row: Row,
    trap: Trap,
) -> f64 {
    least(guess(model, position, ports, row), |k| {
        lean(model, position, ports, row, k, trap)
    })
}

/// The report's own majorants `kappa_J`, `kappa_C` and `kappa_s` (paper
/// constant `Cs^2 = h (1 + q h / sqrt 2)^2`), in floats.
pub(super) fn paper(model: &Model, position: usize, ports: &Ports) -> [f64; 3] {
    let m = &model.modes[position];
    let (h, alpha) = (ratio_to_f64(&model.h), ratio_to_f64(&model.alpha));
    let wave = ratio_to_f64(&m.q2).sqrt();
    let restoring = ratio_to_f64(&m.restoring);
    let jet = alpha * ratio_to_f64(&ports.jet) / wave.sqrt();
    let lift = (ratio_to_f64(&model.rho) / restoring).sqrt() * alpha * ratio_to_f64(&ports.lift)
        / (2.0 * wave);
    let reach = 1.0 + wave * h / 2f64.sqrt();
    let surface = ratio_to_f64(&model.mu)
        * ratio_to_f64(&ports.speed)
        * alpha
        * alpha
        * wave
        * wave
        * h
        * reach
        * reach
        / (4.0 * ratio_to_f64(&model.e2) * restoring);
    [jet, lift, surface]
}

/// A cell proposal: the words, the box and its factor.
pub(super) struct Proposal {
    pub(super) words: SharpCellWordsV1,
    pub(super) matrix: Box<HermitianBoxV1<81>>,
    pub(super) factor: Box<DefiniteCandidatesV1<81>>,
}

/// TAIL in exact form.
pub(super) fn tail_holds(model: &Model, t1: &Q, lambda: &Q, norm: &Q, k: &Q) -> bool {
    let margin = q(150) * &model.d - norm * t1;
    margin > q(0) && (k - lambda) * margin >= t1 * (k + norm) * (k + norm)
}

/// The least words of one cell at the finite top `lambda`.
pub(super) fn proposal(model: &Model, index: usize, lambda: f64) -> Proposal {
    let (t0, t1f) = times(index);
    let t1 = exact(t1f);
    let x = drive(model, &t1);
    let xf = ratio_to_f64(&x);
    let a1 = least(xf.sqrt(), |a| a * a >= x);
    let b = &model.d / &t1;
    let matrix = pencil_box(model, &exact(lambda), &exact(a1), &b);
    let (factor, _) = propose(&matrix);
    let a1q = exact(a1);
    let a1s = &a1q * &a1q;
    let norm = least(a1 * (1.0 - 2.0 / std::f64::consts::PI).sqrt() / 2.0, |a| {
        q(4) * &model.pi_hi * a * a + q(2) * &a1s >= &model.pi_hi * &a1s
    });
    let normq = exact(norm);
    let lq = exact(lambda);
    let margin = 0.49 / t1f - norm / 150.0;
    let c = 1.0 / 150.0;
    // Smaller root of c k^2 - p k + C, in the cancellation-free form.
    let p = margin - 2.0 * c * norm;
    let constant = c * norm * norm + lambda * margin;
    let guess = 2.0 * constant / (p + (p * p - 4.0 * c * constant).sqrt());
    let relaxed = least(guess, |k| tail_holds(model, &t1, &lq, &normq, k));
    let remote = remote_word(model, &x);
    let root = root_word(model, &t1);
    let modes = mode_words(model, &t1, root, relaxed, remote, SharpRateForm::Curvature);
    Proposal {
        words: SharpCellWordsV1 {
            index,
            start: t0.to_bits(),
            end: t1f.to_bits(),
            lambda: lambda.to_bits(),
            scale: a1.to_bits(),
            norm: norm.to_bits(),
            relaxed: relaxed.to_bits(),
            remote: remote.to_bits(),
            root: root.to_bits(),
            modes,
        },
        matrix,
        factor,
    }
}

/// Least remote word: `64 pi_lo r^2 >= 2^-128 X`.
pub(super) fn remote_word(model: &Model, x: &Q) -> f64 {
    least(
        (ratio_to_f64(x) / (64.0 * std::f64::consts::PI)).sqrt() * 2f64.powi(-64),
        |r| q(64) * &model.pi_lo * r * r * Q::from_integer(BigInt::from(1) << 128) >= *x,
    )
}

/// Least root word: `sigma^4 >= nu t1`.
pub(super) fn root_word(model: &Model, t1: &Q) -> f64 {
    let layer = &model.nu * t1;
    least(ratio_to_f64(&layer).powf(0.25), |s| s * s * s * s >= layer)
}

/// The least port words of both modes and the least rate word of `form`.
pub(super) fn mode_words(
    model: &Model,
    t1: &Q,
    root: f64,
    relaxed: f64,
    remote: f64,
    form: SharpRateForm,
) -> [SharpRateWordsV1; 2] {
    let rootq = exact(root);
    std::array::from_fn(|position| {
        let ports = ports(model, position, t1, &rootq);
        let [jet, coupling, surface] = ROWS.map(|row| port_word(model, position, &ports, row));
        let kr = exact(relaxed) + exact(remote);
        let small = exact(jet) + exact(coupling) + exact(surface);
        let rate = match form {
            SharpRateForm::Curvature => &kr + &ports.strain + &small,
            SharpRateForm::Kinetic => kinetic_rate(model, position, &kr, &small),
        };
        SharpRateWordsV1 {
            jet: jet.to_bits(),
            coupling: coupling.to_bits(),
            surface: surface.to_bits(),
            rate: above(&rate),
        }
    })
}

/// Times one kernel call in the curvature form.
pub(super) fn run<'b>(
    model: &'b Model,
    p: &Proposal,
) -> (Result<SharpCellAssessment<'b>, SharpRefusal>, Duration) {
    run_in(model, p, SharpRateForm::Curvature)
}

/// Times one kernel call in the given rate form.
pub(super) fn run_in<'b>(
    model: &'b Model,
    p: &Proposal,
    form: SharpRateForm,
) -> (Result<SharpCellAssessment<'b>, SharpRefusal>, Duration) {
    let start = Instant::now();
    let out = evaluate_sharp_cell(&model.basis, &p.words, &p.matrix, &p.factor, form);
    (out, start.elapsed())
}

/// `k + r` and `s = k_J + k_C + k_s` of one mode of a cell's words.
pub(super) fn rate_parts(words: &SharpCellWordsV1, position: usize) -> [Q; 2] {
    let m = words.modes[position];
    [
        value(words.relaxed) + value(words.remote),
        value(m.jet) + value(m.coupling) + value(m.surface),
    ]
}

/// The least rate of the two rows of Lean `SharpModeRowsKinetic` on kernel
/// words, `nu = mu / rho`, `q^2 = k0^2 |n|^2`:
/// `max(k + r + s, (2 theta (k + r) + d (1 + theta) nu q^4 h^2) / (theta (2 + q^2 h^2)) + s)`.
pub(super) fn kinetic_rate(model: &Model, position: usize, kr: &Q, small: &Q) -> Q {
    let m = &model.modes[position];
    let reach = q(2) + &m.q2 * &model.h * &model.h;
    let bend = &model.d * (q(1) + &model.theta) * &model.nu * &m.q2 * &m.q2 * &model.h * &model.h;
    let kinetic = (q(2) * &model.theta * kr + bend) / (&model.theta * &reach) + small;
    (kr + small).max(kinetic)
}

/// The cell words with each mode's rate word the least binary64 word above
/// `kinetic_rate`.
pub(super) fn kinetic_words(model: &Model, words: &SharpCellWordsV1) -> SharpCellWordsV1 {
    let mut out = *words;
    for (position, mode) in out.modes.iter_mut().enumerate() {
        let [kr, small] = rate_parts(words, position);
        mode.rate = above(&kinetic_rate(model, position, &kr, &small));
    }
    out
}

/// A searched cell: the accepted proposal on the `UNIT` grid above the
/// floating top, the top, the number of refused grid words, and the time of
/// the accepting call.
pub(super) struct Searched<'b> {
    pub(super) proposal: Proposal,
    pub(super) assessment: SharpCellAssessment<'b>,
    pub(super) top: f64,
    pub(super) refused: usize,
    pub(super) elapsed: Duration,
}

pub(super) fn search(model: &Model, index: usize) -> Searched<'_> {
    let (_, t1f) = times(index);
    let t1 = exact(t1f);
    let x = drive(model, &t1);
    let a1 = least(ratio_to_f64(&x).sqrt(), |a| a * a >= x);
    let top = float_top(model, a1, 0.49_f64 / t1f);
    let mut lambda = (top / UNIT).ceil() * UNIT;
    for refused in 0..16 {
        let proposal = proposal(model, index, lambda);
        let (out, elapsed) = run(model, &proposal);
        match out {
            Ok(assessment) => {
                return Searched {
                    proposal,
                    assessment,
                    top,
                    refused,
                    elapsed,
                };
            }
            Err(SharpRefusal::Definite { .. }) => lambda += UNIT,
            Err(other) => panic!("cell {index} at {lambda}: {other:?}"),
        }
    }
    panic!("cell {index}: no grid word accepted");
}

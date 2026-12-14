use super::comparison::coefficient_ratio;
use super::{CELLS, boundary_time, order_words};
use navier::free_surface::response::{
    CellLocalTime, MAX_VERTICAL, MODES, Method, RationalCoefficient, RowWords, VerticalOrder,
    Vorticity, WAVES, poloidal_coefficient, transverse_coefficient,
};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::{
    array::from_fn,
    io::{self, Write},
};

type PhasePair<T = Q> = [T; 2];
pub(super) type Curl<T = Q> = [PhasePair<T>; 3];
pub(super) type Gradient<T = Q> = [[PhasePair<T>; 3]; 3];

// For independent a and b with c = a + b, only permutations of the three
// distinct waves can contribute to an average of three catalogue factors.
const _: () = {
    let [a, b, c] = WAVES;
    assert!(a[0] * b[1] != a[1] * b[0]);
    assert!(c[0] == a[0] + b[0] && c[1] == a[1] + b[1]);
};
const TRIAD_ASSIGNMENTS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

pub(super) fn word_ratio(word: u64) -> Q {
    Q::from_float(f64::from_bits(word)).expect("finite original receipt or query word")
}

// Twice the Lagrange weights, indexed by time power and then by the three
// source/stage vertices. The Radau nodes are exactly 0, 1/3, 1.
pub(super) fn doubled_time_weights(method: Method) -> [[i8; 3]; 3] {
    match method {
        Method::BackwardEuler => [[2, 0, 0], [-2, 2, 0], [0, 0, 0]],
        Method::RadauIIA => [[2, 0, 0], [-8, 9, -1], [6, -9, 3]],
    }
}

fn time_weights(time: CellLocalTime, method: Method) -> [Q; 3] {
    let theta = word_ratio(time.bits());
    let [constant, linear, quadratic] = doubled_time_weights(method);
    from_fn(|vertex| {
        ((&theta * BigInt::from(quadratic[vertex]) + BigInt::from(linear[vertex])) * &theta
            + BigInt::from(constant[vertex]))
            / BigInt::from(2)
    })
}

fn profile_jet<const N: usize>(
    vertices: [&[u64]; 3],
    weights: &[Q; 3],
    depth: &Q,
    degree: usize,
    shape: fn(usize, usize) -> Option<RationalCoefficient>,
) -> [Q; N] {
    let mut profile = from_fn(|_| Q::ZERO);
    for index in 0..vertices[0].len() {
        let amplitude: Q = weights
            .iter()
            .zip(vertices)
            .map(|(weight, values)| weight * word_ratio(values[index]))
            .sum();
        let mut jet = from_fn::<_, N, _>(|_| Q::ZERO);
        for power in (0..=degree).rev() {
            let c = shape(index, power).expect("active shape coefficient");
            // Differentiating each Horner step updates higher derivatives first.
            for derivative in (1..N).rev() {
                jet[derivative] =
                    &jet[derivative] * depth + &jet[derivative - 1] * BigInt::from(derivative);
            }
            jet[0] = &jet[0] * depth + Q::new(c.numerator.into(), c.denominator.into());
        }
        for (value, basis) in profile.iter_mut().zip(jet) {
            *value += &amplitude * basis;
        }
    }
    profile
}

fn turn([cosine, sine]: &PhasePair) -> PhasePair {
    [sine.clone(), -cosine]
}

fn mode_gradient(rows: &[RowWords; 2], weights: &[Q; 3], depth: &Q, h: &Q, k0: &Q) -> Gradient {
    let w = rows.each_ref().map(|row| {
        let order = row.order[0];
        profile_jet::<3>(
            [
                &row.source_poloidal[..order],
                &row.stage_poloidal[0][..order],
                &row.stage_poloidal[1][..order],
            ],
            weights,
            depth,
            MAX_VERTICAL + 1,
            poloidal_coefficient,
        )
    });
    let b = rows.each_ref().map(|row| {
        let order = row.order[1];
        profile_jet::<2>(
            [
                &row.source_transverse[..order],
                &row.stage_transverse[0][..order],
                &row.stage_transverse[1][..order],
            ],
            weights,
            depth,
            MAX_VERTICAL,
            transverse_coefficient,
        )
    });
    gradient_from_jets(rows[0].integer_wave, h, k0, w, b)
}

pub(super) fn gradient_from_jets(
    wave: [i32; 2],
    h: &Q,
    k0: &Q,
    w: [[Q; 3]; 2],
    b: [[Q; 2]; 2],
) -> Gradient {
    let k = wave.map(|n| k0 * BigInt::from(n));
    let perpendicular = [-&k[1], k[0].clone()];
    let qh = k.iter().map(|v| v * v).sum::<Q>() * h;
    let qhh = &qh * h;
    let [[w_c, w_r_c, w_rr_c], [w_s, w_r_s, w_rr_s]] = w;
    let [[b_c, b_r_c], [b_s, b_r_s]] = b;
    let w_r = [w_r_c, w_r_s];
    let b_r = [b_r_c, b_r_s];
    let w_turned = turn(&[w_c, w_s]);
    let w_rr_turned = turn(&[w_rr_c, w_rr_s]);
    let b_turned = turn(&[b_c, b_s]);
    // G[i][j] is ∂_j u_i. Each horizontal derivative applies k_j T,
    // and each vertical derivative divides the corresponding r derivative by h.
    from_fn(|i| {
        from_fn(|j| {
            from_fn(|p| match (i, j) {
                (2, 2) => &w_r[p] / h,
                (2, j) => &k[j] * &w_turned[p],
                (i, 2) => &k[i] * &w_rr_turned[p] / &qhh + &perpendicular[i] * &b_r[p] / h,
                (i, j) => -&k[i] * &k[j] * &w_r[p] / &qh + &perpendicular[i] * &k[j] * &b_turned[p],
            })
        })
    })
}

fn gradients(reading: &Vorticity<'_, '_>) -> [Gradient; MODES] {
    let words = reading.words();
    let [h, _, _, _, _, k0] = words.rows[0][0].parameters;
    let [h, k0] = [h, k0].map(word_ratio);
    let depth = word_ratio(words.depth.bits());
    let weights = time_weights(words.time, reading.receipt().method());
    words
        .rows
        .each_ref()
        .map(|rows| mode_gradient(rows, &weights, &depth, &h, &k0))
}

pub(super) fn curl_coefficients(reading: &Vorticity<'_, '_>) -> [Curl; MODES] {
    from_fn(|mode| {
        let mode = reading.mode(mode).expect("catalogue mode");
        from_fn(|axis| {
            [mode.cosine(), mode.sine()].map(|coefficients| coefficient_ratio(&coefficients[axis]))
        })
    })
}

pub(super) fn triad_terms<T>(
    [[ac, as_], [bc, bs], [cc, cs]]: [&PhasePair<T>; 3],
) -> [([&T; 3], bool); 4] {
    [
        ([ac, bc, cc], false),
        ([as_, bs, cc], true),
        ([as_, bc, cs], false),
        ([ac, bs, cs], false),
    ]
}

pub(super) fn triad_coefficient(a: &PhasePair, b: &PhasePair, c: &PhasePair) -> Q {
    triad_terms([a, b, c])
        .into_iter()
        .map(|([a, b, c], subtract)| {
            let product = a * b * c;
            if subtract { -product } else { product }
        })
        .sum()
}

pub(super) fn for_each_triad_assignment<T>(
    factors: [[&PhasePair<T>; MODES]; 3],
    mut visit: impl FnMut([&PhasePair<T>; 3]),
) {
    for [a, b, c] in TRIAD_ASSIGNMENTS {
        visit([factors[a][0], factors[b][1], factors[c][2]]);
    }
}

pub(super) fn for_each_triad<T>(
    curl: &[Curl<T>; MODES],
    gradient: &[Gradient<T>; MODES],
    mut visit: impl FnMut([&PhasePair<T>; 3]),
) {
    for i in 0..3 {
        for j in 0..3 {
            let factors = [
                curl.each_ref().map(|mode| &mode[i]),
                gradient.each_ref().map(|mode| &mode[i][j]),
                curl.each_ref().map(|mode| &mode[j]),
            ];
            for_each_triad_assignment(factors, &mut visit);
        }
    }
}

// This is the rational coefficient of 1/√2 in the normalized horizontal mean.
pub(super) fn mean_coefficient(reading: &Vorticity<'_, '_>) -> Q {
    let mut mean = Q::ZERO;
    for_each_triad(
        &curl_coefficients(reading),
        &gradients(reading),
        |[a, b, c]| {
            mean += triad_coefficient(a, b, c);
        },
    );
    mean
}

pub(super) fn sign_name(sign: Sign) -> &'static str {
    match sign {
        Sign::Plus => "positive",
        Sign::Minus => "negative",
        Sign::NoSign => "zero",
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct StretchingRow {
    boundary: usize,
    coefficients: [Q; 3],
}

impl StretchingRow {
    pub(super) fn compare(boundary: usize, readings: [&Vorticity<'_, '_>; 2]) -> Self {
        let [candidate, control] = readings.map(mean_coefficient);
        let difference = &candidate - &control;
        Self {
            boundary,
            coefficients: [candidate, control, difference],
        }
    }

    fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let start = boundary_time(self.boundary);
        let end = boundary_time(self.boundary + 1);
        let [candidate, control, difference] = &self.coefficients;
        let [candidate_sign, control_sign, difference_sign] = self
            .coefficients
            .each_ref()
            .map(|value| sign_name(value.numer().sign()));
        writeln!(
            writer,
            "{},{start},{end},{candidate},{control},{difference},{candidate_sign},{control_sign},{difference_sign}",
            self.boundary,
        )
    }
}

pub(super) struct StretchingReport {
    orders: [VerticalOrder; 2],
    pub(super) rows: Vec<StretchingRow>,
}

impl StretchingReport {
    pub(super) fn new(orders: [VerticalOrder; 2]) -> Self {
        Self {
            orders,
            rows: Vec::with_capacity(CELLS - 1),
        }
    }

    pub(super) fn write(&self, writer: &mut impl Write) -> io::Result<()> {
        let [[sp, st], [tp, tt]] = self.orders.map(order_words);
        writeln!(writer)?;
        writeln!(writer, "Matched successor-cell vortex stretching")?;
        writeln!(
            writer,
            "Each boundary compares two independent trials from rest in order {sp}/{st}, with a transfer to {tp}/{tt} in the candidate and a same-order handoff in the control."
        )?;
        writeln!(
            writer,
            "Each value averages omega^T (grad u) omega over one full horizontal period per axis at normalized depth 1/2 and local time theta=1, the end of the successor cell."
        )?;
        writeln!(
            writer,
            "Divide each exact rational coefficient by sqrt(2) to obtain the signed mean in s^-3. Difference is candidate minus control."
        )?;
        writeln!(
            writer,
            "boundary,cell_start_s,cell_end_s,candidate_exact_coefficient_s-3,control_exact_coefficient_s-3,difference_exact_coefficient_s-3,candidate_sign,control_sign,difference_sign"
        )?;
        for row in &self.rows {
            row.write(writer)?;
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "stretching/tests.rs"]
mod tests;

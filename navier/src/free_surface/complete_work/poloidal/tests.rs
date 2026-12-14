use super::tensor::{AccelerationProfiles, TensorPolynomial, TensorScales};
use super::*;

fn raw(numerator: u64, denominator: u64) -> RawRatio {
    RawRatio {
        numerator,
        denominator,
    }
}
fn word(numerator: i64, denominator: u64) -> RawSignedRatio {
    RawSignedRatio {
        negative: numerator < 0,
        magnitude: numerator.unsigned_abs(),
        denominator,
    }
}
fn fixture() -> PoloidalCellInput {
    PoloidalCellInput {
        start_time: raw(0, 1),
        duration: raw(1, 60),
        initial: [word(0, 1), word(0, 1), word(0, 1), word(1, 1)],
        work_tolerance: raw(1, 1),
    }
}
fn natural128(value: u128) -> Natural {
    let mut limbs = [0; 64];
    limbs[0] = value as u64;
    limbs[1] = (value >> 64) as u64;
    Natural::from_limbs(limbs)
}
fn ratio_eq(numerator: &Natural, denominator: &Positive, n: u128, d: u128) -> bool {
    let left = product(numerator, &natural128(d), PoloidalStage::Budget).unwrap();
    let right = product(
        denominator.register(),
        &natural128(n),
        PoloidalStage::Budget,
    )
    .unwrap();
    arithmetic::compare(&left, &right) == Ordering::Equal
}
fn signed_eq(value: &SignedRational, n: i128, d: u128) -> bool {
    value.negative() == (n < 0)
        && ratio_eq(value.magnitude(), value.denominator(), n.unsigned_abs(), d)
}
fn same_budget(first: &WorkBudget, second: &WorkBudget) -> bool {
    let left = product(
        first.numerator(),
        second.denominator().register(),
        PoloidalStage::Budget,
    )
    .unwrap();
    let right = product(
        second.numerator(),
        first.denominator().register(),
        PoloidalStage::Budget,
    )
    .unwrap();
    arithmetic::compare(&left, &right) == Ordering::Equal
}

#[test]
fn pure_poloidal_euler_fixture_has_exact_raw_upper_and_dominates_raw_lower() {
    let input = fixture();
    let cell = check_poloidal_cell(&input).unwrap();
    assert!(std::ptr::eq(cell.input(), &input));
    assert_eq!(cell.end_time(), raw(1, 60));
    for value in &cell.rate()[..3] {
        assert!(signed_eq(value, 0, 1));
    }
    for value in &cell.endpoint()[..3] {
        assert!(signed_eq(value, 0, 1));
    }
    assert!(signed_eq(&cell.rate()[3], -449, 15));
    assert!(signed_eq(&cell.endpoint()[3], 451, 900));
    assert!(ratio_eq(
        cell.budget().numerator(),
        cell.budget().denominator(),
        56_723_325_509_461_579_853,
        638_366_929_200_000_000_000,
    ));
    let upper = times(
        cell.budget().numerator(),
        5_971_968_000_000,
        PoloidalStage::Budget,
    )
    .unwrap();
    let lower = times(
        cell.budget().denominator().register(),
        16_279_441,
        PoloidalStage::Budget,
    )
    .unwrap();
    assert_eq!(arithmetic::compare(&lower, &upper), Ordering::Less);
    assert_eq!(cell.accuracy(), WorkAccuracy::BelowTolerance);
    assert_eq!(
        cell.generated_wavevectors(),
        [[1, 0], [0, 2], [1, 2], [1, -2], [2, 2], [1, 4], [2, 0]],
    );
}

#[test]
fn all_four_coupled_rates_and_endpoints_are_exact() {
    let mut input = fixture();
    input.initial = [word(1, 1); 4];
    let cell = check_poloidal_cell(&input).unwrap();
    let rates = [(-19, 4), (-247, 40), (-827, 100), (-491, 15)];
    let endpoints = [(221, 240), (2153, 2400), (5173, 6000), (409, 900)];
    for i in 0..4 {
        assert!(signed_eq(&cell.rate()[i], rates[i].0, rates[i].1));
        assert!(signed_eq(
            &cell.endpoint()[i],
            endpoints[i].0,
            endpoints[i].1
        ));
    }
}

#[test]
fn zero_initial_poloidal_amplitude_does_not_drop_its_coupled_rate() {
    let mut input = fixture();
    input.initial = [word(0, 1), word(1, 1), word(1, 1), word(0, 1)];
    let cell = check_poloidal_cell(&input).unwrap();
    assert!(signed_eq(&cell.rate()[3], -14, 5));
    assert!(signed_eq(&cell.endpoint()[3], -7, 150));
    assert!(!cell.budget().numerator().is_zero());
}

#[test]
fn pure_horizontal_control_and_strict_tolerance_comparison() {
    // A(t)=1-4t, A'=-4 gives raw density 2/5+(32/3)t^2.
    // Its integral through 1/4 is 7/45, independently of the tensor expansion.
    let mut input = fixture();
    input.initial = [word(1, 1), word(0, 1), word(0, 1), word(0, 1)];
    input.duration = raw(1, 4);
    input.work_tolerance = raw(7, 45);
    let cell = check_poloidal_cell(&input).unwrap();
    assert!(ratio_eq(
        cell.budget().numerator(),
        cell.budget().denominator(),
        7,
        45
    ));
    assert_eq!(cell.accuracy(), WorkAccuracy::Inconclusive);
    assert!(signed_eq(&cell.endpoint()[0], 0, 1));
    input.work_tolerance = raw(8, 45);
    assert_eq!(
        check_poloidal_cell(&input).unwrap().accuracy(),
        WorkAccuracy::BelowTolerance
    );
    input.work_tolerance = raw(6, 45);
    assert_eq!(
        check_poloidal_cell(&input).unwrap().accuracy(),
        WorkAccuracy::Inconclusive
    );
    input.work_tolerance = raw(0, 99);
    assert_eq!(
        check_poloidal_cell(&input).unwrap().accuracy(),
        WorkAccuracy::Inconclusive
    );
}

#[test]
fn absolute_translation_preserves_budget_and_original_rates() {
    let input = fixture();
    let mut shifted = fixture();
    shifted.start_time = raw(7, 3);
    let a = check_poloidal_cell(&input).unwrap();
    let b = check_poloidal_cell(&shifted).unwrap();
    assert_eq!(b.end_time(), raw(423, 180));
    assert_eq!(b.input().start_time, raw(7, 3));
    assert!(same_budget(a.budget(), b.budget()));
    assert!(signed_eq(&b.rate()[3], -449, 15));
    assert!(signed_eq(&b.endpoint()[3], 451, 900));
    // Recomputing a rate at the endpoint would change the physical history.
    assert!(!signed_eq(&b.rate()[3], -202_499, 13_500));
}

#[test]
fn negative_zero_is_canonical_but_the_borrowed_input_is_exact() {
    let mut input = fixture();
    input.initial = [RawSignedRatio {
        negative: true,
        magnitude: 0,
        denominator: 77,
    }; 4];
    input.start_time = raw(0, 999);
    let cell = check_poloidal_cell(&input).unwrap();
    for value in cell.rate().iter().chain(cell.endpoint()) {
        assert!(!value.negative());
        assert!(value.magnitude().is_zero());
        assert_eq!(value.denominator().register(), &natural(1));
    }
    assert!(cell.budget().numerator().is_zero());
    assert_eq!(cell.budget().denominator().register(), &natural(1));
    assert!(std::ptr::eq(cell.input(), &input));
    assert!(cell.input().initial[3].negative);
    assert_eq!(cell.input().initial[3].denominator, 77);
    assert_eq!(cell.end_time(), raw(1, 60));
}

#[test]
fn unreduced_input_ratios_preserve_exact_results() {
    let reduced = fixture();
    let mut unreduced = fixture();
    unreduced.initial = [word(0, 2), word(0, 3), word(0, 5), word(7, 7)];
    unreduced.duration = raw(2, 120);
    unreduced.work_tolerance = raw(11, 11);
    let a = check_poloidal_cell(&reduced).unwrap();
    let b = check_poloidal_cell(&unreduced).unwrap();
    assert!(same_budget(a.budget(), b.budget()));
    assert!(signed_eq(&b.rate()[3], -449, 15));
    assert!(signed_eq(&b.endpoint()[3], 451, 900));
    assert_eq!(b.accuracy(), a.accuracy());
    assert_eq!(b.input().initial[3], word(7, 7));
}

#[test]
fn every_denominator_error_and_zero_duration_are_owned_refusals() {
    for i in 0..4 {
        let mut input = fixture();
        input.initial[i].denominator = 0;
        assert!(
            matches!(check_poloidal_cell(&input), Err(PoloidalRefusal::ZeroDenominator(PoloidalField::Initial(j))) if j == i)
        );
    }
    let mut input = fixture();
    input.start_time.denominator = 0;
    assert!(matches!(
        check_poloidal_cell(&input),
        Err(PoloidalRefusal::ZeroDenominator(PoloidalField::StartTime))
    ));
    input = fixture();
    input.duration.denominator = 0;
    assert!(matches!(
        check_poloidal_cell(&input),
        Err(PoloidalRefusal::ZeroDenominator(PoloidalField::Duration))
    ));
    input = fixture();
    input.work_tolerance.denominator = 0;
    assert!(matches!(
        check_poloidal_cell(&input),
        Err(PoloidalRefusal::ZeroDenominator(
            PoloidalField::WorkTolerance
        ))
    ));
    input = fixture();
    input.duration.numerator = 0;
    assert!(matches!(
        check_poloidal_cell(&input),
        Err(PoloidalRefusal::ZeroDuration)
    ));
}

#[test]
fn checked_absolute_clock_refuses_even_when_a_reduction_could_fit() {
    let mut input = fixture();
    input.start_time = raw(u64::MAX, 1);
    input.duration = raw(1, 1);
    assert!(matches!(
        check_poloidal_cell(&input),
        Err(PoloidalRefusal::ArithmeticCapacity(PoloidalStage::EndTime))
    ));
    input.start_time = raw(u64::MAX, 2);
    input.duration = raw(1, 2);
    assert!(matches!(
        check_poloidal_cell(&input),
        Err(PoloidalRefusal::ArithmeticCapacity(PoloidalStage::EndTime))
    ));
    input.start_time = raw(1, u64::MAX);
    input.duration = raw(1, 2);
    assert!(matches!(
        check_poloidal_cell(&input),
        Err(PoloidalRefusal::ArithmeticCapacity(PoloidalStage::EndTime))
    ));
}

fn signed(value: i64) -> Signed {
    Signed::from_parts(value < 0, natural(value.unsigned_abs()))
}
fn constant_amplitudes(values: [i64; 4]) -> [Affine; 4] {
    [
        [signed(values[0]), Signed::ZERO],
        [signed(values[1]), Signed::ZERO],
        [signed(values[2]), Signed::ZERO],
        [signed(values[3]), Signed::ZERO],
    ]
}

#[test]
fn seven_nonzero_waves_and_raw_mean_are_retained() {
    let a = constant_amplitudes([1, 1, 1, 1]);
    let rates = [const { Signed::ZERO }; 4];
    let scales = TensorScales::new(&natural(1), &natural(1)).unwrap();
    for mode in 0..7 {
        let acceleration = AccelerationProfiles::new(&a, &rates, mode, &scales).unwrap();
        let mut active = false;
        for component in 0..9 {
            let polynomial = tensor::tensor_component(
                &a,
                &acceleration,
                mode,
                component / 3,
                component % 3,
                &scales,
            )
            .unwrap();
            active |= !polynomial.square_moment().unwrap().magnitude().is_zero();
        }
        assert!(active, "dropped wave {mode}");
    }
    let mean = tensor::mean_component(&a, &scales)
        .unwrap()
        .square_moment()
        .unwrap();
    let denominator = times(
        &product(
            &scales.denominator,
            &scales.denominator,
            PoloidalStage::Budget,
        )
        .unwrap(),
        2 * MOMENT_LCM,
        PoloidalStage::Budget,
    )
    .unwrap();
    assert!(ratio_eq(
        mean.magnitude(),
        &positive(denominator, PoloidalStage::Budget).unwrap(),
        1,
        51_480
    ));
}

#[test]
fn square_keeps_tau_four_r_twelve_and_every_cross_term() {
    let mut polynomial = TensorPolynomial::zero();
    polynomial.insert(2, 6, &signed(1)).unwrap();
    let moment = polynomial.square_moment().unwrap();
    assert!(!moment.is_negative());
    assert_eq!(moment.magnitude(), &natural(MOMENT_LCM / (5 * 13)));
    polynomial.insert(0, 0, &signed(-1)).unwrap();
    let expected = MOMENT_LCM + MOMENT_LCM / 65 - 2 * (MOMENT_LCM / 21);
    assert_eq!(
        polynomial.square_moment().unwrap().magnitude(),
        &natural(expected)
    );
    assert_eq!(
        polynomial.insert(3, 0, &Signed::ZERO),
        Err(PoloidalRefusal::PolynomialBandwidth)
    );
    assert_eq!(
        polynomial.insert(0, 7, &Signed::ZERO),
        Err(PoloidalRefusal::PolynomialBandwidth)
    );
}

#[test]
fn checked_capacity_is_retained_and_extreme_valid_words_are_exercised() {
    let huge = Natural::from_limbs([u64::MAX; 64]);
    assert_eq!(
        times(&huge, 2, PoloidalStage::Tensor),
        Err(PoloidalRefusal::ArithmeticCapacity(PoloidalStage::Tensor))
    );
    let mut polynomial = TensorPolynomial::zero();
    polynomial.insert(2, 6, &Signed::positive(huge)).unwrap();
    assert!(matches!(
        polynomial.square_moment(),
        Err(PoloidalRefusal::ArithmeticCapacity(PoloidalStage::Moment))
    ));
    let mut input = fixture();
    input.initial = [RawSignedRatio {
        negative: false,
        magnitude: u64::MAX,
        denominator: u64::MAX,
    }; 4];
    input.duration = raw(1, u64::MAX);
    input.work_tolerance = raw(u64::MAX, u64::MAX);
    let cell = check_poloidal_cell(&input).unwrap();
    assert!(signed_eq(&cell.rate()[0], -19, 4));
    assert!(signed_eq(&cell.rate()[1], -247, 40));
    assert!(signed_eq(&cell.rate()[2], -827, 100));
    assert!(signed_eq(&cell.rate()[3], -491, 15));
    assert!(!cell.budget().numerator().is_zero());
    assert_eq!(cell.accuracy(), WorkAccuracy::BelowTolerance);
}

// Independent small exact-rational oracle. This is regression evidence, not
// Lean evidence or an arithmetic-capacity proof for the producer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rational {
    n: i128,
    d: i128,
}
fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let remainder = a % b;
        a = b;
        b = remainder;
    }
    a
}
impl Rational {
    fn new(n: i128, d: i128) -> Self {
        assert!(d > 0);
        let divisor = gcd(n.abs(), d);
        Self {
            n: n / divisor,
            d: d / divisor,
        }
    }
    fn integer(n: i128) -> Self {
        Self { n, d: 1 }
    }
    fn plus(self, rhs: Self) -> Self {
        let divisor = gcd(self.d, rhs.d);
        Self::new(
            self.n * (rhs.d / divisor) + rhs.n * (self.d / divisor),
            self.d * (rhs.d / divisor),
        )
    }
    fn times(self, rhs: Self) -> Self {
        let first = gcd(self.n.abs(), rhs.d);
        let second = gcd(rhs.n.abs(), self.d);
        Self::new(
            (self.n / first) * (rhs.n / second),
            (self.d / second) * (rhs.d / first),
        )
    }
    fn scale(self, value: i128) -> Self {
        self.times(Self::integer(value))
    }
    fn divided(self, value: i128) -> Self {
        self.times(Self::new(1, value))
    }
    fn power(self, exponent: usize) -> Self {
        let mut result = Self::integer(1);
        for _ in 0..exponent {
            result = result.times(self);
        }
        result
    }
}
fn affine_power_moment(constant: Rational, slope: Rational, power: usize) -> Rational {
    let binomial = [
        [1, 0, 0, 0, 0],
        [1, 1, 0, 0, 0],
        [1, 2, 1, 0, 0],
        [1, 3, 3, 1, 0],
        [1, 4, 6, 4, 1],
    ];
    let mut sum = Rational::integer(0);
    for (k, coefficient) in binomial[power].iter().enumerate().take(power + 1) {
        sum = sum.plus(
            constant
                .power(power - k)
                .times(slope.power(k))
                .scale(*coefficient)
                .divided((k + 1) as i128),
        );
    }
    sum
}
fn pure_p_budget(initial: Rational, duration: Rational) -> Rational {
    let velocity = initial.times(Rational::new(-449, 15));
    let slope = duration.times(velocity);
    let density = affine_power_moment(initial, slope, 2)
        .times(Rational::new(449, 210))
        .plus(
            affine_power_moment(initial, slope, 1)
                .times(velocity)
                .divided(7),
        )
        .plus(velocity.power(2).times(Rational::new(41, 5040)))
        .plus(affine_power_moment(initial, slope, 4).times(Rational::new(26753, 3243240)));
    duration.times(density)
}

#[test]
fn affine_pure_p_budgets_match_independent_closed_polynomial_integrals() {
    for (d, duration) in [(-2, raw(1, 7)), (3, raw(2, 31))] {
        let mut input = fixture();
        input.initial[3] = word(d, 1);
        input.duration = duration;
        let expected = pure_p_budget(
            Rational::integer(i128::from(d)),
            Rational::new(
                i128::from(duration.numerator),
                i128::from(duration.denominator),
            ),
        );
        let cell = check_poloidal_cell(&input).unwrap();
        assert!(expected.n > 0);
        assert!(ratio_eq(
            cell.budget().numerator(),
            cell.budget().denominator(),
            expected.n as u128,
            expected.d as u128
        ));
    }
}

fn rational_signed(value: &Signed) -> Rational {
    assert!(value.magnitude().limbs()[1..].iter().all(|limb| *limb == 0));
    let magnitude = i128::from(value.magnitude().limbs()[0]);
    Rational::integer(if value.is_negative() {
        -magnitude
    } else {
        magnitude
    })
}
fn evaluate_polynomial(
    polynomial: &TensorPolynomial,
    tau: Rational,
    r: Rational,
    depth_derivative: bool,
) -> Rational {
    let mut sum = Rational::integer(0);
    for (time, row) in polynomial.coefficients.iter().enumerate() {
        for (depth, coefficient) in row.iter().enumerate() {
            let factor = if depth_derivative {
                if depth == 0 {
                    continue;
                }
                r.power(depth - 1).scale(depth as i128)
            } else {
                r.power(depth)
            };
            sum = sum.plus(
                rational_signed(coefficient)
                    .times(tau.power(time))
                    .times(factor),
            );
        }
    }
    sum
}

// A rational point on the unit circle represents cos/sin without rounding.
type Trig = [Rational; 2];
fn trig_product(a: Trig, b: Trig) -> Trig {
    [
        a[0].times(b[0]).plus(a[1].times(b[1]).scale(-1)),
        a[1].times(b[0]).plus(a[0].times(b[1])),
    ]
}
fn trig_power(a: Trig, power: i32) -> Trig {
    let mut out = [Rational::integer(1), Rational::integer(0)];
    let base = if power < 0 { [a[0], a[1].scale(-1)] } else { a };
    for _ in 0..power.unsigned_abs() {
        out = trig_product(out, base);
    }
    out
}
fn phase_at(x: Trig, y: Trig, wave: [i32; 2]) -> Trig {
    trig_product(trig_power(x, wave[0]), trig_power(y, wave[1]))
}
fn depth_f(r: Rational) -> Rational {
    r.power(2).plus(r.power(3).scale(-1))
}
fn depth_fp(r: Rational) -> Rational {
    r.scale(2).plus(r.power(2).scale(-3))
}
fn depth_fpp(r: Rational) -> Rational {
    Rational::integer(2).plus(r.scale(-6))
}

// Independent Cartesian U and its actual partial derivatives. No acceleration
// profile, primitive coefficient table, or tensor reconstruction is used here.
fn physical_velocity(q: [Rational; 4], x: Trig, y: Trig, r: Rational) -> [Rational; 3] {
    let y2 = trig_power(y, 2);
    let xy2 = trig_product(x, y2);
    [
        r.times(q[1].times(y2[1]).plus(q[2].times(xy2[1])))
            .scale(-2)
            .plus(q[3].times(depth_fp(r)).times(x[1])),
        r.times(q[0].times(x[1]).plus(q[2].times(xy2[1]))),
        q[3].times(depth_f(r)).times(x[0]).scale(-1),
    ]
}
fn physical_gradient(q: [Rational; 4], x: Trig, y: Trig, r: Rational) -> [[Rational; 3]; 3] {
    let y2 = trig_power(y, 2);
    let xy2 = trig_product(x, y2);
    [
        [
            r.times(q[2])
                .times(xy2[0])
                .scale(-2)
                .plus(q[3].times(depth_fp(r)).times(x[0])),
            r.times(q[1].times(y2[0]).plus(q[2].times(xy2[0])))
                .scale(-4),
            q[1].times(y2[1])
                .scale(-2)
                .plus(q[2].times(xy2[1]).scale(-2))
                .plus(q[3].times(depth_fpp(r)).times(x[1])),
        ],
        [
            r.times(q[0].times(x[0]).plus(q[2].times(xy2[0]))),
            r.times(q[2]).times(xy2[0]).scale(2),
            q[0].times(x[1]).plus(q[2].times(xy2[1])),
        ],
        [
            q[3].times(depth_f(r)).times(x[1]),
            Rational::integer(0),
            q[3].times(depth_fp(r)).times(x[0]).scale(-1),
        ],
    ]
}
fn physical_laplacian(q: [Rational; 4], x: Trig, y: Trig, r: Rational) -> [Rational; 3] {
    let y2 = trig_power(y, 2);
    let xy2 = trig_product(x, y2);
    [
        r.times(q[1])
            .times(y2[1])
            .scale(8)
            .plus(r.times(q[2]).times(xy2[1]).scale(10))
            .plus(
                q[3].times(Rational::integer(-6).plus(depth_fp(r).scale(-1)))
                    .times(x[1]),
            ),
        r.times(q[0])
            .times(x[1])
            .scale(-1)
            .plus(r.times(q[2]).times(xy2[1]).scale(-5)),
        q[3].times(depth_f(r).plus(depth_fpp(r).scale(-1)))
            .times(x[0]),
    ]
}

#[test]
fn full_tensor_divergence_and_top_trace_match_direct_cartesian_physics() {
    let a = [
        [signed(2), signed(1)],
        [signed(-3), signed(2)],
        [signed(4), signed(-1)],
        [signed(1), signed(3)],
    ];
    let rate = [signed(-2), signed(5), signed(-4), signed(7)];
    let scales = TensorScales::new(&natural(3), &natural(2)).unwrap();
    let x = [Rational::new(3, 5), Rational::new(4, 5)];
    let y = [Rational::new(5, 13), Rational::new(12, 13)];
    for (tau, r) in [
        (Rational::new(1, 3), Rational::new(2, 5)),
        (Rational::new(2, 3), Rational::new(3, 7)),
    ] {
        let mut q = [Rational::integer(0); 4];
        let mut b = [Rational::integer(0); 4];
        for i in 0..4 {
            q[i] = rational_signed(&a[i][0])
                .plus(rational_signed(&a[i][1]).times(tau))
                .divided(2);
            b[i] = rational_signed(&rate[i]).divided(3);
        }
        let velocity = physical_velocity(q, x, y, r);
        let gradient = physical_gradient(q, x, y, r);
        let mut acceleration = physical_velocity(b, x, y, r);
        for i in 0..3 {
            for j in 0..3 {
                acceleration[i] = acceleration[i].plus(velocity[j].times(gradient[i][j]));
            }
        }
        let laplacian = physical_laplacian(q, x, y, r);
        let mut divergence = [Rational::integer(0); 3];
        let mut top = [[Rational::integer(0); 3]; 3];
        for (mode, wave) in WAVES.iter().enumerate() {
            let profile = AccelerationProfiles::new(&a, &rate, mode, &scales).unwrap();
            let phase = phase_at(x, y, *wave);
            for i in 0..3 {
                for j in 0..3 {
                    let polynomial =
                        tensor::tensor_component(&a, &profile, mode, i, j, &scales).unwrap();
                    let is_cosine = (i < 2 && j < 2) || (i == 2 && j == 2);
                    let horizontal = phase[usize::from(!is_cosine)];
                    top[i][j] = top[i][j].plus(
                        evaluate_polynomial(&polynomial, tau, Rational::integer(1), false)
                            .divided(1440)
                            .times(horizontal),
                    );
                    let partial = if j == 2 {
                        evaluate_polynomial(&polynomial, tau, r, true).times(horizontal)
                    } else {
                        let derivative = if is_cosine {
                            phase[1].scale(-i128::from(wave[j]))
                        } else {
                            phase[0].scale(i128::from(wave[j]))
                        };
                        evaluate_polynomial(&polynomial, tau, r, false).times(derivative)
                    };
                    divergence[i] = divergence[i].plus(partial.divided(1440));
                }
            }
        }
        let mean = tensor::mean_component(&a, &scales).unwrap();
        divergence[2] = divergence[2].plus(evaluate_polynomial(&mean, tau, r, true).divided(1440));
        assert_eq!(
            evaluate_polynomial(&mean, tau, Rational::integer(1), false),
            Rational::integer(0)
        );
        for i in 0..3 {
            assert_eq!(
                divergence[i],
                laplacian[i].plus(acceleration[i].scale(-1)),
                "component {i}"
            );
        }
        let top_gradient = physical_gradient(q, x, y, Rational::integer(1));
        for i in 0..3 {
            for j in 0..3 {
                assert_eq!(top[i][j], top_gradient[i][j].plus(top_gradient[j][i]));
            }
        }
        assert_eq!(top[2][2], q[3].times(x[0]).scale(2));
    }
}

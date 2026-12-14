use crate::comparison::common_denominator;
use navier::free_surface::response::{MODES, WAVES};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::collections::BTreeMap;

pub(crate) type Wave = [i32; 2];
pub(crate) type ModePhases = [[Q; 2]; MODES];

type Gaussian = [BigInt; 2]; // real, imaginary

fn gaussian_product([a, b]: &Gaussian, [c, d]: &Gaussian) -> Gaussian {
    [a * c - b * d, a * d + b * c]
}

/// A + B sqrt(2) with Gaussian integer numerators.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Coefficient {
    rational: Gaussian,
    root_two: Gaussian,
}

impl Coefficient {
    fn is_zero(&self) -> bool {
        self.rational
            .iter()
            .chain(&self.root_two)
            .all(|value| *value == BigInt::ZERO)
    }

    fn conjugate(&self) -> Self {
        let conjugate = |[real, imaginary]: &Gaussian| [real.clone(), -imaginary];
        Self {
            rational: conjugate(&self.rational),
            root_two: conjugate(&self.root_two),
        }
    }

    fn scale(&mut self, factor: &BigInt) {
        for value in self.rational.iter_mut().chain(&mut self.root_two) {
            *value *= factor;
        }
    }

    fn add(&mut self, other: Self) {
        for (target, value) in self
            .rational
            .iter_mut()
            .chain(&mut self.root_two)
            .zip(other.rational.into_iter().chain(other.root_two))
        {
            *target += value;
        }
    }

    fn add_product(&mut self, a: &Self, b: &Self) {
        let rational = gaussian_product(&a.rational, &b.rational);
        let root_squared = gaussian_product(&a.root_two, &b.root_two);
        for ((out, ab), cd) in self.rational.iter_mut().zip(rational).zip(root_squared) {
            *out += ab + (cd << 1);
        }
        let cross_left = gaussian_product(&a.rational, &b.root_two);
        let cross_right = gaussian_product(&a.root_two, &b.rational);
        for ((out, ad), bc) in self.root_two.iter_mut().zip(cross_left).zip(cross_right) {
            *out += ad + bc;
        }
    }

    fn rotate_and_scale(&mut self, factor: i32) {
        let factor = BigInt::from(factor);
        for [real, imaginary] in [&mut self.rational, &mut self.root_two] {
            let rotated = -&*imaginary * &factor;
            *imaginary = &*real * &factor;
            *real = rotated;
        }
    }

    fn norm_squared(&self) -> [BigInt; 2] {
        let [a, b] = &self.rational;
        let [c, d] = &self.root_two;
        [a * a + b * b + ((c * c + d * d) << 1), (a * c + b * d) << 1]
    }
}

/// Finite signed-wave Laurent spectrum. Each map has one positive denominator
/// so convolution accumulates integers, with exact cancellations removed.
#[derive(Clone, Debug)]
pub(crate) struct Spectrum {
    coefficients: BTreeMap<Wave, Coefficient>,
    denominator: BigInt,
}

impl Default for Spectrum {
    fn default() -> Self {
        Self {
            coefficients: BTreeMap::new(),
            denominator: 1.into(),
        }
    }
}

impl Spectrum {
    pub(crate) fn one() -> Self {
        Self {
            coefficients: BTreeMap::from([(
                [0, 0],
                Coefficient {
                    rational: [1.into(), BigInt::ZERO],
                    ..Default::default()
                },
            )]),
            ..Default::default()
        }
    }

    pub(crate) fn from_phases(phases: &ModePhases) -> Self {
        Self::from_wave_phases(&WAVES, phases)
    }

    /// Encode a validated positive half-plane band in the same normalized basis.
    pub(crate) fn from_wave_phases(waves: &[Wave], phases: &[[Q; 2]]) -> Self {
        Self::from_phase_limbs(waves, phases, None)
    }

    pub(crate) fn from_split_phases(a: &ModePhases, b: &ModePhases) -> Self {
        Self::from_phase_limbs(&WAVES, a, Some(b))
    }

    fn from_phase_limbs(
        waves: &[Wave],
        phases: &[[Q; 2]],
        inverse_root_two: Option<&[[Q; 2]]>,
    ) -> Self {
        assert_eq!(waves.len(), phases.len());
        let common = common_denominator(
            phases
                .iter()
                .chain(inverse_root_two.into_iter().flatten())
                .flatten(),
        );
        let mut coefficients = BTreeMap::new();
        let integer = |value: &Q| value.numer() * (&common / value.denom());
        let encode = |[cosine, sine]: &[Q; 2]| [integer(cosine), -integer(sine)];
        for (mode, (&wave, phase)) in waves.iter().zip(phases).enumerate() {
            // Multiplying (a+b/sqrt(2)) by the normalized phase gives
            // (sqrt(2)*a+b)/2 at the positive wave, with -i for the sine.
            let positive = Coefficient {
                rational: inverse_root_two.map_or_else(Gaussian::default, |b| encode(&b[mode])),
                root_two: encode(phase),
            };
            if !positive.is_zero() {
                coefficients.insert(wave.map(|n| -n), positive.conjugate());
                coefficients.insert(wave, positive);
            }
        }
        Self {
            coefficients,
            denominator: common << 1,
        }
    }

    pub(crate) fn add(&mut self, other: Self) {
        if other.coefficients.is_empty() {
            return;
        }
        if self.coefficients.is_empty() {
            *self = other;
            return;
        }
        // The reduced denominator ratio aligns both maps at their LCM.
        let ratio = Q::new(other.denominator, self.denominator.clone());
        if *ratio.numer() != 1.into() {
            for coefficient in self.coefficients.values_mut() {
                coefficient.scale(ratio.numer());
            }
            self.denominator *= ratio.numer();
        }
        for (wave, mut coefficient) in other.coefficients {
            coefficient.scale(ratio.denom());
            self.coefficients.entry(wave).or_default().add(coefficient);
        }
        self.coefficients.retain(|_, value| !value.is_zero());
    }

    pub(crate) fn subtract(mut self, other: Self) -> Self {
        self.add(other.scaled(&Q::from_integer((-1).into())));
        self
    }

    pub(crate) fn scaled(mut self, factor: &Q) -> Self {
        if *factor == Q::ZERO {
            return Self::default();
        }
        for coefficient in self.coefficients.values_mut() {
            coefficient.scale(factor.numer());
        }
        self.denominator *= factor.denom();
        self
    }

    pub(crate) fn product(&self, other: &Self) -> Self {
        let mut coefficients = BTreeMap::<Wave, Coefficient>::new();
        for ([ax, ay], a) in &self.coefficients {
            for ([bx, by], b) in &other.coefficients {
                coefficients
                    .entry([ax + bx, ay + by])
                    .or_default()
                    .add_product(a, b);
            }
        }
        coefficients.retain(|_, value| !value.is_zero());
        Self {
            coefficients,
            denominator: &self.denominator * &other.denominator,
        }
    }

    /// Rational pointwise bound using |exp(iθ)| = 1 and sqrt(2) < 2.
    pub(crate) fn sup_upper(&self) -> Q {
        let numerator: BigInt = self
            .coefficients
            .values()
            .map(|value| {
                let [real, imaginary] = value.rational.each_ref().map(BigInt::magnitude);
                let [root_real, root_imaginary] = value.root_two.each_ref().map(BigInt::magnitude);
                BigInt::from(real + imaginary + ((root_real + root_imaginary) << 1_u32))
            })
            .sum();
        Q::new(numerator, self.denominator.clone())
    }

    pub(crate) fn mean_product(&self, other: &Self) -> ExactMean {
        // A uniform projected-period mean keeps just pairs of opposite waves,
        // including products involving DC generated by earlier convolutions.
        let mut dc = Coefficient::default();
        for (&wave, a) in &self.coefficients {
            if let Some(b) = other.coefficients.get(&wave.map(|n| -n)) {
                dc.add_product(a, b);
            }
        }
        debug_assert_eq!(dc.rational[1], BigInt::ZERO);
        debug_assert_eq!(dc.root_two[1], BigInt::ZERO);
        let denominator = &self.denominator * &other.denominator;
        ExactMean([dc.rational, dc.root_two].map(|[real, _]| Q::new(real, denominator.clone())))
    }

    /// Normalized cosine and sine coefficients at one signed wave of a real product.
    pub(crate) fn product_phases(&self, other: &Self, [x, y]: Wave) -> [ExactMean; 2] {
        let (left, right) = if self.coefficients.len() <= other.coefficients.len() {
            (self, other)
        } else {
            (other, self)
        };
        let mut coefficient = Coefficient::default();
        for (&[u, v], a) in &left.coefficients {
            if let Some(b) = right.coefficients.get(&[x - u, y - v]) {
                coefficient.add_product(a, b);
            }
        }
        let denominator = &left.denominator * &right.denominator;
        let [real, imaginary] = coefficient.rational;
        let [root_real, root_imaginary] = coefficient.root_two;
        [
            ExactMean::from_parts([
                Q::new(root_real << 1, denominator.clone()),
                Q::new(real, denominator.clone()),
            ]),
            ExactMean::from_parts([
                Q::new(-(root_imaginary << 1_u32), denominator.clone()),
                Q::new(-imaginary, denominator),
            ]),
        ]
    }

    pub(crate) fn derivative(mut self, axis: usize, k0: &Q) -> Self {
        self.coefficients.retain(|wave, coefficient| {
            if wave[axis] == 0 {
                return false;
            }
            coefficient.rotate_and_scale(wave[axis]);
            true
        });
        self.scaled(k0)
    }

    pub(crate) fn first_wave(&self) -> Option<Wave> {
        self.coefficients.first_key_value().map(|(&wave, _)| wave)
    }

    pub(crate) fn has_dc(&self) -> bool {
        self.coefficients.contains_key(&[0, 0])
    }

    pub(crate) fn first_non_hermitian(&self) -> Option<Wave> {
        self.coefficients.iter().find_map(|(&wave, value)| {
            (self.coefficients.get(&wave.map(|n| -n)) != Some(&value.conjugate())).then_some(wave)
        })
    }

    pub(crate) fn mean_square(&self, include: impl Fn(Wave) -> bool) -> MeanSquare {
        let mut numerators = [BigInt::ZERO, BigInt::ZERO];
        for (&wave, coefficient) in &self.coefficients {
            if include(wave) {
                for (sum, part) in numerators.iter_mut().zip(coefficient.norm_squared()) {
                    *sum += part;
                }
            }
        }
        MeanSquare {
            numerators,
            denominator: &self.denominator * &self.denominator,
        }
    }

    pub(crate) fn waves(&self) -> impl Iterator<Item = Wave> + '_ {
        self.coefficients.keys().copied()
    }

    /// Each real phase is a + b/sqrt(2), returned as [[a_cos, a_sin], [b_cos, b_sin]].
    pub(crate) fn normalized_phases(&self, wave: Wave) -> [[Q; 2]; 2] {
        // At +k the Fourier coefficient is (cosine_amplitude - i*sine_amplitude)/sqrt(2).
        let [[a, c], [b, d]] = self.coefficient(wave);
        let two = BigInt::from(2);
        [[b * &two, -d * &two], [a * &two, -c * &two]]
    }

    pub(crate) fn coefficient(&self, wave: Wave) -> [[Q; 2]; 2] {
        self.coefficients
            .get(&wave)
            .map_or_else(Default::default, |value| {
                [&value.rational, &value.root_two].map(|pair| {
                    pair.each_ref()
                        .map(|n| Q::new(n.clone(), self.denominator.clone()))
                })
            })
    }
}

impl std::iter::Sum for Spectrum {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        let mut result = Self::default();
        for value in iter {
            result.add(value);
        }
        result
    }
}

pub(crate) const FRACTIONAL_BITS: u32 = 96;

/// A signed real uniform-period mean in Q(sqrt(2)).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ExactMean([Q; 2]);

impl ExactMean {
    pub(crate) fn from_parts(parts: [Q; 2]) -> Self {
        Self(parts)
    }

    pub(crate) fn parts(&self) -> &[Q; 2] {
        &self.0
    }

    pub(crate) fn add_scaled(&mut self, other: &Self, weight: &Q) {
        for (part, value) in self.0.iter_mut().zip(&other.0) {
            *part += value * weight;
        }
    }

    pub(crate) fn scaled(self, factor: &Q) -> Self {
        Self(self.0.map(|part| part * factor))
    }

    pub(crate) fn sign(&self) -> Sign {
        let [a, b] = self.0.each_ref();
        let [a_sign, b_sign] = [a, b].map(|part| part.numer().sign());
        if a_sign == Sign::NoSign {
            return b_sign;
        }
        if b_sign == Sign::NoSign || a_sign == b_sign {
            return a_sign;
        }
        // Clear the denominators and compare |a|² with 2|b|².
        let rational = a.numer().magnitude() * b.denom().magnitude();
        let radical = b.numer().magnitude() * a.denom().magnitude();
        match (&rational * &rational).cmp(&((&radical * &radical) << 1_u32)) {
            std::cmp::Ordering::Greater => a_sign,
            std::cmp::Ordering::Less => b_sign,
            std::cmp::Ordering::Equal => Sign::NoSign,
        }
    }

    pub(crate) fn outward_words(&self) -> [BigInt; 2] {
        let denominator = common_denominator(self.0.iter());
        let numerators = self
            .0
            .each_ref()
            .map(|part| part.numer() * (&denominator / part.denom()));
        outward_words_at(numerators.each_ref(), &denominator, FRACTIONAL_BITS)
    }

    pub(crate) fn shifted_words(&self, [lower, upper]: [&Q; 2]) -> [BigInt; 2] {
        let shifted = |offset: &Q| Self([&self.0[0] + offset, self.0[1].clone()]).outward_words();
        let [lower, _] = shifted(lower);
        let [_, upper] = shifted(upper);
        [lower, upper]
    }
}

impl std::iter::Sum for ExactMean {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        let mut parts = [Q::ZERO, Q::ZERO];
        for mean in iter {
            for (sum, value) in parts.iter_mut().zip(mean.0) {
                *sum += value;
            }
        }
        Self(parts)
    }
}

fn outward_words_at([a, b]: [&BigInt; 2], denominator: &BigInt, bits: u32) -> [BigInt; 2] {
    let [a, b] = [a << bits, b << bits];
    if b == BigInt::ZERO {
        let value = Q::new(a, denominator.clone());
        return [value.floor().to_integer(), value.ceil().to_integer()];
    }
    // Floor the signed radical in the numerator. The remainder lies in
    // (0, 1) and cannot cross a multiple of the positive integer denominator.
    let magnitude = BigInt::from(((b.magnitude() * b.magnitude()) << 1_u32).sqrt());
    let radical_floor = if b.sign() == Sign::Minus {
        -magnitude - 1
    } else {
        magnitude
    };
    let lower = Q::new(a + radical_floor, denominator.clone())
        .floor()
        .to_integer();
    let upper = &lower + 1;
    [lower, upper]
}

pub(crate) struct MeanSquare {
    numerators: [BigInt; 2],
    denominator: BigInt,
}

impl MeanSquare {
    pub(super) fn outward_words(&self) -> [BigInt; 2] {
        self.outward_words_at(FRACTIONAL_BITS)
    }

    fn outward_words_at(&self, bits: u32) -> [BigInt; 2] {
        outward_words_at(self.numerators.each_ref(), &self.denominator, bits)
    }

    pub(crate) fn rms_words(&self) -> [BigInt; 2] {
        // A Q96 RMS word squared is a Q192 mean-square word. Keeping the
        // upper word distinguishes exact integer roots from tiny remainders.
        let [floor, ceil] = self.outward_words_at(2 * FRACTIONAL_BITS);
        let lower = floor.sqrt();
        let upper = if &lower * &lower == ceil {
            lower.clone()
        } else {
            &lower + 1_u8
        };
        [lower, upper]
    }

    #[cfg(test)]
    pub(super) fn parts(&self) -> [Q; 2] {
        self.numerators
            .each_ref()
            .map(|n| Q::new(n.clone(), self.denominator.clone()))
    }
}

impl std::iter::Sum for MeanSquare {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        let mut result = Self {
            numerators: [BigInt::ZERO, BigInt::ZERO],
            denominator: 1.into(),
        };
        for power in iter {
            let ratio = Q::new(power.denominator, result.denominator.clone());
            for (target, n) in result.numerators.iter_mut().zip(power.numerators) {
                *target *= ratio.numer();
                *target += n * ratio.denom();
            }
            result.denominator *= ratio.numer();
        }
        result
    }
}

#[cfg(test)]
#[test]
fn selected_product_phases_match_full_signed_convolution() {
    let pair = |cosine: i64, sine: i64| [cosine, sine].map(|n| Q::new(n.into(), 3.into()));
    let left = Spectrum::from_wave_phases(
        &[[1, 0], [2, 0], [1, 1]],
        &[pair(1, 2), pair(2, 5), pair(-4, 3)],
    );
    let mut right = Spectrum::one();
    right.add(Spectrum::from_wave_phases(&[[1, 0]], &[pair(3, -1)]));
    let full = left.product(&right);
    for wave in [[1, 0], [-1, 0], [2, 1], [-2, -1], [0, 8]] {
        let [rational, split] = full.normalized_phases(wave);
        let expected = std::array::from_fn(|i| {
            ExactMean::from_parts([rational[i].clone(), &split[i] / BigInt::from(2)])
        });
        assert_eq!(left.product_phases(&right, wave), expected);
        assert_eq!(right.product_phases(&left, wave), expected);
    }
}

#[cfg(test)]
#[test]
fn words_enclose_both_signs_of_the_radical() {
    for (radical, [lower, upper]) in [(-2, [0, 1]), (2, [5, 6])] {
        let value = MeanSquare {
            numerators: [3.into(), radical.into()],
            denominator: BigInt::from(1) << FRACTIONAL_BITS,
        };
        assert_eq!(value.outward_words(), [lower.into(), upper.into()]);
    }
}

#[cfg(test)]
#[test]
fn signed_mean_words_can_lie_entirely_below_zero() {
    let scale = BigInt::from(1) << FRACTIONAL_BITS;
    for (rational, radical, expected) in [(-3, -2, [-6, -5]), (-3, 2, [-1, 0]), (-3, 0, [-3, -3])] {
        let parts = [rational, radical].map(|value| Q::new(value.into(), scale.clone()));
        assert_eq!(ExactMean(parts).outward_words(), expected.map(BigInt::from));
    }
}

#[cfg(test)]
#[test]
fn rms_words_distinguish_exact_and_just_above_the_square() {
    let one_word_squared = BigInt::from(1) << (2 * FRACTIONAL_BITS);
    for (a, b, denominator_multiplier, expected) in [
        (0, 0, 1, [0, 0]),
        (1, 0, 4, [0, 1]),
        (9, 0, 1, [3, 3]),
        (35, 0, 4, [2, 3]),
        (37, 0, 4, [3, 4]),
        (4, -1, 1, [1, 2]),
        (4, 1, 1, [2, 3]),
    ] {
        let power = MeanSquare {
            numerators: [a.into(), b.into()],
            denominator: &one_word_squared * denominator_multiplier,
        };
        assert_eq!(power.rms_words(), expected.map(BigInt::from));
    }
}

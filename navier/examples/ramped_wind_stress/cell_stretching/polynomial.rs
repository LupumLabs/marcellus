use crate::comparison::common_denominator;
use crate::stretching::{
    Curl, Gradient, doubled_time_weights, for_each_triad, gradient_from_jets, triad_terms,
    word_ratio,
};
use navier::free_surface::response::{
    MODES, RationalCoefficient, RowWords, Vorticity, poloidal_coefficient, transverse_coefficient,
};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::array::from_fn;

const FACTOR_TIME_TERMS: usize = 3;
const PAIR_TIME_TERMS: usize = 2 * FACTOR_TIME_TERMS - 1;
pub(super) const TIME_TERMS: usize = 3 * FACTOR_TIME_TERMS - 2;
pub(super) type TimePolynomial = [Q; TIME_TERMS];

// An outer index is a power of r and an inner index is a power of theta.
type Factor<T, const N: usize> = Vec<[T; N]>;

fn profile<const N: usize>(
    vertices: [&[u64]; 3],
    weights: &[[i8; 3]; N],
    degree: usize,
    shape: fn(usize, usize) -> Option<RationalCoefficient>,
) -> Factor<Q, N> {
    let mut coefficients = vec![from_fn(|_| Q::ZERO); degree + 1];
    for index in 0..vertices[0].len() {
        let words = vertices.map(|values| word_ratio(values[index]));
        let amplitudes = weights.each_ref().map(|weights| {
            weights
                .iter()
                .zip(&words)
                .filter(|(weight, _)| **weight != 0)
                .map(|(&weight, word)| word * BigInt::from(weight))
                .sum::<Q>()
                / BigInt::from(2)
        });
        for (power, row) in coefficients.iter_mut().enumerate() {
            let shape = shape(index, power).expect("active shape coefficient");
            if shape.numerator != 0 {
                let value = Q::new(shape.numerator.into(), shape.denominator.into());
                for (coefficient, amplitude) in row.iter_mut().zip(&amplitudes) {
                    *coefficient += &value * amplitude;
                }
            }
        }
    }
    coefficients
}

fn jet_coefficient<const N: usize, const T: usize>(
    profile: &Factor<Q, T>,
    r: usize,
    theta: usize,
) -> [Q; N] {
    from_fn(|derivative| {
        profile.get(r + derivative).map_or(Q::ZERO, |row| {
            let falling_factorial = (r + 1..=r + derivative).product::<usize>();
            &row[theta] * BigInt::from(falling_factorial)
        })
    })
}

fn mode_gradient<const N: usize>(
    rows: &[RowWords; 2],
    weights: &[[i8; 3]; N],
    h: &Q,
    k0: &Q,
) -> (Gradient<Factor<BigInt, N>>, BigInt) {
    let [poloidal, transverse] = rows[0].order;
    let w = rows.each_ref().map(|row| {
        profile(
            [
                &row.source_poloidal[..poloidal],
                &row.stage_poloidal[0][..poloidal],
                &row.stage_poloidal[1][..poloidal],
            ],
            weights,
            poloidal + 1,
            poloidal_coefficient,
        )
    });
    let b = rows.each_ref().map(|row| {
        profile(
            [
                &row.source_transverse[..transverse],
                &row.stage_transverse[0][..transverse],
                &row.stage_transverse[1][..transverse],
            ],
            weights,
            transverse,
            transverse_coefficient,
        )
    });
    // The Cartesian scaling is linear in the jets. Apply it to each
    // coefficient, including the falling factorials for the r derivatives.
    let coefficients: Vec<[Gradient; N]> = (0..=(poloidal + 1).max(transverse))
        .map(|r| {
            from_fn(|theta| {
                gradient_from_jets(
                    rows[0].integer_wave,
                    h,
                    k0,
                    w.each_ref()
                        .map(|profile| jet_coefficient(profile, r, theta)),
                    b.each_ref()
                        .map(|profile| jet_coefficient(profile, r, theta)),
                )
            })
        })
        .collect();
    let denominator = common_denominator(
        coefficients
            .iter()
            .flatten()
            .flat_map(|gradient| gradient.iter().flatten().flatten()),
    );
    let numerators = from_fn(|i| {
        from_fn(|j| {
            from_fn(|phase| {
                coefficients
                    .iter()
                    .map(|time| {
                        time.each_ref().map(|gradient| {
                            let value = &gradient[i][j][phase];
                            value.numer() * (&denominator / value.denom())
                        })
                    })
                    .collect()
            })
        })
    });
    (numerators, denominator)
}

fn curl_from_gradient<const N: usize>(
    gradient: &Gradient<Factor<BigInt, N>>,
) -> Curl<Factor<BigInt, N>> {
    [(2, 1), (0, 2), (1, 0)].map(|(i, j)| {
        from_fn(|phase| {
            gradient[i][j][phase]
                .iter()
                .zip(&gradient[j][i][phase])
                .map(|(a, b)| from_fn(|theta| &a[theta] - &b[theta]))
                .collect()
        })
    })
}

fn add_product<const A: usize, const B: usize, const C: usize>(
    out: &mut [[BigInt; C]],
    left: &[[BigInt; A]],
    right: &[[BigInt; B]],
    subtract: bool,
) {
    for (r, row) in left.iter().enumerate() {
        for (theta, a) in row
            .iter()
            .enumerate()
            .filter(|(_, a)| a.sign() != Sign::NoSign)
        {
            for (s, row) in right.iter().enumerate() {
                for (tau, b) in row
                    .iter()
                    .enumerate()
                    .filter(|(_, b)| b.sign() != Sign::NoSign)
                {
                    let product = a * b;
                    if subtract {
                        out[r + s][theta + tau] -= product;
                    } else {
                        out[r + s][theta + tau] += product;
                    }
                }
            }
        }
    }
}

/// Rational coefficient of 1/√2 in the full-area mean at each depth and time.
pub(super) struct StretchingPolynomial<const N: usize = TIME_TERMS> {
    pub(super) numerators: Vec<[BigInt; N]>,
    pub(super) denominator: BigInt,
}

impl StretchingPolynomial {
    pub(super) fn from_capture(reading: &Vorticity<'_, '_>) -> Self {
        Self::from_rows::<FACTOR_TIME_TERMS, PAIR_TIME_TERMS>(
            &reading.words().rows,
            &doubled_time_weights(reading.receipt().method()),
        )
    }

    pub(super) fn at_depth(&self, depth: &Q) -> TimePolynomial {
        from_fn(|theta| {
            self.numerators
                .iter()
                .rev()
                .fold(Q::ZERO, |acc, row| acc * depth + &row[theta])
                / &self.denominator
        })
    }
}

impl<const N: usize> StretchingPolynomial<N> {
    fn from_rows<const FACTOR: usize, const PAIR: usize>(
        rows: &[[RowWords; 2]; MODES],
        weights: &[[i8; 3]; FACTOR],
    ) -> Self {
        debug_assert_eq!(PAIR, 2 * FACTOR - 1);
        debug_assert_eq!(N, 3 * FACTOR - 2);
        let [h, _, _, _, _, k0] = rows[0][0].parameters;
        let [h, k0] = [h, k0].map(word_ratio);
        let [(a, da), (b, db), (c, dc)] = rows
            .each_ref()
            .map(|rows| mode_gradient(rows, weights, &h, &k0));
        let gradients = [a, b, c];
        let curl = gradients.each_ref().map(curl_from_gradient);
        let [na, nb, nc] = gradients.each_ref().map(|mode| mode[0][0][0].len());
        let mut numerators = vec![from_fn(|_| BigInt::ZERO); na + nb + nc - 2];
        let mut pair = vec![from_fn::<_, PAIR, _>(|_| BigInt::ZERO); na + nb - 1];

        // Each surviving product uses one factor from each wave, so all
        // products share the denominator da*db*dc. Convolve integer monomials.
        for_each_triad(&curl, &gradients, |phases| {
            for ([a, b, c], subtract) in triad_terms(phases) {
                pair.fill_with(|| from_fn(|_| BigInt::ZERO));
                add_product(&mut pair, a, b, false);
                add_product(&mut numerators, &pair, c, subtract);
            }
        });
        Self {
            numerators,
            denominator: da * db * dc,
        }
    }

    pub(super) fn column(&self) -> [Q; N] {
        from_fn(|theta| {
            self.numerators
                .iter()
                .enumerate()
                .map(|(r, row)| Q::new(row[theta].clone(), BigInt::from(r + 1)))
                .sum::<Q>()
                / &self.denominator
        })
    }
}

pub(crate) fn column_at_vertex(rows: &[[RowWords; 2]; MODES], vertex: usize) -> Q {
    // The source is vertex zero, followed by the active stages.
    let mut weights = [0; 3];
    weights[vertex] = 2;
    let [column] = StretchingPolynomial::<1>::from_rows::<1, 1>(rows, &[weights]).column();
    column
}

pub(super) fn time_mean(polynomial: &TimePolynomial) -> Q {
    polynomial
        .iter()
        .enumerate()
        .map(|(power, value)| value / BigInt::from(power + 1))
        .sum()
}

use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;

#[derive(Default, Clone)]
pub(super) struct Polynomial(pub(super) Vec<Q>);

impl Polynomial {
    pub(super) fn derivative(&self) -> Self {
        Self(
            self.0
                .iter()
                .enumerate()
                .skip(1)
                .map(|(power, value)| value * BigInt::from(power))
                .collect(),
        )
    }

    pub(super) fn scaled(&self, scale: &Q) -> Self {
        Self(self.0.iter().map(|value| value * scale).collect())
    }

    pub(super) fn add_scaled(&mut self, other: &Self, scale: &Q) {
        if scale.numer().sign() == Sign::NoSign {
            return;
        }
        self.0.resize(self.0.len().max(other.0.len()), Q::ZERO);
        for (target, value) in self.0.iter_mut().zip(&other.0) {
            *target += value * scale;
        }
    }

    pub(super) fn subtract(&self, other: &Self) -> Self {
        let mut result = self.clone();
        result.add_scaled(other, &Q::from_integer((-1).into()));
        result
    }

    pub(super) fn add_product(&mut self, left: &Self, right: &Self, subtract: bool) {
        if left.0.is_empty() || right.0.is_empty() {
            return;
        }
        let terms = left.0.len() + right.0.len() - 1;
        self.0.resize(self.0.len().max(terms), Q::ZERO);
        for (i, a) in left.nonzero() {
            for (j, b) in right.nonzero() {
                let product = a * b;
                if subtract {
                    self.0[i + j] -= product;
                } else {
                    self.0[i + j] += product;
                }
            }
        }
    }

    pub(super) fn product_moment(&self, other: &Self) -> Q {
        let mut result = Q::ZERO;
        for (i, a) in self.nonzero() {
            for (j, b) in other.nonzero() {
                result += (a * b) / BigInt::from(i + j + 1);
            }
        }
        result
    }

    fn nonzero(&self) -> impl Iterator<Item = (usize, &Q)> {
        self.0
            .iter()
            .enumerate()
            .filter(|(_, a)| a.numer().sign() != Sign::NoSign)
    }
}

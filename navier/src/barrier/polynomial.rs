use std::collections::BTreeMap;

use num_rational::BigRational as Rat;

use super::{
    CheckError, Graph,
    arithmetic::{Arithmetic, Bounds, integer},
};

const MAX_TIME: usize = 12;
const MAX_SPACE: usize = 6;

#[derive(Debug, Clone, Copy)]
pub(super) enum Axis {
    Time,
    Space,
}

#[cfg(test)]
mod tests;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Poly(BTreeMap<(usize, usize), Rat>);

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Bernstein {
    degrees: (usize, usize),
    coefficients: Vec<Vec<Rat>>,
}

impl Bernstein {
    pub fn range(&self) -> Result<Bounds, CheckError> {
        let mut values = self.coefficients.iter().flatten();
        let first = values.next().ok_or(CheckError::Arithmetic)?;
        Ok(values.fold(
            Bounds {
                lo: first.clone(),
                hi: first.clone(),
            },
            |bounds, value| Bounds {
                lo: bounds.lo.min(value.clone()),
                hi: bounds.hi.max(value.clone()),
            },
        ))
    }

    pub fn degrees(&self) -> (usize, usize) {
        self.degrees
    }

    pub fn bisect(self, axis: Axis, a: &mut Arithmetic<'_>) -> Result<[Self; 2], CheckError> {
        let (n, m) = self.degrees;
        let (first, second) = match axis {
            Axis::Space => {
                let mut first = Vec::with_capacity(n + 1);
                let mut second = Vec::with_capacity(n + 1);
                for row in self.coefficients {
                    let [left, right] = bisect_controls(row, a)?;
                    first.push(left);
                    second.push(right);
                }
                (first, second)
            }
            Axis::Time => {
                let mut first = vec![vec![integer(0); m + 1]; n + 1];
                let mut second = first.clone();
                for j in 0..=m {
                    let column = self.coefficients.iter().map(|row| row[j].clone()).collect();
                    let [left, right] = bisect_controls(column, a)?;
                    for i in 0..=n {
                        first[i][j] = left[i].clone();
                        second[i][j] = right[i].clone();
                    }
                }
                (first, second)
            }
        };
        Ok([
            Self {
                degrees: self.degrees,
                coefficients: first,
            },
            Self {
                degrees: self.degrees,
                coefficients: second,
            },
        ])
    }

    pub fn coefficient_range(
        &self,
        other: &Self,
        coefficients: &Bounds,
        a: &mut Arithmetic<'_>,
    ) -> Result<Bounds, CheckError> {
        if self.degrees != other.degrees {
            return Err(CheckError::Arithmetic);
        }
        let mut range: Option<Bounds> = None;
        for (f, g) in self
            .coefficients
            .iter()
            .flatten()
            .zip(other.coefficients.iter().flatten())
        {
            for coefficient in [&coefficients.lo, &coefficients.hi] {
                let value = if *g == integer(0) {
                    f.clone()
                } else {
                    let product = a.mul(coefficient, g)?;
                    a.sub(f, &product)?
                };
                range = Some(match range {
                    None => Bounds {
                        lo: value.clone(),
                        hi: value,
                    },
                    Some(old) => Bounds {
                        lo: old.lo.min(value.clone()),
                        hi: old.hi.max(value),
                    },
                });
            }
        }
        range.ok_or(CheckError::Arithmetic)
    }

    fn difference_hull(
        self,
        other: Self,
        factor: &Rat,
        a: &mut Arithmetic<'_>,
    ) -> Result<Bounds, CheckError> {
        if self.degrees != other.degrees {
            return Err(CheckError::Arithmetic);
        }
        let mut bounds = self.range()?;
        for (base, correction) in self
            .coefficients
            .into_iter()
            .flatten()
            .zip(other.coefficients.into_iter().flatten())
        {
            if correction != integer(0) {
                let correction = a.mul(factor, &correction)?;
                let value = a.sub(&base, &correction)?;
                bounds.lo = bounds.lo.min(value.clone());
                bounds.hi = bounds.hi.max(value);
            }
        }
        Ok(bounds)
    }
}

impl Poly {
    pub fn zero() -> Self {
        Self(BTreeMap::new())
    }

    pub fn constant(value: Rat) -> Self {
        if value == integer(0) {
            return Self::zero();
        }
        Self(BTreeMap::from([((0, 0), value)]))
    }

    pub fn time() -> Self {
        Self(BTreeMap::from([((1, 0), integer(1))]))
    }
    pub fn space() -> Self {
        Self(BTreeMap::from([((0, 1), integer(1))]))
    }

    pub fn graph(graph: &Graph) -> Self {
        let mut terms = BTreeMap::new();
        for (i, row) in graph.coefficients.iter().enumerate() {
            for (j, value) in row.iter().enumerate() {
                let value = value.exact();
                if value != integer(0) {
                    terms.insert((i, j), value);
                }
            }
        }
        Self(terms)
    }

    fn insert(
        &mut self,
        index: (usize, usize),
        value: Rat,
        a: &mut Arithmetic<'_>,
    ) -> Result<(), CheckError> {
        if index.0 > MAX_TIME || index.1 > MAX_SPACE {
            return Err(CheckError::Arithmetic);
        }
        let value = if let Some(old) = self.0.get(&index) {
            a.add(old, &value)?
        } else {
            value
        };
        if value == integer(0) {
            self.0.remove(&index);
        } else {
            self.0.insert(index, value);
        }
        Ok(())
    }

    pub fn add(&self, other: &Self, a: &mut Arithmetic<'_>) -> Result<Self, CheckError> {
        let mut result = self.clone();
        for (&index, value) in &other.0 {
            result.insert(index, value.clone(), a)?;
        }
        Ok(result)
    }

    pub fn sub(&self, other: &Self, a: &mut Arithmetic<'_>) -> Result<Self, CheckError> {
        self.add(&other.scale(&integer(-1), a)?, a)
    }

    pub fn scale(&self, value: &Rat, a: &mut Arithmetic<'_>) -> Result<Self, CheckError> {
        let mut result = Self::zero();
        for (&index, coefficient) in &self.0 {
            result.insert(index, a.mul(coefficient, value)?, a)?;
        }
        Ok(result)
    }

    pub fn mul(&self, other: &Self, a: &mut Arithmetic<'_>) -> Result<Self, CheckError> {
        let mut result = Self::zero();
        for (&(i, j), left) in &self.0 {
            for (&(k, l), right) in &other.0 {
                result.insert((i + k, j + l), a.mul(left, right)?, a)?;
            }
        }
        Ok(result)
    }

    pub fn pow(&self, exponent: usize, a: &mut Arithmetic<'_>) -> Result<Self, CheckError> {
        let mut result = Self::constant(integer(1));
        for _ in 0..exponent {
            result = result.mul(self, a)?;
        }
        Ok(result)
    }

    pub fn derivative(&self, axis: Axis, a: &mut Arithmetic<'_>) -> Result<Self, CheckError> {
        let mut result = Self::zero();
        for (&(i, j), value) in &self.0 {
            let degree = match axis {
                Axis::Time => i,
                Axis::Space => j,
            };
            if degree > 0 {
                let index = match axis {
                    Axis::Time => (i - 1, j),
                    Axis::Space => (i, j - 1),
                };
                result.insert(index, a.mul(value, &integer(degree as i64))?, a)?;
            }
        }
        Ok(result)
    }

    pub fn restrict(
        &self,
        time: &Bounds,
        space: &Bounds,
        a: &mut Arithmetic<'_>,
    ) -> Result<Self, CheckError> {
        if time.lo == integer(0)
            && time.hi == integer(1)
            && space.lo == integer(0)
            && space.hi == integer(1)
        {
            return Ok(self.clone());
        }
        let t = Self::constant(time.lo.clone())
            .add(&Self::time().scale(&a.sub(&time.hi, &time.lo)?, a)?, a)?;
        let y = Self::constant(space.lo.clone())
            .add(&Self::space().scale(&a.sub(&space.hi, &space.lo)?, a)?, a)?;
        let n = self.0.keys().map(|p| p.0).max().unwrap_or(0);
        let m = self.0.keys().map(|p| p.1).max().unwrap_or(0);
        let time_powers = powers(&t, n, a)?;
        let space_powers = powers(&y, m, a)?;

        // Separate affine substitutions avoid expanding every tensor-product term.
        let mut intermediate = Self::zero();
        for (&(i, j), value) in &self.0 {
            if space_powers[j].0.is_empty() {
                continue;
            }
            for (&(k, _), coefficient) in &time_powers[i].0 {
                intermediate.insert((k, j), a.mul(value, coefficient)?, a)?;
            }
        }
        let mut result = Self::zero();
        for (&(i, j), value) in &intermediate.0 {
            for (&(_, k), coefficient) in &space_powers[j].0 {
                result.insert((i, k), a.mul(value, coefficient)?, a)?;
            }
        }
        Ok(result)
    }

    pub fn at_time(&self, value: &Rat, a: &mut Arithmetic<'_>) -> Result<Self, CheckError> {
        self.restrict(
            &Bounds {
                lo: value.clone(),
                hi: value.clone(),
            },
            &unit(),
            a,
        )
    }

    pub fn at_space(&self, value: &Rat, a: &mut Arithmetic<'_>) -> Result<Self, CheckError> {
        self.restrict(
            &unit(),
            &Bounds {
                lo: value.clone(),
                hi: value.clone(),
            },
            a,
        )
    }

    #[cfg(test)]
    pub fn range(
        &self,
        time: &Bounds,
        space: &Bounds,
        a: &mut Arithmetic<'_>,
    ) -> Result<Bounds, CheckError> {
        let restricted = self.restrict(time, space, a)?;
        restricted.bernstein_coefficients(a)?.range()
    }

    /// Unit-square hull of `self - c * other` over both coefficient endpoints.
    pub fn coefficient_range(
        &self,
        other: &Self,
        coefficients: &Bounds,
        a: &mut Arithmetic<'_>,
    ) -> Result<Bounds, CheckError> {
        let low = self.sub(&other.scale(&coefficients.lo, a)?, a)?;
        if coefficients.lo == coefficients.hi {
            return low.bernstein_coefficients(a)?.range();
        }
        let high = self.sub(&other.scale(&coefficients.hi, a)?, a)?;
        if low.degrees() != high.degrees() {
            // Degree elevation would change the hull after endpoint cancellation.
            let low = low.bernstein_coefficients(a)?.range()?;
            let high = high.bernstein_coefficients(a)?.range()?;
            return Ok(Bounds {
                lo: low.lo.min(high.lo),
                hi: low.hi.max(high.hi),
            });
        }
        let degrees = low.degrees();
        let low = low.bernstein_coefficients(a)?;
        let correction = other.bernstein_at_degrees(degrees, a)?;
        let delta = a.sub(&coefficients.hi, &coefficients.lo)?;
        low.difference_hull(correction, &delta, a)
    }

    pub fn degrees(&self) -> (usize, usize) {
        (
            self.0.keys().map(|p| p.0).max().unwrap_or(0),
            self.0.keys().map(|p| p.1).max().unwrap_or(0),
        )
    }

    pub fn bernstein_coefficients(&self, a: &mut Arithmetic<'_>) -> Result<Bernstein, CheckError> {
        self.bernstein_at_degrees(self.degrees(), a)
    }

    pub fn bernstein_at_degrees(
        &self,
        degrees: (usize, usize),
        a: &mut Arithmetic<'_>,
    ) -> Result<Bernstein, CheckError> {
        let (n, m) = degrees;
        let (actual_n, actual_m) = self.degrees();
        if n > MAX_TIME || m > MAX_SPACE || actual_n > n || actual_m > m {
            return Err(CheckError::Arithmetic);
        }
        // Every slice uses the global axis degree, including its zero slots.
        let mut columns = vec![vec![integer(0); n + 1]; m + 1];
        for (&(i, j), coefficient) in &self.0 {
            columns[j][i] = coefficient.clone();
        }
        let columns = columns
            .into_iter()
            .map(|column| power_to_bernstein(column, a))
            .collect::<Result<Vec<_>, _>>()?;
        let coefficients = (0..=n)
            .map(|i| {
                power_to_bernstein(columns.iter().map(|column| column[i].clone()).collect(), a)
            })
            .collect::<Result<_, _>>()?;
        Ok(Bernstein {
            degrees,
            coefficients,
        })
    }
}

fn bisect_controls(
    mut values: Vec<Rat>,
    a: &mut Arithmetic<'_>,
) -> Result<[Vec<Rat>; 2], CheckError> {
    let degree = values.len().checked_sub(1).ok_or(CheckError::Arithmetic)?;
    if degree > MAX_TIME.max(MAX_SPACE) {
        return Err(CheckError::Arithmetic);
    }
    let mut first = vec![values[0].clone()];
    let mut second = vec![values[degree].clone()];
    for remaining in (1..=degree).rev() {
        for i in 0..remaining {
            if values[i] != values[i + 1] {
                let sum = a.add(&values[i], &values[i + 1])?;
                values[i] = a.div(&sum, &integer(2))?;
            }
        }
        first.push(values[0].clone());
        second.push(values[remaining - 1].clone());
    }
    second.reverse();
    Ok([first, second])
}

fn powers(p: &Poly, degree: usize, a: &mut Arithmetic<'_>) -> Result<Vec<Poly>, CheckError> {
    let mut result = vec![Poly::constant(integer(1))];
    for i in 0..degree {
        result.push(result[i].mul(p, a)?);
    }
    Ok(result)
}

fn power_to_bernstein(
    mut coefficients: Vec<Rat>,
    a: &mut Arithmetic<'_>,
) -> Result<Vec<Rat>, CheckError> {
    let degree = coefficients
        .len()
        .checked_sub(1)
        .ok_or(CheckError::Arithmetic)?;
    if degree > MAX_TIME.max(MAX_SPACE) {
        return Err(CheckError::Arithmetic);
    }
    for (i, value) in coefficients.iter_mut().enumerate() {
        if value != &integer(0) {
            *value = a.div(value, &integer(choose(degree, i)))?;
        }
    }
    // Descending updates give b[k] = sum_i choose(k,i) * a[i] / choose(n,i).
    for level in 1..=degree {
        for k in (level..=degree).rev() {
            if coefficients[k - 1] != integer(0) {
                coefficients[k] = a.add(&coefficients[k], &coefficients[k - 1])?;
            }
        }
    }
    Ok(coefficients)
}

pub(super) fn unit() -> Bounds {
    Bounds {
        lo: integer(0),
        hi: integer(1),
    }
}

fn choose(n: usize, k: usize) -> i64 {
    let mut value = 1;
    for i in 0..k {
        value = value * (n - i) as i64 / (i + 1) as i64;
    }
    value
}

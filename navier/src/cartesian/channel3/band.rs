//! In-place band LU with lower-band partial pivoting and upper fill.
//! Past multipliers are not row-swapped: forward substitution applies the
//! recorded row interchange at the corresponding elimination column.
use super::*;
use crate::Complex64 as C;

pub(super) fn checked(value: C) -> Result<C, Error> {
    if value.re.is_finite() && value.im.is_finite() {
        Ok(value)
    } else {
        Err(Error::Arithmetic("complex band/transform"))
    }
}
pub(super) fn complex_zeros(len: usize) -> Result<Vec<C>, Error> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(len)
        .map_err(|_| Error::Allocation)?;
    values.resize(len, C::new(0.0, 0.0));
    Ok(values)
}

pub(super) struct Band {
    n: usize,
    b: usize,
    stride: usize,
    values: Vec<C>,
    pivots: Vec<usize>,
}
impl Band {
    pub(super) fn new(n: usize, b: usize) -> Result<Self, Error> {
        let stride = b
            .checked_mul(3)
            .and_then(|v| v.checked_add(1))
            .ok_or(Error::StorageOverflow)?;
        let len = n.checked_mul(stride).ok_or(Error::StorageOverflow)?;
        let values = complex_zeros(len)?;
        let mut pivots = Vec::new();
        pivots.try_reserve_exact(n).map_err(|_| Error::Allocation)?;
        pivots.resize(n, 0);
        Ok(Self {
            n,
            b,
            stride,
            values,
            pivots,
        })
    }
    fn index(&self, row: usize, col: usize) -> Option<usize> {
        if row >= self.n || col >= self.n || row > col + self.b || col > row + 2 * self.b {
            return None;
        }
        let offset = if row >= col {
            2 * self.b + (row - col)
        } else {
            2 * self.b - (col - row)
        };
        Some(col * self.stride + offset)
    }
    fn get(&self, row: usize, col: usize) -> C {
        self.index(row, col)
            .map_or(C::new(0.0, 0.0), |i| self.values[i])
    }
    fn set(&mut self, row: usize, col: usize, value: C) -> Result<(), Error> {
        let i = self
            .index(row, col)
            .ok_or(Error::Arithmetic("band fill outside admitted width"))?;
        self.values[i] = checked(value)?;
        Ok(())
    }
    pub(super) fn add(
        &mut self,
        row: usize,
        col: usize,
        value: C,
        budget: &mut ChannelBudget3,
    ) -> Result<(), Error> {
        budget.charge(1)?;
        self.set(row, col, self.get(row, col) + value)
    }
    pub(super) fn factor(&mut self, budget: &mut ChannelBudget3) -> Result<(), Error> {
        let mut upper = 0;
        for col in 0..self.n {
            let last = (col + self.b).min(self.n - 1);
            let mut pivot = col;
            let mut largest = 0.0_f64;
            for row in col..=last {
                budget.charge(1)?;
                let value = checked(self.get(row, col))?;
                let norm = value.re.abs().max(value.im.abs());
                if norm > largest {
                    largest = norm;
                    pivot = row;
                }
            }
            if largest == 0.0 {
                return Err(Error::Pivot { row: col });
            }
            self.pivots[col] = pivot;
            upper = upper.max((col + self.b + pivot - col).min(self.n - 1));
            if pivot != col {
                for j in col..=upper {
                    budget.charge(1)?;
                    let a = self.get(col, j);
                    let b = self.get(pivot, j);
                    self.set(col, j, b)?;
                    self.set(pivot, j, a)?;
                }
            }
            let diagonal = self.get(col, col);
            for row in col + 1..=last {
                budget.charge(1)?;
                let factor = checked(self.get(row, col) / diagonal)?;
                self.set(row, col, factor)?;
                if factor != C::new(0.0, 0.0) {
                    for j in col + 1..=upper {
                        budget.charge(1)?;
                        self.set(row, j, self.get(row, j) - factor * self.get(col, j))?;
                    }
                }
            }
        }
        Ok(())
    }
    pub(super) fn solve(&self, rhs: &mut [C], budget: &mut ChannelBudget3) -> Result<(), Error> {
        if rhs.len() != self.n {
            return Err(Error::Arithmetic("band RHS length"));
        }
        for col in 0..self.n {
            budget.charge(1)?;
            rhs.swap(col, self.pivots[col]);
            for row in col + 1..=(col + self.b).min(self.n - 1) {
                budget.charge(1)?;
                rhs[row] = checked(rhs[row] - self.get(row, col) * rhs[col])?;
            }
        }
        for row in (0..self.n).rev() {
            for col in row + 1..=(row + 2 * self.b).min(self.n - 1) {
                budget.charge(1)?;
                rhs[row] = checked(rhs[row] - self.get(row, col) * rhs[col])?;
            }
            budget.charge(1)?;
            rhs[row] = checked(rhs[row] / self.get(row, row))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn lower_pivot_creates_upper_fill_and_rhs_interchanges_are_retained() {
        let mut a = Band::new(4, 1).unwrap();
        let mut b = ChannelBudget3::new(10000);
        for (i, j, x) in [
            (0, 0, 0.0),
            (0, 1, 2.0),
            (1, 0, 3.0),
            (1, 1, 4.0),
            (1, 2, 5.0),
            (2, 1, 6.0),
            (2, 2, 7.0),
            (2, 3, 8.0),
            (3, 2, 9.0),
            (3, 3, 10.0),
        ] {
            a.add(i, j, C::new(x, 0.0), &mut b).unwrap();
        }
        let mut rhs = [
            C::new(4.0, 0.0),
            C::new(26.0, 0.0),
            C::new(65.0, 0.0),
            C::new(67.0, 0.0),
        ];
        a.factor(&mut b).unwrap();
        a.solve(&mut rhs, &mut b).unwrap();
        for (i, x) in rhs.iter().enumerate() {
            assert!((x.re - (i + 1) as f64).abs() < 1e-12);
            assert_eq!(x.im, 0.0);
        }
        assert_eq!(a.pivots[0], 1);
        assert!(b.remaining() < 10000);
    }
    #[test]
    fn cancellation_is_polled_by_band_debits_after_spent_work() {
        let cancel = ChannelCancellation3::default();
        let mut budget = ChannelBudget3::with_cancellation(1000, cancel.clone());
        let mut a = Band::new(2, 1).unwrap();
        a.add(0, 0, C::new(2.0, 0.0), &mut budget).unwrap();
        a.add(1, 1, C::new(3.0, 0.0), &mut budget).unwrap();
        let available = budget.remaining();
        cancel.cancel();
        assert!(matches!(a.factor(&mut budget), Err(Error::Cancelled)));
        assert_eq!(budget.remaining(), available);
        assert_eq!(available, 998);
    }
}

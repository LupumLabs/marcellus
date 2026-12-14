use super::Rational;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TableError {
    Allocation,
    Arithmetic,
}

#[derive(Debug)]
pub(super) struct Matrix {
    pub(super) rows: usize,
    pub(super) columns: usize,
    entries: Vec<Rational>,
}

impl Matrix {
    pub(super) fn from_entries(rows: usize, columns: usize, entries: Vec<Rational>) -> Self {
        debug_assert_eq!(rows * columns, entries.len());
        Self {
            rows,
            columns,
            entries,
        }
    }

    pub(super) fn zero(rows: usize, columns: usize) -> Result<Self, TableError> {
        let size = rows * columns;
        let mut entries = reserve(size)?;
        entries.resize(size, Rational::ZERO);
        Ok(Self::from_entries(rows, columns, entries))
    }

    // Complete table in row-major order.
    pub(super) fn entries(&self) -> &[Rational] {
        &self.entries
    }

    pub(super) fn row(&self, row: usize) -> &[Rational] {
        let start = row * self.columns;
        &self.entries[start..start + self.columns]
    }

    pub(super) fn at(&self, row: usize, column: usize) -> Rational {
        self.entries[row * self.columns + column]
    }

    pub(super) fn column(&self, column: usize) -> impl ExactSizeIterator<Item = Rational> + '_ {
        (0..self.rows).map(move |row| self.at(row, column))
    }

    pub(super) fn set(&mut self, row: usize, column: usize, value: Rational) {
        self.entries[row * self.columns + column] = value;
    }

    pub(super) fn add_to(
        &mut self,
        row: usize,
        column: usize,
        value: Rational,
    ) -> Result<(), TableError> {
        let sum = self
            .at(row, column)
            .add(value)
            .ok_or(TableError::Arithmetic)?;
        self.set(row, column, sum);
        Ok(())
    }

    pub(super) fn product(&self, right: &Self) -> Result<Self, TableError> {
        debug_assert_eq!(self.columns, right.rows);
        let mut result = Self::zero(self.rows, right.columns)?;
        for row in 0..self.rows {
            for column in 0..right.columns {
                let value = dot(self.row(row).iter().copied(), right.column(column))
                    .ok_or(TableError::Arithmetic)?;
                result.set(row, column, value);
            }
        }
        Ok(result)
    }

    pub(super) fn transpose_product(&self, right: &Self) -> Result<Self, TableError> {
        debug_assert_eq!(self.rows, right.rows);
        let mut result = Self::zero(self.columns, right.columns)?;
        for row in 0..self.columns {
            for column in 0..right.columns {
                let value =
                    dot(self.column(row), right.column(column)).ok_or(TableError::Arithmetic)?;
                result.set(row, column, value);
            }
        }
        Ok(result)
    }

    pub(super) fn weighted_gram(&self, weights: &[Rational]) -> Result<Self, TableError> {
        debug_assert_eq!(self.rows, weights.len());
        let mut result = Self::zero(self.columns, self.columns)?;
        for a in 0..self.columns {
            for b in a..self.columns {
                let mut value = Rational::ZERO;
                for (row, &weight) in weights.iter().enumerate() {
                    let weighted = weight.mul(self.at(row, a)).ok_or(TableError::Arithmetic)?;
                    let term = weighted
                        .mul(self.at(row, b))
                        .ok_or(TableError::Arithmetic)?;
                    value = value.add(term).ok_or(TableError::Arithmetic)?;
                }
                result.set(a, b, value);
                result.set(b, a, value);
            }
        }
        Ok(result)
    }
}

pub(super) fn reserve<T>(size: usize) -> Result<Vec<T>, TableError> {
    let mut result = Vec::new();
    match result.try_reserve_exact(size) {
        Ok(()) => Ok(result),
        Err(_) => Err(TableError::Allocation),
    }
}

pub(super) fn dot(
    left: impl ExactSizeIterator<Item = Rational>,
    right: impl ExactSizeIterator<Item = Rational>,
) -> Option<Rational> {
    debug_assert_eq!(left.len(), right.len());
    let mut result = Rational::ZERO;
    for (x, y) in left.zip(right) {
        result = result.add(x.mul(y)?)?;
    }
    Some(result)
}

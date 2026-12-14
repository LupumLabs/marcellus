use super::super::decision::{
    RADAU_INVERSE_DENOMINATOR, RADAU_INVERSE_NUMERATORS, RADAU_WEIGHT_DENOMINATOR,
    RADAU_WEIGHT_NUMERATORS,
};
use super::interval::{Interval as I, dot};
use num_rational::BigRational as Q;
use std::array::from_fn;

pub(super) type Rows = Vec<Vec<I>>;

pub(super) struct Ldl {
    lower: Rows,
    pivots: Vec<I>,
}

impl Ldl {
    /// Each interval encloses the corresponding row operation on the
    /// exact symmetric matrix. Strictly positive pivots certify the form.
    pub(super) fn factor(matrix: &[Vec<I>]) -> Option<Self> {
        let n = matrix.len();
        if n == 0 || matrix.iter().any(|row| row.len() != n) {
            return None;
        }
        let mut schur: Rows = matrix
            .iter()
            .enumerate()
            .map(|(r, row)| row[..=r].to_vec())
            .collect();
        let mut lower: Rows = (0..n).map(|r| vec![I::default(); r]).collect();
        let mut pivots = Vec::with_capacity(n);
        for j in 0..n {
            let pivot = schur[j][j].clone();
            if !pivot.strictly_positive() {
                return None;
            }
            let col: Vec<_> = schur[j + 1..].iter().map(|row| row[j].clone()).collect();
            for (i, x) in col.iter().enumerate() {
                let row = i + j + 1;
                let l = x.divide_positive(&pivot);
                for (entry, y) in schur[row][j + 1..=row].iter_mut().zip(&col) {
                    *entry = entry.subtract(&l.multiply(y));
                }
                lower[row][j] = l;
            }
            pivots.push(pivot);
        }
        Some(Self { lower, pivots })
    }

    pub(super) fn minimum_pivot_lower(&self) -> Q {
        self.pivots.iter().map(I::lower).min().unwrap()
    }

    pub(super) fn dual_square(&self, rhs: &[I]) -> I {
        debug_assert_eq!(rhs.len(), self.pivots.len());
        let mut x = Vec::with_capacity(rhs.len());
        let mut square = I::default();
        for ((r, l), d) in rhs.iter().zip(&self.lower).zip(&self.pivots) {
            let forward = r.subtract(&dot(l, &x));
            square = square.add(&forward.square().divide_positive(d));
            x.push(forward);
        }
        square
    }
}

pub(super) fn apply(rows: &[Vec<I>], vector: &[I]) -> Vec<I> {
    rows.iter().map(|row| dot(row, vector)).collect()
}

pub(super) fn quadratic(rows: &[Vec<I>], vector: &[I]) -> I {
    dot(vector, &apply(rows, vector))
}

pub(super) struct StateRows {
    pub(super) velocity: Vec<I>,
    pub(super) height: Vec<I>,
}

pub(super) struct Audit<'a> {
    pub(super) mass: &'a [Vec<I>],
    pub(super) mass_factor: &'a Ldl,
    pub(super) viscosity: &'a [Vec<I>],
    pub(super) trace: &'a [Vec<I>],
    pub(super) restoring: &'a [I],
    pub(super) duration: &'a I,
    pub(super) wind: &'a [Vec<I>; 2],
}

pub(super) struct StageEquation<'a> {
    pub(super) mass: &'a [Vec<I>],
    pub(super) viscosity: &'a [Vec<I>],
    pub(super) trace: &'a [Vec<I>],
    pub(super) restoring: &'a [I],
    pub(super) duration: &'a I,
    pub(super) wind: &'a [I],
}

fn stage_difference(source: &[I], stages: [&[I]; 2], inverse: &[I; 2]) -> Vec<I> {
    source
        .iter()
        .zip(stages[0])
        .zip(stages[1])
        .map(|((initial, first), second)| {
            inverse[0]
                .multiply(&first.subtract(initial))
                .add(&inverse[1].multiply(&second.subtract(initial)))
        })
        .collect()
}

impl StageEquation<'_> {
    /// Return the original duration-scaled momentum and kinematic rows.
    pub(super) fn residual(
        &self,
        source: &StateRows,
        stages: &[StateRows; 2],
        stage: usize,
    ) -> [Vec<I>; 2] {
        let inverse = RADAU_INVERSE_NUMERATORS[stage]
            .map(|n| I::exact(&Q::new(n.into(), RADAU_INVERSE_DENOMINATOR.into())));
        let dv = stage_difference(
            &source.velocity,
            stages.each_ref().map(|state| state.velocity.as_slice()),
            &inverse,
        );
        let dh = stage_difference(
            &source.height,
            stages.each_ref().map(|state| state.height.as_slice()),
            &inverse,
        );
        let StateRows { velocity, height } = &stages[stage];
        let mut force = vec![I::default(); velocity.len()];
        let kinematic = self
            .trace
            .iter()
            .zip(height)
            .zip(self.restoring)
            .zip(dh)
            .map(|(((row, height), c), rate)| {
                let pressure = c.multiply(height);
                for (force, trace) in force.iter_mut().zip(row) {
                    if !trace.is_zero() {
                        *force = force.add(&trace.multiply(&pressure));
                    }
                }
                rate.subtract(&self.duration.multiply(&dot(row, velocity)))
            })
            .collect();
        let momentum = self
            .mass
            .iter()
            .zip(self.viscosity)
            .zip(force)
            .zip(self.wind)
            .map(|(((mass, viscosity), pressure), wind)| {
                let spatial = dot(viscosity, velocity).add(&pressure).subtract(wind);
                dot(mass, &dv).add(&self.duration.multiply(&spatial))
            })
            .collect();
        [momentum, kinematic]
    }
}

pub(super) fn restoring_square(restoring: &[I], kinematic: &[I]) -> I {
    restoring
        .iter()
        .zip(kinematic)
        .fold(I::default(), |sum, (c, row)| {
            sum.add(&c.multiply(&row.square()))
        })
}

pub(super) fn radau_weights() -> [I; 2] {
    RADAU_WEIGHT_NUMERATORS.map(|n| I::exact(&Q::new(n.into(), RADAU_WEIGHT_DENOMINATOR.into())))
}

impl Audit<'_> {
    /// Duration-scaled residuals of both original row systems, using
    /// a single trace for kinematics and its reciprocal pressure action.
    pub(super) fn residual_square(&self, source: &StateRows, stages: &[StateRows; 2]) -> I {
        let weights = radau_weights();
        let squares: [I; 2] = from_fn(|stage| {
            let [momentum, kinematic] = StageEquation {
                mass: self.mass,
                viscosity: self.viscosity,
                trace: self.trace,
                restoring: self.restoring,
                duration: self.duration,
                wind: &self.wind[stage],
            }
            .residual(source, stages, stage);
            let velocity_square = self.mass_factor.dual_square(&momentum);
            let height_square = restoring_square(self.restoring, &kinematic);
            weights[stage].multiply(&velocity_square.add(&height_square))
        });
        squares[0].add(&squares[1])
    }

    pub(super) fn residual_square_upper(&self, source: &StateRows, stages: &[StateRows; 2]) -> Q {
        self.residual_square(source, stages).upper()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positive_pivots_and_dual_square_check_coupled_rows() {
        let row = |row: [i64; 2]| row.map(I::integer).to_vec();
        let good = Ldl::factor(&[row([2, 1]), row([1, 2])]).unwrap();
        let actual = Q::new(2.into(), 3.into());
        let bound = good.dual_square(&row([1, 0]));
        assert!(bound.lower() <= actual && actual <= bound.upper());
        assert!(Ldl::factor(&[row([1, 2]), row([2, 1])]).is_none());
        assert!(Ldl::factor(&[row([1, 1]), row([1, 1])]).is_none());
    }

    #[test]
    fn momentum_audit_detects_a_mixed_mass_row_without_pressure() {
        let row = |row: [i64; 2]| row.map(I::integer).to_vec();
        let slab = [row([2, 0]), row([0, 2])];
        let wet = [row([2, 1]), row([1, 2])];
        let viscosity = [row([0, 0]), row([0, 0])];
        let wind = [row([4, 0]), row([-4, 0])];
        let state = |v| StateRows {
            velocity: row(v),
            height: Vec::new(),
        };
        let source = state([0, 0]);
        let stages = [state([1, 0]), state([1, 0])];
        let residual = |mass: &[Vec<I>]| {
            Audit {
                mass,
                mass_factor: &Ldl::factor(mass).unwrap(),
                viscosity: &viscosity,
                trace: &[],
                restoring: &[],
                duration: &I::integer(1),
                wind: &wind,
            }
            .residual_square_upper(&source, &stages)
        };

        // The time terms are +/- (4,0) on the slab and +/- (4,2) when
        // coupled. The two wet residuals have M^-1 squares of 8/3.
        assert_eq!(residual(&slab), Q::ZERO);
        let audited = residual(&wet);
        let exact = Q::new(8.into(), 3.into());
        assert!(exact <= audited && audited < exact + Q::new(1.into(), (1_u64 << 60).into()));
    }
}

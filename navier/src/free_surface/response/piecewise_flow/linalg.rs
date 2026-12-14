use super::*;

pub(super) type Matrix = Vec<f64>;

pub(super) fn zero(n: usize) -> Matrix {
    assert!(n <= T9_SYSTEM);
    vec![0.0; n * n]
}

pub(super) fn cholesky(a: &[f64], budget: &mut Budget) -> Result<Matrix, PiecewiseFlowError> {
    let n = T9_DOF;
    let mut l = zero(n);
    for i in 0..n {
        charge(budget, 0)?;
        for j in 0..=i {
            let mut v = a[i * n + j];
            for k in 0..j {
                v -= l[i * n + k] * l[j * n + k];
            }
            l[i * n + j] = if i == j {
                positive(v, "kinetic Cholesky pivot")?.sqrt()
            } else {
                finite(v / l[j * n + j], "kinetic Cholesky entry")?
            };
        }
    }
    Ok(l)
}

pub(super) fn lower(l: &[f64], rhs: &[f64; T9_DOF]) -> [f64; T9_DOF] {
    let mut x = [0.0; T9_DOF];
    for i in 0..T9_DOF {
        let mut v = rhs[i];
        for j in 0..i {
            v -= l[i * T9_DOF + j] * x[j];
        }
        x[i] = v / l[i * T9_DOF + i];
    }
    x
}

pub(super) fn upper(l: &[f64], rhs: &[f64; T9_DOF]) -> [f64; T9_DOF] {
    let mut x = [0.0; T9_DOF];
    for i in (0..T9_DOF).rev() {
        let mut v = rhs[i];
        for j in i + 1..T9_DOF {
            v -= l[j * T9_DOF + i] * x[j];
        }
        x[i] = v / l[i * T9_DOF + i];
    }
    x
}

pub(super) fn encode(l: &[f64], c: &[Phase; T9_DOF], phase: usize) -> [f64; T9_DOF] {
    std::array::from_fn(|i| (i..T9_DOF).map(|j| l[j * T9_DOF + i] * c[j][phase]).sum())
}

pub(super) fn normalized(
    a: &[f64],
    l: &[f64],
    budget: &mut Budget,
) -> Result<Matrix, PiecewiseFlowError> {
    let n = T9_DOF;
    let mut temp = zero(n);
    for j in 0..n {
        charge(budget, 0)?;
        let rhs = std::array::from_fn(|i| a[i * n + j]);
        let x = lower(l, &rhs);
        for i in 0..n {
            temp[i * n + j] = x[i];
        }
    }
    let mut out = zero(n);
    for i in 0..n {
        let rhs = std::array::from_fn(|j| temp[i * n + j]);
        let x = lower(l, &rhs);
        for j in 0..n {
            out[i * n + j] = finite(x[j], "normalized strain")?;
        }
    }
    // This is an approximate proposal. Symmetrization removes solve roundoff;
    // independent physical-form diagnostics still measure the returned words.
    for i in 0..n {
        for j in 0..i {
            let value = 0.5 * out[i * n + j] + 0.5 * out[j * n + i];
            out[i * n + j] = value;
            out[j * n + i] = value;
        }
    }
    Ok(out)
}

#[derive(Debug)]
pub(super) struct Factor {
    values: Matrix,
    permutation: Vec<usize>,
    scale: Vec<f64>,
    n: usize,
}

impl Factor {
    pub fn new(
        mut values: Matrix,
        n: usize,
        budget: &mut Budget,
    ) -> Result<Self, PiecewiseFlowError> {
        let mut permutation: Vec<_> = (0..n).collect();
        let mut scale = vec![0.0; n];
        for i in 0..n {
            charge(budget, 0)?;
            scale[i] = values[i * n..(i + 1) * n]
                .iter()
                .fold(0.0_f64, |a, v| a.max(v.abs()));
            positive(scale[i], "Radau row scale")?;
            for v in &mut values[i * n..(i + 1) * n] {
                *v /= scale[i];
            }
        }
        for k in 0..n {
            charge(budget, 0)?;
            let mut pivot = k;
            for i in k + 1..n {
                if values[i * n + k].abs() > values[pivot * n + k].abs() {
                    pivot = i;
                }
            }
            for j in 0..n {
                values.swap(k * n + j, pivot * n + j);
            }
            permutation.swap(k, pivot);
            if values[k * n + k] == 0.0 || !values[k * n + k].is_finite() {
                return Err(PiecewiseFlowError::Pivot {
                    block: "Radau LU",
                    index: k,
                });
            }
            for i in k + 1..n {
                values[i * n + k] = finite(values[i * n + k] / values[k * n + k], "LU multiplier")?;
                for j in k + 1..n {
                    values[i * n + j] = finite(
                        values[i * n + j] - values[i * n + k] * values[k * n + j],
                        "LU update",
                    )?;
                }
            }
        }
        Ok(Self {
            values,
            permutation,
            scale,
            n,
        })
    }

    pub fn solve(&self, rhs: &[f64], budget: &mut Budget) -> Result<Vec<f64>, PiecewiseFlowError> {
        let n = self.n;
        let mut x = vec![0.0; n];
        for i in 0..n {
            charge(budget, 0)?;
            x[i] = rhs[self.permutation[i]] / self.scale[self.permutation[i]];
            for j in 0..i {
                x[i] -= self.values[i * n + j] * x[j];
            }
        }
        for i in (0..n).rev() {
            for j in i + 1..n {
                x[i] -= self.values[i * n + j] * x[j];
            }
            x[i] = finite(x[i] / self.values[i * n + i], "LU solve")?;
        }
        Ok(x)
    }
}

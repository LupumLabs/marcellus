use navier::cartesian::{Axis, Channel2, GridLimits};
use num_rational::BigRational as Q;
use proptest::prelude::*;

#[path = "step.rs"]
mod step;

type Matrix = Vec<Vec<Q>>;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn zero() -> Q {
    q(0, 1)
}

fn words(values: &[i64]) -> Vec<Q> {
    values.iter().map(|&n| q(n, 1)).collect()
}

fn dot(a: &[Q], b: &[Q]) -> Q {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

fn apply(a: &Matrix, x: &[Q]) -> Vec<Q> {
    a.iter().map(|row| dot(row, x)).collect()
}

fn transpose(a: &Matrix) -> Matrix {
    (0..a[0].len())
        .map(|j| a.iter().map(|row| row[j].clone()).collect())
        .collect()
}

fn combine(a: &[Q], scale: &Q, b: &[Q]) -> Vec<Q> {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(a, b)| a + scale * b).collect()
}

fn mean_zero(values: &mut [Q]) {
    let mean = values.iter().cloned().sum::<Q>() / q(values.len() as i64, 1);
    for value in values {
        *value -= &mean;
    }
}

// Exact, deliberately tiny reference. No production operator or solver is used.
fn solve(mut a: Matrix, mut rhs: Vec<Q>) -> Vec<Q> {
    let n = rhs.len();
    assert!((1..=31).contains(&n));
    assert_eq!(a.len(), n);
    assert!(a.iter().all(|row| row.len() == n));
    for j in 0..n {
        let pivot = (j..n).find(|&i| a[i][j] != zero()).unwrap();
        a.swap(j, pivot);
        rhs.swap(j, pivot);
        let divisor = a[j][j].clone();
        for value in &mut a[j][j..] {
            *value /= &divisor;
        }
        rhs[j] /= divisor;
        for i in j + 1..n {
            let factor = a[i][j].clone();
            let (earlier, later) = a.split_at_mut(i);
            for (value, basis) in later[0][j..].iter_mut().zip(&earlier[j][j..]) {
                *value -= &factor * basis;
            }
            let correction = &factor * &rhs[j];
            rhs[i] -= correction;
        }
    }
    for i in (0..n).rev() {
        for j in i + 1..n {
            let correction = &a[i][j] * &rhs[j];
            rhs[i] -= correction;
        }
    }
    rhs
}

fn gauged_solve(a: &Matrix, rhs: &[Q]) -> Vec<Q> {
    assert_eq!(rhs.iter().cloned().sum::<Q>(), zero());
    let minor = a[1..].iter().map(|row| row[1..].to_vec()).collect();
    let mut result = vec![zero()];
    result.extend(solve(minor, rhs[1..].to_vec()));
    mean_zero(&mut result);
    assert_eq!(apply(a, &result), rhs);
    result
}

// U uses the left face of each cell; V uses the upper face of the preceding row.
struct Oracle {
    nx: usize,
    ny: usize,
    k: Matrix,
    g: Matrix,
    area: Q,
}

impl Oracle {
    fn new(nx: usize, ny: usize, hx: Q, hy: Q, nu: Q) -> Self {
        assert!((3..=4).contains(&nx) && (1..=3).contains(&ny));
        let m = nx * (2 * ny - 1);
        let mut k = vec![vec![zero(); m]; m];
        let mut g = vec![vec![zero(); nx * ny]; m];
        let rx = &nu / (&hx * &hx);
        let ry = &nu / (&hy * &hy);
        for component in 0..2 {
            let rows = ny - component;
            let offset = component * nx * ny;
            for y in 0..rows {
                for x in 0..nx {
                    let i = offset + y * nx + x;
                    k[i][i] = q(2, 1) * (&rx + &ry);
                    for neighbor in [(x + nx - 1) % nx, (x + 1) % nx] {
                        k[i][offset + y * nx + neighbor] -= &rx;
                    }
                    if y > 0 {
                        k[i][i - nx] -= &ry;
                    } else if component == 0 {
                        k[i][i] += &ry;
                    }
                    if y + 1 < rows {
                        k[i][i + nx] -= &ry;
                    } else if component == 0 {
                        k[i][i] += &ry;
                    }
                    if component == 0 {
                        g[i][y * nx + x] = q(1, 1) / &hx;
                        g[i][y * nx + (x + nx - 1) % nx] = -q(1, 1) / &hx;
                    } else {
                        g[i][(y + 1) * nx + x] = q(1, 1) / &hy;
                        g[i][y * nx + x] = -q(1, 1) / &hy;
                    }
                }
            }
        }
        Self {
            nx,
            ny,
            k,
            g,
            area: hx * hy,
        }
    }

    fn h(&self, alpha: &Q) -> Matrix {
        let mut h = self.k.clone();
        for (i, row) in h.iter_mut().enumerate() {
            row[i] += alpha;
        }
        h
    }

    fn divergence(&self, u: &[Q]) -> Vec<Q> {
        apply(&transpose(&self.g), u)
            .into_iter()
            .map(|x| -x)
            .collect()
    }

    fn coupled(&self, alpha: &Q, b: &[Q], d: &[Q]) -> (Vec<Q>, Vec<Q>) {
        assert_eq!(d.iter().cloned().sum::<Q>(), zero());
        let m = self.k.len();
        let n = m + self.nx * self.ny - 1;
        let mut system = vec![vec![zero(); n]; n];
        for (i, row) in self.h(alpha).into_iter().enumerate() {
            system[i][..m].clone_from_slice(&row);
            for j in 1..d.len() {
                system[i][m + j - 1] = self.g[i][j].clone();
                system[m + j - 1][i] = self.g[i][j].clone();
            }
        }
        let mut rhs = b.to_vec();
        rhs.extend(d[1..].iter().map(|x| -x));
        let solution = solve(system, rhs);
        let u = solution[..m].to_vec();
        let mut p = vec![zero()];
        p.extend_from_slice(&solution[m..]);
        mean_zero(&mut p);
        assert_eq!(self.divergence(&u), d);
        assert_eq!(
            combine(&apply(&self.h(alpha), &u), &q(1, 1), &apply(&self.g, &p)),
            b
        );
        (u, p)
    }

    fn energy_identity(&self, k: &Q, old: &[Q], u: &[Q], p: &[Q], force: &[Q]) {
        let delta = combine(u, &q(-1, 1), old);
        let r = combine(
            &combine(
                &apply(&self.h(&(q(1, 1) / k)), u),
                &q(1, 1),
                &apply(&self.g, p),
            ),
            &q(-1, 1),
            &combine(force, &(q(1, 1) / k), old),
        );
        let lhs = (dot(u, u) - dot(old, old) + dot(&delta, &delta)) / q(2, 1)
            + k * dot(u, &apply(&self.k, u));
        let rhs = k * (dot(u, force) + dot(u, &r) + dot(p, &self.divergence(u)));
        assert_eq!(&self.area * lhs, &self.area * rhs);
    }

    fn production_order(&self, op: &Channel2, u: &[Q]) -> Vec<f64> {
        op.grid()
            .faces()
            .map(|f| {
                let x = f.tail() % self.nx;
                let y = f.tail() / self.nx;
                let index = match f.axis() {
                    Axis::X => y * self.nx + (x + 1) % self.nx,
                    Axis::Y => self.nx * self.ny + y * self.nx + x,
                };
                approximate(&u[index])
            })
            .collect()
    }
}

fn approximate(value: &Q) -> f64 {
    value.numer().to_string().parse::<f64>().unwrap()
        / value.denom().to_string().parse::<f64>().unwrap()
}

#[test]
fn exact_stencils_match_native_operators_including_both_walls() {
    for (nx, ny, hx, hy) in [
        (3, 1, q(1, 1), q(1, 1)),
        (3, 2, q(2, 1), q(1, 2)),
        (4, 3, q(1, 2), q(2, 1)),
    ] {
        let oracle = Oracle::new(nx, ny, hx.clone(), hy.clone(), q(1, 4));
        let op = Channel2::new(
            [nx, ny],
            [nx as f64 * approximate(&hx), ny as f64 * approximate(&hy)],
            0.25,
            GridLimits {
                cells: 12,
                faces: 24,
            },
        )
        .unwrap();
        for j in 0..oracle.k.len() {
            let mut basis = vec![zero(); oracle.k.len()];
            basis[j] = q(1, 1);
            let velocity = op.velocity(oracle.production_order(&op, &basis)).unwrap();
            let expected: Vec<_> = apply(&oracle.k, &basis).into_iter().map(|x| -x).collect();
            assert_eq!(
                velocity.viscous().unwrap().as_slice(),
                oracle.production_order(&op, &expected)
            );
            assert_eq!(
                velocity.face_velocity().divergence().unwrap().as_slice(),
                oracle
                    .divergence(&basis)
                    .iter()
                    .map(approximate)
                    .collect::<Vec<_>>()
            );
        }
        for j in 1..nx * ny {
            let mut basis = vec![zero(); nx * ny];
            basis[j] = q(1, 1);
            let potential = op
                .projection()
                .potential(basis.iter().map(approximate).collect())
                .unwrap();
            assert_eq!(
                potential.gradient().unwrap().as_slice(),
                oracle.production_order(&op, &apply(&oracle.g, &basis))
            );
            let gradient = apply(&oracle.g, &basis);
            let ag: Vec<_> = apply(&oracle.k, &gradient)
                .into_iter()
                .map(|x| -x)
                .collect();
            let commutator = combine(
                &ag,
                &q(-1, 4),
                &apply(&oracle.g, &oracle.divergence(&gradient)),
            );
            for (i, actual) in commutator.iter().enumerate() {
                let wall_count = if i < nx * ny {
                    i64::from(i / nx == 0) + i64::from(i / nx + 1 == ny)
                } else {
                    0
                };
                assert_eq!(*actual, q(-2 * wall_count, 4) / (&hy * &hy) * &gradient[i]);
            }
        }
    }
}

#[test]
fn affine_time_fixture_has_exact_endpoint_velocity_and_mean_zero_pressure() {
    let oracle = Oracle::new(3, 2, q(1, 1), q(1, 1), q(1, 10));
    let old = words(&[0, 1, -1, 0, -1, 1, -1, 2, -1]);
    let pressure = words(&[1, -1, 0, -1, 0, 1]);
    let force = vec![
        q(6, 5),
        q(-14, 25),
        q(-16, 25),
        q(-12, 5),
        q(-16, 25),
        q(76, 25),
        q(-4, 1),
        q(22, 5),
        q(-2, 5),
    ];
    let (u, p) = oracle.coupled(&q(5, 1), &combine(&force, &q(5, 1), &old), &vec![zero(); 6]);
    assert_eq!(u, old.iter().map(|x| q(6, 5) * x).collect::<Vec<_>>());
    assert_eq!(p, pressure.iter().map(|x| q(6, 5) * x).collect::<Vec<_>>());
    oracle.energy_identity(&q(1, 5), &old, &u, &p, &force);
    let divergent = combine(&u, &q(1, 100), &words(&[1, 2, 3, 4, 5, 6, 7, 8, 9]));
    assert_ne!(dot(&p, &oracle.divergence(&divergent)), zero());
    oracle.energy_identity(&q(1, 5), &old, &divergent, &p, &force);
}

#[test]
fn exact_energy_and_velocity_do_not_certify_pressure() {
    let oracle = Oracle::new(3, 1, q(1, 1), q(1, 1), q(1, 10));
    let old = words(&[1, 1, 1]);
    let old_p = words(&[1, -1, 0]);
    let exact_u = vec![q(6, 5); 3];
    let exact_p: Vec<_> = old_p.iter().map(|x| q(6, 5) * x).collect();
    let force = combine(
        &combine(&old, &q(1, 1), &apply(&oracle.k, &exact_u)),
        &q(1, 1),
        &apply(&oracle.g, &exact_p),
    );
    let b = combine(&force, &q(5, 1), &old);
    let (u, p) = oracle.coupled(&q(5, 1), &b, &vec![zero(); 3]);
    assert_eq!((u, p), (exact_u.clone(), exact_p.clone()));
    let tentative = solve(
        oracle.h(&q(5, 1)),
        combine(&b, &q(-1, 1), &apply(&oracle.g, &old_p)),
    );
    let gt = transpose(&oracle.g);
    let c: Matrix = gt
        .iter()
        .map(|row| gt.iter().map(|col| dot(row, col)).collect())
        .collect();
    let phi = gauged_solve(&c, &apply(&gt, &tentative));
    assert_eq!(phi, old_p.iter().map(|x| q(2, 57) * x).collect::<Vec<_>>());
    let split_u = combine(&tentative, &q(-1, 1), &apply(&oracle.g, &phi));
    let split_p = combine(
        &combine(&old_p, &q(5, 1), &phi),
        &q(-1, 10),
        &oracle.divergence(&tentative),
    );
    assert_eq!(split_u, exact_u);
    assert_eq!(
        combine(&split_p, &q(-1, 1), &exact_p),
        old_p.iter().map(|x| q(-4, 285) * x).collect::<Vec<_>>()
    );
    let r = combine(
        &combine(
            &apply(&oracle.h(&q(5, 1)), &split_u),
            &q(1, 1),
            &apply(&oracle.g, &split_p),
        ),
        &q(-1, 1),
        &b,
    );
    assert!(r.iter().any(|x| *x != zero()));
    assert_eq!(dot(&split_u, &r), zero());
    assert_eq!(oracle.divergence(&split_u), vec![zero(); 3]);
    oracle.energy_identity(&q(1, 5), &old, &split_u, &split_p, &force);
}

#[test]
fn zero_momentum_residual_does_not_certify_incompressibility() {
    let oracle = Oracle::new(3, 2, q(1, 1), q(1, 1), q(1, 10));
    let d: Vec<_> = words(&[1, -1, 0, -1, 0, 1])
        .into_iter()
        .map(|x| x / q(100, 1))
        .collect();
    let (u, p) = oracle.coupled(&q(5, 1), &vec![zero(); 9], &d);
    assert!(dot(&u, &u) > zero());
    assert!(dot(&p, &p) > zero());
    assert!(dot(&p, &d) > zero());
    oracle.energy_identity(&q(1, 5), &vec![zero(); 9], &u, &p, &vec![zero(); 9]);
}

#[test]
fn unforced_temporal_refinement_has_first_order_velocity_error() {
    let oracle = Oracle::new(3, 1, q(1, 1), q(1, 1), q(1, 4));
    let mut errors = Vec::new();
    for steps in [4, 8, 16] {
        let alpha = q(steps, 1);
        let mut u = words(&[1, 1, 1]);
        for _ in 0..steps {
            let b: Vec<_> = u.iter().map(|x| &alpha * x).collect();
            let (next, pressure) = oracle.coupled(&alpha, &b, &vec![zero(); 3]);
            assert_eq!(pressure, vec![zero(); 3]);
            assert!(dot(&next, &next) < dot(&u, &u));
            oracle.energy_identity(&(q(1, 1) / &alpha), &u, &next, &pressure, &vec![zero(); 3]);
            u = next;
        }
        errors.push((approximate(&u[0]) - (-1.0_f64).exp()).abs());
    }
    for pair in errors.windows(2) {
        assert!((1.8..2.1).contains(&(pair[0] / pair[1])));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn complete_pair_bound_retains_momentum_and_divergence(
        velocity in prop::collection::vec(-3i64..4, 9),
        pressure in prop::collection::vec(-3i64..4, 6),
    ) {
        let oracle = Oracle::new(3, 2, q(2,1), q(1,2), q(1,4));
        let h = oracle.h(&q(3,1));
        let e = words(&velocity);
        let mut p = words(&pressure);
        mean_zero(&mut p);
        let gp = apply(&oracle.g, &p);
        let r = combine(&apply(&h, &e), &q(1,1), &gp);
        let d = oracle.divergence(&e);
        let z = solve(h.clone(), r.clone());
        let (ell, _) = oracle.coupled(&q(3,1), &vec![zero(); 9], &d);
        let w = solve(h.clone(), gp.clone());
        let a2 = dot(&r, &z);
        let b2 = dot(&ell, &apply(&h, &ell));
        prop_assert!(a2 >= zero() && b2 >= zero());
        prop_assert!(dot(&e, &apply(&h, &e)) <= &a2 + &b2);
        let excess = dot(&gp, &w) - &a2 - &b2;
        prop_assert!(excess <= zero() || &excess * &excess <= q(4,1) * &a2 * &b2);
    }
}

#[path = "certificate.rs"]
mod certificates;

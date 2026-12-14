use super::*;
use num_bigint::BigInt;
use num_rational::BigRational as Q;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}
fn word(x: f64) -> Q {
    Q::from_float(x).unwrap()
}
fn number(x: &Q) -> f64 {
    let ns = x.numer().bits().saturating_sub(53) as usize;
    let ds = x.denom().bits().saturating_sub(53) as usize;
    let n: f64 = (x.numer() >> ns).to_string().parse().unwrap();
    let d: f64 = (x.denom() >> ds).to_string().parse().unwrap();
    n / d * 2.0_f64.powi(ns as i32 - ds as i32)
}
fn derivative(p: &[Q]) -> Vec<Q> {
    (1..p.len()).map(|i| &p[i] * BigInt::from(i)).collect()
}
fn integral_product(a: &[Q], b: &[Q]) -> Q {
    let mut out = q(0, 1);
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out += x * y / q((i + j + 1) as i64, 1);
        }
    }
    out
}

pub(super) fn matrices(p: Parameters, mode: usize) -> (Vec<Vec<Q>>, Vec<Vec<Q>>, Q, Q, Q) {
    let [h, rho, mu, g, gamma, k0] = p.values().map(word);
    let n = WAVES[mode];
    let l = &k0 * &k0 * q(i64::from(n[0] * n[0] + n[1] * n[1]), 1);
    let basis = [
        vec![q(0, 1), q(0, 1), q(1, 1)],
        vec![q(0, 1), q(0, 1), q(-1, 1), q(1, 1)],
    ];
    let mut mass = vec![vec![q(0, 1); 2]; 2];
    let mut strain = mass.clone();
    for i in 0..2 {
        for j in 0..2 {
            let di = derivative(&basis[i]);
            let dj = derivative(&basis[j]);
            let ddi = derivative(&di);
            let ddj = derivative(&dj);
            let v = integral_product(&basis[i], &basis[j]);
            let d = integral_product(&di, &dj);
            mass[i][j] = &rho * &h * &v + &rho / (&l * &h) * &d;
            strain[i][j] = q(4, 1) * &mu / &h * d
                + &mu / (&l * &h * &h * &h)
                    * (integral_product(&ddi, &ddj)
                        + &l * &h
                            * &h
                            * (integral_product(&ddi, &basis[j])
                                + integral_product(&basis[i], &ddj))
                        + &l * &l * &h * &h * &h * &h * v);
        }
    }
    let tm = &rho * &h * &l / q(3, 1);
    let ta = &mu * &l / &h + &mu * &h * &l * &l / q(3, 1);
    let restoring = rho * g + gamma * l;
    (mass, strain, tm, ta, restoring)
}

#[test]
fn original_bits_and_rational_physical_moments() {
    let p = Parameters::new([1.125, 1.75, 0.0625, 1.25, 0.375, 0.75]).unwrap();
    let op = Operator::new(p, VerticalOrder::STARTING).unwrap();
    assert_eq!(op.parameters().bits(), p.bits());
    for m in 0..MODES {
        let (mass, strain, tm, ta, r) = matrices(p, m);
        let native = op.matrices(m).unwrap();
        for i in 0..2 {
            for j in 0..2 {
                close(native.mass()[i][j], number(&mass[i][j]), 2e-13);
                close(native.strain()[i][j], number(&strain[i][j]), 2e-13);
            }
        }
        close(native.transverse_mass()[0][0], number(&tm), 2e-13);
        close(native.transverse_strain()[0][0], number(&ta), 2e-13);
        close(native.restoring(), number(&r), 1e-15);
        assert!(native.mass()[0][1] != 0.0);
        assert!(native.strain()[0][1] != 0.0);
    }
}

#[test]
fn every_enriched_descriptor_matches_independent_exact_legendre_recurrence() {
    let mut previous = vec![q(1, 1)];
    let mut current = vec![q(-1, 1), q(2, 1)];
    for index in 0..MAX_VERTICAL {
        let polynomial = if index == 0 {
            previous.clone()
        } else {
            current.clone()
        };
        let expected_pol = if index == 0 {
            vec![q(0, 1), q(0, 1), q(1, 1)]
        } else if index == 1 {
            vec![q(0, 1), q(0, 1), q(-1, 1), q(1, 1)]
        } else {
            let mut v = vec![q(0, 1); polynomial.len() + 2];
            for (power, c) in polynomial.iter().enumerate() {
                v[power + 2] = c / q(((power + 1) * (power + 2)) as i64, 1);
            }
            v
        };
        let expected_trans = if index == 0 {
            vec![q(0, 1), q(1, 1)]
        } else {
            let mut v = vec![q(0, 1); polynomial.len() + 1];
            for (power, c) in polynomial.iter().enumerate() {
                v[power + 1] = c / q((power + 1) as i64, 1);
            }
            v
        };
        for power in 0..=MAX_VERTICAL + 1 {
            let actual = poloidal_coefficient(index, power).unwrap();
            assert_eq!(
                q(actual.numerator, i64::from(actual.denominator)),
                expected_pol.get(power).cloned().unwrap_or(q(0, 1))
            );
            if power <= MAX_VERTICAL {
                let actual = transverse_coefficient(index, power).unwrap();
                assert_eq!(
                    q(actual.numerator, i64::from(actual.denominator)),
                    expected_trans.get(power).cloned().unwrap_or(q(0, 1))
                );
            }
        }
        if index >= 2 {
            assert_eq!(expected_pol.iter().cloned().sum::<Q>(), q(0, 1));
            assert_eq!(derivative(&expected_pol).into_iter().sum::<Q>(), q(0, 1));
        }
        if index >= 1 {
            assert_eq!(expected_trans.into_iter().sum::<Q>(), q(0, 1));
        }
        if index >= 1 && index + 1 < MAX_VERTICAL {
            let mut next = vec![q(0, 1); index + 2];
            for (power, c) in current.iter().enumerate() {
                next[power] -= q((2 * index + 1) as i64, 1) * c;
                next[power + 1] += q((4 * index + 2) as i64, 1) * c;
            }
            for (power, c) in previous.iter().enumerate() {
                next[power] -= q(index as i64, 1) * c;
            }
            for c in &mut next {
                *c /= q((index + 1) as i64, 1);
            }
            previous = current;
            current = next;
        }
    }
    assert!(poloidal_coefficient(usize::MAX, 0).is_none());
    assert!(poloidal_coefficient(0, usize::MAX).is_none());
    assert!(transverse_coefficient(usize::MAX, 0).is_none());
    assert!(transverse_coefficient(0, usize::MAX).is_none());
}

fn solve(mut a: Vec<Vec<Q>>, mut b: Vec<Q>) -> Vec<Q> {
    for k in 0..b.len() {
        let pivot = a[k][k].clone();
        assert!(pivot != q(0, 1));
        for coefficient in &mut a[k][k..] {
            *coefficient /= &pivot;
        }
        b[k] /= pivot;
        let pivot_row = a[k].clone();
        for i in 0..b.len() {
            if i != k {
                let multiple = a[i][k].clone();
                for (coefficient, upper) in a[i][k..].iter_mut().zip(&pivot_row[k..]) {
                    *coefficient -= &multiple * upper;
                }
                let term = multiple * &b[k];
                b[i] -= term;
            }
        }
    }
    b
}

#[test]
fn be_and_radau_match_independent_exact_forward_tableau_solve() {
    let p = parameters();
    let op = Operator::new(p, VerticalOrder::STARTING).unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut initial = [ModeCoefficients::ZERO; MODES];
        initial[0].height = [0.03, -0.02];
        initial[0].poloidal[0] = [0.1, -0.04];
        initial[0].poloidal[1] = [-0.06, 0.02];
        let mut state = op.state(initial, -0.5).unwrap();
        let mut a = [Traction::ZERO; MODES];
        let mut b = a;
        a[0].normal = [0.2, -0.1];
        b[0].normal = [0.3, 0.05];
        a[0].shear[0] = [0.1, 0.2];
        b[0].shear[0] = [-0.15, 0.25];
        let dt = 0.03125;
        let cell = op.traction_cell(-0.5, dt, a, b).unwrap();
        let receipt = state
            .prepare(&cell, method, Limits::default(), &mut budget())
            .unwrap()
            .commit();
        let s = method.stages();
        let table = if s == 1 {
            vec![vec![q(1, 1)]]
        } else {
            vec![vec![q(5, 12), q(-1, 12)], vec![q(3, 4), q(1, 4)]]
        };
        let nodes = if s == 1 {
            vec![q(1, 1)]
        } else {
            vec![q(1, 3), q(1, 1)]
        };
        let (m, v, _, _, r) = matrices(p, 0);
        for phase in 0..2 {
            // Forward equations M(Y_i-old)=dt sum_j Aij(f_j-KY_j).
            let mut matrix = vec![vec![q(0, 1); 3 * s]; 3 * s];
            let mut rhs = vec![q(0, 1); 3 * s];
            for i in 0..s {
                for row in 0..2 {
                    for j in 0..2 {
                        matrix[3 * i + row][3 * i + j] += &m[row][j];
                        rhs[3 * i + row] += &m[row][j] * word(initial[0].poloidal[j][phase]);
                    }
                    for j in 0..s {
                        for col in 0..2 {
                            matrix[3 * i + row][3 * j + col] +=
                                word(dt) * &table[i][j] * &v[row][col];
                        }
                        if row == 0 {
                            matrix[3 * i + row][3 * j + 2] += word(dt) * &table[i][j] * &r;
                        }
                        let normal = word(a[0].normal[phase]) * (q(1, 1) - &nodes[j])
                            + word(b[0].normal[phase]) * &nodes[j];
                        let other = 1 - phase;
                        let shear = word(a[0].shear[0][other]) * (q(1, 1) - &nodes[j])
                            + word(b[0].shear[0][other]) * &nodes[j];
                        let force = if row == 0 { normal } else { q(0, 1) }
                            + (if phase == 0 { q(-1, 1) } else { q(1, 1) })
                                * q(if row == 0 { 2 } else { 1 }, 1)
                                * shear
                                / word(p.values()[5] * p.values()[0]);
                        rhs[3 * i + row] += word(dt) * &table[i][j] * force;
                    }
                }
                matrix[3 * i + 2][3 * i + 2] = q(1, 1);
                rhs[3 * i + 2] = word(initial[0].height[phase]);
                for j in 0..s {
                    matrix[3 * i + 2][3 * j] -= word(dt) * &table[i][j];
                }
            }
            let expected = solve(matrix, rhs);
            for i in 0..s {
                close(
                    receipt.stages()[i][0].poloidal[0][phase],
                    number(&expected[3 * i]),
                    5e-12,
                );
                close(
                    receipt.stages()[i][0].poloidal[1][phase],
                    number(&expected[3 * i + 1]),
                    5e-12,
                );
                close(
                    receipt.stages()[i][0].height[phase],
                    number(&expected[3 * i + 2]),
                    5e-12,
                );
            }
        }
    }
}

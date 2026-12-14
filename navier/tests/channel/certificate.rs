use super::*;
use navier::cartesian::{
    ChannelCheckBudget, ChannelCheckConclusion as Decision, ChannelCheckError, ChannelCheckLimits,
    ChannelHistory, ChannelStep,
};

fn limits() -> ChannelCheckLimits {
    ChannelCheckLimits {
        cells: 64,
        faces: 128,
        rational_entries: 4096,
        integer_bits: 8192,
    }
}

fn op(nx: usize, ny: usize, l: f64, h: f64) -> Channel2 {
    Channel2::new(
        [nx, ny],
        [l, h],
        0.125,
        GridLimits {
            cells: 64,
            faces: 128,
        },
    )
    .unwrap()
}

fn rational(word: f64) -> Q {
    Q::from_float(word).unwrap()
}

fn production_rationals(oracle: &Oracle, op: &Channel2, u: &[Q]) -> Vec<Q> {
    op.grid()
        .faces()
        .map(|f| {
            let x = f.tail() % oracle.nx;
            let y = f.tail() / oracle.nx;
            let i = match f.axis() {
                Axis::X => y * oracle.nx + (x + 1) % oracle.nx,
                Axis::Y => oracle.nx * oracle.ny + y * oracle.nx + x,
            };
            u[i].clone()
        })
        .collect()
}

fn report_order(raw: &[f64], nx: usize, ny: usize, pressure: bool) -> Vec<Q> {
    let mut out = Vec::new();
    for y in 0..ny {
        for x in 0..nx {
            out.push(rational(raw[x * ny + y]));
        }
    }
    if !pressure {
        for y in 0..ny - 1 {
            for x in 0..nx {
                out.push(rational(raw[nx * ny + x * (ny - 1) + y]));
            }
        }
    }
    out
}

fn bits(field: &str) -> Vec<f64> {
    field
        .split(',')
        .map(|s| f64::from_bits(u64::from_str_radix(s, 16).unwrap()))
        .collect()
}

#[test]
fn archived_channel_candidates_match_independent_coupled_oracle() {
    let mut accepted = [0; 2];
    let mut rows = 0;
    for line in include_str!("channel-candidates.txt")
        .lines()
        .filter(|x| !x.starts_with('#'))
    {
        let fields: Vec<_> = line.split('|').collect();
        assert_eq!(fields.len(), 15);
        let n: usize = fields[1].parse().unwrap();
        let scalar = |i| bits(fields[i])[0];
        let k = scalar(3);
        let l = scalar(4);
        let height = scalar(5);
        let nu = scalar(6);
        let eu = scalar(7);
        let ep = scalar(8);
        let channel = op(4, n, l, height);
        let oracle = Oracle::new(
            4,
            n,
            rational(l) / q(4, 1),
            rational(height) / q(n as i64, 1),
            rational(nu),
        );
        let values: Vec<_> = fields[9..].iter().map(|x| bits(x)).collect();
        let us = report_order(&values[0], 4, n, false);
        let ps = report_order(&values[1], 4, n, true);
        let previous = report_order(&values[2], 4, n, false);
        let older = report_order(&values[3], 4, n, false);
        let force = report_order(&values[4], 4, n, false);
        let x = report_order(&values[5], 4, n, false);
        let u = channel
            .velocity(oracle.production_order(&channel, &us))
            .unwrap();
        let un = channel
            .velocity(oracle.production_order(&channel, &previous))
            .unwrap();
        let old = channel
            .velocity(oracle.production_order(&channel, &older))
            .unwrap();
        let p: Vec<_> = ps.iter().map(approximate).collect();
        let f = oracle.production_order(&channel, &force);
        let witness = oracle.production_order(&channel, &x);
        let bdf = fields[2] == "BDF2";
        let history = if bdf {
            ChannelHistory::Bdf2 {
                previous: &un,
                older: &old,
            }
        } else {
            ChannelHistory::BackwardEuler { previous: &un }
        };
        let target = ChannelStep::new(&u, &p, history, &f, k).unwrap();
        let alpha = if bdf {
            q(3, 2) / rational(k)
        } else {
            q(1, 1) / rational(k)
        };
        let source = if bdf {
            combine(&previous, &q(-1, 4), &older)
                .iter()
                .map(|v| v * q(2, 1) / rational(k))
                .collect::<Vec<_>>()
        } else {
            previous.iter().map(|v| &alpha * v).collect()
        };
        let b = combine(&source, &q(1, 1), &force);
        let r = combine(
            &combine(
                &apply(&oracle.h(&alpha), &us),
                &q(1, 1),
                &apply(&oracle.g, &ps),
            ),
            &q(-1, 1),
            &b,
        );
        let d = oracle.divergence(&us);
        let (exact_u, exact_p) = oracle.coupled(&alpha, &b, &vec![zero(); ps.len()]);
        let error_u = combine(&us, &q(-1, 1), &exact_u);
        let error_p = combine(&ps, &q(-1, 1), &exact_p);
        let denominator = q(ps.len() as i64, 1);
        let true_u = dot(&error_u, &error_u) / &denominator;
        let true_p = dot(&error_p, &error_p) / &denominator;
        let dual = solve(oracle.h(&alpha), r.clone());
        let (lift, _) = oracle.coupled(&alpha, &vec![zero(); us.len()], &d);
        let exact_a2 = dot(&r, &dual) / &denominator;
        let exact_b2 = dot(&lift, &apply(&oracle.h(&alpha), &lift)) / &denominator;
        for (stage, witness) in [None, Some(witness.as_slice())].into_iter().enumerate() {
            let mut fuel = ChannelCheckBudget::new(100_000);
            let certificate = target.check(eu, ep, limits(), &mut fuel, witness).unwrap();
            assert!(std::ptr::eq(certificate.target(), &target));
            assert_eq!(
                certificate.momentum_residual(),
                production_rationals(&oracle, &channel, &r),
                "{}",
                fields[0]
            );
            assert_eq!(certificate.divergence(), d, "{}", fields[0]);
            assert!(
                certificate.momentum_energy_upper() >= &exact_a2,
                "{}",
                fields[0]
            );
            assert!(
                certificate.divergence_energy_upper() >= &exact_b2,
                "{}",
                fields[0]
            );
            assert_eq!(certificate.operations(), 100_000 - fuel.remaining());
            assert!(certificate.witness_refusal().is_none());
            match certificate.conclusion() {
                Decision::Accepted => {
                    accepted[stage] += 1;
                    assert!(
                        true_u <= rational(eu).pow(2) && true_p <= rational(ep).pow(2),
                        "{}",
                        fields[0]
                    );
                }
                Decision::ProvedPressureMeanViolation => assert!(true_p > rational(ep).pow(2)),
                Decision::Inconclusive => {}
            }
            if let Some(w) = certificate.witness() {
                let hx = apply(&oracle.h(&alpha), &x);
                let t = combine(&r, &q(-1, 1), &hx);
                assert_eq!(
                    w.functional(),
                    &((q(2, 1) * dot(&r, &x) - dot(&x, &hx)) / &denominator)
                );
                assert_eq!(
                    w.tail_upper(),
                    &(dot(&t, &t) / &denominator / certificate.h_lower())
                );
                assert_eq!(w.energy_upper(), &(w.functional() + w.tail_upper()));
            }
        }
        rows += 1;
    }
    assert_eq!(rows, 32);
    eprintln!(
        "Channel exact rational baseline/H witness acceptances: {accepted:?} of {rows}; not workload rates"
    );
}

#[test]
fn nominal_lengths_and_non_dyadic_temporal_coefficients_are_retained() {
    for bdf in [false, true] {
        let channel = op(3, 2, 1.0, 0.75);
        assert_eq!(channel.lengths(), [1.0, 0.75]);
        let oracle = Oracle::new(3, 2, q(1, 3), q(3, 8), q(1, 8));
        let u0: Vec<_> = (0..9).map(|i| q(i - 4, 16)).collect();
        let un0: Vec<_> = (0..9).map(|i| q(i % 3 - 1, 8)).collect();
        let old0: Vec<_> = (0..9).map(|i| q(i % 5 - 2, 8)).collect();
        let p0 = words(&[-2, 1, 3, -4, 0, 2]);
        let u = channel
            .velocity(oracle.production_order(&channel, &u0))
            .unwrap();
        let un = channel
            .velocity(oracle.production_order(&channel, &un0))
            .unwrap();
        let old = channel
            .velocity(oracle.production_order(&channel, &old0))
            .unwrap();
        let p: Vec<_> = p0.iter().map(approximate).collect();
        let force = vec![0.0; 9];
        let history = if bdf {
            ChannelHistory::Bdf2 {
                previous: &un,
                older: &old,
            }
        } else {
            ChannelHistory::BackwardEuler { previous: &un }
        };
        let target = ChannelStep::new(&u, &p, history, &force, 0.3).unwrap();
        let cert = target
            .check(
                1.0,
                1.0,
                limits(),
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap();
        let k = rational(0.3);
        let alpha = if bdf { q(3, 2) / &k } else { q(1, 1) / &k };
        let b: Vec<Q> = if bdf {
            combine(&un0, &q(-1, 4), &old0)
                .iter()
                .map(|v| q(2, 1) * v / &k)
                .collect()
        } else {
            un0.iter().map(|v| v / &k).collect()
        };
        let expected = combine(
            &combine(
                &apply(&oracle.h(&alpha), &u0),
                &q(1, 1),
                &apply(&oracle.g, &p0),
            ),
            &q(-1, 1),
            &b,
        );
        assert_eq!(
            cert.momentum_residual(),
            production_rationals(&oracle, &channel, &expected)
        );
        assert_eq!(cert.divergence(), oracle.divergence(&u0));
    }
}

#[test]
fn exceptional_wall_faults_do_not_escape_through_stored_residual_replay() {
    for n in [1, 2] {
        let channel = op(4, n, 1.0, 1.0);
        let oracle = Oracle::new(4, n, q(1, 4), q(1, n as i64), q(1, 8));
        let mut u0 = vec![zero(); oracle.k.len()];
        let indices = if n == 1 { 0..4 } else { 8..12 };
        for i in indices.clone() {
            u0[i] = q(1, 1);
        }
        let mut force = apply(&oracle.h(&q(2, 1)), &u0);
        let missing = if n == 1 { q(1, 4) } else { q(1, 2) };
        for i in indices.clone() {
            force[i] -= &missing;
        }
        let u = channel
            .velocity(oracle.production_order(&channel, &u0))
            .unwrap();
        let un = channel.velocity(vec![0.0; u0.len()]).unwrap();
        let f = oracle.production_order(&channel, &force);
        let p = vec![0.0; 4 * n];
        let target = ChannelStep::new(
            &u,
            &p,
            ChannelHistory::BackwardEuler { previous: &un },
            &f,
            0.5,
        )
        .unwrap();
        let cert = target
            .check(
                0.0,
                0.0,
                limits(),
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap();
        assert_eq!(cert.conclusion(), Decision::Inconclusive);
        let mut expected = vec![zero(); u0.len()];
        for i in indices {
            expected[i] = missing.clone();
        }
        assert_eq!(
            cert.momentum_residual(),
            production_rationals(&oracle, &channel, &expected)
        );
    }
}

#[test]
fn mean_violation_and_auxiliary_refusal_preserve_scalar_evidence_and_inputs() {
    let channel = op(4, 1, 1.0, 1.0);
    let u = channel.velocity(vec![0.0; 4]).unwrap();
    let force = [0.0; 4];
    let pressure = [1.0; 4];
    let target = ChannelStep::new(
        &u,
        &pressure,
        ChannelHistory::BackwardEuler { previous: &u },
        &force,
        0.5,
    )
    .unwrap();
    let scalar = target
        .check(
            0.0,
            0.5,
            limits(),
            &mut ChannelCheckBudget::new(100_000),
            None,
        )
        .unwrap();
    assert_eq!(scalar.conclusion(), Decision::ProvedPressureMeanViolation);
    assert_eq!(scalar.momentum_residual(), vec![zero(); 4]);
    for bad in [vec![0.0; 3], vec![f64::NAN; 4]] {
        let result = target
            .check(
                0.0,
                0.5,
                limits(),
                &mut ChannelCheckBudget::new(100_000),
                Some(&bad),
            )
            .unwrap();
        assert_eq!(result.conclusion(), scalar.conclusion());
        assert!(result.witness_refusal().is_some());
    }
    let mut fuel = ChannelCheckBudget::new(scalar.operations());
    let result = target
        .check(0.0, 0.5, limits(), &mut fuel, Some(&[0.0; 4]))
        .unwrap();
    assert_eq!(result.witness_refusal(), Some(&ChannelCheckError::Work));
    assert_eq!(result.conclusion(), scalar.conclusion());
    assert_eq!(pressure, [1.0; 4]);
    assert_eq!(u.as_slice(), &[0.0; 4]);
}

#[test]
fn work_storage_range_and_source_admission_refuse_without_mutation() {
    let channel = op(4, 1, 1.0, 1.0);
    let u = channel.velocity(vec![0.0; 4]).unwrap();
    let p = [0.0; 4];
    let force = [0.0; 4];
    let target = ChannelStep::new(
        &u,
        &p,
        ChannelHistory::BackwardEuler { previous: &u },
        &force,
        0.5,
    )
    .unwrap();
    assert_eq!(
        target
            .check(0.0, 0.0, limits(), &mut ChannelCheckBudget::new(0), None)
            .unwrap_err(),
        ChannelCheckError::Work
    );
    let mut small = limits();
    small.rational_entries = 0;
    let mut fuel = ChannelCheckBudget::new(100_000);
    assert_eq!(
        target.check(0.0, 0.0, small, &mut fuel, None).unwrap_err(),
        ChannelCheckError::StorageLimit
    );
    assert_eq!(fuel.remaining(), 100_000);
    small = limits();
    small.integer_bits = 64;
    assert_eq!(
        target
            .check(f64::from_bits(1), 0.0, small, &mut fuel, None)
            .unwrap_err(),
        ChannelCheckError::IntegerLimit
    );
    let other = op(4, 1, 1.0, 1.0);
    let other_u = other.velocity(vec![0.0; 4]).unwrap();
    assert_eq!(
        ChannelStep::new(
            &u,
            &p,
            ChannelHistory::BackwardEuler { previous: &other_u },
            &force,
            0.5
        )
        .unwrap_err(),
        ChannelCheckError::Owner
    );
    let invalid_force = [f64::INFINITY; 4];
    let invalid = ChannelStep::new(
        &u,
        &p,
        ChannelHistory::BackwardEuler { previous: &u },
        &invalid_force,
        0.5,
    )
    .unwrap();
    assert_eq!(
        invalid
            .check(1.0, 1.0, limits(), &mut fuel, None)
            .unwrap_err(),
        ChannelCheckError::Nonfinite
    );
}

#[test]
fn finite_extremes_have_exact_decoding_and_no_squared_norm_overflow() {
    let channel = op(4, 1, 1.0, 1.0);
    let zero_velocity = channel.velocity(vec![0.0; 4]).unwrap();
    let p = [0.0; 4];
    let force = [0.0; 4];
    for value in [f64::MAX, f64::from_bits(1), -f64::from_bits(1), -0.0] {
        let u = channel.velocity(vec![value; 4]).unwrap();
        let target = ChannelStep::new(
            &u,
            &p,
            ChannelHistory::BackwardEuler {
                previous: &zero_velocity,
            },
            &force,
            1.0,
        )
        .unwrap();
        let mut wide = limits();
        wide.integer_bits = 16384;
        let certificate = target
            .check(
                f64::MAX,
                f64::MAX,
                wide,
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap();
        assert!(
            certificate
                .momentum_residual()
                .iter()
                .all(|x| x == &(q(3, 2) * rational(value)))
        );
    }
}

#[test]
fn zero_momentum_defect_still_requires_continuity_evidence() {
    let channel = op(4, 1, 1.0, 1.0);
    let oracle = Oracle::new(4, 1, q(1, 4), q(1, 1), q(1, 8));
    let pressure = vec![q(21, 256), q(-21, 256), q(21, 256), q(-21, 256)];
    let gradient = apply(&oracle.g, &pressure);
    let us: Vec<_> = gradient.iter().map(|g| -g / q(21, 2)).collect();
    assert_eq!(
        combine(&apply(&oracle.h(&q(2, 1)), &us), &q(1, 1), &gradient),
        vec![zero(); 4]
    );
    let u = channel
        .velocity(oracle.production_order(&channel, &us))
        .unwrap();
    let un = channel.velocity(vec![0.0; 4]).unwrap();
    let p: Vec<_> = pressure.iter().map(approximate).collect();
    let force = [0.0; 4];
    let target = ChannelStep::new(
        &u,
        &p,
        ChannelHistory::BackwardEuler { previous: &un },
        &force,
        0.5,
    )
    .unwrap();
    let cert = target
        .check(
            0.0,
            0.0,
            limits(),
            &mut ChannelCheckBudget::new(100_000),
            None,
        )
        .unwrap();
    assert_eq!(cert.momentum_residual(), vec![zero(); 4]);
    assert!(cert.divergence().iter().any(|d| d != &zero()));
    assert!(cert.divergence_energy_upper() > &zero());
    assert_eq!(cert.conclusion(), Decision::Inconclusive);
}

#[test]
fn exact_temporal_cancellation_preserves_complete_be_and_bdf2_sources() {
    let channel = op(4, 1, 1.0, 1.0);
    let u = channel.velocity(vec![1.0; 4]).unwrap();
    let p = [0.0; 4];
    let force = [0.5; 4];
    for history in [
        ChannelHistory::BackwardEuler { previous: &u },
        ChannelHistory::Bdf2 {
            previous: &u,
            older: &u,
        },
    ] {
        let target = ChannelStep::new(&u, &p, history, &force, 2.0_f64.powi(-40)).unwrap();
        let cert = target
            .check(
                0.0,
                0.0,
                limits(),
                &mut ChannelCheckBudget::new(100_000),
                None,
            )
            .unwrap();
        assert_eq!(cert.momentum_residual(), vec![zero(); 4]);
        assert_eq!(cert.conclusion(), Decision::Accepted);
    }
    for shape in [[1, 1], [2, 1], [3, 0]] {
        assert!(
            Channel2::new(
                shape,
                [1.0, 1.0],
                0.125,
                GridLimits {
                    cells: 64,
                    faces: 128
                }
            )
            .is_err()
        );
    }
}

#[test]
fn tiny_squared_defect_is_not_erased_by_binary64_underflow() {
    let channel = op(4, 1, 1.0, 1.0);
    let u = channel.velocity(vec![0.0; 4]).unwrap();
    let p = [0.0; 4];
    let tiny = 2.0_f64.powi(-600);
    assert_eq!(tiny * tiny, 0.0);
    let force = [tiny; 4];
    let target = ChannelStep::new(
        &u,
        &p,
        ChannelHistory::BackwardEuler { previous: &u },
        &force,
        0.5,
    )
    .unwrap();
    let cert = target
        .check(
            0.0,
            0.0,
            limits(),
            &mut ChannelCheckBudget::new(100_000),
            None,
        )
        .unwrap();
    assert_eq!(cert.momentum_residual(), vec![-rational(tiny); 4]);
    assert_eq!(
        cert.momentum_energy_upper(),
        &(rational(tiny).pow(2) * q(2, 5))
    );
    assert_eq!(cert.conclusion(), Decision::Inconclusive);
}

// Exact symmetric congruence elimination, including zero pivots. This tests
// semidefiniteness over all vectors on each tiny grid, rather than sampled modes.
fn psd_rank(mut matrix: Matrix) -> usize {
    let n = matrix.len();
    let mut rank = 0;
    for k in 0..n {
        for (i, row) in matrix.iter().enumerate() {
            assert_eq!(matrix[k][i], row[k]);
        }
        let pivot = matrix[k][k].clone();
        assert!(pivot >= zero(), "negative pivot {k}: {pivot}");
        if pivot == zero() {
            assert!(matrix[k][k..].iter().all(|x| x == &zero()));
        } else {
            rank += 1;
            for i in k + 1..n {
                for j in k + 1..n {
                    let correction = &matrix[i][k] * &matrix[k][j] / &pivot;
                    matrix[i][j] -= correction;
                }
            }
        }
    }
    rank
}

#[test]
fn baseline_coercivity_and_pressure_rank_hold_on_independent_tiny_grids() {
    for nx in 3..=4 {
        for ny in 1..=3 {
            for nu in [0.125, 0.25] {
                let channel = Channel2::new(
                    [nx, ny],
                    [1.0, 0.75],
                    nu,
                    GridLimits {
                        cells: 64,
                        faces: 128,
                    },
                )
                .unwrap();
                let oracle =
                    Oracle::new(nx, ny, q(1, nx as i64), q(3, 4 * ny as i64), rational(nu));
                let n = nx * ny;
                let m = oracle.k.len();
                let u = channel.velocity(vec![0.0; m]).unwrap();
                let p = vec![0.0; n];
                let f = vec![0.0; m];
                let target = ChannelStep::new(
                    &u,
                    &p,
                    ChannelHistory::BackwardEuler { previous: &u },
                    &f,
                    0.5,
                )
                .unwrap();
                let cert = target
                    .check(
                        0.0,
                        0.0,
                        limits(),
                        &mut ChannelCheckBudget::new(100_000),
                        None,
                    )
                    .unwrap();
                let h = oracle.h(&q(2, 1));
                let hmax = q(2, 1)
                    + q(4, 1)
                        * rational(nu)
                        * (q((nx * nx) as i64, 1) + q((16 * ny * ny) as i64, 9));
                let mut lower = h.clone();
                let mut upper = h.clone();
                for i in 0..m {
                    lower[i][i] -= cert.h_lower();
                    for value in &mut upper[i] {
                        *value = -value.clone();
                    }
                    upper[i][i] += &hmax;
                }
                psd_rank(lower);
                psd_rank(upper);
                let gt = transpose(&oracle.g);
                let hinv_g: Vec<Vec<Q>> =
                    gt.iter().map(|col| solve(h.clone(), col.clone())).collect();
                let s: Matrix = gt
                    .iter()
                    .map(|row| hinv_g.iter().map(|col| dot(row, col)).collect())
                    .collect();
                let c: Matrix = gt
                    .iter()
                    .map(|row| gt.iter().map(|col| dot(row, col)).collect())
                    .collect();
                assert_eq!(psd_rank(s.clone()), n - 1);
                assert_eq!(psd_rank(c.clone()), n - 1);
                let lambda = if ny == 1 { q(16, 1) } else { q(64, 9) };
                assert_eq!(cert.s_lower(), &(&lambda / hmax));
                for (mut operator, lower) in [(s, cert.s_lower().clone()), (c, lambda)] {
                    for (i, row) in operator.iter_mut().enumerate() {
                        for (j, value) in row.iter_mut().enumerate() {
                            *value += &lower / q(n as i64, 1);
                            if i == j {
                                *value -= &lower;
                            }
                        }
                    }
                    psd_rank(operator);
                }
            }
        }
    }
}

#[test]
fn nonzero_scalar_acceptance_and_checked_witness_rescue_are_effective() {
    let channel = op(4, 1, 1.0, 1.0);
    let u = channel.velocity(vec![0.0; 4]).unwrap();
    let p = [0.0; 4];
    let force = [1.0; 4];
    let scalar_target = ChannelStep::new(
        &u,
        &p,
        ChannelHistory::BackwardEuler { previous: &u },
        &force,
        0.5,
    )
    .unwrap();
    let accepted = scalar_target
        .check(
            0.5,
            1.0,
            limits(),
            &mut ChannelCheckBudget::new(100_000),
            None,
        )
        .unwrap();
    assert_eq!(accepted.momentum_energy_upper(), &q(2, 5));
    assert_eq!(accepted.conclusion(), Decision::Accepted);
    let tight = scalar_target
        .check(
            0.25,
            1.0,
            limits(),
            &mut ChannelCheckBudget::new(100_000),
            None,
        )
        .unwrap();
    assert_eq!(tight.conclusion(), Decision::Inconclusive);

    // The alternating residual is an H eigenvector with eigenvalue 21/2.
    // Its dyadic rounded inverse witness reduces A² from 2/5 to near 2/21.
    let force = [-1.0, 1.0, -1.0, 1.0];
    let target = ChannelStep::new(
        &u,
        &p,
        ChannelHistory::BackwardEuler { previous: &u },
        &force,
        0.5,
    )
    .unwrap();
    let scalar = target
        .check(
            0.25,
            0.3,
            limits(),
            &mut ChannelCheckBudget::new(100_000),
            None,
        )
        .unwrap();
    assert_eq!(scalar.conclusion(), Decision::Inconclusive);
    let x = [2.0 / 21.0, -2.0 / 21.0, 2.0 / 21.0, -2.0 / 21.0];
    let witnessed = target
        .check(
            0.25,
            0.3,
            limits(),
            &mut ChannelCheckBudget::new(100_000),
            Some(&x),
        )
        .unwrap();
    let witness = witnessed.witness().unwrap();
    let value = rational(x[0]);
    let functional = q(2, 1) * &value - q(21, 2) * &value * &value;
    let defect = q(1, 1) - q(21, 2) * &value;
    let tail = &defect * &defect * q(2, 5);
    assert_eq!(witness.functional(), &functional);
    assert_eq!(witness.tail_upper(), &tail);
    assert_eq!(witness.energy_upper(), &(functional + tail));
    assert!(witness.energy_upper() >= &q(2, 21));
    assert!(witnessed.momentum_energy_upper() < scalar.momentum_energy_upper());
    assert_eq!(witnessed.conclusion(), Decision::Accepted);
}

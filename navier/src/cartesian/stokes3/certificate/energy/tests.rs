use super::super::tests::problem;
use super::basis::dot;
use super::schur::{strain, triangle};
use super::*;
use std::cmp::Ordering;

type Q = CertificateRational;

fn q(n: i128, d: u128) -> Q {
    Q::new(n, d).unwrap()
}

fn cutoff(level: i128) -> EnergyCutoff {
    EnergyCutoff::new(&problem(), &q(level, 1)).unwrap()
}

fn contains(enclosure: Enclosure, value: &Q) -> bool {
    let lo = enclosure.lower().to_rational().unwrap();
    let hi = enclosure.upper().to_rational().unwrap();
    lo.compare(value).unwrap() != Ordering::Greater
        && value.compare(&hi).unwrap() != Ordering::Greater
}

#[test]
fn cutoff_counts_match_the_report() {
    let twelve = cutoff(12);
    assert_eq!(
        (
            twelve.signed_count(),
            twelve.real_dimension(),
            twelve.low_bound()
        ),
        (122, 244, 3282)
    );
    let fourteen = cutoff(14);
    assert_eq!(
        (fourteen.signed_count(), fourteen.real_dimension()),
        (198, 396)
    );
    assert_eq!(twelve.wave_denominator(), 15);
    for refused in [q(0, 1), q(-1, 1), q(97, 4)] {
        assert_eq!(
            EnergyCutoff::new(&problem(), &refused),
            Err(CertificateRefusal::EnergyCutoff)
        );
    }
}

#[test]
fn transverse_bases_are_integer_orthogonal_and_nonzero() {
    let problem = problem();
    let cutoff = cutoff(12);
    let centre = EnergyCentre::datum(&problem).unwrap();
    let high = strain(&cutoff, &centre).unwrap().high;
    assert_eq!(high.len(), 77);
    for basis in cutoff.pairs().iter().chain(&high) {
        let n = basis.wave();
        let l = basis.frequency();
        assert_eq!(n, [15 * l[0], 10 * l[1], 6 * l[2]]);
        let [b1, b2] = basis.vectors();
        assert_eq!(dot(b1, n).unwrap(), 0);
        assert_eq!(dot(b2, n).unwrap(), 0);
        assert_eq!(dot(b1, b2).unwrap(), 0);
        assert_eq!(basis.gram(), [dot(b1, b1).unwrap(), dot(b2, b2).unwrap()]);
        assert!(basis.gram()[0] > 0);
        assert_eq!(
            basis.gram()[1],
            basis.wave_norm().unwrap() * basis.gram()[0]
        );
    }
    for basis in &high {
        assert!(basis.wave_norm().unwrap() > cutoff.high_bound());
    }
}

/// Independent value of `integral u^T grad z w / |T^3|` over `pi`, by the
/// signed Fourier sum `sum_(l1 + m + l2 = 0) i (c_u(l1) . kappa_m)(z_m . c_w(l2))`
/// in Gaussian rationals. `u`, `w` are `(l, b, sine)` unit fields.
fn fourier(rows: &[CentreRow], u: ([i64; 3], [i64; 3], bool), w: ([i64; 3], [i64; 3], bool)) -> Q {
    let wave = |l: [i64; 3]| [15 * l[0], 10 * l[1], 6 * l[2]];
    // Exponent of `i` of the unit coefficient at `s l`: cosine 1, 1; sine i, -i.
    let unit = |sine: bool, s: i64| -> u8 {
        match (sine, s) {
            (false, _) => 0,
            (true, 1) => 1,
            _ => 3,
        }
    };
    let mut parts = [Q::zero(), Q::zero()];
    for s1 in [1_i64, -1] {
        for s2 in [1_i64, -1] {
            let l1 = u.0.map(|c| s1 * c);
            let l2 = w.0.map(|c| s2 * c);
            let m: [i64; 3] = std::array::from_fn(|a| -l1[a] - l2[a]);
            for row in rows {
                let sign = if m == row.frequency {
                    1
                } else if m == row.frequency.map(|c| -c) {
                    -1
                } else {
                    continue;
                };
                // `z_m = -i v/2` at `+l_r`, `+i v/2` at `-l_r`; `kappa_m = (pi/15) n(m)`.
                let kz = if sign == 1 { 3 } else { 1 };
                let k = (1 + unit(u.2, s1) + kz + unit(w.2, s2)) % 4;
                let bn = dot(u.1, wave(m)).unwrap();
                let mut vb = Q::zero();
                for (v, b) in row.velocity.iter().zip(w.1) {
                    vb = vb
                        .add(&Q::exact(*v).multiply(&Q::integer(b)).unwrap())
                        .unwrap();
                }
                let value = Q::integer(bn)
                    .multiply(&vb)
                    .unwrap()
                    .multiply(&q(1, 30))
                    .unwrap();
                let (slot, negative) = match k {
                    0 => (0, false),
                    1 => (1, false),
                    2 => (0, true),
                    _ => (1, true),
                };
                let value = if negative { value.negate() } else { value };
                parts[slot] = parts[slot].add(&value).unwrap();
            }
        }
    }
    assert!(parts[1].is_zero(), "the form is real");
    parts[0].clone()
}

/// `(E(u, w) + E(w, u))/2`.
fn symmetric(
    rows: &[CentreRow],
    u: ([i64; 3], [i64; 3], bool),
    w: ([i64; 3], [i64; 3], bool),
) -> Q {
    fourier(rows, u, w)
        .add(&fourier(rows, w, u))
        .unwrap()
        .half()
        .unwrap()
}

fn field(basis: &TransverseBasis, a: usize, sine: bool) -> ([i64; 3], [i64; 3], bool) {
    (basis.frequency(), basis.vectors()[a], sine)
}

/// Every low strain sum and every cross entry, over `4 D`, encloses half the
/// independent symmetric Fourier value; the cosine-sine cross block is
/// exactly zero.
#[test]
fn strain_agrees_with_an_exact_fourier_sum() {
    let problem = problem();
    let cutoff = cutoff(12);
    let centre = EnergyCentre::datum(&problem).unwrap();
    let rows = centre.rows();
    let strain = strain(&cutoff, &centre).unwrap();
    let pairs = cutoff.pairs();
    let scale = Enclosure::from_rational(&q(1, 60)).unwrap();
    for (sector, sine) in [(0, false), (1, true)] {
        for i in 0..cutoff.sector_dimension() {
            for j in 0..=i {
                let u = field(&pairs[i / 2], i % 2, sine);
                let w = field(&pairs[j / 2], j % 2, sine);
                let exact = symmetric(rows, u, w).half().unwrap();
                let entry = strain.low[sector][triangle(i, j)].multiply(scale).unwrap();
                assert!(contains(entry, &exact), "{sector} ({i}, {j})");
                if sector == 0 {
                    assert!(symmetric(rows, u, field(&pairs[j / 2], j % 2, true)).is_zero());
                }
            }
        }
        for (column, entries) in strain.columns[sector].iter().enumerate() {
            let w = field(&strain.high[column / 2], column % 2, sine);
            for &(i, value) in entries {
                let u = field(&pairs[i / 2], i % 2, sine);
                let exact = symmetric(rows, u, w).half().unwrap();
                assert!(contains(value.multiply(scale).unwrap(), &exact));
            }
            // Rows absent from a column are exact zeros.
            for i in 0..cutoff.sector_dimension() {
                if entries.iter().all(|e| e.0 != i) {
                    let u = field(&pairs[i / 2], i % 2, sine);
                    assert!(symmetric(rows, u, w).is_zero());
                }
            }
        }
    }
}

/// The assembled diagonal encloses
/// `nu (pi/15)^2 |n|^2 g - alpha g + (pi/60) S_ii - (pi/15)^2 (d - alpha)^-1 sum_k F_ik^2/(16 g_k)`
/// at both pinned `pi`, with the rational parts recomputed exactly.
#[test]
fn diagonal_encloses_the_exact_value_at_both_pins() {
    let problem = problem();
    let cutoff = cutoff(12);
    let centre = EnergyCentre::datum(&problem).unwrap();
    let rows = centre.rows();
    let strain = strain(&cutoff, &centre).unwrap();
    let alpha = q(7, 20);
    let matrices = EnergyMatrices::assemble(&problem, &centre, &cutoff, &alpha, &q(5, 1)).unwrap();
    let gap = q(47, 10).subtract(&alpha).unwrap().reciprocal().unwrap();
    let pairs = cutoff.pairs();
    for (sector, sine) in [(ParitySector::Cosine, false), (ParitySector::Sine, true)] {
        for i in [0, 1, 2, 7, 60, 121] {
            let basis = &pairs[i / 2];
            let u = field(basis, i % 2, sine);
            let g = Q::integer(basis.gram()[i % 2]);
            let s = symmetric(rows, u, u)
                .half()
                .unwrap()
                .multiply(&q(15, 1))
                .unwrap();
            let mut f = Q::zero();
            for high in &strain.high {
                for a in 0..2 {
                    let e = symmetric(rows, u, field(high, a, sine)).half().unwrap();
                    let e = e.multiply(&q(15, 1)).unwrap();
                    let weight = Q::integer(high.gram()[a]).reciprocal().unwrap();
                    f = f
                        .add(&e.square().unwrap().multiply(&weight).unwrap())
                        .unwrap();
                }
            }
            let [lo, hi] = matrices.entry(sector, i, i).unwrap();
            let lo = lo.to_rational().unwrap();
            let hi = hi.to_rational().unwrap();
            for pi in [pinned_pi_lower(), pinned_pi_upper()] {
                let k = pi.multiply(&q(1, 15)).unwrap();
                let viscous = q(1, 20)
                    .multiply(&k.square().unwrap())
                    .unwrap()
                    .multiply(&Q::integer(basis.wave_norm().unwrap()))
                    .unwrap()
                    .multiply(&g)
                    .unwrap();
                let value = viscous
                    .subtract(&alpha.multiply(&g).unwrap())
                    .unwrap()
                    .add(&k.multiply(&s).unwrap())
                    .unwrap()
                    .subtract(
                        &k.square()
                            .unwrap()
                            .multiply(&gap)
                            .unwrap()
                            .multiply(&f)
                            .unwrap(),
                    )
                    .unwrap();
                assert!(
                    lo.compare(&value).unwrap() != Ordering::Greater,
                    "{sector:?} {i}"
                );
                assert!(
                    value.compare(&hi).unwrap() != Ordering::Greater,
                    "{sector:?} {i}"
                );
            }
        }
    }
}

#[test]
fn datum_norm_is_the_closed_form() {
    let problem = problem();
    let centre = EnergyCentre::datum(&problem).unwrap();
    // `H_0(U) = sum_j q_j |v_j|`, 3.62451347642...
    let h0 = centre.h0_upper();
    assert_eq!(
        h0.compare(&q(3_624_513_476, 1_000_000_000)).unwrap(),
        Ordering::Greater
    );
    assert_eq!(
        h0.compare(&q(3_624_513_477, 1_000_000_000)).unwrap(),
        Ordering::Less
    );
    assert_eq!(centre.rows().len(), 3);
    assert_eq!(centre.id(), EnergyCentre::datum(&problem).unwrap().id());
}

#[test]
fn translated_centre_stops_at_the_first_excess_row() {
    let problem = problem();
    let sine = problem.modes()[0].sine();
    let row = (sine.frequency().map(i64::from), sine.velocity());
    let at_limit = std::iter::repeat_n(row, ENERGY_CENTRE_ROWS);
    assert!(matches!(
        EnergyCentre::translated(&problem, at_limit.clone()),
        Err(CertificateRefusal::EnergyCentre {
            defect: EnergyCentreDefect::Duplicate,
            ..
        })
    ));

    let oversized = at_limit.chain([row]).chain(std::iter::once_with(|| {
        panic!("read past the first excess row")
    }));
    assert_eq!(
        EnergyCentre::translated(&problem, oversized),
        Err(CertificateRefusal::Capacity)
    );
}

#[test]
fn centre_rows_are_checked() {
    let problem = problem();
    let datum = EnergyCentre::datum(&problem).unwrap();
    let base = datum.rows().to_vec();
    let refused = |rows: Vec<CentreRow>| EnergyCentre::new(&problem, rows).unwrap_err();
    let defect = |row, defect| CertificateRefusal::EnergyCentre { row, defect };
    let mut rows = base.clone();
    rows[1].frequency = [0; 3];
    assert_eq!(refused(rows), defect(1, EnergyCentreDefect::Mean));
    let mut rows = base.clone();
    rows[2].frequency = [1, 0, 0];
    assert_eq!(refused(rows), defect(2, EnergyCentreDefect::Module));
    let mut rows = base.clone();
    rows[0].velocity[0] = ExactRational3::integer(1);
    assert_eq!(refused(rows), defect(0, EnergyCentreDefect::Divergence));
    let mut rows = base.clone();
    rows[1].phase = RationalTurn3::new(1, 9).unwrap();
    assert_eq!(refused(rows), defect(1, EnergyCentreDefect::Phase));
    // `2 k_1` with the doubled phase is a sine of the frame, then a repeat.
    let mut rows = base.clone();
    let mut double = rows[0];
    double.frequency = double.frequency.map(|c| 2 * c);
    double.phase = RationalTurn3::new(2, 7).unwrap();
    rows.push(double);
    assert!(EnergyCentre::new(&problem, rows.clone()).is_ok());
    let mut negated = rows[0];
    negated.frequency = negated.frequency.map(|c| -c);
    negated.velocity = negated
        .velocity
        .map(|v| ExactRational3::new(-v.numerator(), v.denominator()).unwrap());
    negated.phase = RationalTurn3::new(6, 7).unwrap();
    rows.push(negated);
    assert_eq!(refused(rows), defect(4, EnergyCentreDefect::Duplicate));
    let other = EnergyCentre::new(&problem, base[..2].to_vec()).unwrap();
    assert_ne!(other.id(), datum.id());
}

#[test]
fn dyadic_parts_round_trip() {
    for (m, e) in [
        (0_i64, 5),
        (1, 0),
        (-3, -7),
        (i64::MAX, 40),
        (i64::MIN + 1, -1000),
    ] {
        let d = Dyadic::from_parts(m, e).unwrap();
        let back = Dyadic::from_parts(0, 0).unwrap();
        assert!(back.is_zero());
        let exact = d.to_rational().unwrap();
        let mut expected = Q::new(i128::from(m), 1).unwrap();
        let two = q(2, 1);
        let half = q(1, 2);
        for _ in 0..e.unsigned_abs() {
            expected = expected.multiply(if e > 0 { &two } else { &half }).unwrap();
        }
        assert_eq!(exact, expected);
    }
}

/// Long periods make the box large at any cutoff; it is refused before the scan.
#[test]
fn long_periods_exceed_the_box_budget() {
    let base = problem();
    let long = |length: i128| ExactRational3::new(length, 1).unwrap();
    let stretched = TerminalProblem3::new(
        [long(200), long(300), long(500)],
        base.viscosity(),
        base.time(),
        *base.modes(),
        *base.axis_pressure(),
        base.gauge(),
        base.forcing(),
        base.field_class(),
    )
    .unwrap();
    assert_eq!(
        EnergyCutoff::new(&stretched, &q(12, 1)),
        Err(CertificateRefusal::Capacity)
    );
    assert!(EnergyCutoff::new(&stretched, &q(1, 10)).is_ok());
}

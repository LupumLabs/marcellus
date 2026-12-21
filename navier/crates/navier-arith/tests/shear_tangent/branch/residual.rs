//! Replay completed polynomials in their native solve clocks. Neither the
//! proposal's convolution nor its lists of active outputs enter the bound.

use super::{CELLS, DEG, Equation, FINE, Field, LEN, Poly, R, SCALE, Wave, root, sq, ticks};

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Error {
    Length,
    Support,
    Join { cell: usize, wave: Wave },
}

pub(super) fn validate(f: &Field, vector: bool) -> Result<(), Error> {
    if f.vector != vector || f.rows.len() != LEN {
        return Err(Error::Support);
    }
    let mut modes = f.modes.iter();
    let mut occupied = [false; LEN];
    for j in 0..=R {
        for l in -R..=R {
            let k = Wave(j, l);
            if k.positive() && k.rate() <= R * R && (l % 2 == 0) == vector {
                if modes.next() != Some(&k) {
                    return Err(Error::Support);
                }
                occupied[k.index()] = true;
            }
        }
    }
    if modes.next().is_some()
        || f.rows
            .iter()
            .zip(occupied)
            .any(|(p, live)| !live && *p != [0; DEG + 1])
    {
        return Err(Error::Support);
    }
    Ok(())
}

pub(super) fn check(eq: Equation<'_>, start: &Field, path: &[Field]) -> Result<Vec<i64>, Error> {
    let validate_path = |fields: &[Field], vector| {
        if fields.len() != CELLS as usize {
            return Err(Error::Length);
        }
        fields.iter().try_for_each(|f| validate(f, vector))
    };
    match eq {
        Equation::Velocity => (),
        Equation::Detector(v) | Equation::Total(v) => validate_path(v, true)?,
        Equation::Adjoint {
            velocity,
            total,
            detector,
        } => {
            validate_path(velocity, true)?;
            validate_path(total, false)?;
            validate_path(detector, false)?;
        }
    }
    validate(start, eq.vector())?;
    validate_path(path, eq.vector())?;
    let mut prev = start;
    let mut bounds = Vec::with_capacity(path.len());
    for (cell, field) in path.iter().enumerate() {
        for &wave in &field.modes {
            if field.rows[wave.index()][0] != prev.end(wave) {
                return Err(Error::Join { cell, wave });
            }
        }
        bounds.push(defect(eq, cell, field).norm());
        prev = field;
    }
    Ok(bounds)
}

// Expand p(1−t) by the binomial theorem independently of Horner reflection.
fn backward(p: &Poly) -> Poly {
    let mut result = [0; DEG + 1];
    for (n, &x) in p.iter().enumerate() {
        let mut signed = 1;
        for (j, c) in result.iter_mut().enumerate().take(n + 1) {
            *c += x * signed;
            signed = -signed * (n - j) as i64 / (j + 1) as i64;
        }
    }
    result
}

type Terms = Vec<(Wave, Poly)>;

fn terms(f: &Field, reverse: bool) -> Terms {
    let mut terms = Vec::new();
    for &k in &f.modes {
        let row = f.rows[k.index()];
        if row != [0; DEG + 1] {
            let p = if reverse { backward(&row) } else { row };
            terms.push((k, p));
            terms.push((k.neg(), if f.vector { p } else { p.map(|x| -x) }));
        }
    }
    terms
}

pub(super) type Product = [i128; 2 * DEG + 1];

// Every ordered pair lands in the doubled disk, even when the trial has
// no row there. Accumulate before dividing or taking absolute values.
fn accumulate(out: &mut [Product], a: &Terms, b: &Terms, weight: impl Fn(Wave, Wave, Wave) -> i64) {
    for &(k, ref x) in a {
        for &(l, ref y) in b {
            let m = Wave(k.0 + l.0, k.1 + l.1);
            if !m.positive() {
                continue;
            }
            let factor = i128::from((k.1 * l.0 - k.0 * l.1) * weight(k, l, m));
            if factor == 0 {
                continue;
            }
            let row = &mut out[m.index()];
            for (i, &u) in x.iter().enumerate() {
                if u != 0 {
                    let scaled = factor * i128::from(u);
                    for (j, &v) in y.iter().enumerate() {
                        row[i + j] += scaled * i128::from(v);
                    }
                }
            }
        }
    }
}

struct Defect {
    squares: Vec<i128>,
}

impl Defect {
    fn norm(&self) -> i64 {
        root(self.squares.iter().sum())
    }
}

// Fields are stored in their native clocks. An interaction is ordered,
// so a mixed product can combine factors from distinct variations.
pub(super) enum Interaction<'a> {
    Velocity(&'a Field, &'a Field),
    Detector(&'a Field, &'a Field),
    Total(&'a Field, &'a Field),
    Adjoint {
        velocity: &'a Field,
        adjoint: &'a Field,
        total: &'a Field,
        detector: &'a Field,
    },
}

impl Interaction<'_> {
    pub(super) fn add(self, out: &mut [Product]) {
        match self {
            Self::Velocity(b, t) => {
                accumulate(out, &terms(b, false), &terms(t, false), |_, l, _| l.rate())
            }
            Self::Detector(b, r) => {
                accumulate(out, &terms(b, true), &terms(r, false), |_, _, _| -1)
            }
            Self::Total(b, y) => accumulate(out, &terms(b, false), &terms(y, false), |_, _, _| 1),
            Self::Adjoint {
                velocity,
                adjoint,
                total,
                detector,
            } => {
                accumulate(
                    out,
                    &terms(velocity, true),
                    &terms(adjoint, false),
                    |k, _, m| k.rate() - m.rate(),
                );
                accumulate(
                    out,
                    &terms(total, true),
                    &terms(detector, false),
                    |_, _, _| -1,
                );
            }
        }
    }
}

pub(super) fn forcing(eq: Equation<'_>, cell: usize, f: &Field) -> Vec<Product> {
    let mut rhs = vec![[0; 2 * DEG + 1]; LEN];
    let rev = CELLS as usize - 1 - cell;
    let interaction = match eq {
        Equation::Velocity => Interaction::Velocity(f, f),
        Equation::Detector(b) => Interaction::Detector(&b[rev], f),
        Equation::Total(b) => {
            rhs[Wave(0, 1).index()][0] -= 6 * sq(SCALE);
            Interaction::Total(&b[cell], f)
        }
        Equation::Adjoint {
            velocity,
            total,
            detector,
        } => Interaction::Adjoint {
            velocity: &velocity[rev],
            adjoint: f,
            total: &total[rev],
            detector: &detector[cell],
        },
    };
    interaction.add(&mut rhs);
    rhs
}

fn defect(eq: Equation<'_>, cell: usize, f: &Field) -> Defect {
    measure(f, &forcing(eq, cell, f))
}

pub(super) fn bound(f: &Field, rhs: &[Product]) -> i64 {
    measure(f, rhs).norm()
}

fn measure(f: &Field, rhs: &[Product]) -> Defect {
    assert_eq!(rhs.len(), LEN);
    let mut squares = vec![0; LEN];
    let [t0, t1] = FINE.time.map(i128::from);
    let den = i128::from(CELLS * SCALE);
    for j in 0..=2 * R {
        for l in -2 * R..=2 * R {
            let m = Wave(j, l);
            if !m.positive() || m.rate() > (2 * R).pow(2) {
                continue;
            }
            let i = m.index();
            let mass = i128::from(if f.vector { m.rate() } else { 1 });
            let divisor = mass * i128::from(SCALE);
            let coefficient = |d| i128::from(f.rows[i].get(d).copied().unwrap_or(0));
            let mut error = 0;
            for (d, &forcing) in rhs[i].iter().enumerate() {
                let num = forcing - divisor * i128::from(m.rate()) * coefficient(d);
                let derivative = (d + 1) as i128 * coefficient(d + 1);
                // A zero right hand side still has a derivative to test.
                let lo = num.div_euclid(divisor);
                let hi = -(-num).div_euclid(divisor);
                let lower = (lo * t0).min(lo * t1).div_euclid(den);
                let upper = -(-hi * t0).min(-hi * t1).div_euclid(den);
                error += (derivative - lower).max(upper - derivative);
            }
            squares[i] = mass * sq(ticks(error));
        }
    }
    Defect { squares }
}

fn two_pair_trial() -> Field {
    let mut initial = Field::new(true);
    initial.rows[Wave(13, 0).index()][0] = SCALE / 100;
    initial.rows[Wave(0, 12).index()][0] = SCALE / 100;
    super::propose(Equation::Velocity, &initial, 0)
}

pub(super) fn compare_export<'a>(lines: &mut impl Iterator<Item = &'a str>) {
    let [lo, hi] = FINE.time;
    assert_eq!(
        lines.next(),
        Some(format!("cell {SCALE} {lo} {hi}").as_str())
    );
    let trial = two_pair_trial();
    let full = defect(Equation::Velocity, 0, &trial);
    for k in [Wave(13, 0), Wave(0, 12), Wave(13, 12), Wave(13, -12)] {
        let row = &trial.rows[k.index()];
        let coefficients = if k.rate() > R * R {
            assert_eq!(*row, [0; DEG + 1]);
            &[][..]
        } else {
            &row[..]
        };
        let expected = format!(
            "{} {} {} {coefficients:?}",
            k.0,
            k.1,
            full.squares[k.index()]
        );
        assert_eq!(lines.next(), Some(expected.as_str()), "cell {k:?}");
    }
    // Opposite signs give identical squared charges.
    let rhs = forcing(Equation::Velocity, 0, &trial);
    for k in [Wave(13, 12), Wave(13, -12)] {
        let expected = format!("forcing {} {} {:?}", k.0, k.1, rhs[k.index()]);
        assert_eq!(lines.next(), Some(expected.as_str()), "forcing {k:?}");
    }
}

#[test]
fn cell_defect_pays_for_both_exterior_pairs() {
    let trial = two_pair_trial();
    let mut full = defect(Equation::Velocity, 0, &trial);
    let bound = full.norm();
    assert_eq!(bound, 91_372_914_286);
    let curl = i128::from(FINE.time[0]) * 3900;
    let scale = 313 * sq(CELLS * 10_000);
    assert!(scale * sq(bound) >= 2 * curl.pow(2));
    // Isolate each pair in squared energy despite upward norm rounding.
    for omitted in [Wave(13, 12), Wave(13, -12)] {
        let cost = std::mem::take(&mut full.squares[omitted.index()]);
        assert!(scale * (sq(bound - 1) - sq(full.norm())) >= curl.pow(2));
        full.squares[omitted.index()] = cost;
    }
    for m in super::disk(2 * R, true) {
        if m.rate() > R * R {
            full.squares[m.index()] = 0;
        }
    }
    assert!(scale * sq(full.norm()) < 2 * curl.pow(2));
}

#[test]
fn highest_power_alone_feeds_both_exterior_pairs() {
    let mut trial = Field::new(true);
    trial.rows[Wave(13, 0).index()][DEG] = SCALE / 100;
    trial.rows[Wave(0, 12).index()][DEG] = SCALE / 100;
    let full = defect(Equation::Velocity, 0, &trial);
    for m in [Wave(13, 12), Wave(13, -12)] {
        let curl = i128::from(FINE.time[0]) * 3900;
        assert!(full.squares[m.index()] * 313 * sq(CELLS * 10_000) >= curl.pow(2));
    }
}

#[test]
fn derivative_is_charged_even_when_forcing_vanishes() {
    let mut trial = Field::new(true);
    trial.rows[Wave(1, 0).index()][1] = SCALE;
    assert!(defect(Equation::Velocity, 0, &trial).norm() >= SCALE);
}

#[test]
fn wrong_detector_clock_exceeds_the_correct_defect() {
    let mut velocity = vec![Field::new(true); CELLS as usize];
    velocity.last_mut().unwrap().rows[Wave(1, 0).index()][1] = SCALE;
    let mut g = Field::new(false);
    g.rows[Wave(1, 1).index()][0] = -SCALE;
    let eq = Equation::Detector(&velocity);
    let good = super::propose(eq, &g, 0);
    let wrong = super::propose(eq, &g, 1);
    assert!(defect(eq, 0, &good).norm() < 100_000);
    assert!(defect(eq, 0, &wrong).norm() > SCALE / 1000);
}

#[test]
fn malformed_paths_fail_before_replay() {
    let start = Field::new(true);
    let eq = Equation::Velocity;
    let mut path = vec![start.clone(); CELLS as usize];
    assert_eq!(check(eq, &start, &path[1..]), Err(Error::Length));
    let wave = Wave(1, 0);
    path[0].rows[wave.index()][0] = 1;
    assert_eq!(check(eq, &start, &path), Err(Error::Join { cell: 0, wave }));
    path[0].rows[wave.index()][0] = 0;
    path[2].rows[wave.index()][DEG] = 1;
    assert_eq!(check(eq, &start, &path), Err(Error::Join { cell: 3, wave }));
    path[0].rows[Wave(29, 0).index()][0] = 1;
    assert_eq!(check(eq, &start, &path), Err(Error::Support));
}

//! A short-time stress test at the challenger. All vertical parities
//! occur. The ordinary branch layout stores only one of the two.
use super::{HomStatus, Margin, REFINED, SCALE, Wave, root, sq, ticks};
use std::collections::BTreeMap;

const DEG: usize = 12;
type Poly = [i64; DEG + 1];
const RADIUS: i64 = 28;
const CLOCK: i128 = 256;
const UNIT: i128 = SCALE as i128;
type Field = BTreeMap<Wave, Poly>;
type Force = BTreeMap<Wave, [i128; 2 * DEG + 1]>;

fn data() -> (Field, Field) {
    let mut center = Field::new();
    let mut ellipse = Field::new();
    let mut mass = 0;
    for j in 1..=18 {
        for l in -9..=9 {
            if j * j + 4 * l * l <= 324 {
                let k = Wave(j, l);
                mass += k.rate();
                ellipse.insert(k, [0; DEG + 1]);
            }
        }
    }
    assert_eq!((ellipse.len(), mass), (242, 25029));
    let amplitude = ticks((sq(SCALE) / i128::from(mass)).isqrt());
    assert!(sq(amplitude) * i128::from(mass) <= sq(SCALE));
    assert!(sq(SCALE) < sq(amplitude + 1) * i128::from(mass));
    for row in ellipse.values_mut() {
        row[0] = amplitude;
    }
    let mut rounding = 0;
    for (k, x) in REFINED {
        let power = sq(x * (SCALE / 100_000_000));
        let a = ticks((power / i128::from(k.rate())).isqrt());
        assert!(sq(a) * i128::from(k.rate()) <= power && power < sq(a + 1) * i128::from(k.rate()));
        assert!(k.positive() && k.rate() <= RADIUS * RADIUS);
        let mut row = [0; DEG + 1];
        row[0] = x.signum() * a;
        assert!(center.insert(k, row).is_none());
        rounding += k.rate();
    }
    assert!(rounding <= 25029);
    (center, ellipse)
}

fn signed(f: &Field) -> impl Iterator<Item = (Wave, &Poly)> {
    f.iter().flat_map(|(&k, p)| [(k, p), (k.neg(), p)])
}

// Propose the next two Taylor coefficients together via vorticity.
fn propose(mut base: Field, mut tangent: Field) -> (Field, Field) {
    for d in 0..DEG {
        let mut rhs = BTreeMap::<Wave, [i128; 2]>::new();
        for (k, x) in signed(&base) {
            for (l, v, i) in signed(&base)
                .map(|(m, r)| (m, r, 0))
                .chain(signed(&tangent).map(|(m, r)| (m, r, 1)))
            {
                let q = Wave(k.0 + l.0, k.1 + l.1);
                if !q.positive() || q.rate() > RADIUS * RADIUS {
                    continue;
                }
                let weight = l.rate() - if i == 1 { k.rate() } else { 0 };
                let factor = (k.1 * l.0 - k.0 * l.1) * weight;
                if factor == 0 {
                    continue;
                }
                let conv: i128 = (0..=d)
                    .map(|j| i128::from(x[j]) * i128::from(v[d - j]))
                    .sum();
                if conv != 0 {
                    rhs.entry(q).or_default()[i] += i128::from(factor) * conv;
                }
            }
        }
        for (i, field) in [&mut base, &mut tangent].into_iter().enumerate() {
            for (&q, force) in &rhs {
                if force[i] != 0 {
                    field.entry(q).or_default();
                }
            }
            for (&q, p) in field {
                let m = i128::from(q.rate());
                let num = rhs.get(&q).map_or(0, |f| f[i]) - m * m * UNIT * i128::from(p[d]);
                p[d + 1] = ticks(num / (m * UNIT * CLOCK * (d + 1) as i128));
            }
        }
    }
    (base, tangent)
}

// Independently project the momentum convolution. The derivative
// acts on the output. Keep both orders, including exterior products.
fn transport(out: &mut Force, a: &Field, b: &Field) {
    for (k, x) in signed(a) {
        for (l, y) in signed(b) {
            let q = Wave(k.0 + l.0, k.1 + l.1);
            if !q.positive() {
                continue;
            }
            let factor = i128::from((k.1 * q.0 - k.0 * q.1) * (l.0 * q.0 + l.1 * q.1));
            if factor == 0 {
                continue;
            }
            let row = out.entry(q).or_default();
            for (i, &u) in x.iter().enumerate() {
                if u != 0 {
                    let t = factor * i128::from(u);
                    for (j, &v) in y.iter().enumerate() {
                        row[i + j] += t * i128::from(v);
                    }
                }
            }
        }
    }
}

// Upper bound for cell length times the supremum of the residual.
fn residual(f: &Field, mut force: Force) -> i64 {
    for (&q, p) in f {
        let m = i128::from(q.rate());
        let row = force.entry(q).or_default();
        for (d, &v) in p.iter().enumerate() {
            row[d] -= m * m * UNIT * i128::from(v);
            if d > 0 {
                row[d - 1] -= m * UNIT * CLOCK * d as i128 * i128::from(v);
            }
        }
    }
    root(
        force
            .iter()
            .map(|(q, p)| {
                let m = i128::from(q.rate());
                let den = m * UNIT * CLOCK;
                let n = p.iter().map(|v| v.abs()).sum::<i128>();
                m * sq(ticks((n + den - 1) / den))
            })
            .sum(),
    )
}

// Each term of the mean curl has a one-tick outward interval.
// Projecting to fewer outputs here only weakens the lower bound.
fn mean_square(force: &Force, radius: i64) -> i128 {
    force
        .iter()
        .filter(|(q, _)| q.rate() <= radius * radius)
        .map(|(q, p)| {
            let mut lo = 0;
            let mut hi = 0;
            for (i, n) in p.iter().enumerate() {
                let den = UNIT * (i + 1) as i128;
                lo += n.div_euclid(den);
                hi -= (-n).div_euclid(den);
            }
            sq(ticks(lo.max(-hi).max(0))) / i128::from(q.rate())
        })
        .sum()
}

fn magnitude(p: &Poly) -> i64 {
    p.iter().map(|v| v.abs()).sum()
}

fn comparisons() -> [Margin; 6] {
    let (b, x) = data();
    let (b, x) = propose(b, x);
    let mut f = Force::new();
    transport(&mut f, &b, &b);
    let rb = residual(&b, f);
    let mut fx = Force::new();
    transport(&mut fx, &b, &x);
    transport(&mut fx, &x, &b);
    let rx = residual(&x, fx);
    let mut xx = Force::new();
    transport(&mut xx, &x, &x);
    let sigma: i64 = b.iter().map(|(q, p)| q.rate() * magnitude(p)).sum();
    let z = root(
        x.iter()
            .map(|(q, p)| i128::from(q.rate()) * sq(magnitude(p)))
            .sum(),
    );
    let sup: i64 = x
        .iter()
        .map(|(q, p)| 2 * root(i128::from(q.rate()) * sq(magnitude(p))))
        .sum();
    let cap = |x: i64, units, scale| Margin {
        num: x.try_into().unwrap(),
        den: SCALE as u128,
        units,
        scale,
    };
    [
        cap(rb, 2, 100_000_000_000),
        cap(rx, 18, 100_000_000),
        cap(sigma, 6, 1),
        cap(z, 21, 10),
        cap(sup, 52, 1),
        Margin {
            num: 2488,
            den: 10,
            units: mean_square(&xx, 32).try_into().unwrap(),
            scale: sq(SCALE) as u128,
        },
    ]
}

pub(in super::super) fn compare_export<'a>(lines: &mut impl Iterator<Item = &'a str>) {
    for Margin {
        num,
        den,
        units,
        scale,
    } in comparisons()
    {
        let row = format!("ellipse {num} {den} {units} {scale}");
        assert_eq!(lines.next(), Some(row.as_str()));
    }
}

#[test]
fn challenger_short_time_force() {
    for row in comparisons() {
        assert_eq!(row.check(), HomStatus::Ok);
    }
}

#[test]
fn unequal_carriers_feed_the_difference_mode() {
    let mut f = Field::new();
    for j in [18, 19] {
        f.entry(Wave(j, 1)).or_default()[0] = SCALE;
    }
    let mut out = Force::new();
    transport(&mut out, &f, &f);
    // Negative convection. The sum mode is outside the proposal disk.
    assert_eq!(out[&Wave(1, 0)][0], -37 * sq(SCALE));
    assert_eq!(out[&Wave(37, 2)][0], 37 * sq(SCALE));
    assert_eq!(mean_square(&out, 1), 37 * 37 * sq(SCALE));
}

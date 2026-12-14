//! Emit exact polynomial witnesses. Lean checks the equations independently.

use super::{
    Flow, Path, Q, Vector, Wave, convolve, dot, frozen, linear, propagate, ratio, sensor_adjoint,
};
use navier_arith::hom_poly::jet::plane_symbol;
use std::{collections::BTreeMap, fmt::Write};

// exp(-seed T - rate t) t^degree T^terminal_degree. Backward paths can have negative rates.
type Poly = BTreeMap<(i32, i32, i32, i32), Q>;
type Rows = BTreeMap<Wave, [Poly; 3]>;

fn unpack(path: &Path, sign: i32) -> Rows {
    let mut rows = Rows::new();
    for (m, c) in path {
        let row = rows.entry(m.wave).or_default();
        for (p, d) in row.iter_mut().zip(m.direction) {
            *p.entry((m.seed, m.rate, m.power, 0)).or_default() += c * ratio(sign * d, 1);
        }
    }
    rows
}

fn project(rows: &mut Rows, k: Wave, src: [i32; 3], seed: i32, rate: i32, weight: &Q) {
    let sym = plane_symbol(k.0.try_into().unwrap(), k.1.try_into().unwrap());
    if sym.rate == 0 {
        return;
    }
    let mu = i32::try_from(sym.rate).unwrap();
    let [x, y, z] = src.map(i64::from);
    let projected = [
        x * sym.rate,
        sym.yy * y + sym.yz * z,
        sym.yz * y + sym.zz * z,
    ];
    for (q, value) in rows.entry(k).or_default().iter_mut().zip(projected) {
        *q.entry((seed, rate, 0, 0)).or_default() += weight * ratio(value.try_into().unwrap(), mu);
    }
}

fn convection(f: &Path) -> Rows {
    let mut force = Rows::new();
    for (a, ca) in f {
        for (b, cb) in f {
            let src = b.direction.map(|x| -x * dot(a.direction, b.wave.vector()));
            project(
                &mut force,
                a.wave.plus(b.wave),
                src,
                a.seed + b.seed,
                a.rate + b.rate,
                &(ca * cb),
            );
        }
    }
    force
}

// With f real the adjoint forcing and response both have phase i.
// The longitudinal difference between -l and m disappears under projection.
fn adjoint(f: &Path, p: &Rows) -> (Rows, Rows) {
    let mut force = Rows::new();
    let mut response = Rows::new();
    for (a, ca) in f {
        assert_eq!(a.power, 0);
        for (&m, row) in p {
            let k = a.wave.plus(m);
            for (axis, poly) in row.iter().enumerate() {
                let mut src = a.wave.vector().map(|x| -x * a.direction[axis]);
                src[axis] += dot(m.vector(), a.direction);
                for (&(s, r, degree, terminal), c) in poly {
                    assert_eq!((degree, terminal), (0, 0));
                    let seed = a.seed + s;
                    let rate = a.rate + r;
                    let weight = ca * c;
                    project(&mut force, k, src, seed, rate, &weight);
                    // Integrate from t to T. A resonance contributes (T-t).
                    for term in propagate(Flow::Adjoint, k, src) {
                        let out = response.entry(term.wave).or_default();
                        convolve(-rate, term.rate, 0, |rho, degree, factor| {
                            for (q, value) in out.iter_mut().zip(term.direction) {
                                let w = &weight * &term.scale * &factor * ratio(value, 1);
                                let base = seed + rate + rho;
                                if degree == 0 {
                                    *q.entry((base, -rho, 0, 0)).or_default() += w;
                                } else {
                                    assert_eq!(degree, 1);
                                    *q.entry((base, -rho, 0, 1)).or_default() += &w;
                                    *q.entry((base, -rho, 1, 0)).or_default() -= w;
                                }
                            }
                        });
                    }
                }
            }
        }
    }
    (force, response)
}

fn primitive(g: &Rows, force: &Rows) -> Poly {
    let mut out = Poly::new();
    for (k, row) in g {
        let Some(rhs) = force.get(k) else { continue };
        for (p, q) in row.iter().zip(rhs) {
            for (&(s, r, i, a_deg), a) in p {
                for (&(u, v, j, b_deg), b) in q {
                    convolve(r + v, 0, i + j, |decay, power, c| {
                        *out.entry((s + u, decay, power, a_deg + b_deg)).or_default() += a * b * c;
                    });
                }
            }
        }
    }
    out
}

fn terms(p: &Poly) -> String {
    let mut out = String::from("[");
    for (&(s, r, i, j), c) in p {
        if c != &Q::default() {
            if out.len() > 1 {
                out.push_str(",\n      ");
            }
            write!(out, "⟨{s}, {r}, {i}, {}, {}, {j}⟩", c.numer(), c.denom()).unwrap();
        }
    }
    out.push(']');
    out
}

fn table(out: &mut String, name: &str, rows: &Rows) {
    write!(out, "\ndef {name} : Table :=\n  [").unwrap();
    let mut first = true;
    for (Wave(y, z), row) in rows {
        let [x, yc, zc] = row.each_ref().map(terms);
        if x == "[]" && yc == "[]" && zc == "[]" {
            continue;
        }
        if !first {
            out.push_str(",\n   ");
        }
        first = false;
        write!(out, "(({y}, {z}), ⟨{x},\n      {yc},\n      {zc}⟩)").unwrap();
    }
    out.push_str("]\n");
}

fn certificate() -> String {
    let sensor = sensor_adjoint();
    let mut p = Rows::new();
    for term in &sensor {
        for (q, value) in p
            .entry(term.wave)
            .or_default()
            .iter_mut()
            .zip(term.direction)
        {
            *q.entry((term.rate, -term.rate, 0, 0)).or_default() += &term.scale * ratio(value, 1);
        }
    }
    let f = linear(&sensor);
    // frozen::quadratic factors out -i, the checker uses i.
    let g = unpack(&frozen::quadratic(&f), -1);
    let (force, v) = adjoint(&f, &p);
    let mut out = String::from(
        "import Navier.Analysis.ShearJetCheck\n\n\
        /-! witnesses generated by the shear_tangent jet replay. -/\n\n\
        namespace Navier.Shear.Nonlinear.Fourier.Jet.Data\n",
    );
    table(&mut out, "sensor", &p);
    table(&mut out, "primal", &unpack(&f, 1));
    table(&mut out, "convection", &convection(&f));
    table(&mut out, "quadratic", &g);
    table(&mut out, "gradient", &force);
    table(&mut out, "adjoint", &v);
    writeln!(
        out,
        "\ndef integral : Poly :=\n  {}\n",
        terms(&primitive(&g, &force))
    )
    .unwrap();
    out.push_str("end Navier.Shear.Nonlinear.Fourier.Jet.Data\n");
    out
}

#[test]
#[ignore = "requires the repository Lean witness outside the packaged crate"]
fn reproduce_jet() {
    let generated = certificate();
    let path = "../../proofs/Navier/Analysis/ShearJetData.lean";
    assert_eq!(generated, std::fs::read_to_string(path).unwrap());
}

#[test]
fn plane_symbols_cover_the_mean_and_signed_extremes() {
    for (y, z) in [(0, 0), (1, -2), (i16::MIN, i16::MIN), (i16::MAX, i16::MIN)] {
        let p = plane_symbol(y, z);
        let (y, z) = (i64::from(y), i64::from(z));
        assert_eq!(p.rate, y * y + z * z);
        assert_eq!(p.yy * y + p.yz * z, 0);
        assert_eq!(p.yz * y + p.zz * z, 0);
        assert_eq!(p.yy + p.zz, p.rate);
    }
}

// Factor out the common phase, including -i from convection. Only the
// receiving wave must lie on the streamwise-independent plane.
fn plane_pair(k: Vector, a: Vector, m: Vector, b: Vector) -> (Wave, Vector, [Q; 3]) {
    assert_eq!([dot(k, a), dot(m, b)], [0; 2]);
    assert_eq!(k[0] + m[0], 0);
    let raw = std::array::from_fn(|i| dot(a, m) * b[i] + dot(b, k) * a[i]);
    let mut rows = Rows::new();
    let receiver = Wave(k[1] + m[1], k[2] + m[2]);
    project(&mut rows, receiver, raw, 0, 0, &ratio(1, 1));
    let projected = rows[&receiver].each_ref().map(|p| p[&(0, 0, 0, 0)].clone());
    (receiver, raw, projected)
}

#[test]
fn pressure_cancels_one_triad_and_preserves_the_other_detector_reading() {
    let k = [1, 1, 0];
    let m = [-1, 0, 1];
    assert_eq!(
        plane_pair(k, [-1, 1, 2], m, [1, 2, 1]),
        (Wave(1, 1), [0, 9, 9], [0; 3].map(|x| ratio(x, 1)))
    );
    assert_eq!(
        plane_pair(k, [0, 0, 1], m, [1, 0, 1]),
        (Wave(1, 1), [1, 0, 2], [1, -1, 1].map(|x| ratio(x, 1)))
    );
}

#[test]
fn a_generated_exterior_streak_feeds_back_into_the_detector() {
    // (0,1,0) + (0,1,1) escapes the unit rectangle. Its interaction
    // with the reflected roll feeds (0,1,1) with unit magnitude.
    let roll = [0, 0, 1];
    let streak = [1, 0, 0];
    let (outside, _, generated) = plane_pair([0, 1, 0], roll, [0, 1, 1], streak);
    assert_eq!(outside, Wave(2, 1));
    assert_eq!(generated, streak.map(|x| ratio(x, 1)));
    let (receiver, _, feedback) = plane_pair([0, -1, 0], roll, outside.vector(), streak);
    assert_eq!(receiver, Wave(1, 1));
    assert_eq!(feedback, generated);
}

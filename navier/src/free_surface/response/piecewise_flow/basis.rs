use super::*;

// Integral from zero of P_j(2s-1), j=1..5, in low-to-high powers.
// These integer polynomials vanish at both endpoints.
const BUBBLES: [[f64; T9_DEGREE + 1]; T9_BUBBLES] = [
    [0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 1.0, -3.0, 2.0, 0.0, 0.0, 0.0],
    [0.0, -1.0, 6.0, -10.0, 5.0, 0.0, 0.0],
    [0.0, 1.0, -10.0, 30.0, -35.0, 14.0, 0.0],
    [0.0, -1.0, 15.0, -70.0, 140.0, -126.0, 42.0],
];

pub(super) fn width(e: usize) -> f64 {
    (DepthDescriptorV1::NODES_Q32[e + 1] - DepthDescriptorV1::NODES_Q32[e]) as f64 / 4_294_967_296.0
}

pub(super) fn local(index: usize, element: usize) -> [f64; T9_DEGREE + 1] {
    let mut c = [0.0; T9_DEGREE + 1];
    if index < T9_ELEMENTS {
        let node = index + 1;
        if element + 1 == node {
            c[1] = 1.0;
        } else if element == node {
            c[0] = 1.0;
            c[1] = -1.0;
        }
    } else {
        let bubble = index - T9_ELEMENTS;
        if bubble / T9_BUBBLES == element {
            c = BUBBLES[bubble % T9_BUBBLES];
        }
    }
    c
}

pub(super) fn evaluate(c: &[f64], s: f64) -> f64 {
    c.iter().rev().fold(0.0, |a, &v| a * s + v)
}

pub(super) fn derivative(c: &[f64], s: f64, width: f64) -> f64 {
    c.iter()
        .enumerate()
        .skip(1)
        .rev()
        .fold(0.0, |a, (i, &v)| a * s + i as f64 * v)
        / width
}

fn primitive(c: &[f64; T9_DEGREE + 1], prefix: f64, width: f64) -> [f64; T9_DEGREE + 2] {
    let mut result = [0.0; T9_DEGREE + 2];
    result[0] = prefix;
    for (i, &v) in c.iter().enumerate() {
        result[i + 1] = width * v / (i + 1) as f64;
    }
    result
}

#[derive(Debug)]
pub(super) struct Point {
    pub element: usize,
    pub s: f64,
    pub weight: f64,
    pub v: [f64; T9_DOF],
    pub w: [f64; T9_DOF],
    pub dv: [f64; T9_DOF],
}

#[derive(Debug)]
pub(super) struct Geometry {
    pub points: Vec<Point>,
    pub top_w: [f64; T9_DOF],
    pub top_v: [f64; T9_DOF],
}

impl Geometry {
    pub fn new(budget: &mut Budget) -> Result<Self, PiecewiseFlowError> {
        let mut points = Vec::with_capacity(T9_ELEMENTS * 16);
        let mut prefix = [0.0; T9_DOF];
        for e in 0..T9_ELEMENTS {
            charge(budget, 0)?;
            let local: Vec<_> = (0..T9_DOF).map(|i| local(i, e)).collect();
            let w: Vec<_> = local
                .iter()
                .zip(&prefix)
                .map(|(c, &p)| primitive(c, p, width(e)))
                .collect();
            for &(x, weight) in &super::super::basis::GAUSS {
                for sign in [-1.0, 1.0] {
                    let s = 0.5 * (1.0 + sign * x);
                    points.push(Point {
                        element: e,
                        s,
                        weight: 0.5 * width(e) * weight,
                        v: std::array::from_fn(|i| evaluate(&local[i], s)),
                        w: std::array::from_fn(|i| evaluate(&w[i], s)),
                        dv: std::array::from_fn(|i| derivative(&local[i], s, width(e))),
                    });
                }
            }
            for (p, c) in prefix.iter_mut().zip(&w) {
                *p = evaluate(c, 1.0);
            }
        }
        let top_v = std::array::from_fn(|i| if i + 1 == T9_ELEMENTS { 1.0 } else { 0.0 });
        Ok(Self {
            points,
            top_w: prefix,
            top_v,
        })
    }
}

/// Small per-phase polynomial materialization for independent field quadrature.
/// Its constants are recomputed from the actual coefficient vector.
pub(super) struct Field {
    pub v: [[f64; T9_DEGREE + 1]; T9_ELEMENTS],
    pub w: [[f64; T9_DEGREE + 2]; T9_ELEMENTS],
    pub b: [[f64; T9_DEGREE + 1]; T9_ELEMENTS],
}

impl Field {
    pub fn new(value: &PiecewiseModeCoefficients, phase: usize) -> Self {
        let mut result = Self {
            v: [[0.0; T9_DEGREE + 1]; T9_ELEMENTS],
            w: [[0.0; T9_DEGREE + 2]; T9_ELEMENTS],
            b: [[0.0; T9_DEGREE + 1]; T9_ELEMENTS],
        };
        let mut prefix = 0.0;
        for e in 0..T9_ELEMENTS {
            result.v[e][0] = if e == 0 {
                0.0
            } else {
                value.poloidal[e - 1][phase]
            };
            result.v[e][1] = value.poloidal[e][phase] - result.v[e][0];
            result.b[e][0] = if e == 0 {
                0.0
            } else {
                value.transverse[e - 1][phase]
            };
            result.b[e][1] = value.transverse[e][phase] - result.b[e][0];
            for (j, bubble) in BUBBLES.iter().enumerate() {
                let i = T9_ELEMENTS + e * T9_BUBBLES + j;
                for (k, &c) in bubble.iter().enumerate().skip(1) {
                    result.v[e][k] += value.poloidal[i][phase] * c;
                    result.b[e][k] += value.transverse[i][phase] * c;
                }
            }
            result.w[e] = primitive(&result.v[e], prefix, width(e));
            prefix = evaluate(&result.w[e], 1.0);
        }
        result
    }

    pub fn at(&self, e: usize, s: f64) -> [f64; 5] {
        [
            evaluate(&self.w[e], s),
            evaluate(&self.v[e], s),
            derivative(&self.v[e], s, width(e)),
            evaluate(&self.b[e], s),
            derivative(&self.b[e], s, width(e)),
        ]
    }
}

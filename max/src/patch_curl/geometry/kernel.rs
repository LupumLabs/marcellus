#![allow(clippy::question_mark)] // Keep the scalar kernels explicit for extraction.

use crate::ellipsoid_curl::Rational;
use crate::tetrahedral::{TickTetrahedron, oriented_six_volume};

pub(super) type Vector = [Rational; 3];

#[derive(Clone, Copy)]
pub(super) struct EdgeSamples {
    vertices: [Vector; 4],
    sum: Vector,
}

pub(super) fn gradients(vertices: TickTetrahedron, signed_volume6: i64) -> [Vector; 4] {
    let [a, b, c, d] = vertices;
    let u = difference(b, a);
    let v = difference(c, a);
    let w = difference(d, a);
    let g1 = cross(v, w);
    let g2 = cross(w, u);
    let g3 = cross(u, v);
    // Each cofactor is a difference of two products of i16 differences.
    // Their componentwise sum also fits i64.
    let g0 = [
        -g1[0] - g2[0] - g3[0],
        -g1[1] - g2[1] - g3[1],
        -g1[2] - g2[2] - g3[2],
    ];
    [
        gradient_ratios(g0, signed_volume6),
        gradient_ratios(g1, signed_volume6),
        gradient_ratios(g2, signed_volume6),
        gradient_ratios(g3, signed_volume6),
    ]
}

pub(super) fn replacement_volume6(
    mut vertices: TickTetrahedron,
    opposite: usize,
    point: [i16; 3],
) -> i64 {
    vertices[opposite] = point;
    oriented_six_volume(vertices)
}

pub(super) fn barycentric(
    vertices: TickTetrahedron,
    signed_volume6: i64,
    [p0, p1, p2, p3]: TickTetrahedron,
) -> [[Rational; 4]; 4] {
    [
        point_weights(vertices, signed_volume6, p0),
        point_weights(vertices, signed_volume6, p1),
        point_weights(vertices, signed_volume6, p2),
        point_weights(vertices, signed_volume6, p3),
    ]
}

// An explicit Option match keeps the extracted kernels independent of compiler intrinsics.
macro_rules! checked {
    ($value:expr) => {
        match $value {
            Some(value) => value,
            None => return None,
        }
    };
}

pub(super) fn edge_samples(
    [tail, head]: [usize; 2],
    gradients: &[Vector; 4],
    barycentric: &[[Rational; 4]; 4],
) -> Option<EdgeSamples> {
    let a = gradients[tail];
    let b = gradients[head];
    let [l0, l1, l2, l3] = barycentric;
    let (v0, sum) = checked!(sample_vertex(l0[tail], l0[head], a, b, [Rational::ZERO; 3]));
    let (v1, sum) = checked!(sample_vertex(l1[tail], l1[head], a, b, sum));
    let (v2, sum) = checked!(sample_vertex(l2[tail], l2[head], a, b, sum));
    let (v3, sum) = checked!(sample_vertex(l3[tail], l3[head], a, b, sum));
    Some(EdgeSamples {
        vertices: [v0, v1, v2, v3],
        sum,
    })
}

fn sample_vertex(
    la: Rational,
    lb: Rational,
    a: Vector,
    b: Vector,
    total: Vector,
) -> Option<(Vector, Vector)> {
    let x = checked!(whitney_component(la, lb, a[0], b[0]));
    let sx = checked!(total[0].add(x));
    let y = checked!(whitney_component(la, lb, a[1], b[1]));
    let sy = checked!(total[1].add(y));
    let z = checked!(whitney_component(la, lb, a[2], b[2]));
    let sz = checked!(total[2].add(z));
    Some(([x, y, z], [sx, sy, sz]))
}

fn whitney_component(
    lambda_tail: Rational,
    lambda_head: Rational,
    gradient_tail: Rational,
    gradient_head: Rational,
) -> Option<Rational> {
    let Some(forward) = lambda_tail.mul(gradient_head) else {
        return None;
    };
    let Some(backward) = lambda_head.mul(gradient_tail) else {
        return None;
    };
    forward.sub(backward)
}

pub(super) fn edge_curl([tail, head]: [usize; 2], gradients: &[Vector; 4]) -> Option<Vector> {
    let [ax, ay, az] = gradients[tail];
    let [bx, by, bz] = gradients[head];
    Some([
        checked!(curl_component(ay, bz, az, by)),
        checked!(curl_component(az, bx, ax, bz)),
        checked!(curl_component(ax, by, ay, bx)),
    ])
}

fn curl_component(a: Rational, b: Rational, c: Rational, d: Rational) -> Option<Rational> {
    let Some(positive) = a.mul(b) else {
        return None;
    };
    let Some(negative) = c.mul(d) else {
        return None;
    };
    let Some(difference) = positive.sub(negative) else {
        return None;
    };
    difference.mul(Rational::from_word(2, 1))
}

pub(super) fn integrated_dot(
    left: &EdgeSamples,
    right: &EdgeSamples,
    measure: Rational,
) -> Option<Rational> {
    // Each off-diagonal product of the piece's barycentric coordinates has
    // integral |det| / 120. The matching vertex products contribute twice.
    let [a, b, c, d] = left.vertices;
    let [e, f, g, h] = right.vertices;
    let total = checked!(dot(left.sum, right.sum));
    let total = checked!(total.add(checked!(dot(a, e))));
    let total = checked!(total.add(checked!(dot(b, f))));
    let total = checked!(total.add(checked!(dot(c, g))));
    let total = checked!(total.add(checked!(dot(d, h))));
    total.mul(measure)
}

fn dot([ax, ay, az]: Vector, [bx, by, bz]: Vector) -> Option<Rational> {
    let xy = checked!(checked!(ax.mul(bx)).add(checked!(ay.mul(by))));
    xy.add(checked!(az.mul(bz)))
}

fn determinant_ratio(numerator: i64, denominator: i64) -> Rational {
    // All determinant and cofactor magnitudes are below i64::MAX.
    if denominator < 0 {
        Rational::from_word(-numerator, (-denominator) as u64)
    } else {
        Rational::from_word(numerator, denominator as u64)
    }
}

fn difference([ax, ay, az]: [i16; 3], [bx, by, bz]: [i16; 3]) -> [i64; 3] {
    [
        ax as i64 - bx as i64,
        ay as i64 - by as i64,
        az as i64 - bz as i64,
    ]
}

fn cross([ax, ay, az]: [i64; 3], [bx, by, bz]: [i64; 3]) -> [i64; 3] {
    [ay * bz - az * by, az * bx - ax * bz, ax * by - ay * bx]
}

fn gradient_ratios([x, y, z]: [i64; 3], signed_volume6: i64) -> Vector {
    [
        determinant_ratio(x, signed_volume6),
        determinant_ratio(y, signed_volume6),
        determinant_ratio(z, signed_volume6),
    ]
}

fn point_weights(vertices: TickTetrahedron, signed_volume6: i64, point: [i16; 3]) -> [Rational; 4] {
    [
        determinant_ratio(replacement_volume6(vertices, 0, point), signed_volume6),
        determinant_ratio(replacement_volume6(vertices, 1, point), signed_volume6),
        determinant_ratio(replacement_volume6(vertices, 2, point), signed_volume6),
        determinant_ratio(replacement_volume6(vertices, 3, point), signed_volume6),
    ]
}

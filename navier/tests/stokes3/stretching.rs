use super::*;

#[path = "stretching/enstrophy.rs"]
mod enstrophy;
#[path = "stretching/observability.rs"]
mod observability;

fn three_dimensional([x, y, z]: [f64; 3]) -> [f64; 3] {
    [y.sin(), z.sin(), x.sin() + x.cos() * y.sin()]
}

/// Point-sample each velocity component at its own oriented face center in
/// phase coordinates using the declared block order.
fn sample(g: Coordinates, field: impl Fn([f64; 3]) -> [f64; 3]) -> Vec<f64> {
    let mut u = vec![0.0; 3 * g.n];
    g.each(|cell, point| {
        for component in 0..3 {
            let phase = std::array::from_fn(|axis| {
                let offset = if axis == component { 1.0 } else { 0.5 };
                TAU * (point[axis] as f64 + offset) / g.shape[axis] as f64
            });
            u[component * g.n + cell] = field(phase)[component];
        }
    });
    u
}

fn three_dimensional_mean(g: Coordinates) -> f64 {
    // Each component is independent of its own axis. The four-edge average
    // therefore gives a centered difference with harmonic multiplier a_j.
    // Let A=G_xy, B=G_yz, C=G_zx, D=G_zy. Curl is (D-B,-C,-A) and
    // its contraction is 3ABC-ACD. Only -a_x*a_y^2*cos(x)^2*cos(y)^2
    // survives the discrete phase means for the admitted axis sizes.
    let ax = (TAU / g.shape[0] as f64).sin() / g.h[0];
    let ay = (TAU / g.shape[1] as f64).sin() / g.h[1];
    -ax * ay.powi(2) / 4.0
}

#[test]
fn three_dimensional_mode_matches_closed_form_and_reverses_sign() {
    let shape = [12; 3];
    let lengths = [TAU; 3];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.05);
    let u = sample(g, three_dimensional);
    let negative = op.velocity(u.iter().map(|v| -v).collect()).unwrap();
    let positive = op.velocity(u).unwrap();
    assert_eq!(maximum(&op.divergence(&positive).unwrap()), 0.0);

    let exact = three_dimensional_mean(g);
    let measured = positive.mean_vortex_stretching().unwrap();
    assert!(measured < 0.0 && measured > -0.25);
    assert_close(&[measured], &[exact], 2e-14);
    assert_close(
        &[negative.mean_vortex_stretching().unwrap()],
        &[-exact],
        2e-14,
    );
}

#[test]
fn nonconstant_planar_flow_has_zero_stretching() {
    let shape = [5, 7, 9];
    let lengths = [TAU; 3];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.05);
    let u = op
        .velocity(sample(g, |[x, y, _]| [y.sin(), x.sin(), 0.0]))
        .unwrap();
    assert_eq!(maximum(&op.divergence(&u).unwrap()), 0.0);
    assert_eq!(u.mean_vortex_stretching().unwrap(), 0.0);
}

#[test]
fn noncubic_physical_spacing_and_cyclic_axis_permutation_agree() {
    let shape = [5, 7, 9];
    let lengths = [TAU, 2.0 * TAU, 0.5 * TAU];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.05);
    let fast = |phase| three_dimensional(phase).map(|v| 2.0 * v);
    let u = op.velocity(sample(g, fast)).unwrap();
    let expected = 8.0 * three_dimensional_mean(g);
    assert_close(&[u.mean_vortex_stretching().unwrap()], &[expected], 2e-14);

    let rotated_shape = [shape[1], shape[2], shape[0]];
    let rotated_lengths = [lengths[1], lengths[2], lengths[0]];
    let rotated = operator(rotated_shape, rotated_lengths, 0.05);
    let rotated_g = Coordinates::new(rotated_shape, rotated_lengths);
    let u_rotated = sample(rotated_g, |[x, y, z]| {
        let [old_x, old_y, old_z] = fast([z, x, y]);
        [old_y, old_z, old_x]
    });
    let u_rotated = rotated.velocity(u_rotated).unwrap();
    assert_close(
        &[u_rotated.mean_vortex_stretching().unwrap()],
        &[expected],
        2e-14,
    );
}

#[test]
fn own_axis_variation_matches_center_then_difference_oracle() {
    let shape = [3, 4, 5];
    let lengths = [1.5, 4.0, 10.0];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.05);
    let u: Vec<_> = (0..3 * g.n)
        .map(|i| ((3 * i * i + 11 * i + 17) % 29) as f64 / 8.0 - 1.75)
        .collect();

    let shift = |mut p: [usize; 3], axis: usize, step: usize| {
        p[axis] = (p[axis] + step) % shape[axis];
        p
    };
    let face = |component, p| u[component * g.n + g.index(p)];
    let center = |component, p| {
        0.5 * (face(component, p) + face(component, shift(p, component, shape[component] - 1)))
    };
    let mut sum = 0.0;
    g.each(|_, point| {
        let gradient: [[f64; 3]; 3] = std::array::from_fn(|component| {
            std::array::from_fn(|direction| {
                let back = shift(point, direction, shape[direction] - 1);
                if component == direction {
                    (face(component, point) - face(component, back)) / g.h[direction]
                } else {
                    let next = shift(point, direction, 1);
                    (center(component, next) - center(component, back)) / (2.0 * g.h[direction])
                }
            })
        });
        let omega = [
            gradient[2][1] - gradient[1][2],
            gradient[0][2] - gradient[2][0],
            gradient[1][0] - gradient[0][1],
        ];
        for axis in 0..3 {
            sum += gradient[axis][axis] * omega[axis].powi(2);
            for other in axis + 1..3 {
                sum += (gradient[axis][other] + gradient[other][axis]) * omega[axis] * omega[other];
            }
        }
    });
    let expected = sum / g.n as f64;
    assert!(expected.abs() > 1e-3);
    let actual = op.velocity(u).unwrap().mean_vortex_stretching().unwrap();
    assert_close(&[actual], &[expected], 2e-14);
}

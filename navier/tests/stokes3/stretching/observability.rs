use super::*;

// Integer face values and spacings of 1 or 2 make every derivative an exact
// multiple of 1/8, including each averaged cross derivative.
const SCALE: i64 = 8;
const CURL_PAIRS: [(usize, usize); 3] = [(1, 2), (2, 0), (0, 1)];
const A: [i64; 8] = [1, 0, 0, 0, -1, 0, 0, 0];
const B: [i64; 4] = [0, 1, 0, -1];

type Gradient = [[i64; 3]; 3];

fn faces(g: Coordinates, field: impl Fn([usize; 3]) -> [i64; 3]) -> Vec<i64> {
    let mut result = vec![0; 3 * g.n];
    g.each(|cell, point| {
        for (component, value) in field(point).into_iter().enumerate() {
            result[component * g.n + cell] = value;
        }
    });
    result
}

fn shift(g: Coordinates, mut point: [usize; 3], axis: usize, step: usize) -> [usize; 3] {
    point[axis] = (point[axis] + step) % g.shape[axis];
    point
}

fn face(g: Coordinates, u: &[i64], point: [usize; 3], component: usize) -> i64 {
    u[component * g.n + g.index(point)]
}

fn centered_gradient(g: Coordinates, h: [i64; 3], u: &[i64], point: [usize; 3]) -> Gradient {
    let back = |p, axis: usize| shift(g, p, axis, g.shape[axis] - 1);
    // Sum opposite faces before taking a centered tangential difference.
    let twice_center = |p, i| face(g, u, p, i) + face(g, u, back(p, i), i);
    std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            if i == j {
                (face(g, u, point, i) - face(g, u, back(point, j), i)) * (SCALE / h[j])
            } else {
                (twice_center(shift(g, point, j, 1), i) - twice_center(back(point, j), i))
                    * (SCALE / (4 * h[j]))
            }
        })
    })
}

fn centered_curl(gradient: &Gradient) -> [i64; 3] {
    CURL_PAIRS.map(|(j, k)| gradient[k][j] - gradient[j][k])
}

fn edge_curl(g: Coordinates, h: [i64; 3], u: &[i64], point: [usize; 3]) -> [i64; 3] {
    let forward = |i, j: usize| {
        (face(g, u, shift(g, point, j, 1), i) - face(g, u, point, i)) * (SCALE / h[j])
    };
    CURL_PAIRS.map(|(j, k)| forward(k, j) - forward(j, k))
}

fn square_sum(values: impl IntoIterator<Item = i64>) -> i64 {
    values.into_iter().map(|value| value * value).sum()
}

fn contraction(omega: [i64; 3], gradient: &Gradient) -> i64 {
    let gradient_times_omega =
        gradient.map(|row| row.into_iter().zip(omega).map(|(g, w)| g * w).sum::<i64>());
    omega
        .into_iter()
        .zip(gradient_times_omega)
        .map(|(w, gw)| w * gw)
        .sum()
}

fn parity([x, y, _]: [usize; 3]) -> i64 {
    1 - 2 * ((x + y) % 2) as i64
}

fn observe(op: &PeriodicStokes3, faces: &[i64]) -> f64 {
    let velocity = op
        .velocity(faces.iter().map(|&value| value as f64).collect())
        .unwrap();
    assert_eq!(maximum(&op.divergence(&velocity).unwrap()), 0.0);
    velocity.mean_vortex_stretching().unwrap()
}

fn check_uniform_witness(z_values: &[i64]) {
    let shape = [8, 4, z_values.len()];
    let h = [1; 3];
    let lengths = shape.map(|extent| extent as f64);
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.05);

    let retained = faces(g, |[x, y, _]| [0, 0, A[x] * B[y]]);
    let reference = faces(g, |[x, y, z]| [z_values[z], z_values[z], A[x] * B[y]]);
    assert_eq!(observe(&op, &reference), 0.0);

    for sign in [1, -1] {
        let omitted = faces(g, |point| {
            let q = sign * parity(point);
            [q, -q, 0]
        });
        let full: Vec<_> = reference.iter().zip(&omitted).map(|(v, w)| v + w).collect();
        let mut stretching = 0;
        let mut diagonal_strain_sum = 0;
        let mut curl_moment_by_parity = [0; 2];
        g.each(|_, point| {
            let local_face =
                |u: &[i64]| -> [i64; 3] { std::array::from_fn(|i| face(g, u, point, i)) };
            let full_face = local_face(&full);
            let reference_face = local_face(&reference);
            let shift4 = shift(g, point, 0, 4);
            let doubled_projection =
                std::array::from_fn(|i| full_face[i] - face(g, &full, shift4, i));
            assert_eq!(doubled_projection, local_face(&retained).map(|v| 2 * v));
            // Removing the y-Nyquist coefficient is a conventional low-pass
            // that also keeps the z-dependent part of the reference.
            let four_nyquist: [i64; 3] = std::array::from_fn(|i| {
                [1, -1, 1, -1]
                    .into_iter()
                    .enumerate()
                    .map(|(step, weight)| weight * face(g, &full, shift(g, point, 1, step), i))
                    .sum()
            });
            assert_eq!(
                four_nyquist,
                std::array::from_fn(|i| 4 * (full_face[i] - reference_face[i]))
            );
            assert_eq!(square_sum(full_face), square_sum(reference_face) + 2);

            let full_gradient = centered_gradient(g, h, &full, point);
            let reference_gradient = centered_gradient(g, h, &reference, point);
            let omitted_gradient = centered_gradient(g, h, &omitted, point);
            let curl = centered_curl(&full_gradient);
            assert_eq!(curl, centered_curl(&reference_gradient));
            let q = parity(point);
            let signed_strain = 2 * sign * q * SCALE;
            assert_eq!(
                omitted_gradient,
                [[signed_strain, 0, 0], [0, -signed_strain, 0], [0; 3]]
            );
            assert_eq!(
                square_sum(full_gradient.into_iter().flatten()),
                square_sum(reference_gradient.into_iter().flatten()) + 8 * SCALE.pow(2)
            );

            let [edge_x, edge_y, edge_z] = edge_curl(g, h, &reference, point);
            assert_eq!(edge_z, 0);
            assert_eq!(
                edge_curl(g, h, &full, point),
                [edge_x, edge_y, 4 * sign * q * SCALE]
            );

            let local = contraction(curl, &full_gradient);
            assert_eq!(contraction(curl, &reference_gradient), 0);
            // Here the discarded gradient is diagonal, so it is already the
            // signed strain. Curl alone lacks these signed weights.
            assert_eq!(local, contraction(curl, &omitted_gradient));
            stretching += local;
            diagonal_strain_sum += signed_strain;
            curl_moment_by_parity[usize::from(q < 0)] += curl[0].pow(2) - curl[1].pow(2);
        });
        let [even, odd] = curl_moment_by_parity;
        assert_eq!(diagonal_strain_sum, 0);
        assert_eq!(stretching, 2 * sign * SCALE * (even - odd));
        assert_eq!(8 * stretching, sign * g.n as i64 * SCALE.pow(3));
        assert_eq!(observe(&op, &full), sign as f64 / 8.0);

        // Projection onto constant face fields retains zero. Its alignment
        // term vanishes, so it cannot recover the measured signed contrast.
        assert!(
            full.chunks_exact(g.n)
                .all(|block| block.iter().sum::<i64>() == 0)
        );
        assert_ne!(
            centered_curl(&centered_gradient(g, h, &full, [0; 3])),
            [0; 3]
        );
    }
}

#[test]
fn same_retained_velocity_curl_and_quadratic_data_hide_opposite_stretching() {
    check_uniform_witness(&[0; 3]);
}

#[test]
fn spanwise_variation_preserves_the_opposite_stretching() {
    check_uniform_witness(&B);
}

#[test]
fn unequal_spacing_breaks_the_equal_spacing_phase_cancellation() {
    let shape = [4, 4, 3];
    for (h, expected_quarters) in [([1, 1, 1], 0), ([1, 2, 1], -3)] {
        let lengths = std::array::from_fn(|i| shape[i] as f64 * h[i] as f64);
        let g = Coordinates::new(shape, lengths);
        let op = operator(shape, lengths, 0.05);
        let retained = faces(g, |[x, y, _]| [0, 0, B[(x + y) % 4]]);
        for sign in [1, -1] {
            let full = faces(g, |point @ [x, y, _]| {
                let q = sign * parity(point);
                [h[0] * q, -h[1] * q, B[(x + y) % 4]]
            });
            let mut stretching = 0;
            g.each(|_, point| {
                let gradient = centered_gradient(g, h, &full, point);
                let curl = centered_curl(&gradient);
                assert_eq!(
                    curl,
                    centered_curl(&centered_gradient(g, h, &retained, point))
                );
                let local = contraction(curl, &gradient);
                if h[0] == h[1] {
                    assert_eq!(local, 0);
                }
                stretching += local;
            });
            assert_eq!(
                4 * stretching,
                sign * expected_quarters * g.n as i64 * SCALE.pow(3)
            );
            assert_eq!(observe(&op, &full), (sign * expected_quarters) as f64 / 4.0);
        }
    }
}

//! The lid-driven cavity against published profiles along its centre lines.
use super::*;

/// Values at rising places along a centre line, both walls included.
type Profile = Vec<(f64, f64)>;

/// `u` up the vertical centre line and `v` along the horizontal one, at `end`.
fn profiles(n: usize, reynolds: f64, end: f64) -> [Profile; 2] {
    let domain = Domain::cavity([1.0; 2], speed(1.0)).unwrap();
    let mut flow = Flow::at_rest(domain, [n; 2], viscosity(1.0 / reynolds)).unwrap();
    flow.run_until(end, TimeStep::Cfl(0.9), |_, _| {}).unwrap();
    let faces = flow.velocity().faces();
    [0, 1].map(|axis| {
        // Normal faces lie on the centre line if `n` is even.
        let inside = (0..n).map(|i| {
            let face = if axis == 0 { [n / 2, i] } else { [i, n / 2] };
            ((i as f64 + 0.5) / n as f64, faces.get(axis, face).unwrap())
        });
        // Only `u` moves with the lid.
        let lid = if axis == 0 { 1.0 } else { 0.0 };
        let below = std::iter::once((0.0, 0.0));
        below.chain(inside).chain([(1.0, lid)]).collect()
    })
}

/// The cubic through the four nearest places, which adds less error than the grid.
fn at(profile: &Profile, place: f64) -> f64 {
    let above = profile.partition_point(|&(x, _)| x < place);
    let first = above.saturating_sub(2).min(profile.len() - 4);
    let near = &profile[first..first + 4];
    let weight = |i: usize| {
        let others = (0..4).filter(|&j| j != i);
        others
            .map(|j| (place - near[j].0) / (near[i].0 - near[j].0))
            .product::<f64>()
    };
    (0..4).map(|i| near[i].1 * weight(i)).sum()
}

/// The limit of a second-order sequence from two grids a factor of two apart.
fn extrapolated(coarse: f64, fine: f64) -> f64 {
    fine + (fine - coarse) / 3.0
}

/// Profiles at `k / 16` for `k` from 1 to 15, to seven places: Marchi, Suero and
/// Araki, J. Braz. Soc. Mech. Sci. Eng. 31, 186 (2009), table 6. They extrapolate
/// from 1024² cells and state errors below 4e-6.
struct Reference {
    reynolds: f64,
    /// By then the flow is steady to 1e-5.
    end: f64,
    profiles: [[f64; 15]; 2],
    /// How near the limit of the grids of 64² and 128² cells must come.
    limit: f64,
    /// The same for the older values of [`GHIA_U`] and [`GHIA_V`], whose own errors
    /// reach 0.0185 at the highest Reynolds number.
    ghia: f64,
}

const REFERENCES: [Reference; 3] = [
    Reference {
        reynolds: 100.0,
        end: 30.0,
        profiles: [
            [
                -0.0419750, -0.0771254, -0.1098162, -0.1419301, -0.1727124, -0.1984709, -0.2129624,
                -0.2091491, -0.1820806, -0.1312563, -0.0602456, 0.0278744, 0.1404253, 0.3105571,
                0.5974667,
            ],
            [
                0.0948076, 0.1492430, 0.1743429, 0.1792433, 0.1691321, 0.1457302, 0.1087759,
                0.0575366, -0.0077485, -0.0840667, -0.1630101, -0.2278273, -0.2537686, -0.2186908,
                -0.1233182,
            ],
        ],
        limit: 1e-4,
        ghia: 0.01,
    },
    Reference {
        reynolds: 400.0,
        end: 70.0,
        profiles: [
            [
                -0.0925993, -0.1787481, -0.2639172, -0.3212291, -0.3202511, -0.2663064, -0.1907306,
                -0.1150536, -0.0425689, 0.0302430, 0.1054560, 0.1813068, 0.2522038, 0.3168297,
                0.4695802,
            ],
            [
                0.1851323, 0.2622513, 0.2974792, 0.3009600, 0.2683110, 0.2065714, 0.1305717,
                0.0520581, -0.0247145, -0.1008842, -0.1821092, -0.2809902, -0.4000423, -0.4490118,
                -0.2703549,
            ],
        ],
        limit: 1e-4,
        ghia: 0.01,
    },
    Reference {
        reynolds: 1000.0,
        end: 150.0,
        profiles: [
            [
                -0.2023300, -0.3478451, -0.3844094, -0.3189461, -0.2456937, -0.1837321, -0.1234105,
                -0.0620561, 0.0005618, 0.0652487, 0.1335726, 0.2079146, 0.2884424, 0.3625454,
                0.4229321,
            ],
            [
                0.2807057, 0.3650418, 0.3678527, 0.3071043, 0.2312684, 0.1605642, 0.0929693,
                0.0257995, -0.0418407, -0.1107983, -0.1816797, -0.2533815, -0.3315667, -0.4677756,
                -0.4561525,
            ],
        ],
        limit: 1e-3,
        ghia: 0.02,
    },
];

/// Ghia, Ghia and Shin, J. Comput. Phys. 48, 387 (1982), tables I and II, without
/// the walls: the place in units of 1/128, then the value at each Reynolds number of
/// [`REFERENCES`].
const GHIA_U: [(u32, [f64; 3]); 15] = [
    (125, [0.84123, 0.75837, 0.65928]),
    (124, [0.78871, 0.68439, 0.57492]),
    (123, [0.73722, 0.61756, 0.51117]),
    (122, [0.68717, 0.55892, 0.46604]),
    (109, [0.23151, 0.29093, 0.33304]),
    (94, [0.00332, 0.16256, 0.18719]),
    (79, [-0.13641, 0.02135, 0.05702]),
    (64, [-0.20581, -0.11477, -0.06080]),
    (58, [-0.21090, -0.17119, -0.10648]),
    (36, [-0.15662, -0.32726, -0.27805]),
    (22, [-0.10150, -0.24299, -0.38289]),
    (13, [-0.06434, -0.14612, -0.29730]),
    (9, [-0.04775, -0.10338, -0.22220]),
    (8, [-0.04192, -0.09266, -0.20196]),
    (7, [-0.03717, -0.08186, -0.18109]),
];
const GHIA_V: [(u32, [f64; 3]); 15] = [
    (124, [-0.05906, -0.12146, -0.21388]),
    (123, [-0.07391, -0.15663, -0.27669]),
    (122, [-0.08864, -0.19254, -0.33714]),
    (121, [-0.10313, -0.22847, -0.39188]),
    (116, [-0.16914, -0.23827, -0.51550]),
    (110, [-0.22445, -0.44993, -0.42665]),
    (103, [-0.24533, -0.38598, -0.31966]),
    (64, [0.05454, 0.05186, 0.02526]),
    (30, [0.17527, 0.30174, 0.32235]),
    (29, [0.17507, 0.30203, 0.33075]),
    (20, [0.16077, 0.28124, 0.37095]),
    (12, [0.12317, 0.22965, 0.32627]),
    (10, [0.10890, 0.20920, 0.30353]),
    (9, [0.10091, 0.19713, 0.29012]),
    (8, [0.09233, 0.18360, 0.27485]),
];

/// The largest distance to the reference on each grid, then in the limit.
fn distances(grids: &[[Profile; 2]; 3], reference: &Reference, axis: usize) -> [f64; 4] {
    let mut most = [0.0_f64; 4];
    for (k, wanted) in (1..).zip(reference.profiles[axis]) {
        let [coarse, medium, fine] = grids.each_ref().map(|g| at(&g[axis], f64::from(k) / 16.0));
        let limit = extrapolated(medium, fine);
        for (most, value) in most.iter_mut().zip([coarse, medium, fine, limit]) {
            *most = most.max((value - wanted).abs());
        }
    }
    most
}

/// The distance falls at second order between the two finer grids, to the reference.
fn converges(axis: usize, [coarse, medium, fine, limit]: [f64; 4], tolerance: f64) {
    let order = (medium / fine).log2();
    println!(
        "  axis {axis}: {coarse:.1e} {medium:.1e} {fine:.1e}, order {order:.2}, limit {limit:.1e}"
    );
    assert!((1.85..2.15).contains(&order), "axis {axis}: order {order}");
    assert!(limit < tolerance, "axis {axis}: {limit}");
}

#[test]
fn cavity_at_reynolds_100_converges_to_the_published_profiles() {
    // By then the flow is steady to 4e-5, alike on every grid.
    let grids = [16, 32, 64].map(|n| profiles(n, 100.0, 15.0));
    for axis in [0, 1] {
        converges(axis, distances(&grids, &REFERENCES[0], axis), 2e-4);
    }
}

#[test]
#[ignore = "a minute; cargo test --release --test flow cavity -- --ignored --nocapture"]
fn cavity_converges_to_the_published_profiles_up_to_reynolds_1000() {
    for (i, reference) in REFERENCES.iter().enumerate() {
        println!("Re {}", reference.reynolds);
        let grids = std::thread::scope(|scope| {
            let run = |n| scope.spawn(move || profiles(n, reference.reynolds, reference.end));
            [32, 64, 128].map(run).map(|run| run.join().unwrap())
        });
        for (axis, table) in [GHIA_U, GHIA_V].into_iter().enumerate() {
            converges(axis, distances(&grids, reference, axis), reference.limit);
            for (place, values) in table {
                // A misprint: the values on both sides of it are -0.22847 and -0.44993,
                // around the minimum of -0.4541.
                if (axis, place, i) == (1, 116, 1) {
                    continue;
                }
                let place = f64::from(place) / 128.0;
                let limit = extrapolated(at(&grids[1][axis], place), at(&grids[2][axis], place));
                let off = (limit - values[i]).abs();
                assert!(off < reference.ghia, "axis {axis} at {place}: {off}");
            }
        }
    }
}

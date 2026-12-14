use super::super::super::tests::{big, from_big, problem, r};
use super::kernel::{
    Frame, ONE, WEIGHT_ORDER, ceil_div, divided, floor_div, mode_bound, product, projected_norm,
    root_ceil, root_floor, rounded, row, sinc_products, weight,
};
use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

fn int(n: i128) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn unit() -> BigRational {
    int(ONE)
}

/// `lo <= x 2^48 <= hi`.
fn encloses(interval: [i128; 2], x: &BigRational) -> bool {
    let scaled = x * unit();
    int(interval[0]) <= scaled && scaled <= int(interval[1])
}

/// `sum_(k <= n) x^k/k!`, exact.
fn taylor(x: &BigRational, order: i128) -> BigRational {
    let mut term = int(1);
    let mut sum = int(1);
    for k in 1..=order {
        term = term * x / int(k);
        sum += &term;
    }
    sum
}

fn identity() -> [[i64; 3]; 3] {
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
}

/// A frame on the fixture lengths' scale `(15, 10, 6)/30`, every mode a
/// lattice mode, box `|l_a| <= 2`, tables over `|n| <= 5`.
fn synthetic(
    axis: usize,
    component: usize,
    support: Vec<[i64; 3]>,
    values: Vec<[[i64; 4]; 3]>,
    sinc: [Vec<[i64; 2]>; 2],
    viscous: i64,
) -> Frame {
    Frame {
        scale: [15, 10, 6],
        period: 30,
        half: [2, 2, 2],
        adjugate: identity(),
        determinant: 1,
        axis,
        component,
        support,
        values,
        sinc,
        extent: [5, 5],
        viscous: [viscous, viscous],
        decay: 0,
    }
}

/// The exact `X_l` of a frame with point data, `(re, im)` per component.
fn exact_row(frame: &Frame, l: [i64; 3]) -> [[BigRational; 2]; 3] {
    let a = frame.axis;
    let (b, c) = ((a + 1) % 3, (a + 2) % 3);
    let point = |x: i64| int(i128::from(x)) / unit();
    let s = |p: [i64; 3]| {
        point(frame.sinc[0][(p[b] + 5) as usize][0]) * point(frame.sinc[1][(p[c] + 5) as usize][0])
    };
    let g = |p: [i64; 3]| -> [BigRational; 3] {
        std::array::from_fn(|k| int(i128::from(frame.scale[k] * p[k])))
    };
    let gl = g(l);
    let mut u = [int(0), int(0), int(0)];
    u[frame.component] += &gl[a];
    u[a] += &gl[frame.component];
    let scale = point(frame.viscous[0]) * s(l);
    let mut x: [[BigRational; 2]; 3] = std::array::from_fn(|k| [int(0), &scale * &u[k]]);
    if frame.component == a {
        for (m, v) in frame.support.iter().zip(&frame.values) {
            let p = [l[0] + m[0], l[1] + m[1], l[2] + m[2]];
            if p == [0; 3] {
                continue;
            }
            let gp = g(p);
            let norm: BigRational = gp.iter().map(|x| x * x).sum();
            for part in 0..2 {
                let dot: BigRational = (0..3).map(|k| &gp[k] * point(v[k][2 * part])).sum();
                let coefficient = int(2) * s(p) * dot / &norm;
                for k in 0..3 {
                    x[k][part] += &coefficient * &gp[k];
                }
            }
        }
    }
    x
}

fn projected_square(x: &[[BigRational; 2]; 3], g: [i64; 3], scale: [i64; 3]) -> BigRational {
    let g: [BigRational; 3] = std::array::from_fn(|k| int(i128::from(scale[k] * g[k])));
    let norm: BigRational = g.iter().map(|y| y * y).sum();
    let mut out = int(0);
    for (part, _) in x[0].iter().enumerate() {
        let dot: BigRational = (0..3).map(|k| &g[k] * &x[k][part]).sum();
        for k in 0..3 {
            let y = &x[k][part] - &dot * &g[k] / &norm;
            out += &y * &y;
        }
    }
    out
}

fn point_values() -> impl Strategy<Value = [[i64; 4]; 3]> {
    proptest::array::uniform3((-(1_i64 << 47)..(1_i64 << 47), -(1_i64 << 47)..(1_i64 << 47)))
        .prop_map(|v| v.map(|(re, im)| [re, re, im, im]))
}

fn sinc_values() -> impl Strategy<Value = Vec<[i64; 2]>> {
    proptest::collection::vec(-(ONE as i64)..=(ONE as i64), 11)
        .prop_map(|v| v.into_iter().map(|x| [x, x]).collect())
}

fn mode() -> impl Strategy<Value = [i64; 3]> {
    proptest::array::uniform3(-3_i64..=3)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// A product rounded to `2^-48` encloses every product of members.
    #[test]
    fn rounded_products_enclose_every_member_product(
        x0 in -(1_i128 << 62)..(1_i128 << 62),
        dx in 0_i128..(1 << 40),
        y0 in -(1_i128 << 62)..(1_i128 << 62),
        dy in 0_i128..(1 << 40),
        s in 0_i128..=16,
        t in 0_i128..=16,
    ) {
        let (x, y) = ([x0, x0 + dx], [y0, y0 + dy]);
        let out = rounded(product(x, y));
        for (p, q) in [(x0, y0), (x0 + dx, y0 + dy), (x0, y0 + dy), (x0 + dx, y0)]
            .into_iter()
            .chain([(x0 + dx * s / 16, y0 + dy * t / 16)])
        {
            prop_assert!(encloses(out, &(int(p) * int(q) / unit() / unit())));
        }
        prop_assert!(out[1] - out[0] <= (product(x, y)[1] - product(x, y)[0]) / ONE + 2);
    }

    /// Directed division brackets the exact quotient within one unit.
    #[test]
    fn directed_quotients_bracket_tightly(
        x in -(1_i128 << 120)..(1_i128 << 120),
        d in 1_i128..(1 << 90),
    ) {
        let [lo, hi] = divided([x, x], d);
        prop_assert!(int(lo) <= int(x) / int(d) && int(x) / int(d) <= int(hi));
        prop_assert!(hi - lo <= 1);
        prop_assert_eq!(lo, floor_div(x, d));
        prop_assert_eq!(hi, ceil_div(x, d));
    }

    /// Integer roots bracket the exact root.
    #[test]
    fn integer_roots_bracket(x in 0_i128..(1 << 126)) {
        let (lo, hi) = (root_floor(x), root_ceil(x));
        prop_assert!(lo * lo <= x && x < (lo + 1) * (lo + 1));
        prop_assert!(hi * hi >= x && (hi - 1) * (hi - 1) < x);
    }

    /// `w T_24(x1) >= 1` at an `x1` between the kernel's `x_lo` and the true
    /// `x`, and `w` is within `2^-28` of `1/T_24(x1)` below `x = 4`.
    #[test]
    fn weights_dominate_the_exponential(
        norm in 1_i128..(1 << 42),
        decay in 0_i64..(1 << 56),
        period in 1_i64..(1 << 12),
    ) {
        let w = weight(norm, period, decay);
        prop_assert!(w > 0 && w <= ONE);
        // `x1 = 2 decay floor(sqrt(norm) 2^40)/(P 2^88) <= 2 rho pi |g|/P`.
        let root = root_floor(norm << 80);
        let x1 = int(2) * int(i128::from(decay)) * int(root)
            / (int(i128::from(period)) * int(1 << 88));
        let x1 = x1.min(int(8));
        let product = int(w) / unit() * taylor(&x1, WEIGHT_ORDER);
        prop_assert!(product >= int(1));
        if x1 <= int(4) {
            prop_assert!(product <= int(1) + int(1) / int(1 << 28));
        }
    }

    /// Rationals enter the kernel as one-unit outward brackets.
    #[test]
    fn fixed_point_conversion_brackets(n in -(1_i128 << 100)..(1_i128 << 100), d in 1_u128..(1 << 80)) {
        let x = r(n, d);
        let [lo, hi] = fixed(&x).unwrap();
        prop_assert!(encloses([lo, hi], &big(&x)));
        prop_assert!(hi - lo <= 1);
    }

    /// The phase of an eight-part floored turn encloses the exact cosine and
    /// sine, at a width below 100 units.
    #[test]
    fn phases_enclose_the_exact_turn(
        parts in proptest::collection::vec((-(1_i128 << 20)..(1_i128 << 20), 0_u64..(1 << 33), 1_u64..(1 << 33)), 1..=8),
    ) {
        let mut turn = 0_u64;
        let mut exact = int(0);
        for (k, n, d) in &parts {
            turn = turn.wrapping_add(word(*k, *n, *d));
            exact += int(*k) * int(i128::from(*n)) / int(i128::from(*d));
        }
        let fraction = &exact - exact.floor();
        let angle = 2.0 * std::f64::consts::PI
            * (fraction.numer().to_string().parse::<f64>().unwrap()
                / fraction.denom().to_string().parse::<f64>().unwrap());
        let [cosine, sine] = phase_of(turn);
        let scale = ONE as f64;
        for (interval, value) in [(cosine, angle.cos()), (sine, angle.sin())] {
            prop_assert!(interval[0] as f64 <= value * scale + 0.5);
            prop_assert!(value * scale - 0.5 <= interval[1] as f64);
            prop_assert!(interval[1] - interval[0] < 100);
        }
    }

    /// The kernel's row encloses the exact row of point data, and its
    /// projected norm bounds the exact one from above within `2^-34`.
    #[test]
    fn kernel_rows_enclose_the_exact_row(
        axis in 0_usize..3,
        component in 0_usize..3,
        support in proptest::collection::vec((mode(), point_values()), 1..=4),
        first in sinc_values(),
        second in sinc_values(),
        viscous in 0_i64..(1 << 50),
        l in proptest::array::uniform3(-2_i64..=2),
    ) {
        prop_assume!(l != [0; 3]);
        let (modes, values): (Vec<_>, Vec<_>) = support.into_iter().unzip();
        let frame = synthetic(axis, component, modes, values, [first, second], viscous);
        super::kernel::check(&frame).unwrap();
        let products = sinc_products(&frame);
        let x = row(&frame, &products, l);
        let exact = exact_row(&frame, l);
        for k in 0..3 {
            prop_assert!(encloses([x[k][0], x[k][1]], &exact[k][0]));
            prop_assert!(encloses([x[k][2], x[k][3]], &exact[k][1]));
        }
        let norm = projected_norm(&frame, &products, l).unwrap();
        let square = projected_square(&exact, l, frame.scale) * unit() * unit();
        prop_assert!(int(norm) * int(norm) >= square);
        let slack = 1_i128 << 14;
        if norm > slack {
            prop_assert!(int(norm - slack) * int(norm - slack) <= square);
        }
    }
}

#[test]
fn sinc_tables_keep_exact_zeros() {
    let pi = pi_fixed().unwrap();
    assert_eq!(
        pi,
        [
            fixed(&pinned_pi_lower()).unwrap()[0],
            fixed(&pinned_pi_upper()).unwrap()[1],
        ]
    );
    for (span, period, extent) in [((4, 15), 15, 75_i64), ((6, 25), 25, 100)] {
        let span = TurnSpan3::new(span.0, span.1).unwrap();
        let table = sinc_table(span, extent, pi).unwrap();
        let h = f64::from(span.numerator()) / f64::from(span.denominator());
        for n in -extent..=extent {
            let entry = table[(n + extent) as usize];
            if n == 0 {
                assert_eq!(entry, [ONE as i64; 2]);
            } else if n % period == 0 {
                assert_eq!(entry, [0, 0], "n = {n}");
            } else {
                let x = std::f64::consts::PI * n as f64 * h;
                let value = x.sin() / x * ONE as f64;
                assert!(entry[0] != 0 || entry[1] != 0);
                assert!(entry[0] as f64 <= value + 1e-3 && value - 1e-3 <= entry[1] as f64);
                assert!(entry[1] - entry[0] < 200, "n = {n}: {entry:?}");
            }
        }
    }
}

/// On a tangent the row is the viscous row alone, `W_l` times a vector:
/// exactly zero where either sinc vanishes, however large `l` is.
#[test]
fn tangential_rows_vanish_exactly_at_sinc_zeros() {
    let pi = pi_fixed().unwrap();
    let first = sinc_table(TurnSpan3::new(4, 15).unwrap(), 30, pi).unwrap();
    let second = sinc_table(TurnSpan3::new(6, 25).unwrap(), 50, pi).unwrap();
    let mut frame = synthetic(0, 1, Vec::new(), Vec::new(), [first, second], 1 << 40);
    frame.half = [30, 30, 50];
    frame.extent = [30, 50];
    let products = sinc_products(&frame);
    for l in [[3, 15, 2], [-7, -30, 1], [1, 4, 25], [0, 1, -50]] {
        assert_eq!(mode_bound(&frame, &products, l).unwrap(), 0, "{l:?}");
    }
    assert!(mode_bound(&frame, &products, [3, 14, 2]).unwrap() > 0);
}

#[test]
fn vector_radius_chooses_the_tighter_tangential_bound() {
    for axis in AXES {
        let a = axis.index();
        let mut bounds = [r(0, 1), r(0, 1), r(0, 1)];
        bounds[a] = r(2, 1);
        bounds[(a + 1) % 3] = r(3, 1);
        bounds[(a + 2) % 3] = r(4, 1);
        let grid = BigRational::new(1.into(), BigInt::from(1) << ROOT_BITS);
        let mut previous = int(0);
        for (joint, expected_square) in [(0, 4), (1, 5), (3, 13), (5, 29), (7, 29)] {
            let radius = big(&vector_radius(&bounds, axis, &r(joint, 1)).unwrap());
            let below = &radius - &grid;
            assert!(&below * &below < int(expected_square));
            assert!(&radius * &radius >= int(expected_square));
            assert!(radius >= previous);
            previous = radius;
        }
    }
    let zero = [r(0, 1), r(0, 1), r(0, 1)];
    assert_eq!(vector_radius(&zero, Axis3::X, &r(0, 1)).unwrap(), r(0, 1));
}

#[test]
fn vector_radius_keeps_the_smaller_admitted_root_across_grids() {
    let grid = BigRational::new(1.into(), BigInt::from(1) << ROOT_BITS);
    // The smaller root rounds above the larger root, which fits after reduction.
    let expected = int(1_i128 << 97) + int(4) * &grid;
    let larger = from_big(&expected);
    let smaller = from_big(&(&expected - &grid));
    assert!(big(&round_outward(&smaller).unwrap()) > expected);
    for (separate, joint) in [(&larger, &smaller), (&smaller, &larger)] {
        let components = [r(0, 1), separate.clone(), r(0, 1)];
        assert_eq!(
            big(&vector_radius(&components, Axis3::X, joint).unwrap()),
            expected
        );
    }
}

/// `N_a` is the least natural with `K L_a < 2 (157/50) (N_a + 1)`, and every
/// lattice mode with `|kappa_l| <= K` under either pinned `pi` lies in the
/// box.
#[test]
fn the_box_holds_every_lattice_mode_within_the_cutoff() {
    let problem = problem();
    let lattice = SupportLattice::new(&problem, 4).unwrap();
    let lengths = problem
        .lengths()
        .map(|x| big(&CertificateRational::exact(x)));
    let check = |k: &BigRational, n: i128, a: usize| {
        k * &lengths[a] < int(2) * int(157) / int(50) * int(n + 1)
    };
    for cutoff in [r(60, 1), r(50, 1), r(90, 1), r(377, 7)] {
        let plan = RowPlan::new(&problem, cutoff.clone()).unwrap();
        let n = plan.half_widths().map(i64::from);
        let k = big(&cutoff);
        for (a, half) in n.into_iter().enumerate() {
            assert!(check(&k, i128::from(half), a));
            assert!(half == 0 || !check(&k, i128::from(half) - 1, a));
        }
        // `sum_a (l_a/L_a)^2 = sum_a (c_a l_a)^2/30^2` with `c = (15, 10, 6)`.
        for pi in [pinned_pi_lower(), pinned_pi_upper()] {
            let pi = big(&pi);
            let threshold = &k * &k * int(900) / (int(4) * &pi * &pi);
            let wide = n.map(|x| x + 3);
            for l0 in -wide[0]..=wide[0] {
                for l1 in -wide[1]..=wide[1] {
                    for l2 in -wide[2]..=wide[2] {
                        let l = [l0, l1, l2];
                        let inside = (0..3).all(|a| l[a].abs() <= n[a]);
                        if inside || !lattice.contains(l).unwrap() {
                            continue;
                        }
                        let g = [15 * l0, 10 * l1, 6 * l2];
                        let square = i128::from(g[0] * g[0] + g[1] * g[1] + g[2] * g[2]);
                        assert!(int(square) > threshold, "{l:?} below K = {cutoff}");
                    }
                }
            }
        }
    }
}

#[test]
fn plan_refusals() {
    let problem = problem();
    for cutoff in [r(0, 1), r(-1, 2)] {
        assert_eq!(
            RowPlan::new(&problem, cutoff).unwrap_err(),
            CertificateRefusal::NonPositiveCutoff
        );
    }
    assert_eq!(
        RowPlan::new(&problem, r(10_000, 1)).unwrap_err(),
        CertificateRefusal::RowWork
    );
    assert_eq!(
        RowPlan::new(&problem, r(60, 1)).unwrap().half_widths(),
        [19, 28, 47]
    );
}

#[test]
fn kernel_refusals() {
    let tables = || [vec![[0, 0]; 11], vec![[0, 0]; 11]];
    let base = synthetic(0, 0, vec![[1, 0, 0]], vec![[[0; 4]; 3]], tables(), 0);
    super::kernel::check(&base).unwrap();
    // The work cap is checked before any enumeration: `601^3 2 > 2^28`.
    let mut wide = base.clone();
    wide.half = [300, 300, 300];
    wide.extent = [301, 301];
    wide.sinc = [vec![[0, 0]; 603], vec![[0, 0]; 603]];
    assert_eq!(
        super::kernel::evaluate(&wide).unwrap_err(),
        CertificateRefusal::RowWork
    );
    // A tangent carries no pressure: `601^3 < 2^28`.
    wide.component = 1;
    super::kernel::check(&wide).unwrap();
    wide.half[0] = ROW_BOX + 1;
    assert_eq!(
        super::kernel::check(&wide).unwrap_err(),
        CertificateRefusal::Capacity
    );
    let mut short = base.clone();
    short.sinc[0].pop();
    assert_eq!(
        super::kernel::check(&short).unwrap_err(),
        CertificateRefusal::Capacity
    );
    let mut far = base.clone();
    far.support = vec![[4, 0, 0]];
    far.extent = [5, 5];
    // `|l_a + m_a|` reaches 6 on the axis: allowed; on a tangent it must fit the table.
    super::kernel::check(&far).unwrap();
    far.support = vec![[0, 4, 0]];
    assert_eq!(
        super::kernel::check(&far).unwrap_err(),
        CertificateRefusal::Capacity
    );
    let mut loud = base.clone();
    loud.values = vec![[[1 << 57, 1 << 57, 0, 0], [0; 4], [0; 4]]];
    assert_eq!(
        super::kernel::check(&loud).unwrap_err(),
        CertificateRefusal::Capacity
    );
    // A row endpoint beyond `2^59` is refused before projection.
    let mut steep = synthetic(
        0,
        1,
        Vec::new(),
        Vec::new(),
        [vec![[ONE as i64; 2]; 11], vec![[ONE as i64; 2]; 11]],
        1 << 56,
    );
    steep.scale = [1 << 17, 1 << 17, 1 << 17];
    let products = sinc_products(&steep);
    super::kernel::check(&steep).unwrap();
    assert_eq!(
        mode_bound(&steep, &products, [2, 0, 0]).unwrap_err(),
        CertificateRefusal::Capacity
    );
}

/// Every size a frame's tables depend on is refused before allocation: a
/// support mode at `2^30` would ask for a 34 GB sinc table.
#[test]
fn shapes_are_refused_before_any_table() {
    let shape = super::kernel::shape;
    let far = [[0, 1 << 30, 0]];
    assert_eq!(
        shape(0, 0, [2, 2, 2], [1, 1, 1], &far).unwrap_err(),
        CertificateRefusal::Capacity
    );
    // Within the frequency cap, but `(2^20 + 5)(5) > 2^20` products.
    let wide = [[0, 1 << 19, 0]];
    assert_eq!(
        shape(0, 0, [2, 2, 2], [1, 1, 1], &wide).unwrap_err(),
        CertificateRefusal::Capacity
    );
    assert_eq!(
        shape(0, 0, [2, 2, 2], [1, 1, 1], &[[0, 4, 0]]).unwrap(),
        [6, 2]
    );
    assert_eq!(
        shape(0, 0, [300, 300, 300], [1, 1, 1], &[[1, 0, 0]]).unwrap_err(),
        CertificateRefusal::RowWork
    );
    assert_eq!(
        shape(0, 1, [300, 300, 300], [1, 1, 1], &[]).unwrap(),
        [300, 300]
    );
    let many = vec![[0_i64; 3]; super::kernel::ROW_SUPPORT + 1];
    assert_eq!(
        shape(0, 0, [2, 2, 2], [1, 1, 1], &many).unwrap_err(),
        CertificateRefusal::Capacity
    );
}

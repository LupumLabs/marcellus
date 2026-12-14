use navier::cartesian::{
    RT0_FACTOR_SCALE, RT0_SQUARED_MISMATCH_DENOMINATOR, RT0_WITNESS_SCORE_DENOMINATOR,
    RT0_WORD_SCALE, Rt0Faces, Rt0Patch, Rt0PatchData, Rt0RepairBudget, Rt0RepairRefusal,
    Rt0RepairRequest, Rt0WeakWitness, verify_rt0_repair,
};
use proptest::prelude::*;

const D: i32 = RT0_WORD_SCALE;

const fn faces(west: i32, east: i32, south: i32, north: i32) -> Rt0Faces {
    Rt0Faces {
        west,
        east,
        south,
        north,
    }
}

const fn uniform(x: i32, y: i32) -> Rt0Patch {
    Rt0Patch {
        coarse: faces(x, x, y, y),
        lower_left: faces(x, x, y, y),
        lower_right: faces(x, x, y, y),
        upper_right: faces(x, x, y, y),
        upper_left: faces(x, x, y, y),
    }
}

const fn uniform_data(x: i32, y: i32) -> Rt0PatchData {
    Rt0PatchData {
        coarse_source: 0,
        lower_left_source: 0,
        lower_right_source: 0,
        upper_right_source: 0,
        upper_left_source: 0,
        coarse_west: x,
        coarse_south: y,
        coarse_north: y,
        lower_right_east: x,
        upper_right_east: x,
        lower_left_south: y,
        lower_right_south: y,
        upper_left_north: y,
        upper_right_north: y,
    }
}

const fn tent(amplitude: i32) -> Rt0Patch {
    Rt0Patch {
        lower_left: faces(0, amplitude, 0, -amplitude),
        lower_right: faces(amplitude, 0, 0, amplitude),
        upper_right: faces(-amplitude, 0, amplitude, 0),
        upper_left: faces(0, -amplitude, -amplitude, 0),
        coarse: faces(0, 0, 0, 0),
    }
}

const fn horizontal_witness(amplitude: i32) -> Rt0Patch {
    Rt0Patch {
        coarse: faces(0, amplitude, 0, 0),
        lower_left: faces(amplitude, amplitude, 0, 0),
        lower_right: faces(amplitude, 0, 0, 0),
        upper_right: faces(amplitude, 0, 0, 0),
        upper_left: faces(amplitude, amplitude, 0, 0),
    }
}

const fn absolute(max_squared_numerator: u128) -> Rt0RepairBudget {
    Rt0RepairBudget::Absolute {
        max_squared_numerator,
    }
}

const fn relative(factor: u16, witness_amplitude: i32) -> Rt0RepairBudget {
    Rt0RepairBudget::Relative {
        factor,
        witness_amplitude,
    }
}

#[test]
fn relative_budget_checks_the_submitted_candidate_against_the_same_data() {
    let request = Rt0RepairRequest {
        data: uniform_data(0, 0),
        target: Rt0Patch {
            lower_left: faces(D, D, 0, 0),
            ..uniform(0, 0)
        },
        candidate: tent(3 * D / 16),
        budget: relative(2 * RT0_FACTOR_SCALE, D / 4),
    };
    let accepted = verify_rt0_repair(request).unwrap();
    assert_eq!(accepted.request(), &request);
    assert_eq!(
        accepted.squared_mismatch_numerator(),
        29 * RT0_SQUARED_MISMATCH_DENOMINATOR / 128
    );

    let sweep = Rt0RepairRequest {
        candidate: tent(3 * D / 4),
        ..request
    };
    assert_eq!(
        verify_rt0_repair(sweep),
        Err(Rt0RepairRefusal::InsufficientRelativeEvidence)
    );
    let sweep_cost = 7 * RT0_SQUARED_MISMATCH_DENOMINATOR / 16;
    assert_eq!(
        verify_rt0_repair(Rt0RepairRequest {
            budget: absolute(sweep_cost),
            ..sweep
        })
        .unwrap()
        .squared_mismatch_numerator(),
        sweep_cost
    );
    assert_eq!(
        verify_rt0_repair(Rt0RepairRequest {
            budget: relative(2 * RT0_FACTOR_SCALE, -D / 4),
            ..request
        }),
        Err(Rt0RepairRefusal::InsufficientRelativeEvidence)
    );
}

#[test]
fn relative_equality_and_zero_mismatch_are_inclusive() {
    let request = Rt0RepairRequest {
        data: uniform_data(0, 0),
        target: horizontal_witness(D),
        candidate: uniform(0, 0),
        budget: relative(RT0_FACTOR_SCALE, D),
    };
    assert_eq!(
        verify_rt0_repair(request)
            .unwrap()
            .squared_mismatch_numerator(),
        RT0_SQUARED_MISMATCH_DENOMINATOR
    );
    assert_eq!(
        verify_rt0_repair(Rt0RepairRequest {
            budget: relative(RT0_FACTOR_SCALE - 1, D),
            ..request
        }),
        Err(Rt0RepairRefusal::InsufficientRelativeEvidence)
    );
    assert_eq!(
        verify_rt0_repair(Rt0RepairRequest {
            target: request.candidate,
            budget: relative(0, i32::MIN),
            ..request
        })
        .unwrap()
        .squared_mismatch_numerator(),
        0
    );
}

#[test]
fn relative_dual_uses_the_prescribed_nonzero_sources() {
    let request = Rt0RepairRequest {
        data: Rt0PatchData {
            coarse_source: D,
            lower_right_source: -2 * D,
            upper_right_source: -2 * D,
            ..uniform_data(0, 0)
        },
        target: horizontal_witness(2 * D),
        // The unit witness plus a homogeneous tent.
        candidate: Rt0Patch {
            lower_left: faces(D, 2 * D, 0, -D),
            lower_right: faces(2 * D, 0, 0, D),
            upper_right: faces(0, 0, D, 0),
            upper_left: faces(D, 0, -D, 0),
            ..horizontal_witness(D)
        },
        budget: relative(RT0_FACTOR_SCALE, D),
    };

    let exact = 5 * RT0_SQUARED_MISMATCH_DENOMINATOR / 3;
    let absolute = Rt0RepairRequest {
        budget: absolute(exact),
        ..request
    };
    let certificate = verify_rt0_repair(absolute).unwrap();
    assert_eq!(certificate.request(), &absolute);
    assert_eq!(certificate.squared_mismatch_numerator(), exact);

    // The squared weak optimum is one. A dual score against the target alone is three.
    assert_eq!(
        verify_rt0_repair(request),
        Err(Rt0RepairRefusal::InsufficientRelativeEvidence)
    );
}

#[test]
fn incompatible_sources_or_exterior_normals_cannot_be_certified() {
    let candidate = Rt0Patch {
        coarse: faces(2 * D, 3 * D, -3 * D, -D),
        lower_left: faces(3 * D, 7 * D / 2, -3 * D, -2 * D),
        lower_right: faces(7 * D / 2, 4 * D, -3 * D, -2 * D),
        upper_right: faces(7 * D / 2, 4 * D, -2 * D, -D),
        upper_left: faces(3 * D, 7 * D / 2, -2 * D, -D),
    };
    let data = Rt0PatchData {
        coarse_source: 3 * D,
        lower_left_source: 3 * D,
        lower_right_source: 3 * D,
        upper_right_source: 3 * D,
        upper_left_source: 3 * D,
        coarse_west: 2 * D,
        coarse_south: -3 * D,
        coarse_north: -D,
        lower_right_east: 4 * D,
        upper_right_east: 4 * D,
        lower_left_south: -3 * D,
        lower_right_south: -3 * D,
        upper_left_north: -D,
        upper_right_north: -D,
    };
    let request = Rt0RepairRequest {
        data,
        target: candidate,
        candidate,
        budget: absolute(0),
    };
    assert_eq!(verify_rt0_repair(request).unwrap().request(), &request);
    for invalid in [
        Rt0PatchData {
            coarse_source: data.coarse_source + 1,
            ..data
        },
        Rt0PatchData {
            lower_left_source: data.lower_left_source + 1,
            ..data
        },
        Rt0PatchData {
            lower_right_source: data.lower_right_source + 1,
            ..data
        },
        Rt0PatchData {
            upper_right_source: data.upper_right_source + 1,
            ..data
        },
        Rt0PatchData {
            upper_left_source: data.upper_left_source + 1,
            ..data
        },
        Rt0PatchData {
            coarse_west: data.coarse_west + 1,
            ..data
        },
        Rt0PatchData {
            coarse_south: data.coarse_south + 1,
            ..data
        },
        Rt0PatchData {
            coarse_north: data.coarse_north + 1,
            ..data
        },
        Rt0PatchData {
            lower_right_east: data.lower_right_east + 1,
            ..data
        },
        Rt0PatchData {
            upper_right_east: data.upper_right_east + 1,
            ..data
        },
        Rt0PatchData {
            lower_left_south: data.lower_left_south + 1,
            ..data
        },
        Rt0PatchData {
            lower_right_south: data.lower_right_south + 1,
            ..data
        },
        Rt0PatchData {
            upper_left_north: data.upper_left_north + 1,
            ..data
        },
        Rt0PatchData {
            upper_right_north: data.upper_right_north + 1,
            ..data
        },
    ] {
        assert_eq!(
            verify_rt0_repair(Rt0RepairRequest {
                data: invalid,
                ..request
            }),
            Err(Rt0RepairRefusal::InadmissibleCandidate),
            "{invalid:?}"
        );
    }
}

#[test]
fn each_interface_is_checked_even_when_all_sources_and_exterior_normals_match() {
    let zero = uniform(0, 0);
    let mut parts = [zero; 6];
    let mut data = [uniform_data(0, 0); 6];
    parts[0].lower_left.west = 1;
    data[0].lower_left_source = -2;
    parts[1].upper_left.west = 1;
    data[1].upper_left_source = -2;
    parts[2].lower_left.east = 1;
    data[2].lower_left_source = 2;
    parts[3].upper_left.east = 1;
    data[3].upper_left_source = 2;
    parts[4].lower_left.north = 1;
    data[4].lower_left_source = 2;
    parts[5].lower_right.north = 1;
    data[5].lower_right_source = 2;
    for (candidate, data) in parts.into_iter().zip(data) {
        assert_eq!(
            verify_rt0_repair(Rt0RepairRequest {
                data,
                target: candidate,
                candidate,
                budget: absolute(0),
            }),
            Err(Rt0RepairRefusal::InadmissibleCandidate),
            "{candidate:?}"
        );
    }
}

fn constant_mismatch(x: i32, y: i32, target_x: i32, target_y: i32) {
    let dx = i128::from(target_x) - i128::from(x);
    let dy = i128::from(target_y) - i128::from(y);
    // The patch has area two and the pointwise mismatch is constant.
    let exact = 24 * (dx.unsigned_abs().pow(2) + dy.unsigned_abs().pow(2));
    let request = Rt0RepairRequest {
        data: uniform_data(x, y),
        target: uniform(target_x, target_y),
        candidate: uniform(x, y),
        budget: absolute(exact),
    };
    let certificate = verify_rt0_repair(request).unwrap();
    assert_eq!(certificate.request(), &request);
    assert_eq!(certificate.squared_mismatch_numerator(), exact);
    if exact > 0 {
        assert_eq!(
            verify_rt0_repair(Rt0RepairRequest {
                budget: absolute(exact - 1),
                ..request
            }),
            Err(Rt0RepairRefusal::OverAbsoluteBudget)
        );
    }
}

#[test]
fn opposite_extreme_words_remain_exact() {
    constant_mismatch(i32::MIN, i32::MAX, i32::MAX, i32::MIN);
}

proptest! {
    #[test]
    fn exact_absolute_budget_on_constant_fields(x: i32, y: i32, target_x: i32, target_y: i32) {
        constant_mismatch(x, y, target_x, target_y);
    }
}

const fn witnessed(factor: u16, nodes: [[i32; 5]; 7]) -> Rt0RepairBudget {
    Rt0RepairBudget::Witnessed {
        factor,
        witness: Rt0WeakWitness { nodes },
    }
}

/// Boole weights over `90`, exact up to degree five on the unit interval.
const BOOLE: [i128; 5] = [7, 32, 12, 32, 7];

/// `L_k'(m / 4)` for the quadratic Lagrange basis at `0, 1/2, 1`.
fn basis_slope(k: usize, m: i128) -> i128 {
    [m - 3, 4 - 2 * m, m - 1][k]
}

/// `8 L_k(m / 4)`.
fn basis_value(k: usize, m: i128) -> i128 {
    [(4 - m) * (2 - m), 2 * m * (4 - m), m * (m - 2)][k]
}

fn cells(p: Rt0Patch) -> [Rt0Faces; 5] {
    [
        p.coarse,
        p.lower_left,
        p.lower_right,
        p.upper_right,
        p.upper_left,
    ]
}

/// The score `5L − E` by Boole quadrature of the pointwise gradient and RT₀ field on each
/// scalar rectangle, independent of the verifier's mass forms.
pub(crate) fn oracle_score(target: Rt0Patch, candidate: Rt0Patch, nodes: [[i32; 5]; 7]) -> i128 {
    let (target, candidate) = (cells(target), cells(candidate));
    let difference = |cell: usize| {
        let (q, c) = (target[cell], candidate[cell]);
        [
            i128::from(q.west) - i128::from(c.west),
            i128::from(q.east) - i128::from(c.east),
            i128::from(q.south) - i128::from(c.south),
            i128::from(q.north) - i128::from(c.north),
        ]
    };
    // Column, row, flux cell, and the rectangle's place in that cell's height.
    let rectangles = [
        (0, 0, 0, 0),
        (0, 1, 0, 1),
        (1, 0, 1, 2),
        (1, 1, 4, 2),
        (2, 0, 2, 2),
        (2, 1, 3, 2),
    ];
    let (mut load, mut energy) = (0_i128, 0_i128);
    for (a, b, cell, place) in rectangles {
        let [west, east, south, north] = difference(cell);
        // Twice the width, and the energy weights 2k/h and 2h/k with height k = 1/2.
        let (double_width, x_weight, y_weight) = if a == 0 { (2, 1, 4) } else { (1, 2, 2) };
        for (s, weight_x) in (0_i128..).zip(BOOLE) {
            for (t, weight_y) in (0_i128..).zip(BOOLE) {
                let (mut slope_x, mut slope_y) = (0, 0);
                for k in 0..3 {
                    for l in 0..3 {
                        let node = i128::from(nodes[2 * a + k][2 * b + l]);
                        slope_x += node * basis_slope(k, s) * basis_value(l, t);
                        slope_y += node * basis_value(k, s) * basis_slope(l, t);
                    }
                }
                // Eight times the RT₀ field at the quadrature node.
                let flux_x = 2 * (west * (4 - s) + east * s);
                let flux_y = match place {
                    0 => south * (8 - t) + north * t,
                    1 => south * (4 - t) + north * (4 + t),
                    _ => 2 * (south * (4 - t) + north * t),
                };
                let weight = weight_x * weight_y;
                load += weight * (flux_x * slope_x + double_width * flux_y * slope_y);
                energy += weight * (x_weight * slope_x * slope_x + y_weight * slope_y * slope_y);
            }
        }
    }
    let numerator = 2 * load - energy;
    assert_eq!(numerator % 5760, 0, "the score is integral");
    numerator / 5760
}

fn oracle_mismatch(target: Rt0Patch, candidate: Rt0Patch) -> i128 {
    let segment = |x: i128, y: i128| x * x + x * y + y * y;
    let weights = [4, 1, 1, 1, 1];
    cells(target)
        .into_iter()
        .zip(cells(candidate))
        .zip(weights)
        .map(|((q, c), weight)| {
            let d = |a: i32, b: i32| i128::from(a) - i128::from(b);
            weight
                * (segment(d(q.west, c.west), d(q.east, c.east))
                    + segment(d(q.south, c.south), d(q.north, c.north)))
        })
        .sum()
}

/// The verifier's decision for an admitted candidate under a witnessed budget.
fn oracle_accepts(request: Rt0RepairRequest) -> bool {
    let Rt0RepairBudget::Witnessed { factor, witness } = request.budget else {
        unreachable!("witnessed budgets only")
    };
    let score = oracle_score(request.target, request.candidate, witness.nodes);
    let mismatch = oracle_mismatch(request.target, request.candidate);
    mismatch * 15 * 256 * 256 <= i128::from(factor).pow(2) * score.max(0)
}

/// Data that admits the candidate exactly.
fn data_of(c: Rt0Patch) -> Rt0PatchData {
    let net = |f: Rt0Faces| f.east - f.west + f.north - f.south;
    Rt0PatchData {
        coarse_source: net(c.coarse),
        lower_left_source: 2 * net(c.lower_left),
        lower_right_source: 2 * net(c.lower_right),
        upper_right_source: 2 * net(c.upper_right),
        upper_left_source: 2 * net(c.upper_left),
        coarse_west: c.coarse.west,
        coarse_south: c.coarse.south,
        coarse_north: c.coarse.north,
        lower_right_east: c.lower_right.east,
        upper_right_east: c.upper_right.east,
        lower_left_south: c.lower_left.south,
        lower_right_south: c.lower_right.south,
        upper_left_north: c.upper_left.north,
        upper_right_north: c.upper_right.north,
    }
}

/// Glue twenty free face words into a candidate whose six interfaces match.
fn glued(words: [i32; 20]) -> Rt0Patch {
    let mut p = Rt0Patch {
        coarse: faces(words[0], words[1], words[2], words[3]),
        lower_left: faces(words[4], words[5], words[6], words[7]),
        lower_right: faces(words[8], words[9], words[10], words[11]),
        upper_right: faces(words[12], words[13], words[14], words[15]),
        upper_left: faces(words[16], words[17], words[18], words[19]),
    };
    p.lower_left.west = p.coarse.east;
    p.upper_left.west = p.coarse.east;
    p.lower_right.west = p.lower_left.east;
    p.upper_right.west = p.upper_left.east;
    p.upper_left.south = p.lower_left.north;
    p.upper_right.south = p.lower_right.north;
    p
}

fn check_witnessed(request: Rt0RepairRequest) -> bool {
    let accepts = oracle_accepts(request);
    let mismatch = u128::try_from(oracle_mismatch(request.target, request.candidate)).unwrap();
    match verify_rt0_repair(request) {
        Ok(certificate) => {
            assert!(accepts, "{request:?}");
            assert_eq!(certificate.request(), &request);
            assert_eq!(certificate.squared_mismatch_numerator(), mismatch);
        }
        Err(refusal) => {
            assert!(!accepts, "{request:?}");
            assert_eq!(refusal, Rt0RepairRefusal::InsufficientRelativeEvidence);
        }
    }
    accepts
}

/// Cell centres `(y_c, x_c)` in face words. Their patch has squared mismatch `25/8`.
const XY: Rt0Patch = Rt0Patch {
    coarse: faces(D / 2, D / 2, D / 2, D / 2),
    lower_left: faces(D / 4, D / 4, 5 * D / 4, 5 * D / 4),
    lower_right: faces(D / 4, D / 4, 7 * D / 4, 7 * D / 4),
    upper_right: faces(3 * D / 4, 3 * D / 4, 7 * D / 4, 7 * D / 4),
    upper_left: faces(3 * D / 4, 3 * D / 4, 5 * D / 4, 5 * D / 4),
};

/// The frozen witness `x, 1, 4 − 2x` at amplitude `5/8`, constant in y.
const FROZEN: [[i32; 5]; 7] = [
    [0; 5], [5120; 5], [20480; 5], [30720; 5], [40960; 5], [48640; 5], [51200; 5],
];

/// The rounded optimal biquadratic witness for `XY`.
const OPTIMAL: [[i32; 5]; 7] = [
    [-142514, -133286, -124654, -116022, -106795],
    [-126138, -117766, -108270, -98774, -90402],
    [-118756, -104900, -91886, -78872, -65016],
    [-122005, -102325, -83694, -65063, -45384],
    [-122654, -98867, -75502, -52137, -28351],
    [-122434, -94482, -67310, -40139, -12187],
    [-118236, -90121, -59118, -28115, 0],
];

#[test]
fn witnessed_budgets_on_the_cell_centre_field() {
    let request = Rt0RepairRequest {
        data: uniform_data(0, 0),
        target: XY,
        candidate: uniform(0, 0),
        budget: witnessed(725, FROZEN),
    };
    assert_eq!(oracle_mismatch(XY, uniform(0, 0)), 161_061_273_600);
    assert_eq!(oracle_score(XY, uniform(0, 0), FROZEN), 15 * 20_132_659_200);
    assert_eq!(oracle_score(XY, uniform(0, 0), OPTIMAL), 2_349_029_150_028);
    let certificate = verify_rt0_repair(request).unwrap();
    assert_eq!(certificate.squared_mismatch_numerator(), 161_061_273_600);
    // The frozen witness needs squared factor 8, the optimal one about 1.03.
    for (factor, nodes, accepts) in [
        (725, FROZEN, true),
        (724, FROZEN, false),
        (260, OPTIMAL, true),
        (259, OPTIMAL, false),
    ] {
        let request = Rt0RepairRequest {
            budget: witnessed(factor, nodes),
            ..request
        };
        assert_eq!(check_witnessed(request), accepts, "{factor}");
    }
    // The fixed witness at the same amplitude scores the same.
    assert_eq!(
        verify_rt0_repair(Rt0RepairRequest {
            budget: relative(725, 40960),
            ..request
        })
        .map(|c| c.squared_mismatch_numerator()),
        Ok(161_061_273_600)
    );
}

/// `y` at amplitude `a` in nodal words.
fn vertical_witness(a: i32) -> [[i32; 5]; 7] {
    [[0, a * D / 4, a * D / 2, 3 * a * D / 4, a * D]; 7]
}

#[test]
fn witnessed_boundary_zero_witness_and_sign_of_the_score() {
    let request = Rt0RepairRequest {
        data: uniform_data(0, 0),
        target: uniform(0, D),
        candidate: uniform(0, 0),
        budget: witnessed(RT0_FACTOR_SCALE, vertical_witness(1)),
    };
    let mismatch = oracle_mismatch(request.target, request.candidate);
    // The witness y scores exactly the mismatch, so factor one is the boundary.
    assert_eq!(
        oracle_score(request.target, request.candidate, vertical_witness(1)),
        15 * mismatch
    );
    assert_eq!(
        u128::try_from(15 * mismatch).unwrap() * RT0_SQUARED_MISMATCH_DENOMINATOR,
        u128::try_from(mismatch).unwrap() * RT0_WITNESS_SCORE_DENOMINATOR
    );
    assert!(check_witnessed(request));
    // Twice y scores zero, larger or reversed amplitudes score below zero.
    for (factor, amplitude, sign) in [
        (RT0_FACTOR_SCALE - 1, 1, 1),
        (u16::MAX, 2, 0),
        (u16::MAX, 3, -1),
        (u16::MAX, -1, -1),
        (u16::MAX, 0, 0),
    ] {
        let request = Rt0RepairRequest {
            budget: witnessed(factor, vertical_witness(amplitude)),
            ..request
        };
        let score = oracle_score(
            request.target,
            request.candidate,
            vertical_witness(amplitude),
        );
        assert_eq!(score.signum(), sign, "{amplitude}");
        assert!(!check_witnessed(request), "{amplitude}");
    }
    // A zero witness scores zero and certifies only a zero mismatch.
    assert!(check_witnessed(Rt0RepairRequest {
        target: request.candidate,
        budget: witnessed(0, [[0; 5]; 7]),
        ..request
    }));
    // The score is clipped at zero, not compared signed: with zero mismatch a nonconstant
    // grid scores below zero and still passes.
    let clipped = Rt0RepairRequest {
        target: request.candidate,
        budget: witnessed(RT0_FACTOR_SCALE, vertical_witness(3)),
        ..request
    };
    assert!(oracle_score(clipped.target, clipped.candidate, vertical_witness(3)) < 0);
    assert!(check_witnessed(clipped));
}

#[test]
fn witnessed_extreme_words_remain_exact() {
    let mut nodes = [[i32::MAX; 5]; 7];
    for (i, row) in nodes.iter_mut().enumerate() {
        for (j, node) in row.iter_mut().enumerate() {
            if (i + j) % 2 == 0 {
                *node = i32::MIN;
            }
        }
    }
    let candidate = uniform(i32::MIN, i32::MIN);
    for (target, nodes) in [
        (uniform(i32::MAX, i32::MAX), nodes),
        (uniform(i32::MAX, i32::MIN), [[i32::MIN; 5]; 7]),
        (uniform(i32::MIN, i32::MAX), FROZEN),
    ] {
        check_witnessed(Rt0RepairRequest {
            data: data_of(candidate),
            target,
            candidate,
            budget: witnessed(u16::MAX, nodes),
        });
    }
}

fn node_grid() -> impl Strategy<Value = [[i32; 5]; 7]> {
    proptest::array::uniform7(proptest::array::uniform5(any::<i32>()))
}

proptest! {
    #[test]
    fn witnessed_budget_matches_the_quadrature_oracle(
        words in proptest::array::uniform20(-(1_i32 << 27)..(1_i32 << 27)),
        target in proptest::array::uniform20(any::<i32>()),
        nodes in node_grid(),
        factor: u16,
    ) {
        let candidate = glued(words);
        check_witnessed(Rt0RepairRequest {
            data: data_of(candidate),
            target: glued(target),
            candidate,
            budget: witnessed(factor, nodes),
        });
    }

    #[test]
    fn witnessed_budget_matches_the_oracle_near_good_witnesses(
        words in proptest::array::uniform20(-(1_i32 << 20)..(1_i32 << 20)),
        noise in proptest::array::uniform7(proptest::array::uniform5(-64_i32..64)),
        amplitude in -4_i32..5,
        factor in 200_u16..1000,
    ) {
        let candidate = glued(words);
        let mut target = candidate;
        for (t, x) in [&mut target.coarse, &mut target.lower_left, &mut target.lower_right,
            &mut target.upper_right, &mut target.upper_left].into_iter().zip(cells(XY)) {
            t.west += x.west; t.east += x.east; t.south += x.south; t.north += x.north;
        }
        let mut nodes = OPTIMAL;
        for (row, noise) in nodes.iter_mut().zip(noise) {
            for (node, noise) in row.iter_mut().zip(noise) {
                *node = *node * amplitude / 4 + noise;
            }
        }
        check_witnessed(Rt0RepairRequest {
            data: data_of(candidate),
            target,
            candidate,
            budget: witnessed(factor, nodes),
        });
    }
}

#[test]
fn near_good_witnesses_reach_both_outcomes() {
    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    let mut next = |bound: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % bound
    };
    let (mut accepted, mut refused) = (0, 0);
    for _ in 0..64 {
        let factor = 240 + next(40) as u16;
        let mut nodes = OPTIMAL;
        for node in nodes.iter_mut().flatten() {
            *node += next(2049) as i32 - 1024;
        }
        let request = Rt0RepairRequest {
            data: uniform_data(0, 0),
            target: XY,
            candidate: uniform(0, 0),
            budget: witnessed(factor, nodes),
        };
        if check_witnessed(request) {
            accepted += 1;
        } else {
            refused += 1;
        }
    }
    assert!(accepted > 0 && refused > 0, "{accepted} {refused}");
}

#[test]
fn a_one_word_mismatch_refuses_the_zero_and_single_node_grids() {
    // The fixed witness pairs to 3 here, so no integer amplitude has a positive dual. The zero
    // grid and every grid with one node at plus or minus one word also score at most zero.
    let request = Rt0RepairRequest {
        data: uniform_data(0, 0),
        target: Rt0Patch {
            lower_left: faces(1, 0, 0, 0),
            ..uniform(0, 0)
        },
        candidate: uniform(0, 0),
        budget: witnessed(u16::MAX, [[0; 5]; 7]),
    };
    for amplitude in [-1, 0, 1, i32::MAX] {
        assert_eq!(
            verify_rt0_repair(Rt0RepairRequest {
                budget: relative(u16::MAX, amplitude),
                ..request
            }),
            Err(Rt0RepairRefusal::InsufficientRelativeEvidence)
        );
    }
    assert!(!check_witnessed(request));
    for i in 0..7 {
        for j in 0..5 {
            for value in [-1, 1] {
                let mut nodes = [[0; 5]; 7];
                nodes[i][j] = value;
                assert!(!check_witnessed(Rt0RepairRequest {
                    budget: witnessed(u16::MAX, nodes),
                    ..request
                }));
            }
        }
    }
    // Six words are certified by the grid that is one at x > 1 and at x = 1 above y = 1/2.
    let mut step = [[1; 5]; 7];
    step[0] = [0; 5];
    step[1] = [0; 5];
    step[2] = [0, 0, 0, 1, 1];
    let request = Rt0RepairRequest {
        target: Rt0Patch {
            lower_left: faces(6, 0, 0, 0),
            ..uniform(0, 0)
        },
        ..request
    };
    assert_eq!(oracle_score(request.target, request.candidate, step), 88);
    assert!(check_witnessed(Rt0RepairRequest {
        budget: witnessed(635, step),
        ..request
    }));
    assert!(!check_witnessed(Rt0RepairRequest {
        budget: witnessed(634, step),
        ..request
    }));
}

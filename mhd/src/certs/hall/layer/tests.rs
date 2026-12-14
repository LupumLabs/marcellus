use super::*;
use num_bigint::{BigInt, BigUint};
use proptest::prelude::*;

const ZERO: Layer = Layer {
    material: 1,
    initial_y: 0,
    initial_z: 0,
    trial_y: 0,
    trial_z: 0,
};
const STEP: Parameters = Parameters {
    numerator: 1,
    denominator: 3,
    guide: 0,
    aspect: 1,
};

#[test]
fn reject_degenerate_inputs_before_arithmetic() {
    assert_eq!(produce(STEP, &[]), Err(Rejection::Domain));
    for p in [
        Parameters {
            denominator: 0,
            ..STEP
        },
        Parameters { aspect: 0, ..STEP },
    ] {
        assert_eq!(produce(p, &[ZERO]), Err(Rejection::Domain));
    }
}

#[test]
fn strict_margin_and_aspect_are_observable_even_at_an_exact_root() {
    let line = [
        Layer {
            trial_y: 1,
            initial_y: 1,
            ..ZERO
        },
        ZERO,
        ZERO,
    ];
    assert_eq!(produce(STEP, &line), Err(Rejection::Margin));
    let p = Parameters {
        denominator: 4,
        ..STEP
    };
    assert_eq!(
        produce(p, &line),
        Ok(Bounds {
            residual_sq: 0,
            radius: 0,
            jump_y: 8,
            jump_z: 0,
            margin: 8,
        })
    );
    assert_eq!(
        produce(Parameters { aspect: 2, ..p }, &line),
        Err(Rejection::Margin)
    );
}

#[test]
fn zero_trial_stress_can_hide_negative_work_at_the_solution() {
    // HallLayer.Obstruction.trial_margin_fails gives work -8 along a curl at h=512.
    let p = Parameters {
        numerator: 64,
        denominator: 1,
        ..STEP
    };
    let line = [
        Layer {
            initial_z: -1,
            ..ZERO
        },
        ZERO,
        ZERO,
    ];
    assert_eq!(produce(p, &line), Err(Rejection::Margin));
}

#[test]
fn a_repeated_neighbor_changes_the_jump_budget() {
    let line = [(-2, 1), (-2, 1), (4, -1)].map(|(initial_y, material)| Layer {
        initial_y,
        material,
        ..ZERO
    });
    // At the exact root the first jump is 12, greater than twice ceil(√24).
    // Using factor two here would accept with q = 40.
    let p = Parameters {
        denominator: 40,
        ..STEP
    };
    assert_eq!(produce(p, &line), Err(Rejection::Margin));
    let b = produce(
        Parameters {
            denominator: 45,
            ..p
        },
        &line,
    )
    .unwrap();
    assert_eq!((b.radius, b.jump_y, b.margin), (221, 663, 72));
}

#[test]
fn distinct_neighbors_use_the_line_energy_bound() {
    let mut line = [ZERO; 4];
    line[0].initial_y = 1;
    let b = produce(
        Parameters {
            denominator: 8,
            ..STEP
        },
        &line,
    )
    .unwrap();
    assert_eq!((b.radius, b.jump_y, b.margin), (8, 16, 32));
}

#[test]
fn short_cycles_have_no_centered_current_even_with_nonzero_correction() {
    let p = Parameters {
        numerator: i16::MIN,
        denominator: 1,
        guide: i32::MIN,
        aspect: u8::MAX,
    };
    let line = [
        Layer {
            material: i16::MIN,
            initial_y: 1,
            ..ZERO
        },
        Layer {
            material: i16::MAX,
            initial_z: 1,
            ..ZERO
        },
    ];
    for n in 1..=2 {
        let b = produce(p, &line[..n]).unwrap();
        assert_eq!(b.residual_sq, n as u128);
        assert_eq!(b.radius, n as u64);
        assert_eq!((b.jump_y, b.jump_z, b.margin), (0, 0, 2));
    }
}

#[test]
fn checkerboard_is_invisible_to_current_but_charged_to_error() {
    let line = [100, -100, 100, -100].map(|trial_y| Layer { trial_y, ..ZERO });
    let exact = line.map(|s| Layer {
        initial_y: s.trial_y,
        ..s
    });
    assert_eq!(produce(STEP, &exact).unwrap().radius, 0);
    let p = Parameters {
        denominator: 10_000,
        ..STEP
    };
    let b = produce(p, &line).unwrap();
    assert_eq!(b.radius, 200 * u64::from(p.denominator));
    assert!(b.jump_y > 0 && b.jump_z > 0);
}

#[test]
fn full_width_rounding_and_both_overflow_paths() {
    let m = u128::from(u64::MAX);
    assert_eq!(ceiling(m * m), Some(u64::MAX));
    assert_eq!(ceiling(m * m + 1), None);
    assert_eq!(ceiling((m - 1).pow(2) + 1), Some(u64::MAX));
    let p = Parameters {
        guide: i32::MIN,
        numerator: i16::MIN,
        denominator: u32::MAX,
        ..STEP
    };
    let large = Layer {
        material: i16::MIN,
        trial_y: i32::MAX,
        initial_y: i32::MIN,
        ..ZERO
    };
    assert_eq!(produce(p, &[large, large]), Err(Rejection::Range));
    assert_eq!(produce(p, &[large, large, ZERO]), Err(Rejection::Range));
}

// Independent unbounded reference. Build the whole flux line before differencing.
fn reference(p: Parameters, line: &[Layer]) -> Result<Bounds, Rejection> {
    let n = line.len();
    let q = BigInt::from(p.denominator);
    let g = BigInt::from(p.numerator) * p.guide;
    let trial = |i: usize| [line[i].trial_y, line[i].trial_z];
    let flux: Vec<_> = (0..n)
        .map(|i| {
            let l = trial((i + n - 1) % n);
            let r = trial((i + 1) % n);
            [0, 1].map(|j| BigInt::from(line[i].material) * (BigInt::from(r[j]) - l[j]))
        })
        .collect();
    let mut sum = BigUint::ZERO;
    let mut jumps = [0_u128; 2];
    for (i, s) in line.iter().enumerate() {
        let next = &flux[(i + 1) % n];
        let prev = &flux[(i + n - 1) % n];
        let initial = [s.initial_y, s.initial_z];
        for j in 0..2 {
            let skew = &g * (&next[1 - j] - &prev[1 - j]);
            let r =
                &q * (BigInt::from(trial(i)[j]) - initial[j]) + if j == 0 { -skew } else { skew };
            sum += r.magnitude().pow(2);
            let jump = &next[j] - &flux[i][j];
            jumps[j] = jumps[j].max(jump.magnitude().try_into().unwrap());
        }
    }
    let floor = sum.sqrt();
    let r = &floor + u8::from(floor.pow(2) < sum);
    let radius = u64::try_from(r).map_err(|_| Rejection::Range)?;
    let k = if n <= 2 {
        0
    } else {
        line.iter()
            .map(|s| s.material.unsigned_abs())
            .max()
            .unwrap()
    };
    let [jump_y, jump_z] = jumps.map(|j| {
        u128::from(p.denominator) * j
            + (if n == 3 { 3 } else { 2 }) * u128::from(k) * u128::from(radius)
    });
    let scale = 2 * u128::from(p.denominator).pow(2);
    let loss =
        u128::from(p.numerator.unsigned_abs()) * (2 + u128::from(p.aspect)) * (jump_y + jump_z);
    if loss >= scale {
        return Err(Rejection::Margin);
    }
    Ok(Bounds {
        residual_sq: sum.try_into().unwrap(),
        radius,
        jump_y,
        jump_z,
        margin: scale - loss,
    })
}

fn layers() -> impl Strategy<Value = Layer> {
    prop_oneof![
        1 => (any::<i16>(), any::<[i32; 4]>()),
        4 => (-4_i16..=4, prop::array::uniform4(-16_i32..=16)),
    ]
    .prop_map(
        |(material, [initial_y, initial_z, trial_y, trial_z])| Layer {
            material,
            initial_y,
            initial_z,
            trial_y,
            trial_z,
        },
    )
}

proptest! {
    #[test]
    fn matches_exact_line_and_periodic_rotations(
        line in prop::collection::vec(layers(), 1..=20),
        step in prop_oneof![
            1 => (any::<i16>(), any::<i32>(), 1_u8..=u8::MAX),
            5 => (-3_i16..=3, -50_i32..=50, 1_u8..=4),
        ],
        denominator in 1_u32..=u32::MAX,
        offset in any::<usize>(),
    ) {
        let (numerator, guide, aspect) = step;
        let p = Parameters { numerator, denominator, guide, aspect };
        let expected = reference(p, &line);
        prop_assert_eq!(produce(p, &line), expected);
        let mut moved = line;
        let n = moved.len();
        moved.rotate_left(offset % n);
        prop_assert_eq!(produce(p, &moved), expected);
    }
}

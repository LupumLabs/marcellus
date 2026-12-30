//! Reassemble both rate passes with physical coordinates and no padded slices.

use super::*;

fn neighbor<const D: usize>(faces: &Faces<D>, a: usize, i: [usize; D], b: usize, up: bool) -> f64 {
    let layout = faces.layout();
    if let Some(j) = step(layout, i, b, up) {
        return faces.get(a, j).unwrap();
    }
    if a == b {
        return 0.0;
    }
    let u = faces.get(a, i).unwrap();
    match layout.ends()[b].boundaries().unwrap()[usize::from(up)] {
        Boundary::NoSlip(wall) => 2.0 * wall[a] - u,
        Boundary::FreeSlip => u,
    }
}

fn rate<const D: usize>(
    faces: &Faces<D>,
    a: usize,
    i: [usize; D],
    nu: f64,
    mut push: f64,
) -> [f64; 2] {
    let grid = faces.layout();
    let Some(behind) = step(grid, i, a, false) else {
        return [push; 2];
    };
    let u = faces.get(a, i).unwrap();
    let mut diffusion = 0.0;
    for (b, h) in grid.spacing().into_iter().enumerate() {
        let g = 1.0 / h;
        let [down, up] = [false, true].map(|side| neighbor(faces, a, i, b, side));
        let carrier = |side| {
            reference::through(faces, b, behind, side) + reference::through(faces, b, i, side)
        };
        let incoming = carrier(false) * (down + u);
        let outgoing = carrier(true) * (u + up);
        push += (0.25 * g) * (incoming - outgoing);
        diffusion += (nu * (g * g)) * ((up - u) + (down - u));
    }
    [push, push + diffusion]
}

fn compare<const D: usize>((layout, seed): (Layout<D>, u64), scale: f64, nu: f64, layers: usize) {
    let ends = from_fn(|b| {
        let Some([lower, upper]) = layout.ends()[b].boundaries() else {
            return Ends::Periodic;
        };
        let wall = |side, index: usize| {
            if seed >> (2 * b + index) & 1 == 0 {
                side
            } else {
                Boundary::FreeSlip
            }
        };
        Ends::Mixed {
            lower: wall(lower, 0),
            upper: wall(upper, 1),
        }
    });
    let lengths = from_fn(|b| layout.spacing()[b] * layout.cells()[b] as f64);
    let grid = Layout::new(layout.cells(), lengths, ends).unwrap();
    let mut draw = noise(seed);
    let u = rough(&grid, &mut || scale * draw());
    let mut before = zeros(&grid);
    for (_, row) in before.rows_mut() {
        for x in row {
            *x = draw();
        }
    }
    let mut advected = before.clone();
    for part in advected.parts_mut(layers) {
        add_convection(&u, part).unwrap();
    }
    let mut after = advected.clone();
    for part in after.parts_mut(layers) {
        add_viscosity(&u, nu, part).unwrap();
    }
    for a in 0..D {
        for i in indices(&grid) {
            let expected = rate(u.faces(), a, i, nu, before.get(a, i).unwrap());
            for (want, field) in expected.into_iter().zip([&advected, &after]) {
                let got = field.get(a, i).unwrap();
                if want.is_nan() {
                    assert!(got.is_nan(), "{a} at {i:?}");
                } else {
                    assert_eq!(got.to_bits(), want.to_bits(), "{a} at {i:?}");
                }
            }
        }
    }
}

proptest! {
    #[test]
    fn split_rates_match_physical_faces_including_mixed_corners(
        plane in case([3..9, 3..16]),
        space in case([3..7, 3..7, 3..9]),
        speed in 0_u64..=2046,
        viscosity in 0_u64..=2046,
        layers in 1_usize..10,
    ) {
        let scale = f64::from_bits((speed << 52) | 1);
        let nu = f64::from_bits(viscosity << 52);
        compare(plane, scale, nu, layers);
        compare(space, scale, nu, layers);
    }
}

#[test]
fn convection_adds_each_direction_to_the_running_push() {
    let grid = Layout::new([3; 2], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let u = reference::faces(&grid, |a, i| match (a, i) {
        (0, [2, 1]) => 2.0_f64.powi(28),
        (0, [1, 0]) | (1, [1, 1]) => 2.0,
        _ => 0.0,
    })
    .close();
    let mut out = reference::faces(&grid, |_, _| 2.0_f64.powi(54));
    add_convection(&u, &mut out).unwrap();
    // (2^54 - 2^54) + 1. Summing directions first would lose the unit.
    assert_eq!(out.get(0, [1, 1]), Some(1.0));
}

#[test]
fn viscosity_adds_the_directional_sum_once() {
    let grid = Layout::new([3; 2], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let big = 2.0_f64.powi(54);
    let u = reference::faces(&grid, |a, i| match (a, i) {
        (0, [0, 1]) => -big,
        (0, [1, 0]) => 1.0,
        _ => 0.0,
    })
    .close();
    let mut out = reference::faces(&grid, |_, _| big);
    add_viscosity(&u, 1.0, &mut out).unwrap();
    // 2^54 + (-2^54 + 1). The partial sum rounds to -2^54.
    assert_eq!(out.get(0, [1, 1]).unwrap().to_bits(), 0);
}

#[test]
fn a_wall_with_zero_carrier_does_not_hide_an_overflowed_ghost() {
    let ends = [
        Ends::Periodic,
        Ends::Mixed {
            lower: Boundary::FreeSlip,
            upper: Boundary::NoSlip([f64::MAX, 0.0]),
        },
    ];
    let grid = Layout::new([3; 2], [3.0; 2], ends).unwrap();
    let u = zeros(&grid).close();
    let mut conv = zeros(&grid);
    let mut diff = zeros(&grid);
    add_convection(&u, &mut conv).unwrap();
    add_viscosity(&u, 0.0, &mut diff).unwrap();
    for rates in [conv, diff] {
        // Forming 2 * wall - u overflows before multiplication by zero.
        assert!(rates.get(0, [1, 2]).unwrap().is_nan());
        assert_eq!(rates.get(0, [1, 0]), Some(0.0));
    }
}

#[test]
fn cancellation_cannot_rescue_an_overflowed_viscous_partial_sum() {
    let grid = Layout::new([3; 3], [3.0; 3], [Ends::Periodic; 3]).unwrap();
    let u = reference::faces(&grid, |a, i| match (a, i) {
        (0, [0, 1, 1]) | (0, [1, 0, 1]) => f64::MAX,
        (0, [1, 1, 0]) => -f64::MAX,
        _ => 0.0,
    })
    .close();
    let mut rate = reference::faces(&grid, |_, _| -f64::MAX);
    add_viscosity(&u, 1.0, &mut rate).unwrap();
    // The exact total, including the push, would be zero.
    assert_eq!(rate.get(0, [1, 1, 1]), Some(f64::INFINITY));
}

#[test]
fn the_diffusion_coefficient_can_underflow_before_a_large_jump() {
    let grid = Layout::new([3; 2], [6.0; 2], [Ends::Periodic; 2]).unwrap();
    let u = reference::faces(&grid, |a, i| {
        if a == 0 && i == [0, 1] {
            2.0_f64.powi(1023)
        } else {
            0.0
        }
    })
    .close();
    let mut rate = zeros(&grid);
    add_viscosity(&u, f64::from_bits(1), &mut rate).unwrap();
    // The rate 2^-1076 rounds to zero. Its product would be 2^-53.
    assert_eq!(rate.get(0, [1, 1]).unwrap().to_bits(), 0);
}

#[test]
fn one_active_flux_keeps_every_inverse_spacing_bit() {
    // Include both extreme normal binades of the rounded inverse square.
    for (h, exponent) in [
        (2.0_f64.powi(511), 1),
        (0.7, 1024),
        (0.625 * 2.0_f64.powi(-511), 2046),
    ] {
        let grid = Layout::new([4, 3], [4.0 * h, 3.0], [Ends::Periodic; 2]).unwrap();
        let u =
            reference::faces(&grid, |a, i| if a == 0 && i == [0, 1] { 1.0 } else { 0.0 }).close();
        let mut out = zeros(&grid);
        add_convection(&u, &mut out).unwrap();
        let g = 1.0 / grid.spacing()[0];
        assert_eq!((g * g).to_bits() >> 52, exponent);
        assert_eq!((4.0 * out.get(0, [1, 1]).unwrap()).to_bits(), g.to_bits());
    }
}

#[test]
fn the_moving_ghost_is_doubled_while_the_opposite_free_wall_copies() {
    for (wall, stream, expected) in [
        (f64::from_bits(1), 0.0, f64::from_bits(2)),
        (0.0, 2.5, -5.0),
        (-0.25, 0.75, -2.0),
        // The ghost rounds before the jump. Reassociating as 2 * (wall - stream) gives 1.8.
        (1.0, 0.1, 1.8_f64.next_down()),
        (0.5 * f64::MAX, 0.0, f64::MAX),
    ] {
        let ends = [
            Ends::Periodic,
            Ends::Mixed {
                lower: Boundary::NoSlip([wall, 0.0]),
                upper: Boundary::FreeSlip,
            },
        ];
        let grid = Layout::new([3; 2], [3.0; 2], ends).unwrap();
        let u = reference::faces(&grid, |a, _| [stream, 0.0][a]).close();
        let mut rate = zeros(&grid);
        add_viscosity(&u, 1.0, &mut rate).unwrap();
        for x in 0..3 {
            assert_eq!(rate.get(0, [x, 0]), Some(expected));
            assert_eq!(rate.get(0, [x, 2]), Some(0.0));
        }
    }
}

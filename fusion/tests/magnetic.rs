//! Tests of the observable curl and the two invisible potential modes.

#[path = "support/face_check.rs"]
mod face_check;

#[path = "support/magnetic.rs"]
mod fixture;

use fixture::magnetic;
use fusion::mhd::{Packet, ReconstructionError, Sheet};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

const SHEET: [usize; 3] = [64, 64, 1];

#[test]
fn reconstruction_fails_before_exposing_partial_faces() {
    let wrong = magnetic([1; 3], |_, _, _| [0.; 3]);
    assert!(matches!(
        Sheet::reconstruct(&wrong, &mut meter()),
        Err(ReconstructionError::Grid)
    ));
    let seam = magnetic(SHEET, |x, y, _| {
        if x == 63 && y == 63 {
            [0.01, 0., 0.]
        } else {
            [0.; 3]
        }
    });
    let mut exhausted = WorkMeter::new(WorkBudget::ZERO);
    assert!(matches!(
        Sheet::reconstruct(&seam, &mut exhausted),
        Err(ReconstructionError::Budget(_))
    ));
    assert_eq!(exhausted.used(), WorkUsage::ZERO);
    assert!(matches!(
        Sheet::reconstruct(&seam, &mut meter()),
        Err(ReconstructionError::Inconsistent(4095))
    ));
    for value in [2.01, 1e-100] {
        let extreme = magnetic(SHEET, |_, _, _| [0., 0., value]);
        assert!(matches!(
            Sheet::reconstruct(&extreme, &mut meter()),
            Err(ReconstructionError::Range)
        ));
    }
}

#[test]
fn invisible_checkerboard_and_constant_modes_are_fixed_separately() {
    let zero = magnetic(SHEET, |_, _, _| [0., 0., -0.125]);
    let sheet = Sheet::reconstruct(&zero, &mut meter()).unwrap();
    assert!(sheet.potential().iter().all(|a| *a == 0.));
    assert_eq!(sheet.x_to_o_flux(), 0.);
    assert!(sheet.axial_field().iter().all(|z| *z == -0.125));
    face_check::verify(&zero, sheet.face_fluxes(), 0.);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn periodic_rises_recover_the_even_cut_and_an_exactly_closed_display(
        data in proptest::collection::vec(-2000_i16..2001, 67),
        gauge in any::<i8>(), alternating in any::<i8>(),
    ) {
        let a = |x: usize, y: usize| {
            let parity = if (x + y).is_multiple_of(2) { 1. } else { -1. };
            f64::from(data[(x % 64 + 17 * (y % 64)) % 67]) / 4096.
                + f64::from(gauge) + parity * f64::from(alternating)
        };
        let frame = magnetic(SHEET, |x, y, _| {
            let lo = a(x, y);
            let right = a(x + 1, y);
            let up = a(x, y + 1);
            let hi = a(x + 1, y + 1);
            [0.5 * (up - lo + hi - right), 0.5 * (lo - right + up - hi), 0.015625]
        });
        let sheet = Sheet::reconstruct(&frame, &mut meter()).unwrap();
        prop_assert_eq!(sheet.x_to_o_flux(), a(32, 16) - a(0, 16));
        let mut sums = [0.; 2];
        for (i, v) in sheet.potential().iter().enumerate() {
            sums[(i + i / 64) % 2] += *v;
        }
        prop_assert_eq!(sums, [0.; 2]);
        face_check::verify(&frame, sheet.face_fluxes(), 1.2e-7);
    }
}

const PACKET: [usize; 3] = [32, 16, 16];

#[test]
fn planar_increments_recover_the_signed_flux_including_both_seams() {
    let source = |x: usize, y: usize| {
        let u = (x % 64) as f64;
        let v = (y % 64) as f64;
        (u - 31.5) / 128. + (v - 31.5) / 64.
    };
    let frame = magnetic(SHEET, |x, y, _| {
        let a = source(x, y);
        [source(x, y + 1) - a, a - source(x + 1, y), 0.]
    });
    let sheet = Sheet::reconstruct(&frame, &mut meter()).unwrap();
    let edges: Vec<_> = sheet.planar_increments().map(f64::from).collect();
    assert_eq!(edges.len(), 2 * 64 * 65);
    let (dx, dy) = edges.split_at(64 * 65);
    for y in 0..=64 {
        for x in 0..64 {
            assert_eq!(dx[x + 64 * y], source(x + 1, y) - source(x, y));
            assert_eq!(dy[y + 65 * x], source(y, x + 1) - source(y, x));
        }
    }
}

#[test]
fn reconstruction_reserves_the_complete_grid_before_work() {
    for (shape, rounds) in [(SHEET, 10), (PACKET, 32)] {
        let n = shape.into_iter().product::<usize>() as u64;
        let frame = magnetic(shape, |_, _, _| [0.; 3]);
        let reconstruct = |m: &mut WorkMeter| {
            if shape == SHEET {
                Sheet::reconstruct(&frame, m).map(drop)
            } else {
                Packet::reconstruct(&frame, m).map(drop)
            }
        };
        let reads = 3 * n;
        let actions = rounds * n;
        let mut exact = WorkMeter::new(WorkBudget::new(reads, rounds, actions));
        reconstruct(&mut exact).unwrap();
        assert_eq!(exact.remaining(), WorkUsage::ZERO);
        for (r, t, a) in [
            (reads - 1, rounds, actions),
            (reads, rounds - 1, actions),
            (reads, rounds, actions - 1),
        ] {
            let mut short = WorkMeter::new(WorkBudget::new(r, t, a));
            assert!(matches!(
                reconstruct(&mut short),
                Err(ReconstructionError::Budget(_))
            ));
            assert_eq!(short.used(), WorkUsage::ZERO);
        }
    }
}

#[test]
fn a_seam_exactly_at_the_mean_tolerance_is_admitted() {
    let sample = |v| {
        magnetic(SHEET, |x, y, _| {
            if (x, y) == (63, 63) {
                [v, 0., 0.]
            } else {
                [0.; 3]
            }
        })
    };
    for sign in [-1., 1.] {
        assert!(Sheet::reconstruct(&sample(sign * 2e-12), &mut meter()).is_ok());
        assert!(matches!(
            Sheet::reconstruct(&sample(sign * 2e-12_f64.next_up()), &mut meter()),
            Err(ReconstructionError::Inconsistent(4095))
        ));
    }
}

#[test]
fn a_uniform_guide_survives_quantization_and_half_ticks_round_to_even() {
    let tick = 2_f64.powi(-23);
    let frame = magnetic(PACKET, |_, _, _| [1., 2.5 * tick, -3.5 * tick]);
    let packet = Packet::reconstruct(&frame, &mut meter()).unwrap();
    let faces = packet.face_fluxes();
    face_check::verify(&frame, faces, tick * 0.5);
    assert_eq!(faces[0], 1.);
    assert_eq!(f64::from(faces[33 * 16 * 16]), 2. * tick);
    assert_eq!(f64::from(*faces.last().unwrap()), -4. * tick);
}

#[test]
fn overlapping_alternating_modes_use_the_first_axis_in_xyz_order() {
    let a = 0.125;
    let starts = [0, 33 * 16 * 16, 33 * 16 * 16 + 32 * 17 * 16];
    for (wave, first) in [(2, 0), (0, 1), (1, 0)] {
        let frame = magnetic(PACKET, |x, y, z| {
            let p = [x, y, z];
            let parity = (p[(wave + 1) % 3] + p[(wave + 2) % 3]) % 2;
            let mut b = [0.; 3];
            b[wave] = if (p[wave] % 4 < 2) == (parity == 0) {
                a
            } else {
                -a
            };
            b
        });
        let packet = Packet::reconstruct(&frame, &mut meter()).unwrap();
        let fluxes = packet.face_fluxes();
        // Either alternating axis can absorb the imbalance without
        // changing any cell mean. Only one choice fixes these faces.
        let mut expected = [0.; 3];
        expected[first] = a as f32;
        assert_eq!(starts.map(|i| fluxes[i]), expected);
        face_check::verify(&frame, fluxes, 0.);
    }
}

#[test]
fn nyquist_noise_and_unbalanced_means_cannot_appear_as_closed_fields() {
    let wave = magnetic(PACKET, |x, _, _| {
        [if x.is_multiple_of(2) { 1. } else { -1. }, 0., 0.]
    });
    let open = magnetic(PACKET, |x, _, _| [if x < 16 { 1. } else { 0. }, 0., 0.]);
    for frame in [wave, open] {
        let mut denied = WorkMeter::new(WorkBudget::ZERO);
        assert!(matches!(
            Packet::reconstruct(&frame, &mut denied),
            Err(ReconstructionError::Budget(_))
        ));
        assert_eq!(denied.used(), WorkUsage::ZERO);
        assert!(matches!(
            Packet::reconstruct(&frame, &mut meter()),
            Err(ReconstructionError::Inconsistent(_))
        ));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(12))]
    #[test]
    fn quantized_periodic_curls_preserve_flux_and_all_observed_means(
        edges in proptest::collection::vec(-32_i8..=32, 131),
    ) {
        let edge = |[x, y, z]: [usize; 3], d: usize| {
            let i = (x % 32) + 32 * (y % 16) + 512 * (z % 16);
            f64::from(edges[(3 * i + d) % edges.len()]) / 2048.
        };
        let advance = |mut p: [usize; 3], d: usize| {
            p[d] += 1;
            p
        };
        let curl = |p, d| {
            let (s, t) = ((d + 1) % 3, (d + 2) % 3);
            edge(advance(p, s), t) - edge(p, t) - edge(advance(p, t), s) + edge(p, s)
        };
        let frame = magnetic(PACKET, |x, y, z| {
            let p = [x, y, z];
            std::array::from_fn(|d| {
                let guide = if d == 0 { 1. } else { 0. };
                guide + 0.5 * (curl(p, d) + curl(advance(p, d), d))
            })
        });
        let packet = Packet::reconstruct(&frame, &mut meter()).unwrap();
        face_check::verify(&frame, packet.face_fluxes(), 3e-7);
    }
}

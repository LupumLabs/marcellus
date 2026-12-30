//! Device-independent invariants for the optical packet volume.

use fusion::{
    mhd::Frame,
    render::{
        Integration, OpticalRay, PacketView, VolumeDraw, VolumeError, VolumeStyle, WalkError,
    },
};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;
use std::sync::OnceLock;

const RAY: OpticalRay = OpticalRay {
    origin: [-1., 0.25, 0.25],
    direction: [1., 0., 0.],
};
const MISS: OpticalRay = OpticalRay {
    origin: [32., 0., 0.],
    ..RAY
};
const FIXED: VolumeStyle = VolumeStyle {
    max_work: 512,
    integration: Integration::Fixed,
    skip_empty: true,
};
fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

fn packet(j: &str, b: &str) -> Frame {
    let first = 4 + 32 * (4 + 16 * 4);
    let last = 8192 - first - 1;
    let current = format!("{}{j} {}", "0 ".repeat(first), "0 ".repeat(last));
    let xml = format!(
        r#"<?xml version="1.0"?>
<VTKFile type="ImageData" version="0.1" byte_order="LittleEndian">
<ImageData WholeExtent="0 32 0 16 0 16" Origin="0 0 0" Spacing="1 1 1">
<Piece Extent="0 32 0 16 0 16">
<CellData>
<DataArray type="Float64" Name="magnetic_field" NumberOfComponents="3" format="ascii">{}</DataArray>
<DataArray type="Float64" Name="current_density_magnitude" NumberOfComponents="1" format="ascii">{current}</DataArray>
</CellData>
</Piece>
</ImageData>
</VTKFile>
"#,
        format!("0 0 {b} ").repeat(8192)
    );
    Frame::decode(xml.as_bytes(), &mut meter()).unwrap()
}

fn draw() -> VolumeDraw<'static> {
    plan(FIXED)
}

fn plan(style: VolumeStyle) -> VolumeDraw<'static> {
    static FRAME: OnceLock<Frame> = OnceLock::new();
    static VIEW: OnceLock<PacketView> = OnceLock::new();
    let data = FRAME.get_or_init(|| packet("0.055", "-0.04"));
    let view = VIEW.get_or_init(|| PacketView::new([2, 1], &[RAY, MISS], &mut meter()).unwrap());
    style.draw(data, view).run((), &mut meter()).unwrap()
}

#[test]
fn upper_brick_support_is_shared_without_filling_the_vacuum() {
    let pass = draw();
    let [nx, ny, nz, cap, j, b, s, _, w, h, adaptive, skip] = pass.uniform();
    assert_eq!(
        [nx, ny, nz, cap, w, h, adaptive, skip],
        [32, 16, 16, 512, 2, 1, 0, 1]
    );
    assert_eq!([j, b, s].map(f32::from_bits), [0.055, 0.04, 0.53]);
    assert_eq!(pass.samples()[4 + 32 * (4 + 16 * 4)], [0.055, -0.04]);
    assert_eq!(pass.bricks().len(), 128);
    for (i, &range) in pass.bricks().iter().enumerate() {
        let touched = i % 8 <= 1 && i / 8 % 4 <= 1 && i / 32 <= 1;
        assert_eq!(range, [0., if touched { 0.055 } else { 0. }]);
    }
    assert_eq!(pass.view().rays()[0], [0., 0.25, 0.25, 31., 1., 0., 0., 0.]);
    assert_eq!(pass.view().rays()[1][3], 0.);
    assert_eq!(pass.output_bytes(), 96);
}

#[test]
fn asymmetric_origins_clip_to_the_forward_half_only() {
    let negative = OpticalRay {
        origin: [18., 0., 15.],
        direction: [-1., 0., 0.],
    };
    let inside = OpticalRay {
        origin: [1., 15., 15.],
        ..RAY
    };
    let away = OpticalRay {
        origin: [31., 0., 0.],
        ..RAY
    };
    let rays = [negative, inside, away];
    let view = PacketView::new([1, 3], &rays, &mut meter()).unwrap();
    let spans: Vec<_> = view.rays().iter().map(|p| p[3]).collect();
    assert_eq!(spans, [18., 30., 0.]);
}

#[test]
fn screen_admission_precedes_work_and_refuses_nonportable_inputs() {
    for extent in [[0, 1], [8193, 1], [4096, 4096], [1, 2]] {
        assert!(matches!(
            PacketView::new(extent, &[RAY], &mut meter()),
            Err(VolumeError::Extent)
        ));
    }
    for ray in [
        OpticalRay {
            origin: [f32::NAN, 0., 0.],
            ..RAY
        },
        OpticalRay {
            origin: [129., 0., 0.],
            ..RAY
        },
        OpticalRay {
            direction: [0.; 3],
            ..RAY
        },
        OpticalRay {
            direction: [1., 1., 0.],
            ..RAY
        },
        OpticalRay {
            direction: [1., 0., f32::MIN_POSITIVE],
            ..RAY
        },
        OpticalRay {
            origin: [f32::from_bits(1), 0., 0.],
            ..RAY
        },
    ] {
        let mut work = meter();
        assert!(
            matches!(
                PacketView::new([2, 1], &[RAY, ray], &mut work),
                Err(VolumeError::Ray(1))
            ),
            "{ray:?}"
        );
        assert_eq!(
            work.used(),
            WorkUsage {
                read_words: 6,
                rounds: 1,
                actions: 2
            }
        );
    }
    let mut short = WorkMeter::new(WorkBudget::new(3, 1, 0));
    assert!(matches!(
        PacketView::new([1, 1], &[RAY], &mut short),
        Err(VolumeError::Budget(_))
    ));
    assert_eq!(short.used(), WorkUsage::ZERO);
}

#[test]
fn a_remote_sliver_survives_coincident_binary32_times() {
    let c = core::f32::consts::FRAC_1_SQRT_2;
    let sliver = OpticalRay {
        origin: [-105., -90.0_f32.next_up(), 0.],
        direction: [c, c, 0.],
    };
    let start = 105. / f64::from(c);
    let stop = (15. - f64::from(sliver.origin[1])) / f64::from(c);
    assert_eq!(start as f32, stop as f32);
    let view = PacketView::new([1, 1], &[sliver], &mut meter()).unwrap();
    let [x, y, _, span, ..] = view.rays()[0];
    assert_eq!(x, 0.);
    assert_eq!(y, 105. + sliver.origin[1]);
    assert_eq!(span, (stop - start) as f32);
    assert!(span > 0.);
}

#[test]
fn dispatch_reservation_precedes_conversion_and_covers_the_whole_view() {
    let view = PacketView::new([2, 1], &[RAY, MISS], &mut meter()).unwrap();
    let reads = 2 * 8192 + 125 * 128 + 2 * (4 + 21 * 512 + 6 + 4);
    let actions = 8192 + 125 * 128 + 2 * (2 + 5 * 512);
    let bad = packet("-0.25", "0");
    for (r, t, a) in [
        (reads - 1, 515, actions),
        (reads, 514, actions),
        (reads, 515, actions - 1),
    ] {
        let mut short = WorkMeter::new(WorkBudget::new(r, t, a));
        assert!(matches!(
            FIXED.draw(&bad, &view).run((), &mut short),
            Err(VolumeError::Budget(_))
        ));
        assert_eq!(short.used(), WorkUsage::ZERO);
    }
    for sample in [
        bad,
        packet("1e-80", "0"),
        packet("1", "-0.151"),
        packet("0", "1e-80"),
    ] {
        let mut exact = WorkMeter::new(WorkBudget::new(reads, 515, actions));
        assert!(matches!(
            FIXED.draw(&sample, &view).run((), &mut exact),
            Err(VolumeError::Sample(_))
        ));
        assert_eq!(exact.remaining(), WorkUsage::ZERO);
    }
}

#[test]
fn neither_a_zero_target_nor_unbounded_work_can_be_submitted() {
    let view = PacketView::new([1, 1], &[RAY], &mut meter()).unwrap();
    let frame = packet("1", "0");
    for (max_work, target) in [
        (0, 0.1),
        (513, 0.1),
        (512, 0.),
        (512, f32::NAN),
        (512, f32::from_bits(1)),
        (512, 1.1),
    ] {
        let style = VolumeStyle {
            max_work,
            integration: Integration::Adaptive { target },
            ..FIXED
        };
        let mut work = meter();
        assert!(matches!(
            style.draw(&frame, &view).run((), &mut work),
            Err(VolumeError::Style)
        ));
        assert_eq!(work.used(), WorkUsage::ZERO);
    }
}

fn completed() -> [u32; 24] {
    let mut words = [0; 24];
    // Two bricks touch the bright vertex through their halo. The ray itself stays dark.
    words[4] = 14;
    words[7] = 16;
    words[8] = 31_f32.to_bits();
    words[10] = 6_f32.to_bits();
    words[11] = (-1_f32).to_bits();
    words[23] = (-2_f32).to_bits();
    words
}

fn bytes(words: [u32; 24]) -> [u8; 96] {
    let words = words.map(u32::to_le_bytes);
    core::array::from_fn(|i| words[i / 4][i % 4])
}

#[test]
fn every_pixel_must_complete_before_the_frame_is_visible() {
    let data = bytes(completed());
    let image = draw().finish(&data).unwrap();
    assert_eq!(image.extent(), [2, 1]);
    assert_eq!(image.pixels().len(), 2);
    assert_eq!(image.pixels().next().unwrap().skips, 6);
    assert_eq!(image.pixels().last().unwrap().distance, 0.);
    assert!(matches!(draw().finish(&data[..95]), Err(VolumeError::Size)));
    for (value, reason) in [
        (1., WalkError::Work),
        (2., WalkError::Refinement),
        (3., WalkError::Traversal),
        (4., WalkError::Coverage),
        (5., WalkError::Radiance),
        (0., WalkError::Record),
        (-1., WalkError::Record),
    ] {
        let mut words = completed();
        words[23] = f32::to_bits(value);
        assert!(
            matches!(draw().finish(&bytes(words)),Err(VolumeError::Pixel{index:1,reason:r}) if r==reason)
        );
    }
}

#[test]
fn partial_and_nonfinite_responses_fail_even_with_a_completion_word() {
    for (at, sample) in [
        (0, f32::NAN.to_bits()),
        (3, 1_f32.to_bits()),
        (4, u32::MAX),
        (5, u32::MAX),
        (6, u32::MAX),
        (7, u32::MAX),
        (8, 0),
        (9, f32::INFINITY.to_bits()),
        (10, 0.5_f32.to_bits()),
        (12, 1),
    ] {
        let mut words = completed();
        words[at] = sample;
        assert!(matches!(
            draw().finish(&bytes(words)),
            Err(VolumeError::Pixel { .. })
        ));
    }
}

#[test]
fn a_ray_cannot_skip_more_bricks_than_it_can_cross() {
    let frame = packet("0", "0");
    for (axis, last) in [(0, 31_u32), (1, 15), (2, 15)] {
        for sign in [-1., 1.] {
            for length in [last as f32, 0.75] {
                let mut ray = OpticalRay {
                    origin: [0.; 3],
                    direction: [0.; 3],
                };
                ray.origin[axis] = if sign > 0. {
                    last as f32 - length
                } else {
                    length
                };
                ray.direction[axis] = sign;
                let screen = PacketView::new([2, 1], &[ray, MISS], &mut meter()).unwrap();
                let permitted = if length < 1. { 1 } else { (last + 1) / 4 };
                for count in [permitted, permitted + 1, 14] {
                    let mut row = completed();
                    row[4] = count;
                    row[7] = 0;
                    row[8] = length.to_bits();
                    row[10] = (count as f32).to_bits();
                    let plan = FIXED.draw(&frame, &screen).run((), &mut meter()).unwrap();
                    let raw = bytes(row);
                    let result = plan.finish(&raw);
                    if count == permitted {
                        assert!(result.is_ok());
                    } else {
                        assert!(matches!(
                            result,
                            Err(VolumeError::Pixel {
                                reason: WalkError::Counts,
                                ..
                            })
                        ));
                    }
                }
            }
        }
    }
}

#[test]
fn prepared_draw_releases_the_recording_before_readback() {
    let view = PacketView::new([2, 1], &[RAY, MISS], &mut meter()).unwrap();
    let draw = {
        let frame = packet("0.055", "-0.04");
        FIXED.draw(&frame, &view).run((), &mut meter()).unwrap()
    };
    assert!(draw.finish(&bytes(completed())).is_ok());
}

#[test]
fn impossible_traversal_and_light_are_rejected_after_valid_completion() {
    for (visits, skips, chords) in [(1, 1., 0), (15, 15., 0), (60, 0., 60)] {
        let mut record = completed();
        record[4] = visits;
        record[7] = chords;
        record[10] = f32::to_bits(skips);
        assert!(matches!(
            draw().finish(&bytes(record)),
            Err(VolumeError::Pixel {
                index: 0,
                reason: WalkError::Counts
            })
        ));
    }
    let mut record = completed();
    record[..3].fill(0.004_f32.to_bits());
    record[3] = 0.01_f32.to_bits();
    record[5..7].fill(1);
    assert!(draw().finish(&bytes(record)).is_ok());
    for emission in [0., 0.5] {
        record[0] = f32::to_bits(emission);
        assert!(matches!(
            draw().finish(&bytes(record)),
            Err(VolumeError::Pixel {
                index: 0,
                reason: WalkError::Radiance
            })
        ));
    }
}

fn luminous(depth: f32) -> [u32; 24] {
    let mut record = completed();
    record[..3]
        .copy_from_slice(&[0.93_f32, 1.04, 1.23].map(|b| (-0.5 * (-b * depth).exp_m1()).to_bits()));
    record[3] = depth.to_bits();
    record[5..7].fill(1);
    record
}

#[test]
fn only_unrepresentably_faint_emission_may_vanish() {
    for (depth, allowed) in [
        (f32::from_bits(1), false),
        (f32::MIN_POSITIVE, true),
        (1e-32, false),
    ] {
        let mut record = luminous(depth);
        record[..3].fill(0);
        assert_eq!(draw().finish(&bytes(record)).is_ok(), allowed);
    }
}

#[test]
fn emission_cannot_exceed_the_absorbed_light_in_any_band() {
    for depth in [0.01, 0.81, 1.25] {
        let data = luminous(depth);
        assert!(draw().finish(&bytes(data)).is_ok());
        for (i, band) in [0.93, 1.04, 1.23].into_iter().enumerate() {
            let mut record = data;
            record[i] = (-1.01 * (-band * depth).exp_m1()).to_bits();
            assert!(matches!(
                draw().finish(&bytes(record)),
                Err(VolumeError::Pixel {
                    reason: WalkError::Radiance,
                    ..
                })
            ));
        }
    }
}

#[test]
fn estimate_must_fit_the_admitted_adaptive_target_and_optical_mass() {
    let adaptive = || {
        plan(VolumeStyle {
            integration: Integration::Adaptive { target: 0.001 },
            ..FIXED
        })
    };
    for (depth, allowed, too_large) in [(0.01, 0.00001, 0.0005), (2., 0.0008, 0.5)] {
        let mut record = luminous(depth);
        record[9] = f32::to_bits(allowed);
        assert!(adaptive().finish(&bytes(record)).is_ok());
        record[9] = f32::to_bits(too_large);
        assert!(draw().finish(&bytes(record)).is_ok());
        assert!(matches!(
            adaptive().finish(&bytes(record)),
            Err(VolumeError::Pixel {
                reason: WalkError::Radiance,
                ..
            })
        ));
    }
}

proptest! {
    #[test]
    fn clipping_matches_axis_aligned_half_lines(axis in 0usize..3, p in -256_i16..256, reverse in any::<bool>()){
        let x=f32::from(p)/2.;
        let mut ray=OpticalRay{origin:[0.;3],direction:[0.;3]};
        ray.origin[axis]=x;
        ray.direction[axis]=if reverse{-1.}else{1.};
        let n=[31.,15.,15.][axis];
        let view=PacketView::new([1,1],&[ray],&mut meter()).unwrap();
        let a=if reverse {x-n}else{-x};
        let b=if reverse {x}else{n-x};
        prop_assert_eq!(view.rays()[0][3], b.max(0.) - a.max(0.));
    }

    #[test]
    fn arbitrary_record_counts_cannot_overflow_a_check(words in any::<[u32;4]>()){
        let mut data=completed();
        data[4..8].copy_from_slice(&words);
        let raw=bytes(data);
        if let Ok(image)=draw().finish(&raw){
            let p=image.pixels().next().unwrap();
            prop_assert!(p.visits+p.trials<=512 && p.accepted<=p.trials && p.chords<=4*p.visits);
        }
    }
}

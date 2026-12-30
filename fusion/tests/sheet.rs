//! The renderer sees the measured axial field and the signed cochain separately.
#[path = "support/magnetic.rs"]
mod fixture;

use fixture::magnetic;
use fusion::{
    mhd::Sheet,
    render::{MAX_DIMENSION, MAX_LEVELS, MAX_LIC_STEPS, SheetError, SheetStyle},
};
use hce::{WorkBudget, WorkMeter, WorkUsage};
use proptest::prelude::*;

fn meter() -> WorkMeter {
    WorkMeter::new(WorkBudget::UNBOUNDED)
}

fn recorded(bz: f64) -> Sheet {
    let frame = magnetic([64, 64, 1], |x, y, _| {
        let by = if x == 63 { 63. } else { -1. };
        let bx = if y == 63 { -63. } else { 1. };
        [bx / 64., by / 128., if x >= 32 { bz } else { -bz }]
    });
    Sheet::reconstruct(&frame, &mut meter()).unwrap()
}

#[test]
fn empty_layers_keep_a_bindable_level_and_both_periodic_seams() {
    let sheet = recorded(0.125);
    let draw = SheetStyle::new(0.125)
        .draw(&sheet, [900, 660])
        .run((), &mut meter())
        .unwrap();
    let [axial, az, edges, levels] = draw.storage();
    assert_eq!(draw.extent(), [900, 660]);
    assert_eq!(draw.uniform(), [64, 64, 0, 0, 0.125f32.to_bits(), 0, 0, 0]);
    assert_eq!(levels, [0.]);
    assert_eq!(axial.len(), 4096);
    assert_eq!(az.len(), 65 * 65);
    assert_eq!(edges.len(), 2 * 64 * 65);
    for y in 0..=64 {
        for x in 0..=64 {
            let i = x + 65 * y;
            assert_eq!(
                az[i],
                ((x % 64) as f32 - 31.5) / 128. + ((y % 64) as f32 - 31.5) / 64.
            );
            if x < 64 {
                assert_eq!(edges[x + 64 * y], az[i + 1] - az[i]);
            }
            if y < 64 {
                assert_eq!(edges[64 * 65 + x + 65 * y], az[i + 65] - az[i]);
            }
            if x < 64 && y < 64 {
                assert_eq!(axial[x + 64 * y], if x >= 32 { 0.125 } else { -0.125 });
            }
        }
    }
}

#[test]
fn complete_pass_preflights_all_three_work_dimensions_once() {
    let sheet = recorded(1.);
    let levels = [0.5; MAX_LEVELS];
    let style = SheetStyle {
        levels: &levels,
        emphasized: 2,
        lic_steps: MAX_LIC_STEPS,
        zero_contour: true,
        ticks: true,
        harris_sites: true,
        ..SheetStyle::new(1.)
    };
    let pixels = u64::from(MAX_DIMENSION).pow(2);
    let staging = 4096 + 4225 + 8320 + 32;
    let reads = staging + pixels * (1 + 4 + 4 + 32 + 4 * 28);
    let rounds = 2 + 32 + 28;
    let actions = staging + pixels * (1 + 1 + 1 + 1 + 32 + 2 * 28);
    let draw = || style.draw(&sheet, [MAX_DIMENSION; 2]);
    for budget in [
        WorkBudget::new(reads - 1, rounds, actions),
        WorkBudget::new(reads, rounds - 1, actions),
        WorkBudget::new(reads, rounds, actions - 1),
    ] {
        let mut short = WorkMeter::new(budget);
        assert!(matches!(
            draw().run((), &mut short),
            Err(SheetError::Budget(_))
        ));
        assert_eq!(short.used(), WorkUsage::ZERO);
    }
    let mut exact = WorkMeter::new(WorkBudget::new(reads, rounds, actions));
    let view = draw().run((), &mut exact).unwrap();
    assert_eq!(exact.remaining(), WorkUsage::ZERO);
    assert_eq!(view.uniform(), [64, 64, 31, 32, 1f32.to_bits(), 2, 28, 0]);
    assert_eq!(view.storage()[3], levels);
}

#[test]
fn device_inputs_reject_clipping_and_flush_to_zero() {
    let sheet = recorded(0.125);
    for limit in [
        0.,
        -0.,
        f32::from_bits(1),
        -1.,
        0.0625,
        f32::NAN,
        f32::INFINITY,
    ] {
        let result = SheetStyle::new(limit)
            .draw(&sheet, [1; 2])
            .run((), &mut meter());
        assert!(matches!(result, Err(SheetError::Limit)));
    }
    for invalid in [f32::NAN, -f32::INFINITY, -f32::from_bits(1)] {
        let style = SheetStyle {
            levels: &[0., invalid],
            ..SheetStyle::new(1.)
        };
        assert!(matches!(
            style.draw(&sheet, [1; 2]).run((), &mut meter()),
            Err(SheetError::Level(1))
        ));
    }
    let tiny = recorded(f64::from(f32::from_bits(1)));
    assert!(matches!(
        SheetStyle::new(1.)
            .draw(&tiny, [1; 2])
            .run((), &mut meter()),
        Err(SheetError::Range)
    ));
}

#[test]
fn neither_layers_nor_extents_are_silently_truncated() {
    let sheet = recorded(0.);
    let list = [0.; MAX_LEVELS + 2];
    proptest!(|(
        width in 0..=MAX_DIMENSION + 1,
        height in prop_oneof![Just(0u32), Just(u32::MAX), 1..=MAX_DIMENSION],
        steps in 0u8..32,
        n in 0..=MAX_LEVELS + 2,
        major in 0u8..=34,
    )| {
        let mut work = meter();
        let style = SheetStyle {
            levels: &list[..n],
            emphasized: major,
            lic_steps: steps,
            ..SheetStyle::new(1.)
        };
        let outcome = style.draw(&sheet, [width, height]).run((), &mut work);
        let valid = 1..=MAX_DIMENSION;
        if !valid.contains(&width) || !valid.contains(&height) {
            prop_assert!(matches!(outcome, Err(SheetError::Extent)));
        } else if steps > MAX_LIC_STEPS || steps % 2 == 1 {
            prop_assert!(matches!(outcome, Err(SheetError::Steps)));
        } else if n > MAX_LEVELS || usize::from(major) > n {
            prop_assert!(matches!(outcome, Err(SheetError::Levels)));
        } else {
            let ready = outcome.unwrap();
            prop_assert_eq!(ready.extent(), [width, height]);
            let layers = u32::from(steps > 0) + 2 * u32::from(n > 0);
            prop_assert_eq!(ready.uniform(), [
                64, 64, layers, n as u32, 1f32.to_bits(), u32::from(major), u32::from(steps), 0
            ]);
            return Ok(());
        }
        prop_assert_eq!(work.used(), WorkUsage::ZERO);
    });
}

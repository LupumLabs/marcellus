//! The active correction sees disk 10. The input disk is larger.
//! Cutoffs are inclusive, so the first omitted square is r²+1.
use super::{HomStatus, Margin};
use crate::{Wave, dot};
use proptest::prelude::*;

const ACTIVE: u16 = 10;
const PLANS: [(u16, u16); 2] = [(92, 100), (139, 283)];

fn margin(radius: u16, scalar_hundredths: u16) -> Option<Margin> {
    let first_omitted = u128::from(radius).pow(2) + 1;
    let gap = first_omitted.checked_sub(u128::from(ACTIVE).pow(2))?;
    Some(Margin {
        num: 7225 * 100 + 17579 * u128::from(scalar_hundredths),
        den: 100_000 * gap,
        units: 2973,
        scale: 1_000_000,
    })
}

pub(super) fn compare_export<'a>(lines: &mut impl Iterator<Item = &'a str>) {
    for (r, n) in PLANS {
        for radius in [r, r - 1] {
            let Margin {
                num,
                den,
                units,
                scale,
            } = margin(radius, n).unwrap();
            let row = format!("exterior {radius} {n} {num} {den} {units} {scale}");
            assert_eq!(lines.next(), Some(row.as_str()));
        }
    }
}

#[test]
fn adjacent_disks_cross_the_paid_budget() {
    assert!(margin(ACTIVE - 1, 0).is_none());
    for (r, n) in PLANS {
        assert_eq!(margin(r, n).unwrap().check(), HomStatus::Ok);
        assert_ne!(margin(r - 1, n).unwrap().check(), HomStatus::Ok);
    }
}

// The stream on k=j-l has polarization perpendicular to k.
// Divide the squared edge bound by its unit stream amplitude.
fn slack(j: Wave, l: Wave, gap: i128) -> i128 {
    let k = j.plus(Wave(-l.0, -l.1));
    let edge = i128::from(dot(k.transverse(), l.vector()));
    i128::from(j.rate()) * i128::from(k.rate()).pow(2) * i128::from(l.rate()) - (gap * edge).pow(2)
}

#[test]
fn dropping_the_active_radius_loses_a_real_edge() {
    assert_eq!(slack(Wave(5, 0), Wave(8, 6), 100 - 25), 0);
    let j = Wave(10, 0);
    let l = Wave(25, 101);
    assert!(slack(j, l, 10717) > 0);
    assert!(slack(j, l, 10741) < 0);
}

proptest! {
    #[test]
    fn either_exterior_input_pays_the_squared_gap(
        a in -10..=10i32,b in -10..=10i32,x in -200..=200i32,y in -200..=200i32
    ){
        let j=Wave(a,b);
        let l=Wave(x,y);
        let k=j.plus(Wave(-x,-y));
        let gap=l.rate().max(k.rate())-j.rate();
        if gap>0 {
            prop_assert!(slack(j,l,gap.into())>=0);
        }
    }
}

//! Strict endpoint tests for a tail of norm t at a missed gradient of 0.044.

use super::Margin;
use navier_arith::hom_poly::HomStatus;
use proptest::prelude::*;

#[derive(Clone, Copy)]
struct Envelope {
    net_price_milli: u16,
    loss_micro: u32,
}

const OUTER: Envelope = Envelope {
    net_price_milli: 96,
    loss_micro: 0,
};

const INNER: Envelope = Envelope {
    net_price_milli: 120,
    loss_micro: 999,
};

impl Envelope {
    // Keep the subtraction on the other side so the captured unsigned
    // product handles even a negative net improvement without clipping.
    fn margin(self, radius_milli: u16) -> Margin {
        let r = u128::from(radius_milli);
        Margin {
            num: 44 * r + u128::from(self.loss_micro),
            den: 1_000_000,
            units: 5_000_000 + u128::from(self.net_price_milli) * r * r,
            scale: 1_000_000_000,
        }
    }

    fn slope_micro(self, radius_milli: u16) -> i64 {
        44_000 - 2 * i64::from(self.net_price_milli) * i64::from(radius_milli)
    }
}

pub(super) fn margins() -> [Margin; 3] {
    [OUTER.margin(200), OUTER.margin(260), INNER.margin(200)]
}

#[test]
fn only_the_surviving_interval_needs_the_tighter_work_bound() {
    assert!(OUTER.slope_micro(200) > 0);
    assert!(OUTER.slope_micro(260) < 0);
    assert!(INNER.slope_micro(200) < 0);
    assert_eq!(margins().map(Margin::check), [HomStatus::Ok; 3]);

    // Each bound alone fails. In particular, passing at both outer
    // endpoints cannot justify interpolating across a concave maximum.
    assert_eq!(OUTER.margin(230).check(), HomStatus::BracketFailed);
    assert_eq!(INNER.margin(180).check(), HomStatus::BracketFailed);
}

#[test]
fn one_more_micro_unit_exhausts_the_strict_margin() {
    let equality = Envelope {
        loss_micro: INNER.loss_micro + 1,
        ..INNER
    };
    assert_eq!(equality.margin(200).check(), HomStatus::BracketFailed);
}

proptest! {
    #[test]
    fn endpoint_covers_the_declared_side(
        net_price_milli in 0_u16..=192,
        loss_micro in 0_u32..=10_000,
        pivot in 0_u16..=5000,
        radius in 0_u16..=5000,
    ) {
        let bound = Envelope { net_price_milli, loss_micro };
        // Independent signed arithmetic in billionths of price.
        let excess = |r: u16| {
            let t = i64::from(r);
            (44_000 - i64::from(net_price_milli) * t) * t
                + (i64::from(loss_micro) - 5000) * 1000
        };
        let ok = bound.margin(pivot).check() == HomStatus::Ok;
        prop_assert_eq!(ok, excess(pivot) < 0);
        let step = i64::from(radius) - i64::from(pivot);
        if ok && bound.slope_micro(pivot) * step <= 0 {
            prop_assert!(excess(radius) < 0);
        }
    }
}

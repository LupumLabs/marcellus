use super::{MassRecord, Refusal, SurvivalBounds, certify};
use num_bigint::BigUint;
use proptest::prelude::*;

const HIDDEN: MassRecord = MassRecord {
    scale: 100,
    total: 100,
    retained: 0,
};
const EXACT: SurvivalBounds = SurvivalBounds {
    model_error: 0,
    coupling: 0,
    tail_survival: 0,
};

#[test]
fn forgotten_survival_still_counts_as_loss() {
    let lost = certify(HIDDEN, EXACT, 0).unwrap();
    assert_eq!(lost.offset(), (20_000, 20_000));
    let full = SurvivalBounds {
        tail_survival: 100,
        ..EXACT
    };
    assert_eq!(certify(HIDDEN, full, 49), Err(Refusal::Tolerance));
    assert_eq!(
        certify(HIDDEN, full, 50).unwrap().offset(),
        (10_000, 20_000)
    );
    let odd = MassRecord {
        scale: 3,
        total: 1,
        retained: 0,
    };
    assert_eq!(
        certify(
            odd,
            SurvivalBounds {
                tail_survival: 1,
                ..EXACT
            },
            1
        )
        .unwrap()
        .offset(),
        (5, 18)
    );
}

#[test]
fn coupling_and_model_error_charge_the_closed_threshold() {
    let split = MassRecord {
        retained: 36,
        ..HIDDEN
    };
    let bounds = SurvivalBounds {
        model_error: 10,
        coupling: 25,
        tail_survival: 20,
    };
    // The three charges are 3.6, 24 and 6.4 hundredths.
    assert_eq!(certify(split, bounds, 33), Err(Refusal::Tolerance));
    assert_eq!(
        certify(split, bounds, 34).unwrap().offset(),
        (18_720, 20_000)
    );
    let uncoupled = SurvivalBounds {
        coupling: 0,
        ..bounds
    };
    assert_eq!(certify(split, uncoupled, 9), Err(Refusal::Tolerance));
}

#[test]
fn averaging_orthogonal_inputs_can_saturate_the_mixed_term() {
    // Project (1/2, ±1/2) onto the diagonal. The two records agree,
    // but the true losses are 0 and 1/2. The retained survival is 1/8.
    let record = MassRecord {
        scale: 16,
        total: 8,
        retained: 4,
    };
    let projection = SurvivalBounds {
        model_error: 0,
        coupling: 8,
        tail_survival: 8,
    };
    assert_eq!(certify(record, projection, 4), Err(Refusal::Tolerance));
    let (num, den) = certify(record, projection, 5).unwrap().offset();
    assert_eq!(16 * num - 2 * den, 5 * den);
    let false_independence = SurvivalBounds {
        coupling: 0,
        ..projection
    };
    assert!(certify(record, false_independence, 1).is_ok());
}

#[test]
fn delayed_ramp_charges_half_the_first_omitted_weight() {
    let record = MassRecord {
        scale: 100_000,
        total: 100_000,
        retained: 0,
    };
    let cap = SurvivalBounds {
        tail_survival: 16_664,
        ..EXACT
    };
    assert_eq!(certify(record, cap, 8_331), Err(Refusal::Tolerance));
    let (num, den) = certify(record, cap, 8_332).unwrap().offset();
    assert_eq!(100_000 * num, 91_668 * den);
}

#[test]
fn invalid_records_are_never_clamped() {
    let mut data = MassRecord {
        scale: 0,
        total: 2,
        retained: 3,
    };
    let bounds = SurvivalBounds {
        tail_survival: 2,
        ..EXACT
    };
    assert_eq!(certify(data, bounds, 1), Err(Refusal::ZeroScale));
    data.scale = 1;
    assert_eq!(certify(data, bounds, 1), Err(Refusal::TotalMass));
    data.total = 1;
    assert_eq!(certify(data, bounds, 1), Err(Refusal::RetainedMass));
    data.retained = 1;
    assert_eq!(certify(data, bounds, 1), Err(Refusal::TailSurvival));
}

#[test]
fn full_width_slack_needs_130_bits_before_division() {
    let s = u32::MAX;
    let data = MassRecord {
        scale: s,
        total: s,
        retained: s / 2,
    };
    let mixed = SurvivalBounds {
        coupling: s,
        ..EXACT
    };
    assert!(certify(data, mixed, s).is_ok());
    assert_eq!(certify(data, mixed, s - 1), Err(Refusal::Tolerance));
    let full = SurvivalBounds {
        model_error: s,
        coupling: s,
        tail_survival: s,
    };
    assert_eq!(certify(data, full, s), Err(Refusal::Tolerance));
    let zero = MassRecord {
        total: 0,
        retained: 0,
        ..data
    };
    assert_eq!(
        certify(zero, full, 0).unwrap().offset(),
        (0, 2 * u128::from(s).pow(2))
    );
}

proptest! {
    #[test]
    fn full_width_matches_unbounded_discriminant(words in any::<[u32; 7]>()) {
        let [s, m, a, d, c, w, t] = words;
        let s = s.max(1);
        let m = m.min(s);
        let a = a.min(m);
        let w = w.min(s);
        let data = MassRecord { scale: s, total: m, retained: a };
        let bounds = SurvivalBounds { model_error: d, coupling: c, tail_survival: w };
        let [s,m,a,d,c,w,tol] = [s,m,a,d,c,w,t].map(BigUint::from);
        let r = &m - &a;
        let limit = 2u32 * &s * tol;
        let base = 2u32 * d * &a + &w * &r;
        let ok = limit >= base && (limit-base).pow(2) >= 16u32 * c.pow(2) * a * &r;
        let result = certify(data,bounds,t);
        prop_assert_eq!(result.is_ok(), ok);
        if let Ok(estimate) = result {
            prop_assert_eq!(estimate.inputs(), (data, bounds, t));
            let (num, den) = estimate.offset();
            prop_assert_eq!(BigUint::from(num), 2u32 * &s * m - w * r);
            prop_assert_eq!(BigUint::from(den), 2u32 * s.pow(2));
        }
    }
}

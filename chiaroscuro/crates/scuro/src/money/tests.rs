use super::*;
use proptest::prelude::*;

const USD: Currency = Currency::USD;
const EUR: Currency = Currency::EUR;

fn dec(mantissa: i64, scale: u32) -> Decimal {
    Decimal::new(mantissa, scale)
}

fn usd(mantissa: i64, scale: u32) -> Money {
    Money::new(dec(mantissa, scale), USD)
}

#[test]
fn accessors_reflect_construction() {
    let m = usd(12345, 2);
    assert_eq!(m.amount(), dec(12345, 2));
    assert_eq!(m.currency(), USD);
    assert!(!m.is_zero());
    assert!(Money::zero(USD).is_zero());
}

#[test]
fn non_negative_money_revalidates_construction_and_json() {
    let amount = NonNegativeMoney::new(dec(123, 2), USD).unwrap();
    assert_eq!(amount.money(), usd(123, 2));
    assert_eq!(amount.amount(), dec(123, 2));
    assert_eq!(amount.currency(), USD);
    assert_eq!(NonNegativeMoney::zero(USD).amount(), Decimal::ZERO);
    assert_eq!(
        NonNegativeMoney::try_from(usd(-1, 0)),
        Err(InvalidNonNegativeMoney { currency: USD })
    );

    let json = serde_json::to_string(&amount).unwrap();
    assert_eq!(
        serde_json::from_str::<NonNegativeMoney>(&json).unwrap(),
        amount
    );
    assert!(
        serde_json::from_str::<NonNegativeMoney>(r#"{"amount":"-1","currency":"USD"}"#).is_err()
    );
}

#[test]
fn zero_is_currency_tagged() {
    assert_ne!(Money::zero(USD), Money::zero(EUR));
    assert_eq!(Money::zero(USD), usd(0, 0));
}

#[test]
fn cross_currency_operations_are_rejected() {
    let a = usd(100, 0);
    let b = Money::new(dec(100, 0), EUR);
    assert_eq!(
        a.checked_add(b),
        Err(MoneyError::CurrencyMismatch(CurrencyMismatch {
            left: USD,
            right: EUR,
        }))
    );
    assert!(a.checked_sub(b).is_err());
    assert!(a.checked_cmp(b).is_err());
}

#[test]
fn add_and_sub_within_a_currency_reconcile() {
    let a = usd(15050, 2);
    let b = usd(2550, 2);
    let sum = a.checked_add(b).unwrap();
    assert_eq!(sum, usd(17600, 2));
    assert_eq!(sum.checked_sub(b).unwrap(), a);
}

#[test]
fn magnitude_overflow_is_reported() {
    let max = Money::new(Decimal::MAX, USD);
    assert_eq!(
        max.checked_add(Money::new(Decimal::MAX, USD)),
        Err(MoneyError::Overflow { currency: USD })
    );
}

#[test]
fn inexact_addition_is_rejected_rather_than_rounded() {
    // 29 significant digits at scale 23; adding a finer 1e-24 tick cannot be
    // represented without rounding it away, so `rust_decimal` would return
    // the left operand unchanged. Money refuses instead of lying.
    let a = Money::new(
        Decimal::from_str_exact("108053.27500000000000000000000").unwrap(),
        USD,
    );
    let b = Money::new(
        Decimal::from_str_exact("0.000000000000000000000001").unwrap(),
        USD,
    );
    assert_eq!(a.checked_add(b), Err(MoneyError::Inexact { currency: USD }));
}

#[test]
fn scalar_multiplication_rejects_overflow_and_rounding() {
    assert_eq!(
        Money::new(Decimal::MAX, USD).checked_mul(Decimal::TWO),
        Err(MoneyProductError::Overflow { currency: USD })
    );
    assert_eq!(
        Money::new(
            Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
            USD,
        )
        .checked_mul(Decimal::new(1, 1)),
        Err(MoneyProductError::Inexact { currency: USD })
    );
}

#[test]
fn adding_or_subtracting_zero_is_exact_across_scales() {
    // Zero at a finer scale than the operand must not read as rounding, even
    // at the magnitude extremes where no spare precision exists.
    let bases = [
        Money::new(Decimal::MAX, USD),
        Money::new(-Decimal::MAX, USD),
        usd(12345, 2),
    ];
    for base in bases {
        for zero_scale in 0..6u32 {
            let zero = Money::new(Decimal::new(0, zero_scale), USD);
            assert_eq!(base.checked_add(zero), Ok(base));
            assert_eq!(zero.checked_add(base), Ok(base));
            assert_eq!(base.checked_sub(zero), Ok(base));
        }
    }
}

proptest! {
    #[test]
    fn bounded_amounts_add_exactly_and_reconcile(
        a in any::<i64>(),
        b in any::<i64>(),
        scale in 0u32..12,
    ) {
        let x = Money::new(dec(a, scale), USD);
        let y = Money::new(dec(b, scale), USD);
        // i64 mantissas at modest scale stay far inside Decimal's precision,
        // so the sum is representable exactly and reconciles both ways.
        let sum = x.checked_add(y).unwrap();
        prop_assert_eq!(sum.checked_sub(y).unwrap(), x);
        prop_assert_eq!(sum.checked_sub(x).unwrap(), y);
    }

    #[test]
    fn json_round_trips_with_a_string_amount(mantissa in any::<i64>(), scale in 0u32..8) {
        let money = usd(mantissa, scale);
        let json = serde_json::to_string(&money).unwrap();
        let parsed: Money = serde_json::from_str(&json).unwrap();
        prop_assert_eq!(parsed, money);
        // The amount rides as an exact quoted string, never a float.
        let quoted_amount = format!("\"{}\"", dec(mantissa, scale));
        prop_assert!(json.contains(&quoted_amount));
    }

    #[test]
    fn negation_is_an_involution(mantissa in any::<i64>(), scale in 0u32..8) {
        let money = usd(mantissa, scale);
        prop_assert_eq!(-(-money), money);
        prop_assert_eq!((-money).currency(), money.currency());
    }

    #[test]
    fn same_currency_add_is_commutative(a in any::<i64>(), b in any::<i64>()) {
        let (x, y) = (usd(a, 0), usd(b, 0));
        prop_assert_eq!(x.checked_add(y), y.checked_add(x));
    }

    #[test]
    fn bounded_scalar_products_are_exact(
        amount in -1_000_000_000i64..=1_000_000_000,
        factor in -1_000_000_000i64..=1_000_000_000,
        amount_scale in 0u32..=6,
        factor_scale in 0u32..=6,
    ) {
        let money = Money::new(Decimal::new(amount, amount_scale), USD);
        let factor = Decimal::new(factor, factor_scale);
        let product = money.checked_mul(factor).unwrap();
        prop_assert_eq!(product.amount(), money.amount().checked_mul(factor).unwrap());
        prop_assert_eq!(product.currency(), USD);
    }

    #[test]
    fn checked_cmp_tracks_the_amount_within_a_currency(a in any::<i64>(), b in any::<i64>()) {
        let (x, y) = (usd(a, 0), usd(b, 0));
        prop_assert_eq!(x.checked_cmp(y).unwrap(), a.cmp(&b));
    }
}

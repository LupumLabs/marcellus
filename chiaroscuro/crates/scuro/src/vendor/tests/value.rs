use super::*;

#[test]
fn chiaro_numeric_grammar_binds_exact_values_and_displayed_units() {
    let cases = [
        ("1.", "1", VendorDisplayedUnit::Number),
        (".5x", "0.5", VendorDisplayedUnit::Multiple),
        ("+1.25e2%", "125", VendorDisplayedUnit::Percent),
        (
            "1.0e-28",
            "0.0000000000000000000000000001",
            VendorDisplayedUnit::Number,
        ),
        ("1,250 bps", "1250", VendorDisplayedUnit::BasisPoints),
        (
            "(CN¥1,234.50mM)",
            "-1234.50",
            VendorDisplayedUnit::Currency {
                marker: VendorCurrencyMarker::ChineseYuan,
                scale: VendorCurrencyScale::Millions,
            },
        ),
        (
            "$-2B",
            "-2",
            VendorDisplayedUnit::Currency {
                marker: VendorCurrencyMarker::Dollar,
                scale: VendorCurrencyScale::Billions,
            },
        ),
    ];

    for (raw, expected, unit) in cases {
        let value = VendorDecimal::parse(
            raw,
            VendorNumericGrammar::ChiaroV1,
            VendorNumericContext::Lexeme,
        )
        .unwrap();
        assert_eq!(value.value(), Decimal::from_str_exact(expected).unwrap());
        assert_eq!(value.unit(), unit);
        assert_eq!(value.raw_value(), raw);
    }

    for raw in ["$1%", "1MM", "1e", "--1", "(1)-", "1.2.3"] {
        assert_eq!(
            VendorDecimal::parse(
                raw,
                VendorNumericGrammar::ChiaroV1,
                VendorNumericContext::Lexeme,
            ),
            Err(InvalidVendorDecimal::InvalidLexeme),
            "accepted {raw:?}"
        );
    }
}

#[test]
fn chiaro_contextual_currency_scale_is_derived_and_revalidated() {
    let context = VendorNumericContext::CurrencyScale {
        scale: VendorCurrencyScale::Millions,
    };
    let value =
        VendorDecimal::parse("₩119,427,942.48", VendorNumericGrammar::ChiaroV1, context).unwrap();

    assert_eq!(
        value.value(),
        Decimal::from_str_exact("119427942.48").unwrap()
    );
    assert_eq!(value.context(), context);
    assert_eq!(
        value.unit(),
        VendorDisplayedUnit::Currency {
            marker: VendorCurrencyMarker::Won,
            scale: VendorCurrencyScale::Millions,
        }
    );
    let encoded = serde_json::to_value(&value).unwrap();
    assert_eq!(encoded["context"]["kind"], "currency_scale");
    assert_eq!(
        serde_json::from_value::<VendorDecimal>(encoded).unwrap(),
        value
    );

    for raw in ["119427942.48", "12%", "₩1B"] {
        assert_eq!(
            VendorDecimal::parse(raw, VendorNumericGrammar::ChiaroV1, context),
            Err(InvalidVendorDecimal::InvalidContext),
            "accepted contradictory context for {raw:?}"
        );
    }
}

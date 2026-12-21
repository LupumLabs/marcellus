use std::str::FromStr;

use rust_decimal::Decimal;
use serde_json::{Value, json};

use super::*;
use crate::{
    AnalyticalMetricId, AnalyticalPolarity, CivilDate, Currency, CurrencyResolutionCoordinate,
    CurrencyResolutionEvidence, CurrencyResolutionRevision, CurrencyResolutionStream,
    CurrencyResolutions, EconomicTime, EconomicTimeCoordinate, EconomicTimeEvidence,
    EconomicTimeRevision, EconomicTimeStream, EconomicTimes, EconomicValidity,
    IncomeStatementSection, KnowledgeTime, MetricDisposition, MetricDispositionEntry,
    MetricDispositionKey, MetricDispositions, MetricMapping, MetricMeasurement,
    MonetaryTranslation, MonetaryUnitFamily, Money, Month, ObservationDisposition,
    PeriodRatePolicyId, ResolvedMonetaryAmount, VendorDatasetId, VendorDecimal, VendorEntityKey,
    VendorId, VendorMetric, VendorMetricId, VendorMetricRole, VendorMetricSchemaId,
    VendorNumericContext, VendorNumericGrammar, VendorObservation, VendorPeriod, VendorPeriodId,
    VendorPeriodicity, VendorSource, VendorStatement, VendorStatementKind,
    VendorStatementObservation, VendorStatementSection, VendorValueKind,
};
use proptest::prelude::*;

mod conversion;
mod identity;
mod registry;

fn date(year: u16, month: Month, day: u8) -> CivilDate {
    CivilDate::new(year, month, day).unwrap()
}

fn time(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn series() -> FxSeriesId {
    FxSeriesId::new("ecb-reference-v1").unwrap()
}

fn rate(value: &str) -> FxRate {
    FxRate::new(Decimal::from_str(value).unwrap()).unwrap()
}

fn evidence(value: &str) -> FxRateEvidence {
    FxRateEvidence::new(value).unwrap()
}

fn coordinate(source: Currency, target: Currency) -> FxRateCoordinate {
    FxRateCoordinate::instant_closing(series(), source, target, date(2025, Month::DECEMBER, 31))
        .unwrap()
}

fn revision(known_at: &str, value: &str) -> FxRateRevision {
    FxRateRevision::set(
        time(known_at),
        evidence(&format!("ecb:{known_at}")),
        rate(value),
    )
}

fn stream(
    coordinate: FxRateCoordinate,
    revisions: impl IntoIterator<Item = FxRateRevision>,
) -> FxRateStream {
    FxRateStream::try_new(coordinate, revisions).unwrap()
}

fn source_statement(raw: &str) -> VendorStatement {
    let metric = VendorMetricId::new("fx-source").unwrap();
    let period = VendorPeriodId::new("fy-2025").unwrap();
    VendorStatement::try_new(
        VendorSource::new(
            VendorId::new("chiaro").unwrap(),
            VendorEntityKey::new("vendor-entity-1").unwrap(),
            VendorDatasetId::new("dataset-2025").unwrap(),
            time("2026-01-01T00:00:00Z"),
        ),
        VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [VendorMetric::primary(
            metric.clone(),
            "FX source",
            "Income Statement",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            VendorValueKind::Amount,
        )
        .unwrap()],
        [VendorPeriod::annual(
            period.clone(),
            date(2025, Month::DECEMBER, 31),
        )],
        [VendorObservation::numeric(
            metric,
            period,
            VendorDecimal::parse(
                raw,
                VendorNumericGrammar::ChiaroV1,
                VendorNumericContext::Lexeme,
            )
            .unwrap(),
        )],
    )
    .unwrap()
}

fn only_observation(statement: &VendorStatement) -> VendorStatementObservation<'_> {
    statement.bound_observations().next().unwrap()
}

fn metric_dispositions(polarity: AnalyticalPolarity) -> MetricDispositions {
    MetricDispositions::try_new([MetricDispositionEntry::new(
        MetricDispositionKey::new(
            VendorId::new("chiaro").unwrap(),
            VendorMetricSchemaId::new("chiaro-financial-v1").unwrap(),
            VendorStatementKind::IncomeStatement,
            VendorMetricId::new("fx-source").unwrap(),
        ),
        MetricDisposition::Map(
            MetricMapping::try_new(
                AnalyticalMetricId::new("revenue").unwrap(),
                VendorMetricRole::Primary {
                    value_kind: VendorValueKind::Amount,
                },
                MetricMeasurement::Monetary {
                    unit: MonetaryUnitFamily::Amount,
                    translation: MonetaryTranslation::Duration {
                        rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
                    },
                },
                polarity,
            )
            .unwrap(),
        ),
    )])
    .unwrap()
}

fn currency_resolutions(source: &VendorStatement, currency: Currency) -> CurrencyResolutions {
    let coordinate =
        CurrencyResolutionCoordinate::for_observation(only_observation(source)).unwrap();
    CurrencyResolutions::try_new([CurrencyResolutionStream::try_new(
        coordinate,
        [CurrencyResolutionRevision::resolve(
            time("2026-01-01T00:00:00Z"),
            CurrencyResolutionEvidence::new("test-currency-registry").unwrap(),
            currency,
            EconomicValidity::unbounded(),
        )],
    )
    .unwrap()])
    .unwrap()
}

fn economic_times(source: &VendorStatement) -> EconomicTimes {
    EconomicTimes::try_new([EconomicTimeStream::try_new(
        EconomicTimeCoordinate::for_observation(only_observation(source)),
        [EconomicTimeRevision::set(
            time("2026-01-01T00:00:00Z"),
            EconomicTimeEvidence::new("test-economic-calendar").unwrap(),
            EconomicTime::duration(
                date(2025, Month::JANUARY, 1),
                date(2025, Month::DECEMBER, 31),
            )
            .unwrap(),
        )],
    )
    .unwrap()])
    .unwrap()
}

fn resolved_source<'resolutions, 'profile, 'observation>(
    resolutions: &'resolutions CurrencyResolutions,
    times: &'profile EconomicTimes,
    dispositions: &'profile MetricDispositions,
    source: &'observation VendorStatement,
) -> ResolvedMonetaryAmount<'resolutions, 'profile, 'observation> {
    let ObservationDisposition::Mapped(mapped) = dispositions
        .disposition_for(only_observation(source))
        .unwrap()
    else {
        panic!("test disposition must map");
    };
    let source_with_time = times
        .resolve(mapped, time("2026-02-01T00:00:00Z"))
        .unwrap()
        .into_monetary()
        .unwrap();
    resolutions
        .resolve(source_with_time)
        .unwrap()
        .normalize_source_amount()
        .unwrap()
}

proptest! {
    #[test]
    fn positive_exact_rates_round_trip(mantissa in 1i64..=i64::MAX, scale in 0u32..=18) {
        let rate = FxRate::new(Decimal::new(mantissa, scale)).unwrap();
        let encoded = serde_json::to_string(&rate).unwrap();
        prop_assert_eq!(serde_json::from_str::<FxRate>(&encoded).unwrap(), rate);
    }

    #[test]
    fn bounded_conversion_matches_the_exact_decimal_product(
        amount in -1_000_000_000i64..=1_000_000_000,
        rate_mantissa in 1i64..=1_000_000_000,
        amount_scale in 0u32..=6,
        rate_scale in 0u32..=6,
    ) {
        let source_value = Decimal::new(amount, amount_scale);
        let statement = source_statement(&format!("${source_value}"));
        let resolutions = currency_resolutions(&statement, Currency::USD);
        let dispositions = metric_dispositions(AnalyticalPolarity::Preserve);
        let times = economic_times(&statement);
        let source = resolved_source(&resolutions, &times, &dispositions, &statement);
        let rate = Decimal::new(rate_mantissa, rate_scale);
        let CurrencyConversion::RequiresRate(required) =
            CurrencyConversion::new(source, Currency::EUR)
        else {
            unreachable!("property currencies differ");
        };
        let coordinate = required.coordinate(series());
        let rates = FxRates::try_new([stream(
            coordinate.clone(),
            [FxRateRevision::set(
                time("2026-01-01T00:00:00Z"),
                evidence("property"),
                FxRate::new(rate).unwrap(),
            )],
        )])
        .unwrap();
        let selected = rates
            .rate_at(&coordinate, time("2026-02-01T00:00:00Z"))
            .unwrap();
        let converted = required.apply(selected).unwrap();
        prop_assert_eq!(
            converted.target().amount(),
            source.money().amount().checked_mul(rate).unwrap()
        );
        prop_assert_eq!(converted.target().currency(), Currency::EUR);
        prop_assert_eq!(
            converted.source().resolution().revision(),
            source.resolution().revision()
        );
    }
}

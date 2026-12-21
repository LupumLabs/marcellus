use std::fmt;

use rust_decimal::Decimal;
use serde::de::Visitor;
use serde::{Deserialize, Deserializer, Serialize};

use super::InvalidVendorText;

pub(super) const MAX_RAW_VALUE_BYTES: usize = 16_384;

#[derive(Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct VendorRawValue(Box<str>);

impl VendorRawValue {
    /// Construct a raw display value, including an empty value.
    ///
    /// # Errors
    /// Returns [`InvalidVendorText`] when `value` is oversized.
    pub fn new(value: &str) -> Result<Self, InvalidVendorText> {
        if value.len() > MAX_RAW_VALUE_BYTES {
            return Err(InvalidVendorText::TooLong {
                field: "raw value",
                length: value.len(),
                maximum: MAX_RAW_VALUE_BYTES,
            });
        }
        Ok(Self(value.into()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for VendorRawValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VendorRawValue")
            .field("bytes", &self.0.len())
            .finish_non_exhaustive()
    }
}

impl<'de> Deserialize<'de> for VendorRawValue {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_str(VendorRawValueVisitor)
    }
}

struct VendorRawValueVisitor;

impl Visitor<'_> for VendorRawValueVisitor {
    type Value = VendorRawValue;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "a vendor raw value of at most {MAX_RAW_VALUE_BYTES} bytes"
        )
    }

    fn visit_str<E>(self, value: &str) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        VendorRawValue::new(value).map_err(E::custom)
    }

    fn visit_string<E>(self, value: String) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        if value.len() > MAX_RAW_VALUE_BYTES {
            return Err(E::custom(InvalidVendorText::TooLong {
                field: "raw value",
                length: value.len(),
                maximum: MAX_RAW_VALUE_BYTES,
            }));
        }
        Ok(VendorRawValue(value.into_boxed_str()))
    }
}

/// A currency marker retained from a vendor's display text.
///
/// A marker is not an ISO 4217 currency identity. Currency resolution remains
/// an explicit normalization step.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VendorCurrencyMarker {
    #[serde(rename = "$")]
    Dollar,
    #[serde(rename = "€")]
    Euro,
    #[serde(rename = "£")]
    Pound,
    #[serde(rename = "¥")]
    Yen,
    #[serde(rename = "₩")]
    Won,
    #[serde(rename = "HK$")]
    HongKongDollar,
    #[serde(rename = "NT$")]
    NewTaiwanDollar,
    #[serde(rename = "CN¥")]
    ChineseYuan,
    #[serde(rename = "CHF")]
    SwissFranc,
    #[serde(rename = "₹")]
    IndianRupee,
    #[serde(rename = "SGD")]
    SingaporeDollar,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VendorCurrencyScale {
    Units,
    Millions,
    Billions,
}

/// The display unit attached to one vendor numeric observation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum VendorDisplayedUnit {
    Number,
    Percent,
    BasisPoints,
    Multiple,
    Currency {
        marker: VendorCurrencyMarker,
        scale: VendorCurrencyScale,
    },
}

/// The closed grammar used to bind a displayed lexeme to an exact value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VendorNumericGrammar {
    /// Chiaro's Protocol 6 table-cell grammar.
    ChiaroV1,
}

/// Bounded source context that participates in numeric unit derivation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum VendorNumericContext {
    /// The lexeme carries all displayed-unit evidence.
    Lexeme,
    /// A surrounding source declaration supplies the currency scale.
    CurrencyScale { scale: VendorCurrencyScale },
}

/// A source lexeme and context validated into an exact value and unit.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct VendorDecimal {
    grammar: VendorNumericGrammar,
    context: VendorNumericContext,
    raw_value: VendorRawValue,
    #[serde(skip)]
    value: Decimal,
    #[serde(skip)]
    unit: VendorDisplayedUnit,
}

impl VendorDecimal {
    /// Parse a bounded source lexeme under an explicit grammar.
    ///
    /// The returned value is before displayed currency scale, analytical
    /// polarity, or FX translation.
    ///
    /// # Errors
    /// Returns [`InvalidVendorDecimal`] when the lexeme is oversized, is not
    /// numeric under `grammar`, contradicts `context`, or cannot be represented
    /// exactly.
    pub fn parse(
        raw_value: &str,
        grammar: VendorNumericGrammar,
        context: VendorNumericContext,
    ) -> Result<Self, InvalidVendorDecimal> {
        let raw_value = VendorRawValue::new(raw_value)?;
        Self::from_raw_value(raw_value, grammar, context)
    }

    fn from_raw_value(
        raw_value: VendorRawValue,
        grammar: VendorNumericGrammar,
        context: VendorNumericContext,
    ) -> Result<Self, InvalidVendorDecimal> {
        let (value, lexeme_unit) = match grammar {
            VendorNumericGrammar::ChiaroV1 => parse_chiaro_decimal(raw_value.as_str())?,
        };
        let unit = apply_numeric_context(lexeme_unit, context)?;
        Ok(Self {
            grammar,
            context,
            raw_value,
            value,
            unit,
        })
    }

    #[must_use]
    pub const fn grammar(&self) -> VendorNumericGrammar {
        self.grammar
    }

    #[must_use]
    pub const fn context(&self) -> VendorNumericContext {
        self.context
    }

    #[must_use]
    pub fn raw_value(&self) -> &str {
        self.raw_value.as_str()
    }

    #[must_use]
    pub const fn value(&self) -> Decimal {
        self.value
    }

    #[must_use]
    pub const fn unit(&self) -> VendorDisplayedUnit {
        self.unit
    }
}

impl fmt::Debug for VendorDecimal {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("VendorDecimal")
            .field("grammar", &self.grammar)
            .field("context", &self.context)
            .field("unit", &self.unit)
            .field("raw_bytes", &self.raw_value.as_str().len())
            .finish_non_exhaustive()
    }
}

impl<'de> Deserialize<'de> for VendorDecimal {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = VendorDecimalRepr::deserialize(deserializer)?;
        Self::from_raw_value(repr.raw_value, repr.grammar, repr.context)
            .map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VendorDecimalRepr {
    grammar: VendorNumericGrammar,
    context: VendorNumericContext,
    raw_value: VendorRawValue,
}

/// Why a source numeric lexeme could not become an exact vendor decimal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidVendorDecimal {
    #[error(transparent)]
    InvalidText(#[from] InvalidVendorText),
    #[error("vendor numeric lexeme does not match its declared grammar")]
    InvalidLexeme,
    #[error("vendor numeric context contradicts its source lexeme")]
    InvalidContext,
    #[error("vendor numeric lexeme is outside the exact decimal range")]
    OutOfRange,
}

fn apply_numeric_context(
    lexeme_unit: VendorDisplayedUnit,
    context: VendorNumericContext,
) -> Result<VendorDisplayedUnit, InvalidVendorDecimal> {
    match context {
        VendorNumericContext::Lexeme => Ok(lexeme_unit),
        VendorNumericContext::CurrencyScale { scale } => match lexeme_unit {
            VendorDisplayedUnit::Currency {
                marker,
                scale: VendorCurrencyScale::Units,
            } => Ok(VendorDisplayedUnit::Currency { marker, scale }),
            VendorDisplayedUnit::Currency {
                marker,
                scale: lexeme_scale,
            } if lexeme_scale == scale => Ok(VendorDisplayedUnit::Currency { marker, scale }),
            VendorDisplayedUnit::Number
            | VendorDisplayedUnit::Percent
            | VendorDisplayedUnit::BasisPoints
            | VendorDisplayedUnit::Multiple
            | VendorDisplayedUnit::Currency { .. } => Err(InvalidVendorDecimal::InvalidContext),
        },
    }
}

fn parse_chiaro_decimal(
    raw_value: &str,
) -> Result<(Decimal, VendorDisplayedUnit), InvalidVendorDecimal> {
    let trimmed = raw_value.trim_matches(is_ecmascript_whitespace);
    let parenthesized = trimmed.starts_with('(')
        && trimmed.ends_with(')')
        && !trimmed.chars().any(is_ecmascript_line_terminator);
    let unwrapped = if parenthesized {
        &trimmed[1..trimmed.len() - 1]
    } else {
        trimmed
    };
    let normalized = unwrapped
        .chars()
        .filter(|character| !is_ecmascript_whitespace(*character) && *character != ',')
        .collect::<String>();
    let (outer_negative, unsigned) = strip_sign(&normalized);
    let (marker, after_marker) = strip_currency_marker(unsigned);
    let (inner_negative, number_with_suffix) = strip_sign(after_marker);
    if outer_negative.is_some() && inner_negative.is_some()
        || parenthesized && (outer_negative.is_some() || inner_negative.is_some())
    {
        return Err(InvalidVendorDecimal::InvalidLexeme);
    }
    let (suffix, digits) = strip_display_suffix(number_with_suffix);
    if !valid_decimal_digits(digits)
        || marker.is_some() && suffix.is_some_and(|suffix| !is_currency_scale(suffix))
        || marker.is_none() && suffix.is_some_and(is_currency_scale)
    {
        return Err(InvalidVendorDecimal::InvalidLexeme);
    }

    let mut value = parse_exact_decimal(digits)?;
    let negative = parenthesized || outer_negative == Some(true) || inner_negative == Some(true);
    if negative {
        value = -value;
    }

    let unit = match marker {
        Some(marker) => VendorDisplayedUnit::Currency {
            marker,
            scale: match suffix {
                Some(suffix) if suffix.eq_ignore_ascii_case("MM") => VendorCurrencyScale::Millions,
                Some(suffix) if suffix.eq_ignore_ascii_case("B") => VendorCurrencyScale::Billions,
                None => VendorCurrencyScale::Units,
                Some(_) => return Err(InvalidVendorDecimal::InvalidLexeme),
            },
        },
        None => match suffix {
            Some("%") => VendorDisplayedUnit::Percent,
            Some(suffix) if suffix.eq_ignore_ascii_case("bps") => VendorDisplayedUnit::BasisPoints,
            Some(suffix) if suffix.eq_ignore_ascii_case("x") => VendorDisplayedUnit::Multiple,
            None => VendorDisplayedUnit::Number,
            Some(_) => return Err(InvalidVendorDecimal::InvalidLexeme),
        },
    };
    Ok((value, unit))
}

fn parse_exact_decimal(value: &str) -> Result<Decimal, InvalidVendorDecimal> {
    let exponent_index = value.bytes().position(|byte| matches!(byte, b'e' | b'E'));
    let (mantissa, exponent) =
        exponent_index.map_or((value, "0"), |index| (&value[..index], &value[index + 1..]));
    let exponent = exponent
        .parse::<i64>()
        .map_err(|_| InvalidVendorDecimal::OutOfRange)?;
    let fraction_digits = mantissa
        .find('.')
        .map_or(0usize, |point| mantissa.len() - point - 1);
    let coefficient = mantissa
        .bytes()
        .filter(|byte| *byte != b'.')
        .skip_while(|byte| *byte == b'0')
        .map(char::from)
        .collect::<String>();
    if coefficient.is_empty() {
        return Ok(Decimal::ZERO);
    }

    let mut coefficient = coefficient.as_str();
    let trailing_zeros = coefficient
        .bytes()
        .rev()
        .take_while(|byte| *byte == b'0')
        .count();
    coefficient = &coefficient[..coefficient.len() - trailing_zeros];
    if coefficient.len() > 29 {
        return Err(InvalidVendorDecimal::OutOfRange);
    }
    let power = exponent
        .checked_sub(i64::try_from(fraction_digits).map_err(|_| InvalidVendorDecimal::OutOfRange)?)
        .and_then(|power| power.checked_add(i64::try_from(trailing_zeros).ok()?))
        .ok_or(InvalidVendorDecimal::OutOfRange)?;

    let canonical = if power >= 0 {
        let zeros = usize::try_from(power).map_err(|_| InvalidVendorDecimal::OutOfRange)?;
        let length = coefficient
            .len()
            .checked_add(zeros)
            .filter(|length| *length <= 29)
            .ok_or(InvalidVendorDecimal::OutOfRange)?;
        let mut canonical = String::with_capacity(length);
        canonical.push_str(coefficient);
        canonical.extend(std::iter::repeat_n('0', zeros));
        canonical
    } else {
        let scale = power
            .checked_neg()
            .and_then(|scale| u32::try_from(scale).ok())
            .filter(|scale| *scale <= Decimal::MAX_SCALE)
            .ok_or(InvalidVendorDecimal::OutOfRange)?;
        let integer_digits = i64::try_from(coefficient.len())
            .map_err(|_| InvalidVendorDecimal::OutOfRange)?
            - i64::from(scale);
        if integer_digits > 0 {
            let point =
                usize::try_from(integer_digits).map_err(|_| InvalidVendorDecimal::OutOfRange)?;
            let mut canonical = String::with_capacity(coefficient.len() + 1);
            canonical.push_str(&coefficient[..point]);
            canonical.push('.');
            canonical.push_str(&coefficient[point..]);
            canonical
        } else {
            let zeros =
                usize::try_from(-integer_digits).map_err(|_| InvalidVendorDecimal::OutOfRange)?;
            let mut canonical = String::with_capacity(2 + zeros + coefficient.len());
            canonical.push_str("0.");
            canonical.extend(std::iter::repeat_n('0', zeros));
            canonical.push_str(coefficient);
            canonical
        }
    };
    Decimal::from_str_exact(&canonical).map_err(|_| InvalidVendorDecimal::OutOfRange)
}

const fn is_ecmascript_line_terminator(character: char) -> bool {
    matches!(character, '\n' | '\r' | '\u{2028}' | '\u{2029}')
}

const fn is_ecmascript_whitespace(character: char) -> bool {
    matches!(
        character,
        '\u{0009}' | '\u{000B}' | '\u{000C}' | '\u{0020}' | '\u{00A0}' | '\u{1680}' | '\u{2000}'
            ..='\u{200A}' | '\u{202F}' | '\u{205F}' | '\u{3000}' | '\u{FEFF}'
    ) || is_ecmascript_line_terminator(character)
}

fn strip_sign(value: &str) -> (Option<bool>, &str) {
    match value.as_bytes().first() {
        Some(b'+') => (Some(false), &value[1..]),
        Some(b'-') => (Some(true), &value[1..]),
        _ => (None, value),
    }
}

fn strip_currency_marker(value: &str) -> (Option<VendorCurrencyMarker>, &str) {
    const MARKERS: [(&str, VendorCurrencyMarker); 11] = [
        ("HK$", VendorCurrencyMarker::HongKongDollar),
        ("NT$", VendorCurrencyMarker::NewTaiwanDollar),
        ("CN¥", VendorCurrencyMarker::ChineseYuan),
        ("CHF", VendorCurrencyMarker::SwissFranc),
        ("SGD", VendorCurrencyMarker::SingaporeDollar),
        ("$", VendorCurrencyMarker::Dollar),
        ("€", VendorCurrencyMarker::Euro),
        ("£", VendorCurrencyMarker::Pound),
        ("¥", VendorCurrencyMarker::Yen),
        ("₩", VendorCurrencyMarker::Won),
        ("₹", VendorCurrencyMarker::IndianRupee),
    ];
    for (text, marker) in MARKERS {
        if value
            .get(..text.len())
            .is_some_and(|prefix| prefix.eq_ignore_ascii_case(text))
        {
            return (Some(marker), &value[text.len()..]);
        }
    }
    (None, value)
}

fn strip_display_suffix(value: &str) -> (Option<&str>, &str) {
    for suffix in ["bps", "MM", "%", "x", "B"] {
        let start = value.len().saturating_sub(suffix.len());
        if value
            .get(start..)
            .is_some_and(|candidate| candidate.eq_ignore_ascii_case(suffix))
        {
            return (Some(&value[start..]), &value[..start]);
        }
    }
    (None, value)
}

fn is_currency_scale(value: &str) -> bool {
    value.eq_ignore_ascii_case("MM") || value.eq_ignore_ascii_case("B")
}

fn valid_decimal_digits(value: &str) -> bool {
    let mut exponent_parts = value.split(['e', 'E']);
    let mantissa = exponent_parts.next().unwrap_or_default();
    let exponent = exponent_parts.next();
    if exponent_parts.next().is_some() {
        return false;
    }
    if let Some(exponent) = exponent {
        let exponent = exponent.strip_prefix(['+', '-']).unwrap_or(exponent);
        if exponent.is_empty() || !exponent.bytes().all(|byte| byte.is_ascii_digit()) {
            return false;
        }
    }

    let mut decimal_parts = mantissa.split('.');
    let integer = decimal_parts.next().unwrap_or_default();
    let fraction = decimal_parts.next();
    if decimal_parts.next().is_some() {
        return false;
    }
    match fraction {
        Some(fraction) => {
            (!integer.is_empty() || !fraction.is_empty())
                && integer.bytes().all(|byte| byte.is_ascii_digit())
                && fraction.bytes().all(|byte| byte.is_ascii_digit())
        }
        None => !integer.is_empty() && integer.bytes().all(|byte| byte.is_ascii_digit()),
    }
}

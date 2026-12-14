//! Exact decimal spellings at the packet trust boundary.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;

/// A printed decimal read as the exact rational it spells.
///
/// The packet convention is that printed decimal endpoints are exact. The
/// grammar is `[+-]? digit+ ('.' digit+)?` in ASCII: one optional sign, at
/// least one integer digit and, after a point, at least one fraction digit.
/// `"0."`, `".5"`, exponents, whitespace and every other byte are refused as
/// [`CertificateRefusal::MalformedDecimal`], so each spelling has one reading.
///
/// The spelled length is capped at 512 ASCII bytes; longer input is refused
/// as [`CertificateRefusal::OperandWidth`] before any arithmetic. Within the
/// cap, numerator and `10^k` need under 1701 bits, so the register width is
/// never exceeded; [`CertificateRefusal::Capacity`] remains the checked
/// refusal for that overflow. Whether the value is admitted as a comparison
/// operand is decided later, against `OPERAND_BITS`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExactDecimal(CertificateRational);

/// Longest admitted decimal spelling, in ASCII bytes.
const MAX_DECIMAL_BYTES: usize = 512;

fn digits(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.iter().all(u8::is_ascii_digit)
}

impl ExactDecimal {
    pub fn parse(text: &str) -> Result<Self, CertificateRefusal> {
        let bytes = text.as_bytes();
        if bytes.len() > MAX_DECIMAL_BYTES {
            return Err(CertificateRefusal::OperandWidth);
        }
        let (negative, body) = match bytes.first() {
            Some(b'-') => (true, &bytes[1..]),
            Some(b'+') => (false, &bytes[1..]),
            _ => (false, bytes),
        };
        let (whole, fraction) = match body.iter().position(|&b| b == b'.') {
            Some(point) => (&body[..point], &body[point + 1..]),
            None => (body, &[][..]),
        };
        let has_point = whole.len() != body.len();
        if !digits(whole) || (has_point && !digits(fraction)) {
            return Err(CertificateRefusal::MalformedDecimal);
        }
        let all = whole.iter().chain(fraction).copied();
        Ok(Self(CertificateRational::decimal(
            negative,
            all,
            fraction.len(),
        )?))
    }

    pub fn rational(&self) -> &CertificateRational {
        &self.0
    }

    pub fn into_rational(self) -> CertificateRational {
        self.0
    }
}

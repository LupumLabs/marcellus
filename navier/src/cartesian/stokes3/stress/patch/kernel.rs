//! Pure integer rows selected for a later source correspondence proof.
use super::{
    PatchTraction3Error, TurnSpan3,
    arithmetic::{Integer, Interval},
    weights::PatchWeight3,
};

pub(super) fn term(
    stress: u64,
    lengths: [u64; 2],
    weights: [PatchWeight3; 3],
) -> Result<Interval, PatchTraction3Error> {
    let value = Interval::exact(Integer::product([stress, lengths[0], lengths[1]])?);
    let first = value.weight(weights[0])?;
    let second = first.weight(weights[1])?;
    second.weight(weights[2])
}

pub(super) fn gauge(
    sum: &Integer,
    lengths: [u64; 2],
    spans: [TurnSpan3; 2],
    cells: usize,
) -> Result<Interval, PatchTraction3Error> {
    let first = sum.factor(lengths[0])?;
    let second = first.factor(lengths[1])?;
    let third = second.multiply(u64::from(spans[0].numerator()), false)?;
    let numerator = third
        .multiply(u64::from(spans[1].numerator()), false)?
        .shift(144)?;
    let denominator = (cells as u128)
        .checked_mul(u128::from(spans[0].denominator()))
        .and_then(|n| n.checked_mul(u128::from(spans[1].denominator())))
        .ok_or(PatchTraction3Error::Capacity)?;
    Ok(Interval {
        lower: numerator.divide(denominator, false)?,
        upper: numerator.divide(denominator, true)?,
    })
}

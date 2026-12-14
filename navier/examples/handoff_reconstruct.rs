//! Bounded stored-word adapter for the moving-shell diagnostic.

use std::io::{self, Read, Write};
use std::process::ExitCode;

use navier::reference::handoff::{EncodingLimit, ReconstructionBudget, Words, admit_lift};

const REQUEST: &[u8; 8] = b"NVHND001";
const RESPONSE: &[u8; 8] = b"NVHNR001";
const MAX_INPUT: usize = 24 + 4096 * 10 + 64 * 8;
const BUILD: Option<&str> = option_env!("NAVIER_HANDOFF_SOURCE_SHA256");

#[derive(Debug, PartialEq, Eq)]
enum Refusal {
    Format,
    Admission,
    Reconstruction,
    Encoding,
    Io,
}

impl Refusal {
    fn code(&self) -> u8 {
        match self {
            Self::Format => 2,
            Self::Admission => 3,
            Self::Reconstruction => 4,
            Self::Encoding => 5,
            Self::Io => 6,
        }
    }
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn word<const N: usize>(&mut self) -> Result<[u8; N], Refusal> {
        let (word, rest) = self.0.split_at_checked(N).ok_or(Refusal::Format)?;
        self.0 = rest;
        word.try_into().map_err(|_| Refusal::Format)
    }
}

fn reconstruct(input: &[u8]) -> Result<Vec<u8>, Refusal> {
    if input.len() > MAX_INPUT {
        return Err(Refusal::Format);
    }
    let mut reader = Reader(input);
    if &reader.word::<8>()? != REQUEST {
        return Err(Refusal::Format);
    }
    let fine = u32::from_le_bytes(reader.word()?) as usize;
    let coarse = u32::from_le_bytes(reader.word()?) as usize;
    let limit = EncodingLimit::from_bits(u64::from_le_bytes(reader.word()?))
        .map_err(|_| Refusal::Format)?;
    if !(1..=4096).contains(&fine) || !(1..=64).contains(&coarse) || coarse > fine {
        return Err(Refusal::Format);
    }
    if input.len() != 24 + fine * 10 + coarse * 8 {
        return Err(Refusal::Format);
    }
    let mut owners = Vec::with_capacity(fine);
    let mut capacities = Vec::with_capacity(fine);
    let mut amounts = Vec::with_capacity(coarse);
    for _ in 0..fine {
        owners.push(u16::from_le_bytes(reader.word()?) as usize);
        capacities.push(u64::from_le_bytes(reader.word()?));
    }
    for _ in 0..coarse {
        amounts.push(u64::from_le_bytes(reader.word()?));
    }
    let admitted = admit_lift(Words {
        owners: &owners,
        capacities: &capacities,
        amounts: &amounts,
    })
    .map_err(|_| Refusal::Admission)?;
    let mut budget = ReconstructionBudget::new(1);
    let checked = admitted
        .reconstruct_uniform(&mut budget)
        .map_err(|_| Refusal::Reconstruction)?
        .check(limit)
        .map_err(|_| Refusal::Encoding)?;
    let field = checked.field();
    let mut output = Vec::with_capacity(77 + input.len() + 66 * 8 + fine * 8);
    output.extend_from_slice(RESPONSE);
    output.extend_from_slice(
        BUILD
            .unwrap_or("0000000000000000000000000000000000000000000000000000000000000000")
            .as_bytes(),
    );
    output.push((1 - budget.remaining()) as u8);
    output.extend_from_slice(&(input.len() as u32).to_le_bytes());
    output.extend_from_slice(input);
    for limb in field.encoding_bound().numerator().limbs() {
        output.extend_from_slice(&limb.to_le_bytes());
    }
    for amount in field.amounts() {
        output.extend_from_slice(&amount.to_le_bytes());
    }
    Ok(output)
}

fn run() -> Result<(), Refusal> {
    if std::env::args_os().len() != 1
        || !BUILD.is_some_and(|id| id.len() == 64 && id.bytes().all(|b| b.is_ascii_hexdigit()))
    {
        return Err(Refusal::Format);
    }
    let mut input = Vec::new();
    io::stdin()
        .take((MAX_INPUT + 1) as u64)
        .read_to_end(&mut input)
        .map_err(|_| Refusal::Io)?;
    let output = reconstruct(&input)?;
    io::stdout().write_all(&output).map_err(|_| Refusal::Io)
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(refusal) => {
            eprintln!("handoff reconstruction refused: {refusal:?}");
            ExitCode::from(refusal.code())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(capacities: &[f64], owners: &[u16], amounts: &[f64], limit: f64) -> Vec<u8> {
        let mut bytes = REQUEST.to_vec();
        bytes.extend_from_slice(&(capacities.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&(amounts.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&limit.to_bits().to_le_bytes());
        for (&capacity, &owner) in capacities.iter().zip(owners) {
            bytes.extend_from_slice(&owner.to_le_bytes());
            bytes.extend_from_slice(&capacity.to_bits().to_le_bytes());
        }
        for &amount in amounts {
            bytes.extend_from_slice(&amount.to_bits().to_le_bytes());
        }
        bytes
    }

    #[test]
    fn response_binds_request_credit_and_source_order() {
        let input = request(&[1.0, 3.0, 1.0], &[0, 1, 0], &[1.0, 2.0], 0.0);
        let response = reconstruct(&input).unwrap();
        assert_eq!(&response[..8], RESPONSE);
        assert_eq!(response[72], 1);
        assert_eq!(
            u32::from_le_bytes(response[73..77].try_into().unwrap()) as usize,
            input.len()
        );
        assert_eq!(&response[77..77 + input.len()], &input);
        let bound_end = 77 + input.len() + 66 * 8;
        assert!(
            response[77 + input.len()..bound_end]
                .iter()
                .all(|&b| b == 0)
        );
        let expected: Vec<_> = [0.5_f64, 2.0, 0.5]
            .into_iter()
            .flat_map(|x| x.to_bits().to_le_bytes())
            .collect();
        assert_eq!(&response[bound_end..], &expected);
    }

    #[test]
    fn incomplete_trailing_and_oversized_requests_refuse() {
        let input = request(&[1.0], &[0], &[0.5], 0.0);
        for end in 0..input.len() {
            assert_eq!(reconstruct(&input[..end]), Err(Refusal::Format));
        }
        let mut trailing = input;
        trailing.push(0);
        assert_eq!(reconstruct(&trailing), Err(Refusal::Format));
        assert_eq!(reconstruct(&vec![0; MAX_INPUT + 1]), Err(Refusal::Format));
        let mut dimensions = request(&[1.0], &[0], &[0.5], 0.0);
        dimensions[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(reconstruct(&dimensions), Err(Refusal::Format));
    }

    #[test]
    fn admission_and_allowance_refusals_publish_no_field() {
        for input in [
            request(&[1.0], &[1], &[0.5], 0.0),
            request(&[1.0], &[0], &[2.0], 0.0),
            request(&[f64::NAN], &[0], &[0.0], 0.0),
        ] {
            assert_eq!(reconstruct(&input), Err(Refusal::Admission));
        }
        assert_eq!(
            reconstruct(&request(&[1.0, 2.0], &[0, 0], &[1.0], 0.0)),
            Err(Refusal::Encoding)
        );
        assert_eq!(
            reconstruct(&request(&[1.0], &[0], &[0.0], f64::NAN)),
            Err(Refusal::Format)
        );
    }

    #[test]
    fn maximum_request_has_a_bounded_response() {
        let capacities = vec![f64::MAX; 4096];
        let owners: Vec<_> = (0..4096).map(|i| (i % 64) as u16).collect();
        let input = request(&capacities, &owners, &[f64::MAX; 64], 0.0);
        assert_eq!(input.len(), MAX_INPUT);
        assert_eq!(
            reconstruct(&input).unwrap().len(),
            77 + MAX_INPUT + 66 * 8 + 4096 * 8
        );
    }
}

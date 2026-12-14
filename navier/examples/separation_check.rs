//! Bounded offline adapter for exact finite-system infeasibility witnesses.

use std::io::{self, Read, Write};
use std::process::ExitCode;

use navier::separation::{
    Budget, Combination, MAX_COLUMNS, MAX_ROWS, MAX_TERMS, MAX_WEIGHTS, Problem, Row, Term, Weight,
    Witness, Word, verify,
};

const MAGIC: &[u8; 8] = b"NVSEP001";
const MAX_INPUT: usize = 5 * 1024 * 1024;

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn word<const N: usize>(&mut self) -> Result<[u8; N], &'static str> {
        let (word, rest) = self.0.split_at_checked(N).ok_or("truncated request")?;
        self.0 = rest;
        word.try_into().map_err(|_| "truncated word")
    }

    fn count(&mut self, maximum: usize) -> Result<usize, &'static str> {
        let count = usize::from(u16::from_le_bytes(self.word()?));
        if count > maximum {
            return Err("count exceeds limit");
        }
        Ok(count)
    }

    fn scalar(&mut self) -> Result<Word, &'static str> {
        Word::from_bits(u64::from_le_bytes(self.word()?)).map_err(|_| "invalid word")
    }

    fn combination(&mut self, remaining: &mut usize) -> Result<Combination, &'static str> {
        let count = self.count(MAX_ROWS.min(*remaining))?;
        *remaining -= count;
        let mut weights = Vec::new();
        weights
            .try_reserve_exact(count)
            .map_err(|_| "allocation failed")?;
        for _ in 0..count {
            let row = u16::from_le_bytes(self.word()?);
            weights.push(Weight::new(row, self.scalar()?).map_err(|_| "invalid weight")?);
        }
        Combination::new(weights).map_err(|_| "invalid combination")
    }
}

fn check(input: &[u8]) -> Result<String, &'static str> {
    if input.len() > MAX_INPUT {
        return Err("oversized request");
    }
    let mut reader = Reader(input);
    if &reader.word::<8>()? != MAGIC {
        return Err("unknown protocol");
    }
    let allowance = u64::from_le_bytes(reader.word()?);
    let mut budget = Budget::new(allowance).map_err(|_| "invalid budget")?;
    let columns = reader.count(MAX_COLUMNS)?;
    let count = reader.count(MAX_ROWS)?;
    if columns == 0 || count == 0 {
        return Err("empty dimensions");
    }
    let mut rows = Vec::new();
    rows.try_reserve_exact(count)
        .map_err(|_| "allocation failed")?;
    let mut remaining = MAX_TERMS;
    for _ in 0..count {
        let rhs = reader.scalar()?;
        let count = reader.count(columns.min(remaining))?;
        remaining -= count;
        let mut terms = Vec::new();
        terms
            .try_reserve_exact(count)
            .map_err(|_| "allocation failed")?;
        for _ in 0..count {
            terms.push(Term::new(
                u16::from_le_bytes(reader.word()?),
                reader.scalar()?,
            ));
        }
        rows.push(Row::new(terms, rhs).map_err(|_| "invalid row")?);
    }
    let problem = Problem::new(columns, rows).map_err(|_| "invalid problem")?;
    let mut coordinates = Vec::new();
    coordinates
        .try_reserve_exact(columns)
        .map_err(|_| "allocation failed")?;
    let mut remaining = MAX_WEIGHTS;
    for _ in 0..columns {
        coordinates.push([
            reader.combination(&mut remaining)?,
            reader.combination(&mut remaining)?,
        ]);
    }
    let separating = reader.combination(&mut remaining)?;
    let witness = Witness::new(coordinates, separating).map_err(|_| "invalid witness")?;
    if !reader.0.is_empty() {
        return Err("trailing request bytes");
    }
    let checked = verify(&problem, &witness, &mut budget);
    let spent = allowance - budget.remaining();
    Ok(match checked {
        Ok(verified) => format!(
            "Separation: Verified (stored finite inequalities only)\nDerived norm bound: {}\nStrict margin: {}\nSpent rational operations: {spent}\n",
            verified.norm_bound(),
            verified.margin()
        ),
        Err(error) => {
            format!("Separation: Unverified({error:?})\nSpent rational operations: {spent}\n")
        }
    })
}

fn run() -> Result<(), &'static str> {
    if std::env::args_os().len() != 1 {
        return Err("unexpected argument");
    }
    let mut input = Vec::new();
    io::stdin()
        .take((MAX_INPUT + 1) as u64)
        .read_to_end(&mut input)
        .map_err(|_| "input failed")?;
    let output = check(&input)?;
    io::stdout()
        .write_all(output.as_bytes())
        .map_err(|_| "output failed")
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("Separation request refused: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn request() -> Vec<u8> {
        let mut bytes = MAGIC.to_vec();
        bytes.extend(1000_u64.to_le_bytes());
        bytes.extend(1_u16.to_le_bytes());
        bytes.extend(2_u16.to_le_bytes());
        for (coefficient, rhs) in [(1.0_f64, 3.0_f64), (-1.0, -4.0)] {
            bytes.extend(rhs.to_bits().to_le_bytes());
            bytes.extend(1_u16.to_le_bytes());
            bytes.extend(0_u16.to_le_bytes());
            bytes.extend(coefficient.to_bits().to_le_bytes());
        }
        for (row, weight) in [(0_u16, 0.5_f64), (1, 0.5), (1, 1.0)] {
            bytes.extend(1_u16.to_le_bytes());
            bytes.extend(row.to_le_bytes());
            bytes.extend(weight.to_bits().to_le_bytes());
        }
        bytes
    }

    #[test]
    fn complete_witness_and_exhausted_budget_have_distinct_outputs() {
        let mut bytes = request();
        let output = check(&bytes).unwrap();
        assert!(output.starts_with("Separation: Verified"));
        assert!(output.contains("Derived norm bound: 3\nStrict margin: 1\n"));
        bytes[8..16].copy_from_slice(&0_u64.to_le_bytes());
        assert!(check(&bytes).unwrap().contains("Unverified(Operations)"));
    }

    #[test]
    fn malformed_and_noncanonical_requests_are_refused() {
        let bytes = request();
        for length in 0..bytes.len() {
            assert!(check(&bytes[..length]).is_err());
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert_eq!(check(&trailing), Err("trailing request bytes"));
        assert_eq!(check(&vec![0; MAX_INPUT + 1]), Err("oversized request"));
        let mut nonfinite = bytes.clone();
        nonfinite[20..28].copy_from_slice(&f64::NAN.to_bits().to_le_bytes());
        assert_eq!(check(&nonfinite), Err("invalid word"));
        let mut oversized = bytes;
        oversized[16..18].copy_from_slice(&u16::MAX.to_le_bytes());
        assert_eq!(check(&oversized), Err("count exceeds limit"));
        let mut remaining = 1;
        assert_eq!(
            Reader(&2_u16.to_le_bytes())
                .combination(&mut remaining)
                .unwrap_err(),
            "count exceeds limit"
        );
        assert_eq!(remaining, 1);
        let mut absent_column = request();
        absent_column[30..32].copy_from_slice(&1_u16.to_le_bytes());
        assert_eq!(check(&absent_column), Err("invalid problem"));
        let mut absent_row = request();
        absent_row[62..64].copy_from_slice(&2_u16.to_le_bytes());
        assert!(check(&absent_row).unwrap().contains("Unverified(Row)"));
        let mut repeated = request();
        repeated[60..62].copy_from_slice(&2_u16.to_le_bytes());
        let weight = repeated[62..72].to_vec();
        repeated.splice(72..72, weight);
        assert_eq!(check(&repeated), Err("invalid combination"));
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]
        #[test]
        fn arbitrary_small_requests_do_not_panic_or_emit_unbounded_output(bytes in prop::collection::vec(any::<u8>(), 0..2048)) {
            if let Ok(output) = check(&bytes) { prop_assert!(output.len() < 8192); }
        }
    }
}

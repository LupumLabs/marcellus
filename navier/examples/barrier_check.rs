//! Finite binary adapter for rational moving-sphere barrier proposals.
//!
//! This offline diagnostic prints conditional inequality evidence. Its text
//! output is not a receipt for a production state transition.

use std::io::{self, Read, Write};
use std::process::ExitCode;

use navier::barrier::{
    AmountBounds, Boundary, Budget, Graph, Mesh, Observation, Pair, Parameters, Problem, Proposal,
    Scalar, Slab, evaluate,
};

const MAX_INPUT: usize = 600_000;

#[derive(Clone, Copy)]
enum ObservationFormat {
    Exact,
    Bounded,
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn word<const N: usize>(&mut self) -> Result<[u8; N], &'static str> {
        let (word, rest) = self.0.split_at_checked(N).ok_or("truncated request")?;
        self.0 = rest;
        word.try_into().map_err(|_| "truncated word")
    }

    fn count(&mut self, maximum: usize) -> Result<usize, &'static str> {
        let value = u16::from_le_bytes(self.word()?) as usize;
        if value == 0 || value > maximum {
            return Err("count outside bounds");
        }
        Ok(value)
    }

    fn scalar(&mut self) -> Result<Scalar, &'static str> {
        Scalar::ratio(
            i64::from_le_bytes(self.word()?),
            u64::from_le_bytes(self.word()?),
        )
        .map_err(|_| "invalid scalar")
    }

    fn amount(&mut self, format: ObservationFormat) -> Result<AmountBounds, &'static str> {
        let lower = self.scalar()?;
        let upper = match format {
            ObservationFormat::Exact => lower,
            ObservationFormat::Bounded => self.scalar()?,
        };
        AmountBounds::new(lower, upper).map_err(|_| "invalid problem")
    }

    fn proposal(&mut self) -> Result<Proposal, &'static str> {
        let initial = self.scalar()?;
        let patches = self.count(32)?;
        let slabs = self.count(32)?;
        let mut breaks = Vec::with_capacity(patches + 1);
        for _ in 0..=patches {
            breaks.push(self.scalar()?);
        }
        let mesh = Mesh::new(breaks).map_err(|_| "invalid mesh")?;
        let mut history = Vec::with_capacity(slabs);
        for _ in 0..slabs {
            let duration = self.scalar()?;
            let radius = self.scalar()?;
            let mut graphs = Vec::with_capacity(patches);
            for _ in 0..patches {
                let mut coefficients = [[Scalar::ZERO; 4]; 4];
                for row in &mut coefficients {
                    for coefficient in row {
                        *coefficient = self.scalar()?;
                    }
                }
                graphs.push(Graph::new(coefficients));
            }
            history.push(Slab::new(duration, radius, graphs).map_err(|_| "invalid slab")?);
        }
        Proposal::new(initial, mesh, history).map_err(|_| "invalid proposal")
    }
}

fn check(input: &[u8]) -> Result<String, &'static str> {
    if input.len() > MAX_INPUT {
        return Err("oversized request");
    }
    let mut reader = Reader(input);
    let format = match &reader.word::<8>()? {
        b"NVBAR001" => ObservationFormat::Exact,
        b"NVBAR002" => ObservationFormat::Bounded,
        _ => return Err("unknown protocol"),
    };
    let operations = u64::from_le_bytes(reader.word()?);
    let boxes = u32::from_le_bytes(reader.word()?);
    let mut budget = Budget::new(operations, boxes).map_err(|_| "invalid budget")?;
    let epsilon = reader.scalar()?;
    let kappa = reader.scalar()?;
    let outer_radius = reader.scalar()?;
    let minimum_radius = reader.scalar()?;
    let boundary = match reader.word::<1>()?[0] {
        0 => Boundary::Controlled(reader.scalar()?),
        1 => Boundary::Closed,
        _ => return Err("unknown outer policy"),
    };
    let count = reader.count(64)?;
    let mut observations = Vec::with_capacity(count);
    for _ in 0..count {
        observations.push(Observation {
            outer_radius: reader.scalar()?,
            amount: reader.amount(format)?,
        });
    }
    let problem = Problem::new(
        Parameters {
            epsilon,
            kappa,
            outer_radius,
            minimum_radius,
            boundary,
        },
        observations,
    )
    .map_err(|_| "invalid problem")?;
    let pair = Pair {
        upper_deficit: reader.proposal()?,
        lower_deficit: reader.proposal()?,
    };
    if !reader.0.is_empty() {
        return Err("trailing request bytes");
    }
    let result = evaluate(&problem, &pair, &mut budget).map_err(|_| "invalid common horizon")?;
    Ok(format!(
        "Refinement: {:?}\nRelease interval (conditional on comparison premise): [{}, {}]\nSpent rational operations: {}\nVisited boxes: {}\n",
        result.refinement(),
        result.interval().lower(),
        result.interval().upper(),
        result.operations(),
        result.boxes()
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn scalar(bytes: &mut Vec<u8>, numerator: i64, denominator: u64) {
        bytes.extend(numerator.to_le_bytes());
        bytes.extend(denominator.to_le_bytes());
    }

    fn request() -> Vec<u8> {
        let mut bytes = b"NVBAR001".to_vec();
        bytes.extend(0_u64.to_le_bytes());
        bytes.extend(0_u32.to_le_bytes());
        for (n, d) in [(1, 5), (1, 1), (5, 4), (1, 2)] {
            scalar(&mut bytes, n, d);
        }
        bytes.push(1);
        bytes.extend(1_u16.to_le_bytes());
        scalar(&mut bytes, 5, 4);
        scalar(&mut bytes, 0, 1);
        for _ in 0..2 {
            scalar(&mut bytes, 1, 1);
            bytes.extend(1_u16.to_le_bytes());
            bytes.extend(1_u16.to_le_bytes());
            scalar(&mut bytes, 0, 1);
            scalar(&mut bytes, 1, 1);
            scalar(&mut bytes, 1, 4);
            scalar(&mut bytes, 1, 1);
            for _ in 0..16 {
                scalar(&mut bytes, 0, 1);
            }
        }
        bytes
    }

    #[test]
    fn a_complete_request_retains_the_analytic_fallback_on_exhaustion() {
        let output = check(&request()).unwrap();
        assert!(output.contains("Unverified(Operations)"), "{output}");
        assert!(output.contains("[0, 1141/4800]"), "{output}");
    }

    #[test]
    fn bounded_wire_preserves_points_and_admits_nonzero_width_without_clipping() {
        let exact = request();
        let mut bounded = exact.clone();
        bounded[..8].copy_from_slice(b"NVBAR002");
        let amount_end = 20 + 4 * 16 + 1 + 2 + 2 * 16;
        let mut upper = Vec::new();
        scalar(&mut upper, 0, 1);
        bounded.splice(amount_end..amount_end, upper);
        assert_eq!(check(&bounded), check(&exact));
        bounded[amount_end..amount_end + 8].copy_from_slice(&1_i64.to_le_bytes());
        bounded[amount_end + 8..amount_end + 16].copy_from_slice(&1000_u64.to_le_bytes());
        assert!(check(&bounded).is_ok());
        for length in 0..bounded.len() {
            assert!(check(&bounded[..length]).is_err(), "prefix {length}");
        }
        bounded[amount_end..amount_end + 8].copy_from_slice(&(-1_i64).to_le_bytes());
        assert_eq!(check(&bounded), Err("invalid problem"));
        bounded[amount_end..amount_end + 8].copy_from_slice(&1000_i64.to_le_bytes());
        assert_eq!(check(&bounded), Err("invalid problem"));
    }

    #[test]
    fn bounded_wire_refines_and_refuses_against_its_declared_interval() {
        use num_rational::BigRational as Rat;

        let r = |n: i64, d: i64| Rat::new(n.into(), d.into());
        fn rational(bytes: &mut Vec<u8>, value: &Rat) {
            scalar(
                bytes,
                value.numer().try_into().unwrap(),
                value.denom().try_into().unwrap(),
            );
        }

        let mut bytes = b"NVBAR002".to_vec();
        bytes.extend(4_000_000_u64.to_le_bytes());
        bytes.extend(4096_u32.to_le_bytes());
        for (n, d) in [(1, 5), (1, 1), (5, 4), (1, 2)] {
            scalar(&mut bytes, n, d);
        }
        bytes.push(1);
        bytes.extend(1_u16.to_le_bytes());
        scalar(&mut bytes, 5, 4);
        scalar(&mut bytes, 0, 1);
        let upper_amount = bytes.len();
        scalar(&mut bytes, 1, 4096);
        for (initial, end, slope, curve) in [
            (r(1, 1), r(19, 20), r(5, 1), r(0, 1)),
            (r(257, 256), r(1269, 1280), r(9, 2), r(1, 4)),
        ] {
            rational(&mut bytes, &initial);
            bytes.extend(1_u16.to_le_bytes());
            bytes.extend(1_u16.to_le_bytes());
            scalar(&mut bytes, 0, 1);
            scalar(&mut bytes, 1, 1);
            scalar(&mut bytes, 1, 4);
            rational(&mut bytes, &end);
            // P = ((B^3-a(z)^3)/3) * (s*y+q*y^2).
            let delta = end - &initial;
            let length = [
                r(125, 192) - initial.pow(3) / r(3, 1),
                -initial.pow(2) * &delta,
                -initial * delta.pow(2),
                -delta.pow(3) / r(3, 1),
            ];
            let space = [r(0, 1), slope, curve, r(0, 1)];
            for a in length {
                for b in &space {
                    rational(&mut bytes, &(&a * b));
                }
            }
        }
        let output = check(&bytes).unwrap();
        assert!(output.contains("InequalitiesVerified"), "{output}");
        assert!(
            output.contains("[53603891/1258291200, 1141/4800]"),
            "{output}"
        );
        bytes[upper_amount + 8..upper_amount + 16].copy_from_slice(&8_u64.to_le_bytes());
        let output = check(&bytes).unwrap();
        assert!(
            output.contains("role: LowerDeficit, slab: 0, patch: 0, stage: Initial"),
            "{output}"
        );
        assert!(output.contains("[0, 1141/4800]"), "{output}");
    }

    #[test]
    fn truncation_trailing_bytes_and_oversize_are_refused() {
        let mut bytes = request();
        for length in 0..bytes.len() {
            assert!(check(&bytes[..length]).is_err(), "prefix {length}");
        }
        bytes.push(0);
        assert_eq!(check(&bytes), Err("trailing request bytes"));
        assert_eq!(check(&vec![0; MAX_INPUT + 1]), Err("oversized request"));
    }

    #[test]
    fn allocation_counts_and_denominators_are_bounded() {
        for count in [0_u16, 33, u16::MAX] {
            assert!(Reader(&count.to_le_bytes()).count(32).is_err());
        }
        let mut bytes = Vec::new();
        scalar(&mut bytes, 1, 0);
        assert_eq!(Reader(&bytes).scalar(), Err("invalid scalar"));
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]
        #[test]
        fn arbitrary_small_requests_do_not_panic_or_emit_unbounded_output(bytes in prop::collection::vec(any::<u8>(), 0..2048)) {
            if let Ok(output) = check(&bytes) {
                prop_assert!(output.len() <= 8192);
            }
        }
    }
}

fn run() -> Result<(), &'static str> {
    if std::env::args_os().len() != 1 {
        return Err("unexpected argument");
    }
    let mut input = Vec::new();
    io::stdin()
        .take((MAX_INPUT + 1) as u64)
        .read_to_end(&mut input)
        .map_err(|_| "input I/O")?;
    let output = check(&input)?;
    io::stdout()
        .write_all(output.as_bytes())
        .map_err(|_| "output I/O")
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("barrier checker refused: {reason}");
            ExitCode::from(2)
        }
    }
}

//! Drives the checkout's Euler word and anchor verifier with rational fixtures.

pub mod euler_word;

use euler_word::window::{AnchorCertificate, Ratio, SignedRatio, SpectralFrame, verify_anchors};
use euler_word::{Duration, State, StepHeader, Word, verify};
use std::io::{self, BufRead, Write};

fn ratio(token: &str) -> Ratio {
    let (n, d) = token.split_once('/').unwrap();
    Ratio {
        numerator: n.parse().unwrap(),
        denominator: d.parse().unwrap(),
    }
}

fn signed(token: &str) -> SignedRatio {
    let (negative, magnitude) = match token.strip_prefix('-') {
        Some(rest) => (true, ratio(rest)),
        None => (false, ratio(token)),
    };
    SignedRatio {
        negative,
        magnitude,
    }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let name = fields.next().unwrap();
        let duration = ratio(fields.next().unwrap());
        let spacing = ratio(fields.next().unwrap());
        let deadline = ratio(fields.next().unwrap());
        let precision = fields.next().unwrap().parse().unwrap();
        let taylor_order = fields.next().unwrap().parse().unwrap();
        let radius = ratio(fields.next().unwrap());
        let m: usize = fields.next().unwrap().parse().unwrap();
        let n: usize = fields.next().unwrap().parse().unwrap();
        let degrees: Vec<u64> = (0..m)
            .map(|_| fields.next().unwrap().parse().unwrap())
            .collect();
        let nodes: Vec<_> = (0..n).map(|_| ratio(fields.next().unwrap())).collect();
        let mix: Vec<_> = (0..n * (m + 1))
            .map(|_| ratio(fields.next().unwrap()))
            .collect();
        let fitted: Vec<_> = (0..(m + 1).pow(2))
            .map(|_| signed(fields.next().unwrap()))
            .collect();
        let inverse: Vec<_> = (0..(m + 1).pow(2))
            .map(|_| signed(fields.next().unwrap()))
            .collect();
        let generator_denominator = fields.next().unwrap().parse().unwrap();
        let rates: Vec<i64> = (0..m)
            .map(|_| fields.next().unwrap().parse().unwrap())
            .collect();
        assert_eq!(fields.next(), None);

        let mut generators = vec![0; m * m];
        let mut vectors = vec![0; m * m];
        for i in 0..m {
            generators[i * m + i] = rates[i];
            vectors[i * m + i] = 1;
        }
        let zero = vec![0; m];
        let steps = [StepHeader {
            generator_denominator,
            duration: Duration {
                numerator: duration.numerator.try_into().unwrap(),
                denominator: duration.denominator.try_into().unwrap(),
            },
            next_denominator: 1,
        }];
        let admitted = verify(Word {
            initial: State {
                numerators: &zero,
                denominator: 1,
            },
            steps: &steps,
            generators: &generators,
            endpoints: &zero,
        })
        .unwrap();
        let certificate = AnchorCertificate {
            degrees: &degrees,
            nodes: &nodes,
            mix: &mix,
            fitted: &fitted,
            inverse: &inverse,
            radius,
            precision,
            taylor_order,
        };
        let frame = SpectralFrame {
            spacing,
            degrees: &degrees,
            vectors: &vectors,
        };
        let verdict = match verify_anchors(admitted, 0, deadline, frame, certificate) {
            Ok(_) => "Accepted".to_owned(),
            Err(error) => format!("{error:?}"),
        };
        println!("verdict\t{name}\t{verdict}");
        io::stdout().flush().unwrap();
    }
}

#[cfg(profile_trace)]
mod profile_trace {
    use std::panic::Location;

    #[track_caller]
    pub fn record(kind: &str, operator: &str, left: u128, right: u128) {
        let location = Location::caller();
        println!(
            "trace\t{}\t{}\t{}\t{kind}\t{operator}\t{left}\t{right}",
            location.file(),
            location.line(),
            location.column()
        );
    }

    #[track_caller]
    pub fn mul(kind: &str, left: u128, right: u128) -> Option<u128> {
        record(kind, "*", left, right);
        left.checked_mul(right)
    }

    #[track_caller]
    pub fn add(kind: &str, left: u128, right: u128) -> Option<u128> {
        record(kind, "+", left, right);
        left.checked_add(right)
    }

    #[track_caller]
    pub fn sub(kind: &str, left: u128, right: u128) -> Option<u128> {
        record(kind, "-", left, right);
        left.checked_sub(right)
    }
}

use super::super::tests::{constant, seal};
use super::super::{BernsteinReference, PackingDefect};
use super::*;
use crate::cartesian::stokes3::certificate::tests::{problem, r};
use proptest::prelude::*;

type Q = CertificateRational;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn codec(defect: BernsteinCodecDefect) -> Result<BernsteinReferenceData, CertificateRefusal> {
    Err(CertificateRefusal::BernsteinCodec { defect })
}

fn assert_encoding_refusal(data: &BernsteinReferenceData, defect: BernsteinCodecDefect) {
    assert_eq!(data.encode(), Err(refuse(defect)));
    assert_eq!(data.record_digest(), Err(refuse(defect)));
}

#[test]
fn sha256_matches_the_fips_vectors() {
    let vectors: [(&[u8], &str); 3] = [
        (
            b"",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
        (
            b"abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
    ];
    for (message, expected) in vectors {
        assert_eq!(hex(&sha256::digest(message)), expected);
    }
    let million = vec![b'a'; 1_000_000];
    assert_eq!(
        hex(&sha256::digest(&million)),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

/// A well-shaped record of `rows` rows and `cells` cells, sealed; not
/// admissible, only decodable.
fn record(
    cells: u32,
    rows: usize,
    seed: &[i64],
    exponent: i32,
    denominator: u64,
    problem: Vec<u8>,
    fractions: &[(i128, u128)],
) -> BernsteinReferenceData {
    let count = (BERNSTEIN_DEGREE * cells as usize + 1) * rows;
    let pick = |i: usize| seed[i % seed.len()];
    let fraction = |i: usize| {
        let (n, d) = fractions[i % fractions.len()];
        Q::new(n, d).unwrap()
    };
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem,
        support: 7,
        cells,
        width: fraction(0),
        horizon: fraction(1),
        analytic_radius: fraction(2),
        scale: ControlScale::new(exponent, NonZeroU64::new(denominator).unwrap()).unwrap(),
        modes: (0..rows)
            .map(|i| std::array::from_fn(|a| pick(3 * i + a)))
            .collect(),
        controls: (0..count)
            .map(|i| std::array::from_fn(|a| pick(7 * i + a + 1)))
            .collect(),
        bounds: (0..cells as usize)
            .map(|c| BernsteinBounds {
                velocity: fraction(3 * c + 3),
                derivative: fraction(3 * c + 4),
                base: fraction(3 * c + 5),
            })
            .collect(),
        defects: (0..cells as usize).map(|c| fraction(5 * c + 1)).collect(),
        digest: [0; 32],
    };
    data.digest = data.record_digest().unwrap();
    data
}

fn small() -> BernsteinReferenceData {
    record(
        2,
        3,
        &[1, -2, i64::MAX, i64::MIN, 0, 77],
        -56,
        25,
        vec![9, 8, 7],
        &[(1, 100), (-3, 7), (0, 1), (i128::MAX, u128::MAX)],
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn records_round_trip(
        cells in 1_u32..4,
        rows in 0_usize..5,
        seed in proptest::collection::vec(any::<i64>(), 1..40),
        exponent in any::<i32>(),
        half in 0_u64..(u64::MAX / 2),
        problem in proptest::collection::vec(any::<u8>(), 0..80),
        fractions in proptest::collection::vec((any::<i128>(), 1_u128..), 1..12),
    ) {
        let data = record(cells, rows, &seed, exponent, 2 * half + 1, problem, &fractions);
        let bytes = data.encode().unwrap();
        prop_assert_eq!(&bytes[bytes.len() - 32..], &data.digest[..]);
        let decoded = BernsteinReferenceData::decode(&bytes).unwrap();
        prop_assert_eq!(&decoded, &data);
        prop_assert_eq!(decoded.encode().unwrap(), bytes);
    }

    #[test]
    fn streamed_and_one_shot_digests_agree(
        message in proptest::collection::vec(any::<u8>(), 0..300),
        cuts in proptest::collection::vec(0_usize..300, 0..6),
    ) {
        let mut hasher = Sha256::new();
        let mut cuts: Vec<_> = cuts.into_iter().map(|c| c.min(message.len())).collect();
        cuts.sort_unstable();
        let mut start = 0;
        for cut in cuts {
            hasher.update(&message[start..cut]);
            start = cut;
        }
        hasher.update(&message[start..]);
        prop_assert_eq!(hasher.finish(), sha256::digest(&message));
    }
}

#[test]
fn every_strict_prefix_is_truncated_and_a_longer_record_trails() {
    let bytes = small().encode().unwrap();
    for length in 0..bytes.len() {
        assert_eq!(
            BernsteinReferenceData::decode(&bytes[..length]),
            codec(BernsteinCodecDefect::Truncated),
            "length {length}"
        );
    }
    let mut longer = bytes.clone();
    longer.push(0);
    assert_eq!(
        BernsteinReferenceData::decode(&longer),
        codec(BernsteinCodecDefect::Trailing)
    );
}

#[test]
fn header_refusals() {
    let bytes = small().encode().unwrap();
    let mut magic = bytes.clone();
    magic[0] ^= 1;
    assert_eq!(
        BernsteinReferenceData::decode(&magic),
        codec(BernsteinCodecDefect::Magic)
    );
    let mut version = bytes.clone();
    version[16] = 2;
    assert_eq!(
        BernsteinReferenceData::decode(&version),
        codec(BernsteinCodecDefect::Version)
    );
    let mut schema = bytes.clone();
    schema[20] ^= 1;
    assert_eq!(
        BernsteinReferenceData::decode(&schema),
        codec(BernsteinCodecDefect::Schema)
    );
    let mut data = small();
    data.schema = "navier.sine_hermite.v1".to_owned();
    assert_encoding_refusal(&data, BernsteinCodecDefect::Schema);
    let mut zero = bytes;
    // The denominator follows the three rationals `1/100`, `-3/7`, `0`.
    let at = 16 + 2 + 2 + BERNSTEIN_SCHEMA.len() + 2 + 3 + 4 + 4 + 7 + 7 + 6 + 4;
    assert_eq!(zero[at..at + 8], 25_u64.to_le_bytes());
    for denominator in [0_u64, 50] {
        zero[at..at + 8].copy_from_slice(&denominator.to_le_bytes());
        assert_eq!(
            BernsteinReferenceData::decode(&zero),
            codec(BernsteinCodecDefect::Scale)
        );
    }
}

#[test]
fn encoding_refuses_overlong_problem_identifiers() {
    let mut data = small();
    data.problem.resize(usize::from(u16::MAX), 0x9a);
    let bytes = data.encode().unwrap();
    let decoded = BernsteinReferenceData::decode(&bytes).unwrap();
    assert_eq!(decoded.problem, data.problem);
    assert_eq!(decoded.digest, data.record_digest().unwrap());

    data.problem.push(42);
    assert_encoding_refusal(&data, BernsteinCodecDefect::Shape);
}

#[test]
fn encoding_checks_numerator_and_denominator_widths_in_every_section() {
    let mut data = small();
    data.width = Q::from_dyadic(false, 1, 255).unwrap();
    data.defects[0] = Q::from_dyadic(false, 1, -255).unwrap();
    let bytes = data.encode().unwrap();
    assert_eq!(BernsteinReferenceData::decode(&bytes).unwrap(), seal(data));

    let mut data = small();
    data.width = Q::from_dyadic(false, 1, 256).unwrap();
    assert_encoding_refusal(&data, BernsteinCodecDefect::Rational);
    let mut data = small();
    data.bounds[1].base = Q::from_dyadic(false, 1, -256).unwrap();
    assert_encoding_refusal(&data, BernsteinCodecDefect::Rational);
    let mut data = small();
    data.defects[1] = Q::from_dyadic(true, 1, 300).unwrap();
    assert_encoding_refusal(&data, BernsteinCodecDefect::Rational);
}

#[test]
fn encoding_checks_the_header_counts_against_each_vector() {
    let shape = BernsteinCodecDefect::Shape;
    let mut data = small();
    data.cells = 0;
    assert_encoding_refusal(&data, shape);
    let mut data = small();
    data.cells = BERNSTEIN_CELL_CAP + 1;
    assert_encoding_refusal(&data, shape);
    let mut data = small();
    data.controls.pop();
    assert_encoding_refusal(&data, shape);
    let mut data = small();
    data.modes = vec![[1, 0, 0]; PHYSICAL_SUPPORT_ROWS + 1];
    assert_encoding_refusal(&data, shape);
    let mut data = small();
    data.defects.pop();
    assert_encoding_refusal(&data, shape);
    let mut data = small();
    data.bounds.pop();
    assert_encoding_refusal(&data, shape);
}

#[test]
fn decoding_checks_the_header_counts() {
    let data = small();
    let bytes = data.encode().unwrap();
    let cells_at = 16 + 2 + 2 + BERNSTEIN_SCHEMA.len() + 2 + data.problem.len() + 4;
    let rows_at = cells_at + 4 + 7 + 7 + 6 + 4 + 8;
    for (at, count) in [
        (cells_at, 0),
        (cells_at, BERNSTEIN_CELL_CAP + 1),
        (rows_at, PHYSICAL_SUPPORT_ROWS as u32 + 1),
    ] {
        let mut invalid = bytes.clone();
        invalid[at..at + 4].copy_from_slice(&count.to_le_bytes());
        assert_eq!(
            BernsteinReferenceData::decode(&invalid),
            codec(BernsteinCodecDefect::Shape)
        );
    }
    let mut invalid = bytes;
    let controls_at = invalid.len() - DIGEST_BYTES - CONTROL_BYTES * data.controls.len() - 8;
    invalid[controls_at..controls_at + 8]
        .copy_from_slice(&(data.controls.len() as u64 - 1).to_le_bytes());
    assert_eq!(
        BernsteinReferenceData::decode(&invalid),
        codec(BernsteinCodecDefect::Shape)
    );
}

#[test]
fn a_bound_triple_cannot_be_relabelled_as_defects() {
    let mut data = small();
    let BernsteinBounds {
        velocity,
        derivative,
        base,
    } = data.bounds.pop().unwrap();
    // Moving the final triple here preserves the order of the rational bytes.
    data.defects.splice(..0, [velocity, derivative, base]);
    assert_encoding_refusal(&data, BernsteinCodecDefect::Shape);
}

#[test]
fn a_changed_byte_breaks_the_digest() {
    let bytes = small().encode().unwrap();
    for at in [bytes.len() - 40, bytes.len() - 1] {
        let mut changed = bytes.clone();
        changed[at] ^= 0x10;
        assert_eq!(
            BernsteinReferenceData::decode(&changed),
            codec(BernsteinCodecDefect::Digest)
        );
    }
}

#[test]
fn the_budget_is_checked_before_any_read() {
    let budget = vec![0; BERNSTEIN_RECORD_BYTES + 1];
    assert_eq!(
        BernsteinReferenceData::decode(&budget),
        codec(BernsteinCodecDefect::Budget)
    );
}

#[test]
fn the_encoding_budget_includes_every_field_and_the_trailer() {
    // A possible near-cap layout, with every rational encoded as six-byte 0/1.
    // Pass its lengths directly so the test needs no gigabyte-scale buffer.
    let cells = 2397;
    let rows = 3110;
    let controls = (BERNSTEIN_DEGREE * cells + 1) * rows;
    let rational_bytes = 6 * (4 * cells + 3);
    assert_eq!(
        record_size(62_408, rows, controls, rational_bytes),
        Ok(BERNSTEIN_RECORD_BYTES)
    );
    assert_eq!(
        record_size(62_409, rows, controls, rational_bytes),
        Err(refuse(BernsteinCodecDefect::Budget))
    );
}

#[test]
fn an_unavailable_triple_buffer_is_refused_as_budget() {
    // The element count overflows the byte capacity before an allocation.
    assert_eq!(
        reserved_buffer::<[i64; 3]>(usize::MAX),
        Err(refuse(BernsteinCodecDefect::Budget))
    );
}

/// Hand-spelled rationals: only the reduced, minimal spelling decodes.
#[test]
fn only_canonical_rationals_decode() {
    let read = |bytes: &[u8]| Reader { bytes, at: 0 }.rational();
    assert_eq!(read(&[0, 1, 0, 3, 1, 0, 4]), Ok(r(3, 4)));
    assert_eq!(read(&[1, 1, 0, 3, 1, 0, 4]), Ok(r(-3, 4)));
    assert_eq!(read(&[0, 0, 0, 1, 0, 1]), Ok(Q::zero()));
    let invalid = Err(CertificateRefusal::BernsteinCodec {
        defect: BernsteinCodecDefect::Rational,
    });
    for bytes in [
        &[0, 1, 0, 2, 1, 0, 4][..],
        &[1, 0, 0, 1, 0, 1],
        &[0, 2, 0, 3, 0, 1, 0, 4],
        &[0, 1, 0, 3, 0, 0],
        &[2, 1, 0, 3, 1, 0, 4],
    ] {
        assert_eq!(read(bytes), invalid, "{bytes:?}");
    }
    let mut wide = vec![0, 33, 0];
    wide.extend([1; 33]);
    wide.extend([1, 0, 1]);
    assert_eq!(read(&wide), invalid);
}

/// An even denominator has no `ControlScale`, so no admitted reference
/// carries one, and every admitted scale round-trips.
#[test]
fn even_scales_are_unrepresentable_and_admitted_scales_round_trip() {
    for d in [2, 50, 1 << 40] {
        assert_eq!(
            ControlScale::new(-7, NonZeroU64::new(d).unwrap()),
            Err(CertificateRefusal::BernsteinPacking {
                defect: PackingDefect::EvenDenominator
            })
        );
    }
    let data = constant(20);
    BernsteinReference::new(&problem(), data.clone()).unwrap();
    let decoded = BernsteinReferenceData::decode(&data.encode().unwrap()).unwrap();
    assert_eq!(decoded.scale, data.scale);
    BernsteinReference::new(&problem(), decoded).unwrap();
}

#[test]
fn an_admitted_reference_carries_the_record_digest() {
    let data = constant(20);
    let bytes = data.encode().unwrap();
    let decoded = BernsteinReferenceData::decode(&bytes).unwrap();
    assert_eq!(decoded, data);
    let reference = BernsteinReference::new(&problem(), decoded).unwrap();
    assert_eq!(
        reference.digest(),
        &sha256::digest(&bytes[..bytes.len() - 32])
    );
    let mut pinned = data.clone();
    pinned.digest = [7; 32];
    assert_eq!(
        BernsteinReference::new(&problem(), pinned).map(|_| ()),
        Err(CertificateRefusal::BernsteinCodec {
            defect: BernsteinCodecDefect::Digest
        })
    );
    let mut other = seal(data);
    other.problem.push(0);
    assert_eq!(
        BernsteinReference::new(&problem(), seal(other)).map(|_| ()),
        Err(CertificateRefusal::ProblemMismatch)
    );
}

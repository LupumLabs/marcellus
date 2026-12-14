use super::*;
use crate::reference::free_surface as arithmetic;
use num_bigint::{BigInt, BigUint};
use proptest::prelude::*;

fn parameters() -> Parameters24 {
    Parameters24::new([[1, 1]; 5]).unwrap()
}

fn phase(x: i64, y: i64) -> Q44Phase {
    Q44Phase::from_words([x as u64, y as u64])
}

fn zero(chart: Chart) -> InitialCore {
    InitialCore::new(chart, Q44Phase::ZERO, Q44Phase::ZERO)
}

fn packet(sequence: u16, f0: Q44Phase, f1: Q44Phase, swap: bool) -> [u8; PACKET_BYTES] {
    let mut bytes = [0; PACKET_BYTES];
    bytes[..8].copy_from_slice(b"RQ103P01");
    bytes[8..10].copy_from_slice(&sequence.to_le_bytes());
    bytes[10] = 1;
    bytes[11] = u8::from(swap);
    for (index, value) in f0.words().into_iter().chain(f1.words()).enumerate() {
        bytes[12 + 8 * index..20 + 8 * index].copy_from_slice(&value.to_le_bytes());
    }
    bytes
}

fn snapshot(producer: &Producer) -> String {
    // Test-only complete ring observation; no production path formats/copies it.
    format!("{producer:?}")
}

fn refused(producer: &mut Producer, bytes: &[u8], expected: Error) {
    let before = snapshot(producer);
    let mut budget = UpdateBudget::new(1);
    assert_eq!(producer.advance(bytes, &mut budget), Err(expected));
    assert_eq!(budget.remaining(), 0);
    assert_eq!(snapshot(producer), before);
}

fn nearest(numerator: BigInt, denominator: BigInt) -> BigInt {
    let negative = numerator < BigInt::from(0);
    let magnitude = if negative { -numerator } else { numerator };
    let mut quotient = &magnitude / &denominator;
    let remainder = &magnitude % &denominator;
    if 2 * &remainder > denominator
        || (2 * &remainder == denominator && &quotient % 2 == BigInt::from(1))
    {
        quotient += 1;
    }
    if negative { -quotient } else { quotient }
}

fn assert_recurrence(receipt: &CellReceipt) {
    let cell = receipt.reconstruction();
    let (kn, kd) = cell.parameters().kappa_ratio();
    let f0 = cell.force_start().words();
    let eta0 = cell.eta_start().words();
    let eta1 = cell.eta_end().words();
    for index in 0..2 {
        let qn = BigInt::from(kd) * BigInt::from(f0[index] as i64)
            - BigInt::from(kn) * BigInt::from(eta0[index] as i64);
        let increment = nearest(
            BigInt::from(cell.chart().beta_q48()) * qn,
            BigInt::from(kd) << 53,
        );
        assert_eq!(
            BigInt::from(eta1[index] as i64),
            BigInt::from(eta0[index] as i64) + increment
        );
    }
}

#[test]
fn parameter_admission_retains_original_ratios_and_exact_stiffness() {
    let max = (1 << 24) - 1;
    let ratios = [[max, max - 1]; 5];
    let parameters = Parameters24::new(ratios).unwrap();
    assert_eq!(parameters.ratios(), ratios);
    let (kn, kd) = parameters.kappa_ratio();
    let n = u128::from(max);
    let d = u128::from(max - 1);
    assert_eq!((kn, kd), (n * n * d + n * d * d, d * d * d));
    for invalid in [[0, 1], [1, 0], [1 << 24, 1 << 24], [198, 200], [202, 200]] {
        assert_eq!(Parameters24::new([invalid; 5]), Err(Error::Parameter));
    }
    for corner in 0..32 {
        let mut ratios = [[199, 200]; 5];
        for (index, value) in ratios.iter_mut().enumerate() {
            if corner & (1 << index) != 0 {
                *value = [201, 200];
            }
        }
        let p = Parameters24::new(ratios).unwrap();
        let mut producer = Producer::new(p, zero(Chart::Cubic)).unwrap();
        let receipt = producer
            .advance(
                &packet(0, Q44Phase::ZERO, phase(1 << 27, 0), true),
                &mut UpdateBudget::new(1),
            )
            .unwrap();
        assert_recurrence(&receipt);
        assert_eq!(receipt.reconstruction().parameters().ratios(), ratios);
    }
}

#[test]
fn extreme_initial_words_are_rejected_before_wide_squares() {
    let max = (1 << 24) - 1;
    let p = Parameters24::new([[max, max - 1]; 5]).unwrap();
    for word in [i64::MIN as u64, i64::MAX as u64, (1 << 36) + 1] {
        let core = InitialCore::new(
            Chart::Cubic,
            Q44Phase::from_words([word, 0]),
            Q44Phase::ZERO,
        );
        assert_eq!(Producer::new(p, core).unwrap_err(), Error::InitialRange);
        let core = InitialCore::new(
            Chart::Cubic,
            Q44Phase::ZERO,
            Q44Phase::from_words([word, 0]),
        );
        assert_eq!(Producer::new(p, core).unwrap_err(), Error::Amplitude);
    }
    assert_eq!(arithmetic::decode(i64::MIN as u64).magnitude, 1 << 63);
    assert_eq!(
        arithmetic::encode(arithmetic::decode(i64::MIN as u64)),
        Ok(i64::MIN as u64)
    );
}

#[test]
fn original_q_ball_boundary_and_redundant_height_guard() {
    // q=-2*eta at the normalized point; a 3-4-5 pair reaches Q exactly.
    let core = InitialCore::new(Chart::Cubic, phase(3 << 31, -(4 << 31)), Q44Phase::ZERO);
    let mut producer = Producer::new(parameters(), core).unwrap();
    let receipt = producer
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, true),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    assert_recurrence(&receipt);
    assert_eq!(producer.origin(), core);
    let excess = InitialCore::new(Chart::Cubic, phase((5 << 31) + 1, 0), Q44Phase::ZERO);
    assert_eq!(
        Producer::new(parameters(), excess).unwrap_err(),
        Error::Invariant
    );
    // Equal array lengths check the fixed height-bound inequality at compile time.
    const _: [(); 1] = [(); (1_320_000_u64 * 256 < 8192 * 79_401) as usize];
}

#[test]
fn signed_nearest_ties_are_even_and_zero_is_canonical() {
    for lower in 0..6_u128 {
        for negative in [false, true] {
            let q = arithmetic::Signed {
                negative,
                magnitude: (2 * lower + 1) << 52,
            };
            let rounded = arithmetic::increment(q, 1, 1).unwrap();
            let expected = lower + lower % 2;
            assert_eq!(rounded.magnitude, expected);
            assert_eq!(rounded.negative, negative && expected != 0);
        }
    }
}

#[test]
fn packet_refusals_preserve_every_committed_word_and_spent_credit() {
    let mut producer = Producer::new(parameters(), zero(Chart::Cubic)).unwrap();
    let original = packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false);
    refused(&mut producer, &original[..127], Error::PacketSize);
    let mut oversized = [0; 129];
    oversized[..128].copy_from_slice(&original);
    refused(&mut producer, &oversized, Error::PacketSize);
    for (index, value, error) in [
        (0, 0, Error::Header),
        (10, 2, Error::Header),
        (8, 1, Error::Sequence),
        (11, 2, Error::EventEncoding),
        (44, 1, Error::Reserved),
        (127, 1, Error::Reserved),
    ] {
        let mut malformed = original;
        malformed[index] = value;
        refused(&mut producer, &malformed, error);
    }
    refused(
        &mut producer,
        &packet(0, phase(1, 0), phase(1, 0), false),
        Error::Continuity,
    );
    refused(
        &mut producer,
        &packet(
            0,
            Q44Phase::ZERO,
            phase(profile::AMPLITUDE as i64 + 1, 0),
            false,
        ),
        Error::Amplitude,
    );
    refused(
        &mut producer,
        &packet(
            0,
            Q44Phase::ZERO,
            phase(profile::CELL_SLEW as i64 + 1, 0),
            false,
        ),
        Error::Slew,
    );
    refused(
        &mut producer,
        &packet(0, Q44Phase::ZERO, phase(i64::MIN, 0), false),
        Error::Amplitude,
    );
    let before = snapshot(&producer);
    assert_eq!(
        producer.advance(&original, &mut UpdateBudget::new(0)),
        Err(Error::Work)
    );
    assert_eq!(snapshot(&producer), before);
}

#[test]
fn amplitude_and_slew_are_euclidean_two_phase_bounds() {
    let a = profile::AMPLITUDE as i64;
    let f = phase(a, 0);
    let core = InitialCore::new(Chart::Quintic, phase(a / 2, 0), f);
    let mut producer = Producer::new(parameters(), core).unwrap();
    let receipt = producer
        .advance(&packet(0, f, f, false), &mut UpdateBudget::new(1))
        .unwrap();
    assert_recurrence(&receipt);
    assert_eq!(receipt.reconstruction().eta_end(), core.eta());
    assert_eq!(packet::amplitude(phase(a, 1)), Err(Error::Amplitude));
    let mut producer = Producer::new(parameters(), zero(Chart::Cubic)).unwrap();
    let s = profile::CELL_SLEW as i64;
    let bytes = packet(0, Q44Phase::ZERO, phase(s, 1), false);
    refused(&mut producer, &bytes, Error::Slew);
    assert!(
        producer
            .advance(
                &packet(0, Q44Phase::ZERO, phase(s, 0), false),
                &mut UpdateBudget::new(1)
            )
            .is_ok()
    );
}

#[test]
fn cancellation_and_owned_receipt_preserve_actual_source_and_parameters() {
    let mut producer = Producer::new(parameters(), zero(Chart::Cubic)).unwrap();
    let before = snapshot(&producer);
    let bytes = packet(0, Q44Phase::ZERO, phase(1 << 27, 0), true);
    let mut budget = UpdateBudget::new(3);
    let candidate = producer.prepare(&bytes, &mut budget).unwrap();
    let reconstruction = *candidate.reconstruction();
    candidate.cancel();
    assert_eq!(snapshot(&producer), before);
    assert_eq!(budget.remaining(), 2);
    drop(producer.prepare(&bytes, &mut budget).unwrap());
    assert_eq!(snapshot(&producer), before);
    assert_eq!(budget.remaining(), 1);
    let receipt = producer.prepare(&bytes, &mut budget).unwrap().commit();
    assert_eq!(*receipt.reconstruction(), reconstruction);
    assert_eq!(producer.current().eta(), reconstruction.eta_end());
    assert_eq!(producer.origin(), zero(Chart::Cubic));
    assert_eq!(receipt.reconstruction().origin(), zero(Chart::Cubic));
    assert_eq!(producer.totals(), receipt.totals());
    assert_eq!(receipt.reconstruction().old_chart(), Chart::Cubic);
    assert_eq!(receipt.reconstruction().chart(), Chart::Quintic);
    assert_recurrence(&receipt);
    let next = packet(1, producer.current().force(), Q44Phase::ZERO, false);
    producer.advance(&next, &mut UpdateBudget::new(1)).unwrap();
    assert_eq!(*receipt.reconstruction(), reconstruction);
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn four_clustered_mandatory_swaps_pass_and_eviction_releases_exact_old_charge() {
    let mut producer = Producer::new(parameters(), zero(Chart::Cubic)).unwrap();
    for _ in 0..4 {
        let receipt = producer
            .advance(
                &packet(producer.sequence(), Q44Phase::ZERO, Q44Phase::ZERO, true),
                &mut UpdateBudget::new(1),
            )
            .unwrap();
        assert_eq!(receipt.charge().jump_q64(), profile::EVENT_JUMP_Q64);
    }
    assert_eq!(producer.totals().events(), 4);
    refused(
        &mut producer,
        &packet(4, Q44Phase::ZERO, Q44Phase::ZERO, true),
        Error::EventLimit,
    );
    for _ in 4..WINDOW_CELLS {
        producer
            .advance(
                &packet(producer.sequence(), Q44Phase::ZERO, Q44Phase::ZERO, false),
                &mut UpdateBudget::new(1),
            )
            .unwrap();
    }
    assert_eq!(
        producer.totals().jump_q64(),
        4 * u128::from(profile::EVENT_JUMP_Q64)
    );
    let receipt = producer
        .advance(
            &packet(513, Q44Phase::ZERO, Q44Phase::ZERO, true),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    assert_eq!(receipt.totals().events(), 4);
    assert_eq!(
        receipt.totals().jump_q64(),
        4 * u128::from(profile::EVENT_JUMP_Q64)
    );
    for _ in 0..WINDOW_CELLS {
        producer
            .advance(
                &packet(producer.sequence(), Q44Phase::ZERO, Q44Phase::ZERO, false),
                &mut UpdateBudget::new(1),
            )
            .unwrap();
    }
    assert_eq!(producer.totals().events(), 0);
    assert_eq!(producer.totals().jump_q64(), 0);
    assert_eq!(
        producer.totals().forcing_squared_q80(),
        513 * Chart::Cubic.charge(false).forcing_squared_q80()
    );
}

#[test]
fn prospective_exhaustion_does_not_install_and_sequence_wrap_is_explicit() {
    let mut producer = Producer::new(parameters(), zero(Chart::Cubic)).unwrap();
    producer.ledger.totals.residual_squared = ledger::R_CAP;
    refused(
        &mut producer,
        &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false),
        Error::LedgerLimit,
    );
    let mut producer = Producer::new(parameters(), zero(Chart::Cubic)).unwrap();
    producer.sequence = u16::MAX;
    let receipt = producer
        .advance(
            &packet(u16::MAX, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    assert_eq!(receipt.reconstruction().sequence(), u16::MAX);
    assert_eq!(producer.sequence(), 0);
    producer
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    assert_eq!(producer.sequence(), 1);
}

#[test]
fn exact_templates_cover_all_chart_policies_and_original_event_allowance() {
    assert_eq!(
        Chart::Cubic.coefficients_q48().iter().sum::<i64>() as u64,
        Chart::Cubic.beta_q48()
    );
    assert_eq!(
        Chart::Quintic.coefficients_q48().iter().sum::<i64>() as u64,
        Chart::Quintic.beta_q48()
    );
    assert_eq!(&Chart::Cubic.coefficients_q48()[2..], &[0, 0]);
    for chart in [Chart::Cubic, Chart::Quintic] {
        let charge = chart.charge(true);
        assert!(513 * charge.forcing_squared_q80() <= ledger::F_CAP);
        assert!(513 * charge.residual_squared_q80() <= ledger::R_CAP);
        assert!(513 * u128::from(charge.kinematic_q64()) <= ledger::K_CAP);
        assert!(4 * u128::from(charge.jump_q64()) <= ledger::D_CAP);
    }
    assert_eq!(u128::from(profile::EVENT_JUMP_Q64) * 4, 131_014_157_336_576);
    assert_eq!(
        u128::from(profile::EVENT_JUMP_Q64),
        1_999_117_391_u128 << 14
    );
}

#[test]
fn runtime_layout_separates_setup_ring_from_online_workspace() {
    use std::mem::size_of;
    // Host representation check, not a portable ABI or stack/WCET theorem.
    assert!(size_of::<CellCharge>() <= 64);
    assert!(size_of::<Producer>() <= 40 * 1024);
    assert!(size_of::<PreparedCell<'_>>() <= 512);
    assert!(size_of::<CellReceipt>() <= 512);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn full_width_squares_match_independent_integers(value in any::<u128>()) {
        let actual = arithmetic::square(value).unwrap();
        let bytes: Vec<u8> = actual.limbs().iter().flat_map(|x| x.to_le_bytes()).collect();
        let expected = BigUint::from(value) * BigUint::from(value);
        prop_assert_eq!(BigUint::from_bytes_le(&bytes), expected);
    }

    #[test]
    fn continuing_external_commands_preserve_actual_recurrence(
        commands in prop::collection::vec(any::<u8>(), 1..100),
        chart in any::<bool>(),
        high_denominators in any::<bool>(),
    ) {
        let p = if high_denominators {
            Parameters24::new([[(1 << 24) - 1, (1 << 24) - 2]; 5]).unwrap()
        } else { parameters() };
        let mut producer = Producer::new(p, zero(if chart {Chart::Cubic} else {Chart::Quintic})).unwrap();
        let mut cooldown = 129;
        for command in commands {
            let current = producer.current().force();
            let mut words = current.words();
            let axis = usize::from(command & 1);
            let increment = if command & 2 == 0 {1 << 27} else {-(1 << 27)};
            words[axis] = ((words[axis] as i64) + increment) as u64;
            let proposal = Q44Phase::from_words(words);
            let end = if packet::amplitude(proposal).is_ok() {proposal} else {current};
            let swap = cooldown >= 129 && command & 4 != 0;
            let receipt = producer.advance(&packet(producer.sequence(), current, end, swap), &mut UpdateBudget::new(1)).unwrap();
            assert_recurrence(&receipt);
            prop_assert_eq!(receipt.reconstruction().parameters().ratios(), p.ratios());
            prop_assert!(producer.totals().forcing_squared_q80() <= ledger::F_CAP);
            prop_assert!(producer.totals().residual_squared_q80() <= ledger::R_CAP);
            prop_assert!(producer.totals().kinematic_q64() <= ledger::K_CAP);
            prop_assert!(producer.totals().jump_q64() <= ledger::D_CAP);
            cooldown = if swap {1} else {(cooldown + 1).min(129)};
        }
    }
}

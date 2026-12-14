use super::*;
use crate::reference::history::HistoryQuantity;
use num_bigint::{BigInt, Sign};
use proptest::prelude::*;

const SIGN: u64 = 1_u64 << 63;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;

fn finite(value: f64) -> FiniteBinary64 {
    FiniteBinary64::from_bits(value.to_bits()).unwrap()
}

fn duration(value: f64) -> Duration {
    Duration::from_bits(value.to_bits()).unwrap()
}

fn threshold(value: f64) -> Threshold {
    Threshold::from_bits(value.to_bits()).unwrap()
}

// Independent IEEE decoding, in units of 2^-1074.
fn decoded(word: u64) -> BigInt {
    let exponent = (word >> 52) & 0x7ff;
    assert_ne!(exponent, 0x7ff);
    let fraction = word & ((1_u64 << 52) - 1);
    let magnitude = if exponent == 0 {
        BigInt::from(fraction)
    } else {
        BigInt::from((1_u64 << 52) | fraction) << (exponent - 1) as usize
    };
    if word & SIGN == 0 {
        magnitude
    } else {
        -magnitude
    }
}

fn integer<const N: usize>(register: &Register<N>) -> BigInt {
    let bytes: Vec<_> = register
        .limbs()
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    BigInt::from_bytes_le(Sign::Plus, &bytes)
}

fn register<const N: usize>(value: &BigInt) -> Register<N> {
    assert!(value >= &BigInt::ZERO);
    let words = value.to_biguint().unwrap().to_u64_digits();
    assert!(words.len() <= N);
    let mut limbs = [0; N];
    limbs[..words.len()].copy_from_slice(&words);
    Register::from_limbs(limbs)
}

// Shared-face accumulation supplies an independent operator construction.
fn oracle_charge(
    first: &[FiniteBinary64],
    last: &[FiniteBinary64],
    rates: [u64; 2],
    h: Duration,
) -> BigInt {
    let n = first.len();
    let mut total = BigInt::ZERO;
    for node in [first, last] {
        let mut generator = vec![BigInt::ZERO; n];
        for a in 0..n {
            let b = (a + 1) % n;
            let flux = decoded(rates[0]) * decoded(node[a].to_bits())
                - decoded(rates[1]) * decoded(node[b].to_bits());
            generator[a] -= &flux;
            generator[b] += flux;
        }
        for i in 0..n {
            let delta = decoded(last[i].to_bits()) - decoded(first[i].to_bits());
            let residual: BigInt = (delta << 2148) - decoded(h.to_bits()) * &generator[i];
            total += BigInt::from(residual.magnitude().clone());
        }
    }
    total << 1074
}

#[test]
fn two_nonzero_slabs_retain_source_joins_time_and_inherited_radius() {
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let middle = [finite(7.0 / 8.0), finite(1.0 / 8.0), finite(0.0)];
    let last = [finite(49.0 / 64.0), finite(14.0 / 64.0), finite(1.0 / 64.0)];
    let slabs = [
        PolygonSlab::new(duration(1.0 / 8.0), &middle),
        PolygonSlab::new(duration(1.0 / 8.0), &last),
    ];
    let inherited = AmountRadius::ZERO
        .after_delay(&register(&(BigInt::from(1) << 4293)))
        .unwrap();
    let model = Periodic::new(&source, finite(1.0), finite(0.0)).unwrap();
    let mut work = PolygonBudget::new(1);
    let bound = model.polygon(&slabs, &inherited, &mut work).unwrap();
    assert_eq!(work.remaining(), 0);
    assert!(std::ptr::eq(bound.source(), source.as_slice()));
    assert!(std::ptr::eq(bound.slabs(), slabs.as_slice()));
    assert!(std::ptr::eq(bound.inherited(), &inherited));
    assert_eq!(bound.rate_bits(), [1.0_f64.to_bits(), 0]);
    assert_eq!(
        integer(bound.slab_charge(0).unwrap()),
        BigInt::from(1) << 4292
    );
    assert_eq!(
        integer(bound.slab_charge(1).unwrap()),
        BigInt::from(13) << 4288
    );
    assert_eq!(
        integer(bound.total_radius().numerator()),
        BigInt::from(61) << 4288
    );
    assert_eq!(
        integer(bound.slab_cut(0).unwrap().numerator()),
        BigInt::from(1) << 1071
    );
    assert_eq!(
        integer(bound.elapsed().numerator()),
        BigInt::from(1) << 1072
    );
    assert!(bound.slab_charge(2).is_none());
    assert!(bound.slab_radius(2).is_none());
    assert!(bound.slab_cut(2).is_none());

    let mut guards = CellGuardBudget::new(2);
    let clear = bound
        .check_cell_guard(1, threshold(0.5), &mut guards)
        .unwrap();
    assert!(std::ptr::eq(clear.bound(), &bound));
    assert_eq!(clear.conclusion(), CellGuardConclusion::StrictlyBelow);
    assert_eq!(clear.unresolved_slab(), None);
    let contact = bound
        .check_cell_guard(1, threshold(173.0 / 512.0), &mut guards)
        .unwrap();
    assert_eq!(contact.conclusion(), CellGuardConclusion::Unresolved);
    assert_eq!(contact.unresolved_slab(), Some(1));
    assert_eq!(guards.remaining(), 0);
}

#[test]
fn later_charge_does_not_weaken_an_earlier_slab() {
    let source = [finite(0.0); 3];
    let last = [finite(0.0), finite(10.0), finite(0.0)];
    let slabs = [
        PolygonSlab::new(duration(1.0), &source),
        PolygonSlab::new(duration(1.0), &last),
    ];
    let model = Periodic::new(&source, finite(0.0), finite(-0.0)).unwrap();
    let inherited = AmountRadius::ZERO;
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    let guard = bound
        .check_cell_guard(0, threshold(1.0), &mut CellGuardBudget::new(1))
        .unwrap();
    assert_eq!(guard.unresolved_slab(), Some(1));
    assert!(bound.slab_radius(0).unwrap().numerator().is_zero());
    assert_eq!(
        integer(bound.total_radius().numerator()),
        BigInt::from(10) << 4297
    );
}

#[test]
fn constant_path_preserves_inherited_uncertainty_and_strict_equality() {
    let source = [finite(1.0); 3];
    let slabs = [
        PolygonSlab::new(duration(0.1), &source),
        PolygonSlab::new(duration(0.2), &source),
    ];
    let inherited = AmountRadius::ZERO
        .after_delay(&register(&(BigInt::from(1) << 4296)))
        .unwrap();
    let model = Periodic::new(&source, finite(f64::MAX), finite(f64::MAX)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    assert_eq!(bound.total_radius(), &inherited);
    assert_eq!(
        integer(bound.elapsed().numerator()),
        decoded(0.1_f64.to_bits()) + decoded(0.2_f64.to_bits())
    );
    let mut guards = CellGuardBudget::new(2);
    assert_eq!(
        bound
            .check_cell_guard(0, threshold(1.5), &mut guards)
            .unwrap()
            .conclusion(),
        CellGuardConclusion::Unresolved
    );
    assert_eq!(
        bound
            .check_cell_guard(
                0,
                threshold(f64::from_bits(1.5_f64.to_bits() + 1)),
                &mut guards
            )
            .unwrap()
            .conclusion(),
        CellGuardConclusion::StrictlyBelow
    );
}

#[test]
fn guard_uses_the_previous_endpoint_with_the_current_prefix_radius() {
    let source = [finite(0.0); 3];
    let middle = [finite(0.5), finite(0.0), finite(0.0)];
    let slabs = [
        PolygonSlab::new(duration(1.0), &middle),
        PolygonSlab::new(duration(1.0), &source),
    ];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    let mut budget = CellGuardBudget::new(1);
    let guard = bound
        .check_cell_guard(0, threshold(1.5), &mut budget)
        .unwrap();
    assert_eq!(guard.unresolved_slab(), Some(1));
    assert_eq!(guard.conclusion(), CellGuardConclusion::Unresolved);
    assert!(std::ptr::eq(guard.bound(), &bound));
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn guard_reaches_the_last_admitted_slab_and_cell() {
    let source = [finite(0.0); 64];
    let mut last = source;
    last[63] = finite(1.0);
    let mut slabs = [PolygonSlab::new(duration(1.0), &source); MAX_POLYGON_SLABS];
    slabs[MAX_POLYGON_SLABS - 1] = PolygonSlab::new(duration(1.0), &last);
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    let guard = bound
        .check_cell_guard(63, threshold(2.0), &mut CellGuardBudget::new(1))
        .unwrap();
    assert_eq!(guard.unresolved_slab(), Some(MAX_POLYGON_SLABS - 1));
    assert_eq!(guard.cell(), 63);
    assert_eq!(guard.threshold(), threshold(2.0));
}

#[test]
fn guard_payment_precedes_cell_refusal_and_retains_the_debit() {
    let source = [finite(0.0); 3];
    let slabs = [PolygonSlab::new(duration(1.0), &source)];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    let mut exhausted = CellGuardBudget::new(0);
    assert!(matches!(
        bound.check_cell_guard(3, threshold(2.0), &mut exhausted),
        Err(CellGuardError::Exhausted)
    ));
    assert_eq!(exhausted.remaining(), 0);
    let mut paid = CellGuardBudget::new(1);
    assert!(matches!(
        bound.check_cell_guard(3, threshold(2.0), &mut paid),
        Err(CellGuardError::Cell { cell: 3, cells: 3 })
    ));
    assert_eq!(paid.remaining(), 0);
}

#[test]
fn returning_to_safe_nodes_does_not_certify_interior_absence() {
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let slabs = [PolygonSlab::new(duration(1.2), &source)];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(1.0), finite(0.0)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    let guard = bound
        .check_cell_guard(1, threshold(0.2), &mut CellGuardBudget::new(1))
        .unwrap();
    // The exact directed three-cell trajectory exceeds .2 at t=1, while both
    // analysis nodes have zero in this cell. Unresolved asserts no event time.
    assert!(1.0_f64.exp().recip() > 0.2);
    assert_eq!(guard.conclusion(), CellGuardConclusion::Unresolved);
    assert_eq!(guard.unresolved_slab(), Some(0));
}

#[test]
fn invalid_path_admission_and_guard_refusal_retain_debits() {
    let source = [finite(1.0); 3];
    let shorter = [finite(1.0); 2];
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let inherited = AmountRadius::ZERO;
    let mut budget = PolygonBudget::new(4);
    assert!(matches!(
        model.polygon(&[], &inherited, &mut budget),
        Err(PolygonError::SlabCount { actual: 0 })
    ));
    for zero in [0.0, -0.0] {
        assert!(matches!(
            model.polygon(
                &[PolygonSlab::new(duration(zero), &source)],
                &inherited,
                &mut budget
            ),
            Err(PolygonError::ZeroDuration { slab: 0 })
        ));
    }
    assert!(matches!(
        model.polygon(
            &[PolygonSlab::new(duration(1.0), &shorter)],
            &inherited,
            &mut budget
        ),
        Err(PolygonError::CellCount {
            slab: 0,
            actual: 2,
            expected: 3
        })
    ));
    assert_eq!(budget.remaining(), 0);
    assert!(matches!(
        model.polygon(&[], &inherited, &mut budget),
        Err(PolygonError::Exhausted)
    ));
    let too_many = [PolygonSlab::new(duration(1.0), &source); 9];
    assert!(matches!(
        model.polygon(&too_many, &inherited, &mut PolygonBudget::new(1)),
        Err(PolygonError::SlabCount { actual: 9 })
    ));

    let slabs = [PolygonSlab::new(duration(1.0), &source)];
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    let mut guards = CellGuardBudget::new(1);
    assert!(matches!(
        bound.check_cell_guard(3, threshold(2.0), &mut guards),
        Err(CellGuardError::Cell { cell: 3, cells: 3 })
    ));
    assert_eq!(guards.remaining(), 0);
    assert!(matches!(
        bound.check_cell_guard(0, threshold(2.0), &mut guards),
        Err(CellGuardError::Exhausted)
    ));
    assert_eq!(source, [finite(1.0); 3]);
    assert_eq!(inherited, AmountRadius::ZERO);
}

#[test]
fn path_validation_precedes_history_and_preserves_first_error() {
    let source = [finite(0.0); 3];
    let last = [finite(1.0); 3];
    let shorter = [finite(1.0); 2];
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let inherited = AmountRadius::ZERO
        .after_delay(&Register::from_limbs([u64::MAX; 132]))
        .unwrap();
    let mut budget = PolygonBudget::new(3);
    let malformed = [
        PolygonSlab::new(duration(1.0), &last),
        PolygonSlab::new(duration(0.0), &shorter),
    ];
    assert!(matches!(
        model.polygon(&malformed, &inherited, &mut budget),
        Err(PolygonError::CellCount {
            slab: 1,
            actual: 2,
            expected: 3
        })
    ));
    let zero_duration = [
        PolygonSlab::new(duration(1.0), &last),
        PolygonSlab::new(duration(-0.0), &last),
        PolygonSlab::new(duration(1.0), &shorter),
    ];
    assert!(matches!(
        model.polygon(&zero_duration, &inherited, &mut budget),
        Err(PolygonError::ZeroDuration { slab: 1 })
    ));
    assert!(matches!(
        model.polygon(&malformed[..1], &inherited, &mut budget),
        Err(PolygonError::History {
            slab: 0,
            error: HistoryError::Capacity {
                quantity: HistoryQuantity::FieldAmount
            }
        })
    ));
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn first_overflowing_prefix_refuses_at_exact_capacity() {
    let source = [finite(0.0); 3];
    let middle = [finite(1.0); 3];
    let last = [finite(2.0); 3];
    let step = duration(1.0);
    let rates = [0, 0];
    let first_charge = oracle_charge(&source, &middle, rates, step);
    let second_charge = oracle_charge(&middle, &last, rates, step);
    assert!(first_charge > BigInt::ZERO);
    assert!(second_charge > BigInt::ZERO);
    let capacity = BigInt::from(1u8) << (64 * 132);
    let inherited_numerator = &capacity - &first_charge - &second_charge;
    let inherited = AmountRadius::ZERO
        .after_delay(&register::<132>(&inherited_numerator))
        .unwrap();
    let retained = inherited.clone();
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let slabs = [
        PolygonSlab::new(step, &middle),
        PolygonSlab::new(step, &last),
    ];
    let mut budget = PolygonBudget::new(1);
    assert!(matches!(
        model.polygon(&slabs, &inherited, &mut budget),
        Err(PolygonError::History {
            slab: 1,
            error: HistoryError::Capacity {
                quantity: HistoryQuantity::FieldAmount
            }
        })
    ));
    assert_eq!(budget.remaining(), 0);
    assert_eq!(inherited, retained);
}

#[test]
fn cumulative_overflow_preserves_borrowed_inputs() {
    let source = [finite(0.0); 3];
    let last = [finite(1.0); 3];
    let slabs = [PolygonSlab::new(duration(1.0), &last)];
    let inherited = AmountRadius::ZERO
        .after_delay(&Register::from_limbs([u64::MAX; 132]))
        .unwrap();
    let retained = inherited.clone();
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let mut budget = PolygonBudget::new(1);
    assert!(matches!(
        model.polygon(&slabs, &inherited, &mut budget),
        Err(PolygonError::History {
            slab: 0,
            error: HistoryError::Capacity { .. }
        })
    ));
    assert_eq!(budget.remaining(), 0);
    assert_eq!(inherited, retained);
    assert_eq!(source, [finite(0.0); 3]);
    assert_eq!(last, [finite(1.0); 3]);
}

#[test]
fn asymmetric_sixty_four_cell_endpoints_match_shared_face_oracle() {
    let mut first: Vec<_> = (0..64)
        .map(|i| finite((i * 17 % 29 + 1) as f64 / 32.0))
        .collect();
    let mut last: Vec<_> = (0..64)
        .map(|i| finite(((i * 11 + 7) % 31 + 1) as f64 / 16.0))
        .collect();
    first[0] = finite(9.0 / 8.0);
    first[1] = finite(3.0 / 8.0);
    first[62] = finite(7.0 / 4.0);
    first[63] = finite(3.0 / 16.0);
    last[0] = finite(5.0 / 4.0);
    last[1] = finite(11.0 / 16.0);
    last[62] = finite(9.0 / 16.0);
    last[63] = finite(13.0 / 8.0);
    first[14] = finite(-0.0);
    first[29] = finite(0.0);
    last[14] = finite(0.0);
    last[29] = finite(-0.0);
    let h = duration(1.0 / 8.0);
    let slabs = [PolygonSlab::new(h, &last)];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&first, finite(7.0 / 8.0), finite(3.0 / 16.0)).unwrap();
    let mut budget = PolygonBudget::new(1);
    let bound = model.polygon(&slabs, &inherited, &mut budget).unwrap();
    assert_eq!(budget.remaining(), 0);
    assert_eq!(
        integer(bound.slab_charge(0).unwrap()),
        oracle_charge(&first, &last, bound.rate_bits(), h)
    );
    assert_eq!(bound.source()[14].to_bits(), SIGN);
    assert_eq!(bound.source()[29].to_bits(), 0);
    assert_eq!(bound.slabs()[0].endpoint[14].to_bits(), 0);
    assert_eq!(bound.slabs()[0].endpoint[29].to_bits(), SIGN);
}

#[test]
fn maximum_admitted_path_keeps_extreme_residuals_and_exact_time() {
    let source = [finite(f64::MAX); 64];
    let last: Vec<_> = (0..64)
        .map(|i| finite(if i % 2 == 0 { -f64::MAX } else { f64::MAX }))
        .collect();
    let slabs = [PolygonSlab::new(duration(f64::MAX), &last); MAX_POLYGON_SLABS];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(f64::MAX), finite(f64::MAX)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    assert_eq!(
        integer(bound.slab_charge(0).unwrap()),
        oracle_charge(&source, &last, bound.rate_bits(), duration(f64::MAX))
    );
    assert_eq!(
        integer(bound.elapsed().numerator()),
        decoded(f64::MAX.to_bits()) * 8
    );
    assert!(integer(bound.total_radius().numerator()).bits() < 8448);
}

#[test]
fn half_charge_alignment_retains_odd_units_and_full_width() {
    for sum in [
        Register::from_limbs({
            let mut limbs = [0; 99];
            limbs[0] = 1;
            limbs
        }),
        Register::from_limbs([u64::MAX; 99]),
    ] {
        assert_eq!(integer(&align_charge(&sum)), integer(&sum) << 1074);
    }
    let terms = [Term {
        factors: [1; 3],
        subtract: false,
    }];
    let row = triple::evaluate(&terms).unwrap();
    let mut sum = Register::from_limbs([u64::MAX; 99]);
    let retained = sum.clone();
    assert!(add_row(&mut sum, &row).is_err());
    assert_eq!(sum, retained);
}

#[test]
fn minimum_subnormal_products_survive_a_complete_path_check() {
    let minimum = FiniteBinary64::from_bits(1).unwrap();
    let source = [minimum, finite(0.0), finite(0.0)];
    let h = Duration::from_bits(1).unwrap();
    let slabs = [PolygonSlab::new(h, &source)];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, minimum, finite(-0.0)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    assert_eq!(
        integer(bound.slab_charge(0).unwrap()),
        BigInt::from(4) << 1074
    );
    assert_eq!(integer(bound.elapsed().numerator()), BigInt::from(1));
    let threshold = Threshold::from_bits(1).unwrap();
    let mut guards = CellGuardBudget::new(2);
    assert_eq!(
        bound
            .check_cell_guard(1, threshold, &mut guards)
            .unwrap()
            .conclusion(),
        CellGuardConclusion::StrictlyBelow
    );
    assert_eq!(
        bound
            .check_cell_guard(0, threshold, &mut guards)
            .unwrap()
            .conclusion(),
        CellGuardConclusion::Unresolved
    );
    assert_eq!(guards.remaining(), 0);
}

#[test]
fn last_endpoint_and_common_radius_control_separation() {
    let first = Finite::from_bits(0.125_f64.to_bits()).unwrap();
    let last = Finite::from_bits(0.375_f64.to_bits()).unwrap();
    let limit = Finite::from_bits(0.5_f64.to_bits()).unwrap();
    let zero = Register::from_limbs([0; 132]);
    assert!(endpoints_below(first, last, &zero, limit).unwrap());
    assert!(!endpoints_below(first, limit, &zero, limit).unwrap());
    let common = register(&(BigInt::from(1u8) << 4294));
    assert!(!endpoints_below(first, last, &common, limit).unwrap());
    let below = register(&(integer(&common) - BigInt::from(1u8)));
    assert!(endpoints_below(first, last, &below, limit).unwrap());
}

#[test]
fn signed_zero_and_subnormal_endpoint_guard_edges() {
    let negative_zero = Finite::from_bits(SIGN).unwrap();
    let positive_zero = Finite::from_bits(0).unwrap();
    let minimum = Finite::from_bits(1).unwrap();
    let zero = Register::from_limbs([0; 132]);
    assert!(!endpoints_below(negative_zero, positive_zero, &zero, positive_zero).unwrap());
    assert!(endpoints_below(negative_zero, positive_zero, &zero, minimum).unwrap());
    let common = register(&(BigInt::from(1u8) << 3223));
    assert!(!endpoints_below(negative_zero, positive_zero, &common, minimum).unwrap());
    let below = register(&(integer(&common) - BigInt::from(1u8)));
    assert!(endpoints_below(negative_zero, positive_zero, &below, minimum).unwrap());
}

fn finite_word() -> impl Strategy<Value = u64> {
    (0_u64..INFINITY, any::<bool>())
        .prop_map(|(word, negative)| word | if negative { SIGN } else { 0 })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn endpoint_pair_strict_boundary_matches_independent_ieee_oracle(
        first_word in finite_word(),
        last_word in finite_word(),
        limit_word in finite_word(),
    ) {
        let maximum = decoded(first_word).max(decoded(last_word));
        let gap: BigInt = (decoded(limit_word) - maximum) << 3223;
        prop_assume!(gap > BigInt::ZERO);
        let first = Finite::from_bits(first_word).unwrap();
        let last = Finite::from_bits(last_word).unwrap();
        let limit = Finite::from_bits(limit_word).unwrap();
        let below = register(&(&gap - BigInt::from(1u8)));
        let equal = register(&gap);
        let above = register(&(&gap + BigInt::from(1u8)));
        prop_assert!(endpoints_below(first, last, &below, limit).unwrap());
        prop_assert!(!endpoints_below(first, last, &equal, limit).unwrap());
        prop_assert!(!endpoints_below(first, last, &above, limit).unwrap());
    }

    #[test]
    fn normalized_residual_charge_matches_independent_shared_face_oracle(
        nodes in prop::collection::vec((finite_word(), finite_word()), 3..=64),
        right in 0_u64..INFINITY,
        left in 0_u64..INFINITY,
        h in 1_u64..INFINITY,
    ) {
        let first: Vec<_> = nodes.iter().map(|(word, _)| FiniteBinary64::from_bits(*word).unwrap()).collect();
        let last: Vec<_> = nodes.iter().map(|(_, word)| FiniteBinary64::from_bits(*word).unwrap()).collect();
        let h = Duration::from_bits(h).unwrap();
        let charge = slab_charge(&first, &last, [right, left], h, 0).unwrap();
        prop_assert_eq!(integer(&charge), oracle_charge(&first, &last, [right, left], h));
    }
}

#[test]
fn capture_retains_original_geometry_and_exact_checked_history() {
    let source = [finite(1.0), finite(0.0), finite(-0.0)];
    let middle = [finite(7.0 / 8.0), finite(1.0 / 8.0), finite(-0.0)];
    let last = [finite(49.0 / 64.0), finite(14.0 / 64.0), finite(1.0 / 64.0)];
    let slabs = [
        PolygonSlab::new(duration(1.0 / 8.0), &middle),
        PolygonSlab::new(duration(1.0 / 8.0), &last),
    ];
    let inherited = AmountRadius::ZERO
        .after_delay(&register(&(BigInt::from(1) << 4293)))
        .unwrap();
    let model = Periodic::new(&source, finite(1.0), finite(-0.0)).unwrap();
    let mut polygon_budget = PolygonBudget::new(1);
    let bound = model
        .polygon(&slabs, &inherited, &mut polygon_budget)
        .unwrap();
    let charges = bound.charges.clone();
    let radii = bound.radii.clone();
    let cuts = bound.cuts.clone();
    let elapsed = bound.elapsed().clone();
    let total_radius = bound.total_radius().clone();
    let mut capture_budget = PolygonCaptureBudget::new(1);
    let owned = bound.capture(&mut capture_budget).unwrap();

    assert_eq!(polygon_budget.remaining(), 0);
    assert_eq!(capture_budget.remaining(), 0);
    assert_eq!(owned.source(), &source);
    assert_eq!(owned.rate_bits(), [1.0_f64.to_bits(), SIGN]);
    assert_eq!(owned.inherited(), &inherited);
    assert_eq!(owned.slab_cut(owned.slab_count() - 1).unwrap(), &elapsed);
    assert_eq!(
        owned.slab_radius(owned.slab_count() - 1).unwrap(),
        &total_radius
    );
    assert_eq!(owned.slab_count(), 2);
    assert_eq!(owned.charges, charges);
    assert_eq!(owned.radii, radii);
    assert_eq!(owned.cuts, cuts);
    for (index, slab) in slabs.iter().enumerate() {
        assert_eq!(owned.slab_duration(index), Some(slab.duration()));
        assert_eq!(owned.slab_endpoint(index), Some(slab.endpoint()));
        assert_eq!(owned.slab_charge(index), Some(&charges[index]));
        assert_eq!(owned.slab_radius(index), Some(&radii[index]));
        assert_eq!(owned.slab_cut(index), Some(&cuts[index]));
    }
    assert!(
        owned.source[source.len()..]
            .iter()
            .all(|value| *value == FiniteBinary64::ZERO)
    );
    for slab in &owned.slabs {
        assert!(
            slab.endpoint[source.len()..]
                .iter()
                .all(|value| *value == FiniteBinary64::ZERO)
        );
    }
    for index in [2, MAX_POLYGON_SLABS, usize::MAX] {
        assert!(owned.slab_duration(index).is_none());
        assert!(owned.slab_endpoint(index).is_none());
        assert!(owned.slab_charge(index).is_none());
        assert!(owned.slab_radius(index).is_none());
        assert!(owned.slab_cut(index).is_none());
    }
}

#[test]
fn capture_exhaustion_is_separate_from_the_paid_polygon_attempt() {
    let source = [finite(0.0); 3];
    let slabs = [PolygonSlab::new(duration(1.0), &source)];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let mut polygon_budget = PolygonBudget::new(3);
    let bound = model
        .polygon(&slabs, &inherited, &mut polygon_budget)
        .unwrap();
    let mut capture_budget = PolygonCaptureBudget::new(0);
    assert!(matches!(
        bound.capture(&mut capture_budget),
        Err(PolygonCaptureError::Exhausted)
    ));
    assert_eq!(polygon_budget.remaining(), 2);
    assert_eq!(capture_budget.remaining(), 0);

    let bound = model
        .polygon(&slabs, &inherited, &mut polygon_budget)
        .unwrap();
    let mut capture_budget = PolygonCaptureBudget::new(2);
    let owned = bound.capture(&mut capture_budget).unwrap();
    assert_eq!(polygon_budget.remaining(), 1);
    assert_eq!(capture_budget.remaining(), 1);
    assert_eq!(owned.source(), &source);
}

#[test]
fn captured_analysis_survives_borrowed_inputs_and_their_mutation() {
    let owned = {
        let mut source = [finite(-0.0), finite(0.0), finite(1.0)];
        let mut endpoint = source;
        let mut inherited = AmountRadius::ZERO
            .after_delay(&register(&(BigInt::from(1) << 4294)))
            .unwrap();
        let owned = {
            let model = Periodic::new(&source, finite(-0.0), finite(0.0)).unwrap();
            let slabs = [PolygonSlab::new(duration(0.5), &endpoint)];
            model
                .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
                .unwrap()
                .capture(&mut PolygonCaptureBudget::new(1))
                .unwrap()
        };
        source.fill(finite(9.0));
        endpoint.fill(finite(8.0));
        inherited = AmountRadius::ZERO;
        assert_ne!(owned.source(), source.as_slice());
        assert_ne!(owned.slab_endpoint(0), Some(endpoint.as_slice()));
        assert_ne!(owned.inherited(), &inherited);
        owned
    };
    assert_eq!(owned.source(), &[finite(-0.0), finite(0.0), finite(1.0)]);
    assert_eq!(owned.slab_endpoint(0), Some(owned.source()));
    assert_eq!(owned.rate_bits(), [SIGN, 0]);
    assert_eq!(owned.slab_duration(0), Some(duration(0.5)));
    assert_eq!(
        owned
            .check_cell_guard(2, threshold(2.0), &mut CellGuardBudget::new(1))
            .unwrap(),
        None
    );
}

#[test]
fn owned_and_legacy_guards_have_identical_decisions_and_debits() {
    let source = [finite(0.0); 3];
    let middle = [finite(0.25), finite(0.0), finite(-0.0)];
    let last = [finite(0.0); 3];
    let slabs = [
        PolygonSlab::new(duration(0.5), &middle),
        PolygonSlab::new(duration(0.5), &last),
    ];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(0.0), finite(-0.0)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    let mut expected = Vec::new();
    for cell in [0, 1, 2, 3, usize::MAX] {
        for word in [
            SIGN,
            0,
            1,
            0.25_f64.to_bits(),
            0.5_f64.to_bits(),
            1.0_f64.to_bits(),
        ] {
            for credit in [0, 1, 2] {
                let limit = Threshold::from_bits(word).unwrap();
                let mut budget = CellGuardBudget::new(credit);
                let result = bound
                    .check_cell_guard(cell, limit, &mut budget)
                    .map(|report| report.unresolved_slab());
                expected.push((cell, limit, credit, result, budget.remaining()));
            }
        }
    }
    let owned = bound.capture(&mut PolygonCaptureBudget::new(1)).unwrap();
    for (cell, limit, credit, expected_result, expected_remaining) in expected {
        let mut budget = CellGuardBudget::new(credit);
        assert_eq!(
            owned.check_cell_guard(cell, limit, &mut budget),
            expected_result
        );
        assert_eq!(budget.remaining(), expected_remaining);
    }
}

#[test]
fn maximum_owned_shape_uses_the_last_cell_and_earliest_unresolved_slab() {
    let source = [finite(1.0); 64];
    let mut nodes = [[finite(1.0); 64]; MAX_POLYGON_SLABS];
    nodes[MAX_POLYGON_SLABS - 1][63] = finite(2.0);
    let slabs = std::array::from_fn::<_, MAX_POLYGON_SLABS, _>(|index| {
        PolygonSlab::new(duration(0.125), &nodes[index])
    });
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(-0.0), finite(0.0)).unwrap();
    let bound = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap();
    let owned = bound.capture(&mut PolygonCaptureBudget::new(1)).unwrap();
    assert_eq!(owned.source().len(), 64);
    assert_eq!(owned.slab_count(), MAX_POLYGON_SLABS);
    for (index, endpoint) in nodes.iter().enumerate() {
        assert_eq!(owned.slab_endpoint(index).unwrap(), endpoint.as_slice());
    }
    let mut budget = CellGuardBudget::new(2);
    assert_eq!(
        owned
            .check_cell_guard(63, threshold(2.0), &mut budget)
            .unwrap(),
        Some(MAX_POLYGON_SLABS - 1)
    );
    assert_eq!(
        owned
            .check_cell_guard(63, threshold(4.0), &mut budget)
            .unwrap(),
        None
    );
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn owned_capture_retains_signed_zero_and_subnormal_guard_boundaries() {
    let minimum = FiniteBinary64::from_bits(1).unwrap();
    let source = [finite(-0.0), finite(0.0), minimum];
    let slabs = [PolygonSlab::new(Duration::from_bits(1).unwrap(), &source)];
    let inherited = AmountRadius::ZERO;
    let model = Periodic::new(&source, finite(-0.0), finite(0.0)).unwrap();
    let owned = model
        .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
        .unwrap()
        .capture(&mut PolygonCaptureBudget::new(1))
        .unwrap();
    assert_eq!(owned.source()[0].to_bits(), SIGN);
    assert_eq!(owned.source()[1].to_bits(), 0);
    assert_eq!(owned.source()[2].to_bits(), 1);
    assert_eq!(owned.slab_endpoint(0).unwrap(), &source);
    assert_eq!(owned.slab_duration(0).unwrap().to_bits(), 1);
    let mut budget = CellGuardBudget::new(3);
    assert_eq!(
        owned
            .check_cell_guard(0, threshold(0.0), &mut budget)
            .unwrap(),
        Some(0)
    );
    let limit = Threshold::from_bits(1).unwrap();
    assert_eq!(owned.check_cell_guard(0, limit, &mut budget).unwrap(), None);
    assert_eq!(
        owned.check_cell_guard(2, limit, &mut budget).unwrap(),
        Some(0)
    );
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn owned_polygon_layout_has_no_heap_drop_and_reports_native_size() {
    assert!(!std::mem::needs_drop::<OwnedPolygonBound>());
    println!(
        "owned_polygon_bytes={} alignment={} owned_slab_bytes={} borrowed_polygon_bytes={}",
        std::mem::size_of::<OwnedPolygonBound>(),
        std::mem::align_of::<OwnedPolygonBound>(),
        std::mem::size_of::<OwnedPolygonSlab>(),
        std::mem::size_of::<PolygonBound<'_, '_, '_>>(),
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn actual_owned_and_borrowed_constant_paths_agree(
        word in finite_word(),
        limit_word in finite_word(),
        cells in 3_usize..=64,
        count in 1_usize..=MAX_POLYGON_SLABS,
        cell in 0_usize..=65,
        credit in 0_usize..=2,
    ) {
        let value = FiniteBinary64::from_bits(word).unwrap();
        let source = vec![value; cells];
        let endpoint = source.clone();
        let slabs: Vec<_> = (0..count)
            .map(|_| PolygonSlab::new(duration(1.0), &endpoint))
            .collect();
        let inherited = AmountRadius::ZERO;
        let model = Periodic::new(&source, finite(-0.0), finite(0.0)).unwrap();
        let bound = model
            .polygon(&slabs, &inherited, &mut PolygonBudget::new(1))
            .unwrap();
        let limit = Threshold::from_bits(limit_word).unwrap();
        let mut legacy_budget = CellGuardBudget::new(credit);
        let expected = bound
            .check_cell_guard(cell, limit, &mut legacy_budget)
            .map(|report| report.unresolved_slab());
        let mut capture_budget = PolygonCaptureBudget::new(1);
        let owned = bound.capture(&mut capture_budget).unwrap();
        let mut owned_budget = CellGuardBudget::new(credit);
        prop_assert_eq!(owned.check_cell_guard(cell, limit, &mut owned_budget), expected);
        prop_assert_eq!(owned_budget.remaining(), legacy_budget.remaining());
        prop_assert_eq!(capture_budget.remaining(), 0);
        prop_assert_eq!(owned.source(), source.as_slice());
        prop_assert_eq!(owned.slab_count(), count);
        for slab in 0..count {
            prop_assert_eq!(owned.slab_endpoint(slab), Some(endpoint.as_slice()));
        }
    }
}

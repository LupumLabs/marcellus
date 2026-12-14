use super::super::tests::{problem, r, surface};
use super::super::verdict::{TractionTolerance, TruthEnclosure, compare_terminal};
use super::super::words::CandidateWords;
use super::*;
use proptest::prelude::*;

fn make(
    surface: &SharpSurface3,
    quantity: CertifiedQuantity,
    order: u32,
    ball: CertificateRational,
    cost: Option<MeasuredCost>,
) -> Result<DiscriminatorEntry, CertificateRefusal> {
    let evidence = SupplierEvidence::Conditional;
    DiscriminatorEntry::new(
        surface,
        FrameworkLabel::Newton,
        quantity,
        Some(order),
        ball,
        evidence,
        cost,
    )
}

fn entry(ball: (i64, u64), cost: Option<(&str, (i64, u64), u64)>) -> DiscriminatorEntry {
    let p = problem();
    let cost = cost.map(|(machine, (n, d), credits)| {
        let seconds = format!("{n}.{d:03}");
        MeasuredCost::new(machine, ExactDecimal::parse(&seconds).unwrap(), credits).unwrap()
    });
    let ball = r(i128::from(ball.0), u128::from(ball.1));
    make(
        &surface(&p, Axis3::X),
        CertifiedQuantity::TruthBall,
        4,
        ball,
        cost,
    )
    .unwrap()
}

#[test]
fn dominance_follows_the_declared_order() {
    use Dominance::*;
    let at = |ball, seconds, credits| entry(ball, Some(("m", seconds, credits)));
    let base = at((2, 3), (10, 0), 5);
    assert_eq!(at((1, 3), (10, 0), 5).dominance(&base).unwrap(), Dominates);
    assert_eq!(at((2, 3), (9, 999), 5).dominance(&base).unwrap(), Dominates);
    assert_eq!(at((2, 3), (10, 0), 4).dominance(&base).unwrap(), Dominates);
    assert_eq!(
        at((1, 3), (10, 1), 5).dominance(&base).unwrap(),
        Incomparable
    );
    assert_eq!(
        at((1, 3), (9, 0), 6).dominance(&base).unwrap(),
        Incomparable
    );
    assert_eq!(
        at((3, 3), (10, 0), 5).dominance(&base).unwrap(),
        DominatedBy
    );
    assert_eq!(base.dominance(&base).unwrap(), Equivalent);
    let note = base.clone().with_note("E0");
    assert_eq!(
        (
            note.note(),
            note.framework(),
            note.axis(),
            note.reference_order()
        ),
        ("E0", FrameworkLabel::Newton, Axis3::X, Some(4))
    );
    assert_eq!(entry((1, 3), None).dominance(&base).unwrap(), Incomparable);
    let p = problem();
    let reversed = surface(&p, Axis3::X).reversed();
    let truth = CertifiedQuantity::TruthBall;
    let other = make(&reversed, truth, 4, r(1, 3), None).unwrap();
    assert_eq!(
        other.dominance(&base).unwrap_err(),
        CertificateRefusal::SurfaceMismatch
    );
    let x = surface(&p, Axis3::X);
    for (quantity, order) in [(truth, 3), (CertifiedQuantity::Words([0; 3]), 4)] {
        let entry = make(&x, quantity, order, r(1, 3), None).unwrap();
        assert_eq!(
            entry.dominance(&base).unwrap_err(),
            CertificateRefusal::QuantityMismatch
        );
    }
    let negative = make(&reversed, truth, 4, r(-1, 3), None);
    assert_eq!(negative.unwrap_err(), CertificateRefusal::NegativeRadius);
}

fn measured() -> impl Strategy<Value = DiscriminatorEntry> {
    (
        1_i64..5,
        1_u64..4,
        0_i64..4,
        0_u64..3,
        0_u64..3,
        any::<bool>(),
    )
        .prop_map(|(n, d, s, ms, credits, machine)| {
            entry(
                (n, d),
                Some((if machine { "a" } else { "b" }, (s, ms), credits)),
            )
        })
}

fn any_entry() -> impl Strategy<Value = DiscriminatorEntry> {
    prop_oneof![
        measured(),
        (1_i64..5, 1_u64..4).prop_map(|ball| entry(ball, None))
    ]
}

proptest! {
    #[test]
    fn dominance_is_antisymmetric(a in any_entry(), b in any_entry()) {
        let (ab, ba) = (a.dominance(&b).unwrap(), b.dominance(&a).unwrap());
        let mirrored = match ab {
            Dominance::Dominates => Dominance::DominatedBy,
            Dominance::DominatedBy => Dominance::Dominates,
            other => other,
        };
        prop_assert_eq!(ba, mirrored);
    }

    #[test]
    fn measured_entries_are_equivalent_to_themselves(a in measured()) {
        prop_assert_eq!(a.dominance(&a).unwrap(), Dominance::Equivalent);
    }
}

#[test]
fn entries_copy_their_source_evidence() {
    let p = problem();
    let x = surface(&p, Axis3::X);
    let point = || [(); 3].map(|()| [r(0, 1), r(0, 1)]);
    for evidence in [SupplierEvidence::Admitted, SupplierEvidence::Conditional] {
        let enclosure = TruthEnclosure::new(&p, &x, point(), r(1, 3), evidence).unwrap();
        let entry = DiscriminatorEntry::from_enclosure(
            &enclosure,
            4,
            FrameworkLabel::Incumbent,
            CertifiedQuantity::TruthBall,
            None,
        )
        .unwrap();
        assert_eq!((entry.evidence(), entry.ball()), (evidence, &r(1, 3)));
    }
    let enclosure = TruthEnclosure::new(&p, &x, point(), r(1, 3), SupplierEvidence::Conditional);
    let zero = DiscriminatorEntry::from_enclosure(
        &enclosure.unwrap(),
        0,
        FrameworkLabel::Incumbent,
        CertifiedQuantity::TruthBall,
        None,
    );
    assert_eq!(zero.unwrap_err(), CertificateRefusal::ReferenceOrder);

    // An Admitted zero ball at zero certifies no words.
    let zero = TruthEnclosure::new(&p, &x, point(), r(0, 1), SupplierEvidence::Admitted).unwrap();
    let words = CertifiedQuantity::Words([0x3ff0_0000_0000_0000; 3]);
    let forged = DiscriminatorEntry::from_enclosure(&zero, 4, FrameworkLabel::Newton, words, None);
    assert_eq!(forged.unwrap_err(), CertificateRefusal::QuantityKind);

    // Words come from the verdict, on the verdict's surface only.
    let candidate =
        CandidateWords::new(p.id().clone(), x.id().clone(), p.time(), p.gauge(), [0; 3]);
    let tau = TractionTolerance::new(r(1, 1)).unwrap();
    let verdict = compare_terminal(&zero, &candidate, &tau).unwrap();
    let entry =
        DiscriminatorEntry::from_verdict(&verdict, &x, FrameworkLabel::Newton, None).unwrap();
    assert_eq!(entry.quantity(), CertifiedQuantity::Words([0; 3]));
    assert_eq!((entry.ball(), entry.reference_order()), (&r(0, 1), None));
    assert_eq!(entry.evidence(), SupplierEvidence::Admitted);
    let reversed = x.reversed();
    let refused =
        DiscriminatorEntry::from_verdict(&verdict, &reversed, FrameworkLabel::Newton, None);
    assert_eq!(refused.unwrap_err(), CertificateRefusal::SurfaceMismatch);
}

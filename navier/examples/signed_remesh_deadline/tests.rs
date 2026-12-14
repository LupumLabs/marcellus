use num_rational::Ratio as Exact;

use super::episode::{
    Advance, AdvanceRefusal, Episode, Inventory, Labels, RemeshRefusal, Snapshot, WorkOverflow,
};
use super::model::{AdmissionError, CUT, Coordinate, Cut, DeadlineError, Plan};
use super::rational::Ratio;
use super::{END, SEAM, START, amount, fixture};

fn q(numerator: i64, denominator: i64) -> Exact<i64> {
    Exact::new(numerator, denominator)
}

fn native(value: Exact<i64>) -> Ratio {
    Ratio::new(
        u64::try_from(*value.numer()).unwrap(),
        u64::try_from(*value.denom()).unwrap(),
    )
}

fn oracle_first(word: i16) -> (Exact<i64>, Labels) {
    let x = q(i64::from(word), 16);
    let middle_at_seam = q(1, 8) + x / 2;
    if middle_at_seam > q(0, 1) {
        // Both old guards start at -1. The middle score rises faster.
        (q(1, 1) / (q(1, 1) + middle_at_seam), Labels::Middle)
    } else if middle_at_seam == q(0, 1) {
        (q(1, 1), Labels::Both)
    } else {
        let subcell_at_seam = q(1, 16) + x / 4;
        let subcell_at_end = q(1, 8) - x / 4;
        (
            q(1, 1) - subcell_at_seam / (subcell_at_end - subcell_at_seam),
            Labels::Subcell,
        )
    }
}

/// The uninterrupted coarse history, evaluated with independent rational arithmetic.
fn coarse_stock(word: i16, time: Exact<i64>) -> [Exact<i64>; 3] {
    let x = q(i64::from(word), 16);
    let seam = [q(33, 8) + x / 2, q(17, 8) + x / 2, q(23, 4) - x];
    let (left, right, phase) = if time <= q(1, 1) {
        ([q(2, 1), q(1, 1), q(9, 1)], seam, time)
    } else {
        let end = [q(17, 4) - x / 2, q(17, 8) + x / 2, q(45, 8)];
        (seam, end, time - 1)
    };
    std::array::from_fn(|i| left[i] + phase * (right[i] - left[i]))
}

fn assert_checkpoint(actual: Snapshot, word: i16, at: Exact<i64>, refined: bool) {
    let [parent, middle, reservoir] = coarse_stock(word, at);
    assert_eq!(parent + middle + reservoir, q(12, 1));
    let stock = if refined {
        Inventory::Refined([parent / 2, parent / 2, middle, reservoir].map(native))
    } else {
        Inventory::Coarse([parent, middle, reservoir].map(native))
    };
    assert_eq!(
        actual,
        Snapshot {
            at: native(at),
            stock
        },
        "coordinate word {word}"
    );
}

#[test]
fn every_admitted_coordinate_matches_the_uninterrupted_exact_history() {
    let plan = fixture();
    for word in -16..=16 {
        let (first, labels) = oracle_first(word);
        let refined = first > q(1, 1);
        let mut owner = Episode::start(&plan, Coordinate::new(word).unwrap(), 5);
        assert_checkpoint(owner.snapshot(), word, q(0, 1), false);
        if refined {
            assert_eq!(owner.advance(), Ok(Advance::AtSeam));
            assert_checkpoint(owner.snapshot(), word, q(1, 1), false);
            assert_eq!(owner.work(), 4);
            let installed = owner.prepare_remesh(CUT).unwrap().commit();
            assert_checkpoint(installed.snapshot(), word, q(1, 1), true);
            assert_eq!(installed.work(), 1);
        }
        let Advance::Fired(event) = owner.advance().unwrap() else {
            panic!("coordinate word {word} should fire");
        };
        assert_eq!(event.labels, labels, "coordinate word {word}");
        assert_checkpoint(event.snapshot, word, first, refined);
        assert_eq!(owner.snapshot(), event.snapshot);
        assert_eq!(owner.work(), if refined { 0 } else { 4 });
    }
}

#[test]
fn an_inclusive_seam_tie_fires_both_labels_before_remesh() {
    let plan = fixture();
    let mut owner = Episode::start(&plan, Coordinate::new(-4).unwrap(), 5);
    let Advance::Fired(event) = owner.advance().unwrap() else {
        panic!("both old guards reach zero at the seam");
    };
    assert_eq!(event.labels, Labels::Both);
    assert_checkpoint(event.snapshot, -4, q(1, 1), false);
    assert_eq!(
        owner.prepare_remesh(CUT).unwrap_err(),
        RemeshRefusal::WrongPhase
    );
    assert_eq!(owner.advance(), Err(AdvanceRefusal::Terminal));
    assert_eq!((owner.snapshot(), owner.work()), (event.snapshot, 4));
}

#[test]
fn signed_joint_scores_supply_one_deadline_across_the_split() {
    let plan = fixture();
    let deadline = plan.certify([1, 2]).unwrap();
    assert_eq!(deadline.margin(), Ratio::new(1, 8));
    assert_eq!(plan.certify([0, 0]).unwrap_err(), DeadlineError::NoWeight);
    for weights in [[1, 0], [0, 1]] {
        assert!(matches!(
            plan.certify(weights),
            Err(DeadlineError::Inconclusive { .. })
        ));
    }

    // Equal weight certifies a zero lower margin at the left cube endpoint.
    assert_eq!(plan.certify([1, 1]).unwrap().margin(), Ratio::integer(0));
    let large = u32::MAX / 2;
    assert_eq!(
        plan.certify([large, 2 * large]).unwrap().margin(),
        deadline.margin()
    );

    let mut early = Episode::start(deadline.plan(), Coordinate::new(16).unwrap(), 1);
    let Advance::Fired(event) = early.advance().unwrap() else {
        panic!("the owner must scan the old window before reaching either deadline sample");
    };
    assert_eq!(event.labels, Labels::Middle);
    assert_checkpoint(event.snapshot, 16, q(8, 13), false);
}

#[test]
fn first_contact_scans_labels_outside_the_deadline_support() {
    let seam = [amount(78, 0), amount(34, 0), amount(80, 0)];
    let plan = Plan::admit(START, seam, seam).unwrap();
    let middle_only = plan.certify([1, 0]).unwrap();
    assert_eq!(middle_only.margin(), Ratio::new(1, 8));
    let mut owner = Episode::start(middle_only.plan(), Coordinate::new(0).unwrap(), 1);
    let Advance::Fired(event) = owner.advance().unwrap() else {
        panic!("both guards are nonnegative by the seam");
    };
    assert_eq!(event.labels, Labels::Subcell);
    assert_eq!(
        event.snapshot,
        Snapshot {
            at: Ratio::new(16, 23),
            stock: Inventory::Coarse([Ratio::integer(4), Ratio::new(41, 23), Ratio::new(143, 23)]),
        }
    );
    assert_eq!((owner.snapshot(), owner.work()), (event.snapshot, 0));
}

#[test]
fn initial_equality_fires_without_advancing_the_clock() {
    let initial = [amount(64, 0), amount(16, 0), amount(112, 0)];
    let plan = Plan::admit(initial, START, START).unwrap();
    let mut owner = Episode::start(&plan, Coordinate::new(0).unwrap(), 1);
    let at_origin = owner.snapshot();
    assert_eq!(at_origin.at, Ratio::integer(0));
    let Advance::Fired(event) = owner.advance().unwrap() else {
        panic!("the subcell is at its threshold at the origin");
    };
    assert_eq!(event.labels, Labels::Subcell);
    assert_eq!(event.snapshot, at_origin);
    assert_eq!((owner.snapshot(), owner.work()), (at_origin, 0));
}

#[test]
fn paid_refusal_cancellation_and_drop_leave_the_same_seam_for_retry() {
    let plan = fixture();
    let mut owner = Episode::start(&plan, Coordinate::new(-16).unwrap(), 0);
    let start = owner.snapshot();
    assert_eq!(owner.advance(), Err(AdvanceRefusal::Work));
    assert_eq!(
        owner.prepare_remesh(CUT).unwrap_err(),
        RemeshRefusal::WrongPhase
    );
    assert_eq!((owner.snapshot(), owner.work()), (start, 0));

    owner.grant_work(1).unwrap();
    assert_eq!(owner.advance(), Ok(Advance::AtSeam));
    let seam = owner.snapshot();
    assert_checkpoint(seam, -16, q(1, 1), false);
    assert_eq!(owner.advance(), Err(AdvanceRefusal::NeedsRemesh));
    assert_eq!(
        owner.prepare_remesh(0).unwrap_err(),
        RemeshRefusal::PreparationWork
    );
    assert_eq!((owner.snapshot(), owner.work()), (seam, 0));

    owner.grant_work(1).unwrap();
    assert_eq!(
        owner.prepare_remesh(0).unwrap_err(),
        RemeshRefusal::UnsupportedCut(0)
    );
    assert_eq!((owner.snapshot(), owner.work()), (seam, 0));
    owner.grant_work(1).unwrap();
    assert_eq!(
        owner.prepare_remesh(CUT).unwrap_err(),
        RemeshRefusal::InstallWork
    );
    assert_eq!((owner.snapshot(), owner.work()), (seam, 0));

    owner.grant_work(5).unwrap();
    let owner = owner.prepare_remesh(CUT).unwrap().cancel();
    assert_eq!((owner.snapshot(), owner.work()), (seam, 4));
    {
        let _prepared = owner.prepare_remesh(CUT).unwrap();
    }
    assert_eq!((owner.snapshot(), owner.work()), (seam, 3));
    let owner = owner.prepare_remesh(CUT).unwrap().commit();
    let installed = owner.snapshot();
    assert_checkpoint(installed, -16, q(1, 1), true);
    assert_eq!(
        owner.prepare_remesh(CUT).unwrap_err(),
        RemeshRefusal::WrongPhase
    );
    assert_eq!(owner.advance(), Err(AdvanceRefusal::Work));
    assert_eq!((owner.snapshot(), owner.work()), (installed, 0));

    owner.grant_work(1).unwrap();
    let Advance::Fired(event) = owner.advance().unwrap() else {
        panic!("the installed owner should reach the subcell guard");
    };
    assert_eq!(event.labels, Labels::Subcell);
    assert_checkpoint(event.snapshot, -16, q(4, 3), true);
    assert_eq!((owner.snapshot(), owner.work()), (event.snapshot, 0));
}

#[test]
fn rejects_outside_coordinates_and_nonconserving_affine_histories() {
    for outside in [i16::MIN, -17, 17, i16::MAX] {
        assert!(Coordinate::new(outside).is_none());
    }

    // This stock is positive at the centre but negative at the left endpoint.
    let mut negative = SEAM;
    negative[0].slope = 67;
    negative[2].slope = -75;
    assert_eq!(
        Plan::admit(START, negative, END).unwrap_err(),
        AdmissionError::NegativeStock {
            cut: Cut::Seam,
            cell: 0
        }
    );

    negative[0].slope = i16::MIN;
    assert_eq!(
        Plan::admit(START, negative, END).unwrap_err(),
        AdmissionError::NegativeStock {
            cut: Cut::Seam,
            cell: 0
        }
    );

    let mut changed_slope = END;
    changed_slope[2].slope = 1;
    assert_eq!(
        Plan::admit(START, SEAM, changed_slope).unwrap_err(),
        AdmissionError::ChangedTotal(Cut::End)
    );
    let mut changed_centre = SEAM;
    changed_centre[2].centre += 1;
    assert_eq!(
        Plan::admit(START, changed_centre, END).unwrap_err(),
        AdmissionError::ChangedTotal(Cut::Seam)
    );
}

#[test]
fn a_zero_final_score_is_an_inclusive_contact_on_the_new_chart() {
    let plan = Plan::admit(START, START, [amount(64, 0), amount(16, 0), amount(112, 0)]).unwrap();
    let deadline = plan.certify([0, 1]).unwrap();
    assert_eq!(deadline.margin(), Ratio::integer(0));
    let mut owner = Episode::start(deadline.plan(), Coordinate::new(0).unwrap(), 5);
    assert_eq!(owner.advance(), Ok(Advance::AtSeam));
    let owner = owner.prepare_remesh(CUT).unwrap().commit();
    let Advance::Fired(event) = owner.advance().unwrap() else {
        panic!("a zero at the last endpoint is contact");
    };
    assert_eq!(event.labels, Labels::Subcell);
    assert_eq!(
        event.snapshot,
        Snapshot {
            at: Ratio::integer(2),
            stock: Inventory::Refined([2, 2, 1, 7].map(Ratio::integer)),
        }
    );
    assert_eq!((owner.snapshot(), owner.work()), (event.snapshot, 0));
}

#[test]
fn a_zero_stock_cell_can_reach_the_end_without_contact() {
    let constant = [amount(16, 16), amount(16, 0), amount(160, -16)];
    let plan = Plan::admit(constant, constant, constant).unwrap();
    assert!(matches!(
        plan.certify([1, 2]),
        Err(DeadlineError::Inconclusive { .. })
    ));
    let mut owner = Episode::start(&plan, Coordinate::new(-16).unwrap(), 5);
    assert_eq!(owner.advance(), Ok(Advance::AtSeam));
    let owner = owner.prepare_remesh(CUT).unwrap().commit();
    assert_eq!(owner.advance(), Ok(Advance::AtEnd));
    let end = Snapshot {
        at: Ratio::integer(2),
        stock: Inventory::Refined([0, 0, 1, 11].map(Ratio::integer)),
    };
    assert_eq!(owner.advance(), Err(AdvanceRefusal::Terminal));
    assert_eq!((owner.snapshot(), owner.work()), (end, 0));
}

#[test]
fn overflowing_work_grant_preserves_the_owner() {
    let plan = fixture();
    let mut owner = Episode::start(&plan, Coordinate::new(0).unwrap(), u32::MAX);
    let before = owner.snapshot();
    assert_eq!(owner.grant_work(1), Err(WorkOverflow));
    assert_eq!((owner.snapshot(), owner.work()), (before, u32::MAX));
}

use proptest::prelude::*;

use super::*;
use episode::{AdmissionError, Incomparable, Inventory};

#[test]
fn paid_refusal_and_resumption_check_the_demo() {
    main();
}

#[test]
fn unsealed_batch_cannot_route_just_the_first_parcel() {
    let mut owner = admitted(COARSE, 4);
    owner.dispatch_through(Tick(1)).unwrap();
    let before = owner.checkpoint();
    let Receive::Refused { mut owner, reason } = owner.receive() else {
        panic!("a due parcel is still with the donor");
    };
    assert_eq!(reason, Refusal::Unsealed(Tick(4)));
    assert_eq!(owner.work(), 3);
    assert_eq!(owner.checkpoint(), before);
    assert_eq!(
        owner.inventory(),
        Inventory {
            donor: 2,
            escrow: 2,
            ..Inventory::default()
        }
    );

    owner.dispatch_through(Tick(2)).unwrap();
    let owner = completed(owner);
    assert_eq!(owner.checkpoint().events, Events::ValveThenAlarm(Tick(4)));
    assert_eq!(owner.inventory().old_outlet, 4);
    assert_eq!(owner.work(), 0);
}

#[test]
fn earlier_donor_parcel_blocks_a_later_escrowed_arrival() {
    let mut owner = admitted([Tick(5), Tick(3)], 5);
    owner.dispatch_through(Tick(1)).unwrap();
    let before = owner.checkpoint();
    assert_eq!(before.receiver_through, None);
    assert_eq!(before.locations, [Location::Escrow, Location::Donor]);

    let Receive::Refused { mut owner, reason } = owner.receive() else {
        panic!("the earlier arrival must be sealed first");
    };
    assert_eq!(reason, Refusal::Unsealed(Tick(3)));
    assert_eq!(owner.checkpoint(), before);
    assert_eq!(owner.work(), 4);

    owner.dispatch_through(Tick(2)).unwrap();
    let Receive::Committed(owner) = owner.receive() else {
        panic!("the earlier batch should commit at tick 3");
    };
    assert_eq!(owner.checkpoint().receiver_through, Some(Tick(3)));
    assert_eq!(owner.checkpoint().events, Events::Valve(Tick(3)));
    assert_eq!(
        owner.checkpoint().locations,
        [Location::Escrow, Location::OldOutlet]
    );

    let Receive::Committed(owner) = owner.receive() else {
        panic!("the later batch should commit at tick 5");
    };
    assert_eq!(owner.checkpoint().receiver_through, Some(Tick(5)));
    assert_eq!(owner.checkpoint().events, Events::Valve(Tick(3)));
    assert_eq!(
        owner.checkpoint().locations,
        [Location::NewOutlet, Location::OldOutlet]
    );
    assert_eq!(owner.work(), 0);
}

#[test]
fn paid_refusal_keeps_the_committed_prefix_and_a_later_escrowed_parcel() {
    let mut owner = admitted(FINE, 3);
    owner.dispatch_through(Tick(2)).unwrap();
    let Receive::Committed(owner) = owner.receive() else {
        panic!("first batch should commit");
    };
    let before = owner.checkpoint();
    assert_eq!(before.donor_through, Some(Tick(2)));
    assert_eq!(before.receiver_through, Some(Tick(3)));
    assert_eq!(before.events, Events::Valve(Tick(3)));
    let Receive::Refused { owner, reason } = owner.receive() else {
        panic!("second batch should refuse after preparation");
    };
    assert_eq!(
        reason,
        Refusal::CommitWork {
            at: Tick(5),
            required: 1
        }
    );
    assert_eq!(owner.checkpoint(), before);
    assert_eq!(owner.work(), 0);
    assert_eq!(
        owner.inventory(),
        Inventory {
            old_outlet: 2,
            escrow: 2,
            ..Inventory::default()
        }
    );

    let Receive::Refused { mut owner, reason } = owner.receive() else {
        panic!("zero work should refuse without preparation");
    };
    assert_eq!(reason, Refusal::PreparationWork(Tick(5)));
    assert_eq!(owner.checkpoint(), before);
    assert_eq!(owner.work(), 0);
    owner.grant_work(2).unwrap();
    let owner = completed(owner);
    assert_eq!(
        owner.checkpoint().locations,
        [Location::OldOutlet, Location::NewOutlet]
    );
    assert_eq!(owner.checkpoint().events, Events::Valve(Tick(3)));
    assert_eq!(owner.work(), 0);
}

#[test]
fn time_zero_receipts_commit_before_the_guards() {
    let dispatches = DISPATCHES.map(|dispatch| Dispatch {
        at: Tick(0),
        ..dispatch
    });
    let mut owner = Episode::admit(dispatches, [Tick(0); 2], GUARDS, 3).unwrap();
    assert_eq!(owner.checkpoint().receiver_through, None);
    owner.dispatch_through(Tick(0)).unwrap();
    let owner = completed(owner);
    assert_eq!(owner.checkpoint().receiver_through, Some(Tick(0)));
    assert_eq!(owner.checkpoint().events, Events::ValveThenAlarm(Tick(0)));
    assert_eq!(owner.inventory().old_outlet, 4);
    assert_eq!(owner.work(), 0);
}

#[test]
fn matching_outlet_totals_can_hide_crossed_parcels() {
    let mut left = admitted(FINE, 4);
    let mut right = admitted([Tick(5), Tick(3)], 4);
    left.dispatch_through(Tick(2)).unwrap();
    right.dispatch_through(Tick(2)).unwrap();
    let left = completed(left);
    let right = completed(right);
    let comparison = left.compare(&right).unwrap();
    assert_eq!(comparison.events, [Events::Valve(Tick(3)); 2]);
    assert_eq!(comparison.old_outlet_difference, 0);
    assert_eq!(comparison.crossed_mass, 4);
}

#[test]
fn admission_and_comparison_bind_receipt_identity() {
    assert!(matches!(
        Episode::admit(DISPATCHES, [Tick(0), Tick(4)], GUARDS, 4),
        Err(AdmissionError::DeliveryBeforeDispatch { parcel: 0 })
    ));
    for guards in [
        Guards { valve: 0, alarm: 3 },
        Guards { valve: 2, alarm: 2 },
        Guards { valve: 2, alarm: 5 },
    ] {
        assert!(matches!(
            Episode::admit(DISPATCHES, COARSE, guards, 4),
            Err(AdmissionError::GuardThresholds)
        ));
    }
    let mut owner = admitted(COARSE, 4);
    assert_eq!(owner.compare(&owner), Err(Incomparable::Unfinished));
    let mut altered = DISPATCHES;
    altered[0].mass = NonZeroU32::new(1).unwrap();
    altered[1].mass = NonZeroU32::new(3).unwrap();
    let mut other = Episode::admit(altered, COARSE, GUARDS, 4).unwrap();
    owner.dispatch_through(Tick(2)).unwrap();
    other.dispatch_through(Tick(2)).unwrap();
    assert_eq!(
        completed(owner).compare(&completed(other)),
        Err(Incomparable::DifferentManifest)
    );
}

#[test]
fn donor_watermark_is_monotone_and_repeatable() {
    let mut owner = admitted(FINE, u32::MAX);
    owner.dispatch_through(Tick(2)).unwrap();
    let before = owner.checkpoint();
    assert!(owner.dispatch_through(Tick(1)).is_err());
    assert!(owner.grant_work(1).is_err());
    owner.dispatch_through(Tick(2)).unwrap();
    assert_eq!(owner.checkpoint(), before);
    assert_eq!(owner.inventory().escrow, 4);
    assert_eq!(owner.work(), u32::MAX);
}

proptest! {
    #[test]
    fn causal_schedules_conserve_stock_and_preserve_the_receipt_bounds(
        left in prop_oneof![(2..20u16).prop_map(|a| [a; 2]), prop::array::uniform2(2..20u16)],
        right in prop_oneof![(2..20u16).prop_map(|a| [a; 2]), prop::array::uniform2(2..20u16)],
        masses in prop::array::uniform2(1..u32::MAX),
    ) {
        let dispatches = [
            Dispatch { at: Tick(1), mass: NonZeroU32::new(masses[0]).unwrap() },
            Dispatch { at: Tick(2), mass: NonZeroU32::new(masses[1]).unwrap() },
        ];
        let total = u64::from(masses[0]) + u64::from(masses[1]);
        let guards = Guards { valve: total / 2, alarm: total / 2 + 1 };
        let mut a = Episode::admit(dispatches, left.map(Tick), guards, 4).unwrap();
        let mut b = Episode::admit(dispatches, right.map(Tick), guards, 4).unwrap();
        a.dispatch_through(Tick(2)).unwrap();
        b.dispatch_through(Tick(2)).unwrap();
        let a = completed(a);
        let b = completed(b);
        for owner in [&a, &b] {
            let inventory = owner.inventory();
            prop_assert_eq!((inventory.donor, inventory.escrow), (0, 0));
            prop_assert_eq!(inventory.old_outlet + inventory.new_outlet, total);
            prop_assert!(inventory.old_outlet >= guards.valve);
        }
        let comparison = a.compare(&b).unwrap();
        prop_assert!(comparison.valve_lag <= comparison.delivery_lag);
        prop_assert!(comparison.old_outlet_difference <= comparison.crossed_mass);
        prop_assert!(comparison.crossed_mass <= total);
    }
}

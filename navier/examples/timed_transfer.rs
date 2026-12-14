//! Two independent delivery schedules for one exact material-transfer episode.

use std::num::NonZeroU32;

#[path = "timed_transfer/episode.rs"]
mod episode;

#[cfg(test)]
#[path = "timed_transfer/tests.rs"]
mod tests;

use episode::{Comparison, Dispatch, Episode, Events, Guards, Location, Receive, Refusal, Tick};

const DISPATCHES: [Dispatch; 2] = [
    Dispatch {
        at: Tick(1),
        mass: NonZeroU32::new(2).unwrap(),
    },
    Dispatch {
        at: Tick(2),
        mass: NonZeroU32::new(2).unwrap(),
    },
];
const GUARDS: Guards = Guards { valve: 2, alarm: 3 };
const FINE: [Tick; 2] = [Tick(3), Tick(5)];
const COARSE: [Tick; 2] = [Tick(4), Tick(4)];

fn admitted(arrivals: [Tick; 2], work: u32) -> Episode {
    Episode::admit(DISPATCHES, arrivals, GUARDS, work).expect("causal fixture")
}

fn completed(mut owner: Episode) -> Episode {
    loop {
        match owner.receive() {
            Receive::Committed(next) => owner = next,
            Receive::Complete(done) => return done,
            Receive::Refused { reason, .. } => panic!("fixture refused: {reason:?}"),
        }
    }
}

fn main() {
    let mut fine = admitted(FINE, 4);
    fine.dispatch_through(Tick(1)).expect("first dispatch");
    let Receive::Committed(mut fine) = fine.receive() else {
        panic!("first fine receipt should commit at tick 3");
    };
    fine.dispatch_through(Tick(2)).expect("second dispatch");
    let fine = completed(fine);

    let mut coarse = admitted(COARSE, 2);
    coarse.dispatch_through(Tick(2)).expect("both dispatches");
    let before = coarse.checkpoint();
    let Receive::Refused {
        owner: mut coarse,
        reason,
    } = coarse.receive()
    else {
        panic!("coarse batch must refuse after spending preparation work");
    };
    assert_eq!(
        reason,
        Refusal::CommitWork {
            at: Tick(4),
            required: 2
        }
    );
    assert_eq!(coarse.checkpoint(), before);
    assert_eq!(coarse.checkpoint().locations, [Location::Escrow; 2]);
    assert_eq!(coarse.inventory().escrow, 4);
    assert_eq!(coarse.work(), 1);
    println!(
        "Paid refusal leaves both parcels in escrow, with {} work credit remaining",
        coarse.work()
    );
    coarse.grant_work(2).expect("bounded retry credit");
    let coarse = completed(coarse);

    let comparison = fine.compare(&coarse).expect("same complete shipment");
    assert_eq!(
        comparison,
        Comparison {
            events: [Events::Valve(Tick(3)), Events::ValveThenAlarm(Tick(4))],
            delivery_lag: 1,
            valve_lag: 1,
            crossed_mass: 2,
            old_outlet_difference: 2,
        }
    );
    assert_eq!(fine.work(), 0);
    assert_eq!(coarse.work(), 0);
    println!(
        "Fine {:?}, outlets {} and {}",
        comparison.events[0],
        fine.inventory().old_outlet,
        fine.inventory().new_outlet
    );
    println!(
        "Coarse {:?}, outlets {} and {}",
        comparison.events[1],
        coarse.inventory().old_outlet,
        coarse.inventory().new_outlet
    );
    println!(
        "Matched delivery lag {} tick, valve lag {} tick, crossed mass {}",
        comparison.delivery_lag, comparison.valve_lag, comparison.crossed_mass
    );
}

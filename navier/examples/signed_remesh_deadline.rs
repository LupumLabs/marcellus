//! A signed sampled deadline and an owned first-contact episode across one split.

#[path = "signed_remesh_deadline/episode.rs"]
mod episode;
#[path = "signed_remesh_deadline/model.rs"]
mod model;
#[path = "signed_remesh_deadline/rational.rs"]
mod rational;
#[cfg(test)]
#[path = "signed_remesh_deadline/tests.rs"]
mod tests;

use episode::{Advance, Episode, Labels, RemeshRefusal};
use model::{Affine, CUT, Coordinate, Plan};
use rational::Ratio;

const fn amount(centre: i16, slope: i16) -> Affine {
    Affine { centre, slope }
}

const START: [Affine; 3] = [amount(32, 0), amount(16, 0), amount(144, 0)];
const SEAM: [Affine; 3] = [amount(66, 8), amount(34, 8), amount(92, -16)];
const END: [Affine; 3] = [amount(68, -8), amount(34, 8), amount(90, 0)];

fn fixture() -> Plan {
    Plan::admit(START, SEAM, END).expect("nonnegative conserving fixture")
}

fn main() {
    let plan = fixture();
    let deadline = plan.certify([1, 2]).expect("positive joint signed margin");
    assert_eq!(deadline.margin(), Ratio::new(1, 8));
    println!(
        "For each coordinate, the model continued without firing has an enabled sample by t=2, with margin {}",
        deadline.margin()
    );

    for (point, time, labels) in [
        (16, Ratio::new(8, 13), Labels::Middle),
        (-4, Ratio::integer(1), Labels::Both),
    ] {
        let mut owner = Episode::start(deadline.plan(), Coordinate::new(point).unwrap(), 1);
        let Advance::Fired(event) = owner.advance().unwrap() else {
            panic!("expected old-window contact");
        };
        assert_eq!((event.snapshot.at, event.labels), (time, labels));
        println!(
            "First contact at {} with {:?}",
            event.snapshot.at, event.labels
        );
    }

    let mut late = Episode::start(deadline.plan(), Coordinate::new(-16).unwrap(), 2);
    assert_eq!(late.advance(), Ok(Advance::AtSeam));
    let seam = late.snapshot();
    assert!(matches!(
        late.prepare_remesh(CUT),
        Err(RemeshRefusal::InstallWork)
    ));
    assert_eq!((late.snapshot(), late.work()), (seam, 0));
    late.grant_work(4).unwrap();
    let late = late.prepare_remesh(CUT).unwrap().cancel();
    assert_eq!((late.snapshot(), late.work()), (seam, 3));
    let late = late.prepare_remesh(CUT).unwrap().commit();
    late.grant_work(1).unwrap();
    let Advance::Fired(event) = late.advance().unwrap() else {
        panic!("expected new-window contact");
    };
    assert_eq!(
        (event.snapshot.at, event.labels),
        (Ratio::new(4, 3), Labels::Subcell)
    );
    println!(
        "Retried from the retained seam, then fired at {} with {:?} and {} work left",
        event.snapshot.at,
        event.labels,
        late.work()
    );
}

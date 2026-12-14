//! A deadline for every compatible history and a first firing for one actual episode.

use std::num::NonZeroU32;

#[path = "sparse_deadline/model.rs"]
mod model;

#[cfg(test)]
#[path = "sparse_deadline/tests.rs"]
mod tests;

use model::{Episode, Observation, Row, Sample, SampleError, Schedule, Term, Tick};

const SAMPLES: [Sample; 3] = [
    Sample {
        at: Tick(1),
        row: Row {
            coefficients: [8, 0],
            offset: 0,
        },
    },
    Sample {
        at: Tick(2),
        row: Row {
            coefficients: [0, 8],
            offset: 0,
        },
    },
    Sample {
        at: Tick(3),
        row: Row {
            coefficients: [-8, -8],
            offset: 3,
        },
    },
];

fn witness() -> [Term; 3] {
    SAMPLES.map(|sample| Term {
        at: sample.at,
        weight: NonZeroU32::MIN,
        estimate: sample.row,
        radius: 0,
    })
}

fn main() {
    let samples = &SAMPLES;
    let schedule = Schedule::admit(samples).expect("ordered guard samples");
    let deadline = schedule
        .certify_deadline(Tick(3), &witness())
        .expect("the three signed rows cancel");
    assert!(std::ptr::eq(deadline.samples(), samples.as_slice()));
    let (numerator, denominator) = deadline.margin();
    assert_eq!((numerator, denominator), (3, 24));
    println!(
        "Certified an enabled sample by tick {} over the whole cube, with margin {numerator}/{denominator}",
        deadline.through().0
    );

    let mut early = Episode::new(schedule, [1, -1]).expect("point in the cube");
    let mut late = Episode::new(schedule, [-1, -1]).expect("point in the cube");
    assert!(matches!(
        late.observe(deadline.through()),
        Err(SampleError::OutOfOrder {
            expected: Tick(1),
            at: Tick(3)
        })
    ));

    let Observation::Ready(first) = early.observe(Tick(1)).expect("first sample") else {
        panic!("the first guard is enabled for this owner");
    };
    let early_at = first.commit();
    assert_eq!(early_at, Tick(1));

    for at in [Tick(1), Tick(2)] {
        assert!(matches!(
            late.observe(at).expect("next sample"),
            Observation::Absent(observed) if observed == at
        ));
    }
    let Observation::Ready(first) = late.observe(Tick(3)).expect("third sample") else {
        panic!("the third guard is enabled for this owner");
    };
    let late_at = first.commit();
    assert_eq!(late_at, Tick(3));
    println!(
        "The two owners authorized their first firings at ticks {} and {}",
        early_at.0, late_at.0
    );
}

//! Independent replay of Atlantic's stopped-transport histories and flag policies.

#[path = "stopped_transport/ring.rs"]
mod ring;

use Site::{A, B, C, D};
use num_rational::BigRational as Q;
use ring::{Blocked, Erasure, Ring, SITES, Site, error, q, requested};

fn stopped(hot: Site, removed: Q) -> Ring {
    Ring::after_erasure(hot, Erasure::Stopped { removed }).unwrap()
}

fn midpoint(x: &Q, y: &Q) -> Q {
    (x + y) * q(1, 2)
}

fn check_winner(levels: &[Q; 4], hot: Site) -> Q {
    for i in SITES {
        assert_eq!(levels[i as usize] > q(3, 1), i == hot, "{levels:?}");
    }
    &levels[hot as usize] - q(3, 1)
}

#[test]
fn a_timeout_is_not_a_stopped_draw() {
    assert_eq!(
        Ring::after_erasure(A, Erasure::Pending).unwrap_err(),
        Blocked::NotFinal
    );
    for removed in [q(-1, 102), q(6, 102)] {
        assert_eq!(
            Ring::after_erasure(A, Erasure::Stopped { removed }).unwrap_err(),
            Blocked::ImpossibleVolume
        );
    }
}

// Reconstruct the nominal full-dose policy without access to the simulated opening.
fn nominal_choice(first: &Q, second: &Q) -> Site {
    let [a, b, c, d] = SITES.map(|hot| {
        let mut ring = stopped(hot, requested());
        [ring.draw(D, &q(30, 607)), ring.draw(D, &q(12140, 42121))]
    });
    assert!(first <= &midpoint(&b[0], &d[0]));
    assert!(&a[1] + error() < &b[1] - error());
    if second <= &midpoint(&a[1], &b[1]) {
        A
    } else if second <= &midpoint(&b[1], &c[1]) {
        B
    } else {
        C
    }
}

#[test]
fn identical_reports_require_incompatible_choices() {
    let mut rows = include_str!("fixtures/stopped_histories.csv")
        .lines()
        .skip(1);
    for (hot, name, loss) in [(A, "A", 1), (B, "B", 4)] {
        let row: Vec<_> = rows.next().unwrap().split(',').collect();
        let [opening, removed, scale, x, y, r, s, a, b, c, d, selected] = row.as_slice() else {
            panic!("invalid history: {row:?}")
        };
        let integer = |v: &str| v.parse::<i64>().unwrap();
        let read = |v: &str| q(integer(v), integer(scale));
        assert_eq!((*opening, integer(removed)), (name, loss));

        let mut ring = stopped(hot, q(loss, 102));
        let before = ring.level(D).clone();
        let centers = [ring.draw(D, &q(30, 607)), ring.draw(D, &q(12140, 42121))];
        assert_eq!(centers, [read(x), read(y)]);
        assert_eq!(centers[1], before * q(20, 73));
        let reports = [read(r), read(s)];
        assert_eq!(reports, [q(2540, 30957), q(5080, 11169)]);
        for (center, report) in centers.iter().zip(&reports) {
            assert!(&(center - error()) <= report && report <= &(center + error()));
        }
        assert_eq!(*selected, "B");
        assert_eq!(nominal_choice(&reports[0], &reports[1]), B);
        let levels = ring.finish();
        assert_eq!(levels, [read(a), read(b), read(c), read(d)]);
        assert!(check_winner(&levels, hot) > q(0, 1));
    }
    assert!(rows.next().is_none());
}

/// A qualified answer selects a plan. The controller cannot inspect the hidden volume.
struct Recovery {
    lower: Q,
    upper: Q,
    probe: Q,
    repeat: Q,
    split: Q,
    cuts: [Q; 2],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Action {
    CompareC,
    RepeatD,
}
use Action::{CompareC, RepeatD};

impl Recovery {
    fn action(&self, report: &Q) -> Action {
        if report <= &self.split {
            RepeatD
        } else {
            CompareC
        }
    }

    fn choose(&self, action: Action, report: &Q) -> Site {
        match action {
            CompareC if report <= &q(12, 100) => D,
            CompareC => C,
            RepeatD if report <= &self.cuts[0] => A,
            RepeatD if report <= &self.cuts[1] => B,
            RepeatD => C,
        }
    }

    // The effective repeat is a fraction of D's level *before* the probe.
    fn finish(&self, mut ring: Ring, action: Action) -> (Q, [Q; 4]) {
        let before = ring.level(D).clone();
        ring.draw(D, &self.probe);
        let center = match action {
            CompareC => ring.draw(C, &q(45, 1000)),
            RepeatD => {
                let physical = &self.repeat / (q(1, 1) - &self.probe);
                let actual = ring.draw(D, &physical);
                assert_eq!(actual, before * &self.repeat);
                actual
            }
        };
        (center, ring.finish())
    }
}

fn atlantic() -> [Recovery; 2] {
    [
        Recovery {
            lower: q(0, 1),
            upper: q(46, 1000),
            probe: q(1, 20),
            repeat: q(302, 1000),
            split: q(141, 1000),
            cuts: [q(5022, 10000), q(7, 10)],
        },
        Recovery {
            lower: q(44, 1000),
            upper: requested(),
            probe: q(1, 20),
            repeat: q(277, 1000),
            split: q(141, 1000),
            cuts: [q(4564, 10000), q(65, 100)],
        },
    ]
}

// Exact midpoint cuts for the rational strategy in Navier.StoppedTransport.
fn wider() -> [Recovery; 2] {
    [
        Recovery {
            lower: q(0, 1),
            upper: q(59, 1250),
            probe: q(31, 625),
            repeat: q(6023, 20000),
            split: q(1312013, 9375000),
            cuts: [q(150219643, 300000000), q(105047143, 150000000)],
        },
        Recovery {
            lower: q(37, 1000),
            upper: requested(),
            probe: q(2473, 50000),
            repeat: q(5603, 20000),
            split: q(1421655983, 10200000000),
            cuts: [q(176836283, 382500000), q(7962496139, 12240000000)],
        },
    ]
}

#[test]
fn wide_cuts_match_extreme_physical_readings() {
    let at_d = |s: &Q, hot| stopped(hot, s.clone()).level(D).clone();
    for (plan, physical) in wider().into_iter().zip([q(6023, 19008), q(28015, 95054)]) {
        let cut = |dose: &Q, u, v| dose * midpoint(&at_d(&plan.lower, u), &at_d(&plan.upper, v));
        assert_eq!(plan.split, cut(&plan.probe, B, D));
        assert_eq!(
            plan.cuts,
            [cut(&plan.repeat, A, B), cut(&plan.repeat, B, C)]
        );
        assert_eq!(&plan.repeat / (q(1, 1) - &plan.probe), physical);
    }
}

fn sweep(plans: [Recovery; 2], expected_minimum: Q) {
    let [low, high] = &plans;
    // Include off-grid endpoints and the midpoint as well as the 1/51000 sweep.
    let stops = (0..=2500).map(|i| q(i, 51000)).chain([
        low.upper.clone(),
        high.lower.clone(),
        midpoint(&low.upper, &high.lower),
    ]);
    let mut minimum = q(1, 1);
    for removed in stops {
        let mut admitted = 0;
        for plan in &plans {
            if removed < plan.lower || plan.upper < removed {
                continue;
            }
            admitted += 1;
            for hot in SITES {
                let ring = stopped(hot, removed.clone());
                let center = ring.level(D) * &plan.probe;
                // Both decisions are monotone within a report interval. Its endpoints
                // visit every possible action and bracket every final classification.
                for y in [&center - error(), &center + error()] {
                    let action = plan.action(&y);
                    let (last, levels) = plan.finish(ring.clone(), action);
                    for z in [&last - error(), &last + error()] {
                        assert_eq!(plan.choose(action, &z), hot, "stop={removed}, y={y}, z={z}");
                    }
                    minimum = minimum.min(check_winner(&levels, hot));
                }
            }
        }
        let overlap = high.lower <= removed && removed <= low.upper;
        assert_eq!(admitted, if overlap { 2 } else { 1 });
    }
    assert_eq!(minimum, expected_minimum);
}

#[test]
fn both_flags_work_at_every_overlap_tick_and_at_the_exact_endpoints() {
    sweep(atlantic(), q(1177, 2448000));
    sweep(wider(), q(511, 244800000));
}

#[test]
fn equality_at_a_cut_is_safe_but_equality_at_three_is_not() {
    let [low, high] = atlantic();
    let tie = q(243, 5540);
    let repeat = |s| {
        let ring = stopped(A, s);
        assert_eq!(high.action(&(ring.level(D) * &high.probe)), RepeatD);
        high.finish(ring, RepeatD)
    };
    let (center, _) = repeat(tie.clone());
    assert_eq!(&center + error(), high.cuts[0]);
    assert_eq!(high.choose(RepeatD, &(&center + error())), A);
    let (earlier, levels) = repeat(tie - q(1, 1000000));
    assert_eq!(high.choose(RepeatD, &(earlier + error())), B);
    assert!(check_winner(&levels, A) > q(0, 1));

    let ring = stopped(A, q(151, 3206));
    let report = ring.level(D) * &low.probe;
    assert_eq!(low.action(&report), RepeatD);
    let (center, levels) = low.finish(ring, RepeatD);
    assert_eq!(low.choose(RepeatD, &center), A);
    assert_eq!(levels[A as usize], q(3, 1));
    assert!(levels.iter().all(|x| x <= &q(3, 1)));
}

#[test]
fn every_closed_cut_uses_the_lower_branch() {
    let step = q(1, 100000000);
    for policy in atlantic().into_iter().chain(wider()) {
        assert_eq!(policy.action(&policy.split), RepeatD);
        assert_eq!(policy.action(&(&policy.split + &step)), CompareC);
        for (action, cut, below, above) in [
            (CompareC, &q(12, 100), D, C),
            (RepeatD, &policy.cuts[0], A, B),
            (RepeatD, &policy.cuts[1], B, C),
        ] {
            assert_eq!(policy.choose(action, cut), below);
            assert_eq!(policy.choose(action, &(cut + &step)), above);
        }
    }
}

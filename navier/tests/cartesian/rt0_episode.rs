use navier::cartesian::{
    Rt0Amounts, Rt0CloseError, Rt0CloseRefusal, Rt0Closed, Rt0Episode, Rt0EpisodeInput,
    Rt0EpisodeProgress, Rt0EpisodeState, Rt0Event, Rt0Faces, Rt0FineSources, Rt0Forecast, Rt0Guard,
    Rt0GuardEvidence, Rt0GuardRefusal, Rt0Patch, Rt0ReopenRefusal, Rt0RepairBudget,
    Rt0RepairRefusal, Rt0StartError, Rt0StepRefusal, Rt0Threshold, Rt0WeakWitness, Rt0Window,
    Rt0Work, close_rt0_event, forecast_rt0_window, narrow_rt0_guard, reopen_rt0_episode,
    start_rt0_episode, step_rt0_episode,
};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::collections::BTreeMap;

const PARENT_AMOUNT: u32 = 262_144;
const STOCK: u32 = 65_536;
const MISMATCH: u128 = 536_870_912;
const GUARDED_AMOUNT: u32 = 327_680;
const RELEASE_THRESHOLD: Rt0Threshold = Rt0Threshold {
    numerator: 655_360,
    denominator: 2,
};

const fn faces(west: i32, east: i32, south: i32, north: i32) -> Rt0Faces {
    Rt0Faces {
        west,
        east,
        south,
        north,
    }
}

fn input(guard: Rt0Guard) -> Rt0EpisodeInput {
    let parent = faces(16_384, 16_384, 0, 0);
    Rt0EpisodeInput {
        west: parent,
        east: parent,
        west_amount: PARENT_AMOUNT,
        east_amount: 4 * PARENT_AMOUNT,
        stock: STOCK,
        candidate: Rt0Patch {
            coarse: parent,
            lower_left: faces(16_384, 0, 0, 0),
            lower_right: faces(0, 16_384, 0, 0),
            upper_right: parent,
            upper_left: parent,
        },
        fine_sources: Rt0FineSources {
            lower_left: -32_768,
            lower_right: 32_768,
            upper_right: 0,
            upper_left: 0,
        },
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: MISMATCH,
        },
        guard,
        threshold: RELEASE_THRESHOLD,
        work_limit: 5,
    }
}

fn evidence(band: Rt0Guard) -> Rt0GuardEvidence {
    Rt0GuardEvidence {
        band,
        threshold: Rt0Threshold {
            numerator: 983_040,
            denominator: 3,
        },
    }
}

fn amounts(words: Rt0Amounts) -> [u32; 5] {
    [
        words.coarse,
        words.lower_left,
        words.lower_right,
        words.upper_right,
        words.upper_left,
    ]
}

fn total(words: Rt0Amounts, stock: u32) -> u64 {
    amounts(words).into_iter().map(u64::from).sum::<u64>() + u64::from(stock)
}

fn start(input: Rt0EpisodeInput) -> Rt0Episode {
    let Ok(episode) = start_rt0_episode(input) else {
        panic!("expected the conservative remesh and repair to be admitted");
    };
    episode
}

fn step_below_guard(episode: Rt0Episode) -> Rt0Episode {
    let Rt0EpisodeProgress::Advanced(episode) = step_rt0_episode(episode) else {
        panic!("expected a committed step below the guard");
    };
    episode
}

#[test]
fn paired_bands_fire_at_the_same_exact_threshold() {
    let firing_guard = Rt0Guard {
        lower: 327_679,
        upper: 327_680,
    };
    let ambiguous_guard = Rt0Guard {
        upper: 327_681,
        ..firing_guard
    };
    let firing_input = input(firing_guard);
    let candidate = firing_input.candidate;
    let firing = start(firing_input);
    let ambiguous = start(input(ambiguous_guard));

    let inventory = u64::from(5 * PARENT_AMOUNT + STOCK);
    for episode in [&firing, &ambiguous] {
        let state = episode.state();
        assert_eq!(state.cut().tick(), 0);
        assert_eq!(amounts(state.cut().amounts()), [PARENT_AMOUNT; 5]);
        assert_eq!(state.cut().stock(), STOCK);
        assert_eq!(total(state.cut().amounts(), state.cut().stock()), inventory);
        assert_eq!(state.repair().request().candidate, candidate);
        assert_eq!(state.repair().request().target.lower_left.east, 16_384);
        assert_eq!(state.repair().squared_mismatch_numerator(), MISMATCH);
        assert_eq!(state.threshold(), RELEASE_THRESHOLD);
        assert_eq!(state.work().limit(), 5);
        assert_eq!(state.work().remaining(), 4);
        assert_eq!(state.work().spent(), 1);
    }

    let firing = step_below_guard(firing);
    let wide = step_below_guard(ambiguous);
    let before = wide.state().clone();
    assert_eq!(firing.state().cut(), before.cut());
    assert_eq!(firing.state().repair(), before.repair());
    assert_eq!(before.cut().tick(), 1);
    assert_eq!(
        amounts(before.cut().amounts()),
        [
            PARENT_AMOUNT,
            294_912,
            229_376,
            PARENT_AMOUNT,
            PARENT_AMOUNT
        ]
    );
    assert_eq!(before.cut().stock(), STOCK);
    assert_eq!(
        total(before.cut().amounts(), before.cut().stock()),
        inventory
    );
    assert_eq!(before.work().spent(), 2);

    let Rt0EpisodeProgress::Fired(event) = step_rt0_episode(firing) else {
        panic!("expected firing at the inclusive upper endpoint");
    };
    let state = event.state();
    assert_eq!(event.guarded_amount(), 327_680);
    assert_eq!(state.cut().tick(), 2);
    assert_eq!(
        amounts(state.cut().amounts()),
        [
            PARENT_AMOUNT,
            393_216,
            196_608,
            PARENT_AMOUNT,
            PARENT_AMOUNT
        ]
    );
    assert_eq!(state.cut().stock(), 0);
    assert_eq!(total(state.cut().amounts(), state.cut().stock()), inventory);
    assert_eq!(state.repair(), before.repair());
    assert_eq!(state.guard(), firing_guard);
    assert_eq!(state.work().spent(), 3);
    assert_eq!(state.work().remaining(), 2);

    // The wider band encloses the same threshold 655360 / 2, so the exact comparison fires
    // on the same slab with the same amounts. The band does not enter the decision.
    let Rt0EpisodeProgress::Fired(wide_event) = step_rt0_episode(wide) else {
        panic!("expected the wider band to fire at the exact threshold");
    };
    assert_eq!(wide_event.guarded_amount(), 327_680);
    assert_eq!(wide_event.state().cut(), state.cut());
    assert_eq!(wide_event.state().repair(), state.repair());
    assert_eq!(wide_event.state().work(), state.work());
    assert_eq!(wide_event.state().guard(), ambiguous_guard);
}

#[test]
fn narrowing_changes_only_the_band_and_not_the_exact_decision() {
    let guard = Rt0Guard {
        lower: 327_679,
        upper: 327_681,
    };
    let mut live = step_below_guard(start(input(guard)));
    let prefix = live.state().clone();

    let wrong_threshold = Rt0GuardEvidence {
        band: Rt0Guard {
            lower: GUARDED_AMOUNT,
            upper: guard.upper,
        },
        threshold: Rt0Threshold {
            numerator: 655_361,
            denominator: 2,
        },
    };
    assert_eq!(
        narrow_rt0_guard(&mut live, wrong_threshold),
        Err(Rt0GuardRefusal::ThresholdMismatch)
    );
    assert_eq!(live.state(), &prefix);

    let singleton = Rt0Guard {
        lower: GUARDED_AMOUNT,
        upper: GUARDED_AMOUNT,
    };
    assert_eq!(narrow_rt0_guard(&mut live, evidence(singleton)), Ok(()));
    let narrowed = live.state().clone();
    assert_eq!(narrowed.guard(), singleton);
    assert_eq!(narrowed.threshold(), prefix.threshold());
    assert_eq!(narrowed.cut(), prefix.cut());
    assert_eq!(narrowed.repair(), prefix.repair());
    assert_eq!(narrowed.work(), prefix.work());
    assert_eq!(
        narrow_rt0_guard(&mut live, evidence(guard)),
        Err(Rt0GuardRefusal::OutsideCurrentBand)
    );
    assert_eq!(live.state(), &narrowed);

    let Rt0EpisodeProgress::Fired(event) = step_rt0_episode(live) else {
        panic!("expected the narrowed owner to fire on the same slab");
    };
    let state = event.state();
    assert_eq!(event.guarded_amount(), GUARDED_AMOUNT);
    assert_eq!(state.cut().tick(), 2);
    assert_eq!(state.cut().amounts().lower_left, GUARDED_AMOUNT + STOCK);
    assert_eq!(state.cut().stock(), 0);
    assert_eq!(state.guard(), singleton);
    assert_eq!(state.repair(), prefix.repair());
    assert_eq!(state.threshold(), prefix.threshold());
    assert_eq!(state.work().limit(), 5);
    assert_eq!(state.work().remaining(), 2);
    assert_eq!(state.work().spent(), 3);
}

#[test]
fn refused_narrowing_keeps_the_live_owner_unchanged() {
    let guard = Rt0Guard {
        lower: 327_679,
        upper: 327_681,
    };
    let mut live = start(input(guard));
    let before = live.state().clone();
    for (proposed, reason) in [
        (
            Rt0Guard {
                lower: guard.upper,
                upper: guard.lower,
            },
            Rt0GuardRefusal::ReversedBand,
        ),
        (
            Rt0Guard {
                lower: guard.lower - 1,
                upper: guard.upper - 1,
            },
            Rt0GuardRefusal::OutsideCurrentBand,
        ),
        (
            Rt0Guard {
                lower: guard.lower + 1,
                upper: guard.upper + 1,
            },
            Rt0GuardRefusal::OutsideCurrentBand,
        ),
        (guard, Rt0GuardRefusal::UnchangedBand),
    ] {
        assert_eq!(narrow_rt0_guard(&mut live, evidence(proposed)), Err(reason));
        assert_eq!(live.state(), &before);
    }
    let mut malformed = evidence(Rt0Guard {
        upper: GUARDED_AMOUNT,
        ..guard
    });
    malformed.threshold.denominator = 0;
    assert_eq!(
        narrow_rt0_guard(&mut live, malformed),
        Err(Rt0GuardRefusal::InvalidEvidence)
    );
    assert_eq!(live.state(), &before);
}

#[test]
fn narrowing_can_tighten_either_endpoint_independently() {
    let guard = Rt0Guard {
        lower: 327_679,
        upper: 327_681,
    };
    let upper_only = Rt0Guard {
        upper: 327_680,
        ..guard
    };
    let singleton = Rt0Guard {
        lower: 327_680,
        ..upper_only
    };
    let mut live = start(input(guard));
    let before = live.state().clone();
    for narrower in [upper_only, singleton] {
        assert_eq!(narrow_rt0_guard(&mut live, evidence(narrower)), Ok(()));
        let state = live.state();
        assert_eq!(state.guard(), narrower);
        assert_eq!(state.cut(), before.cut());
        assert_eq!(state.repair(), before.repair());
        assert_eq!(state.work(), before.work());
    }
}

#[test]
fn a_fractional_threshold_advances_at_the_lower_word_and_fires_one_tick_later() {
    let mut request = input(Rt0Guard {
        lower: GUARDED_AMOUNT - 1,
        upper: GUARDED_AMOUNT + 1,
    });
    request.threshold.numerator += 1;
    let mut live = step_below_guard(start(request));
    let before = live.state().clone();

    let singleton = Rt0Guard {
        lower: GUARDED_AMOUNT,
        upper: GUARDED_AMOUNT,
    };
    assert_eq!(
        narrow_rt0_guard(&mut live, evidence(singleton)),
        Err(Rt0GuardRefusal::ThresholdMismatch)
    );
    assert_eq!(live.state(), &before);
    let tight = Rt0Guard {
        lower: GUARDED_AMOUNT,
        upper: GUARDED_AMOUNT + 1,
    };
    assert_eq!(
        narrow_rt0_guard(
            &mut live,
            Rt0GuardEvidence {
                band: tight,
                threshold: request.threshold,
            },
        ),
        Ok(())
    );
    for word in [tight.lower, tight.upper] {
        let evidence = Rt0GuardEvidence {
            band: Rt0Guard {
                lower: word,
                upper: word,
            },
            threshold: request.threshold,
        };
        assert_eq!(
            narrow_rt0_guard(&mut live, evidence),
            Err(Rt0GuardRefusal::ThresholdOutsideBand)
        );
    }

    // 327680 * 2 < 655361: the slab ending at the lower word advances.
    let live = step_below_guard(live);
    let state = live.state();
    assert_eq!(state.cut().tick(), 2);
    assert_eq!(state.cut().amounts().lower_left, GUARDED_AMOUNT);
    assert_eq!(state.guard(), tight);
    assert!(state.cut().amounts().lower_left >= state.guard().lower);

    // 360448 * 2 >= 655361: the next slab fires with contact 1 / 65536 into it.
    let event = fire(live);
    let fired = event.state();
    assert_eq!(event.guarded_amount(), 360_448);
    assert_eq!(fired.cut().tick(), 3);
    assert_eq!(
        amounts(fired.cut().amounts()),
        [
            PARENT_AMOUNT,
            425_984,
            163_840,
            PARENT_AMOUNT,
            PARENT_AMOUNT
        ]
    );
    assert_eq!(fired.cut().stock(), 0);
    assert_eq!(fired.work().spent(), 4);
    let closed = close(event);
    assert_eq!(closed.east_amount(), 1_114_112);
    assert_eq!(closed_total(&closed), INITIAL_TOTAL);
}

#[test]
fn startup_pays_to_check_the_initial_threshold() {
    let request = input(Rt0Guard {
        lower: 327_679,
        upper: 327_681,
    });
    for (threshold, expected) in [
        (
            Rt0Threshold {
                numerator: 0,
                denominator: 0,
            },
            Rt0StartError::InvalidThreshold,
        ),
        (
            Rt0Threshold {
                numerator: 655_357,
                denominator: 2,
            },
            Rt0StartError::ThresholdOutsideGuard,
        ),
        (
            Rt0Threshold {
                numerator: 655_363,
                denominator: 2,
            },
            Rt0StartError::ThresholdOutsideGuard,
        ),
    ] {
        let refusal = start_rt0_episode(Rt0EpisodeInput {
            threshold,
            ..request
        })
        .unwrap_err();
        assert_eq!(refusal.reason(), expected);
        assert_eq!(refusal.work().limit(), 5);
        assert_eq!(refusal.work().remaining(), 4);
    }
}

#[test]
fn threshold_checks_widen_products_of_maximum_words() {
    let threshold = Rt0Threshold {
        numerator: u32::MAX,
        denominator: u32::MAX,
    };
    let mut live = start(Rt0EpisodeInput {
        east_amount: 0,
        threshold,
        ..input(Rt0Guard {
            lower: 1,
            upper: u32::MAX,
        })
    });
    let band = Rt0Guard { lower: 1, upper: 1 };
    assert_eq!(
        narrow_rt0_guard(&mut live, Rt0GuardEvidence { band, threshold }),
        Ok(())
    );
    assert_eq!(live.state().guard(), band);
    assert_eq!(live.state().work().spent(), 1);
}

#[test]
fn a_singleton_band_fires_on_contact_and_refuses_initial_contact() {
    let threshold = 327_680;
    let guard = Rt0Guard {
        lower: threshold,
        upper: threshold,
    };
    let episode = start(input(guard));
    assert_eq!(episode.state().guard(), guard);
    assert_eq!(episode.state().work().spent(), 1);

    let episode = step_below_guard(episode);
    assert_eq!(episode.state().cut().tick(), 1);
    assert_eq!(episode.state().cut().amounts().lower_left, 294_912);
    assert_eq!(episode.state().work().spent(), 2);

    let Rt0EpisodeProgress::Fired(event) = step_rt0_episode(episode) else {
        panic!("expected firing on exact contact with the singleton threshold");
    };
    let state = event.state();
    assert_eq!(event.guarded_amount(), threshold);
    assert_eq!(state.cut().tick(), 2);
    assert_eq!(state.cut().amounts().lower_left, threshold + STOCK);
    assert_eq!(state.cut().stock(), 0);
    assert_eq!(state.guard(), guard);
    assert_eq!(state.work().limit(), 5);
    assert_eq!(state.work().remaining(), 2);
    assert_eq!(state.work().spent(), 3);

    let refusal = start_rt0_episode(Rt0EpisodeInput {
        threshold: Rt0Threshold {
            numerator: PARENT_AMOUNT,
            denominator: 1,
        },
        ..input(Rt0Guard {
            lower: PARENT_AMOUNT,
            upper: PARENT_AMOUNT,
        })
    })
    .unwrap_err();
    assert_eq!(refusal.reason(), Rt0StartError::GuardInitiallyOpen);
    assert_eq!(refusal.work().limit(), 5);
    assert_eq!(refusal.work().remaining(), 4);
    assert_eq!(refusal.work().spent(), 1);
}

#[test]
fn a_nonzero_parent_divergence_is_conserved_across_the_split() {
    let request = Rt0EpisodeInput {
        west: faces(4, 12, 2, 2),
        east: faces(12, 4, -2, -2),
        candidate: Rt0Patch {
            coarse: faces(4, 12, 2, 2),
            lower_left: faces(12, 6, -2, -2),
            lower_right: faces(6, 4, -2, -2),
            upper_right: faces(8, 4, -2, -2),
            upper_left: faces(12, 8, -2, -2),
        },
        fine_sources: Rt0FineSources {
            lower_left: -12,
            lower_right: -4,
            upper_right: -8,
            upper_left: -8,
        },
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: 8,
        },
        ..input(Rt0Guard {
            lower: 327_679,
            upper: 327_680,
        })
    };
    let next = step_below_guard(start(request));
    let state = next.state();
    let admitted = state.repair().request();
    assert_eq!(admitted.target.lower_left.east, 8);
    assert_eq!(admitted.target.lower_right.west, 8);
    assert_eq!(admitted.data.coarse_source, 8);
    assert_eq!(state.cut().tick(), 1);
    assert_eq!(
        amounts(state.cut().amounts()),
        [
            PARENT_AMOUNT - 32,
            PARENT_AMOUNT + 12,
            PARENT_AMOUNT + 4,
            PARENT_AMOUNT + 8,
            PARENT_AMOUNT + 8,
        ]
    );
    assert_eq!(
        total(state.cut().amounts(), state.cut().stock()),
        u64::from(5 * PARENT_AMOUNT + STOCK)
    );
}

#[test]
fn stale_repair_is_refused_and_the_admitted_control_stays_below_the_guard() {
    let guard = Rt0Guard {
        lower: 327_679,
        upper: 327_680,
    };
    let mut stale = input(guard);
    stale.fine_sources = Rt0FineSources {
        lower_left: 0,
        lower_right: 0,
        upper_right: 0,
        upper_left: 0,
    };
    let Err(refusal) = start_rt0_episode(stale) else {
        panic!("expected refusal of a stale candidate for the new source data");
    };
    assert_eq!(
        refusal.reason(),
        Rt0StartError::Repair(Rt0RepairRefusal::InadmissibleCandidate)
    );
    assert_eq!(refusal.work().spent(), 1);
    assert_eq!(refusal.work().remaining(), 4);

    let mut control = stale;
    control.candidate.lower_left = control.east;
    control.candidate.lower_right = control.east;
    let control = step_below_guard(step_below_guard(start(control)));
    let state = control.state();
    assert_eq!(state.cut().tick(), 2);
    assert_eq!(state.cut().stock(), STOCK);
    assert_eq!(amounts(state.cut().amounts()), [PARENT_AMOUNT; 5]);
    assert_eq!(state.repair().squared_mismatch_numerator(), 0);
    assert_eq!(state.work().spent(), 3);
}

#[test]
fn unsupported_parents_and_repairs_retain_the_paid_startup_check() {
    let guard = Rt0Guard {
        lower: 327_679,
        upper: 327_680,
    };
    let mut nonintegral_midpoint = input(guard);
    nonintegral_midpoint.west.east += 1;
    nonintegral_midpoint.east.west += 1;

    let mut open_seam = input(guard);
    open_seam.east.east += 1;

    // Periodic parents with integral midpoints whose west net flux is 2^31.
    let mut coarse_source_range = input(guard);
    coarse_source_range.west = faces(-1, i32::MAX, 0, 0);
    coarse_source_range.east = faces(i32::MAX, -1, 0, 0);

    let mut nonconservative = input(guard);
    nonconservative.fine_sources.lower_left += 2;

    let mut over_budget = input(guard);
    over_budget.budget = Rt0RepairBudget::Absolute {
        max_squared_numerator: MISMATCH - 1,
    };

    for (unsupported, reason) in [
        (nonintegral_midpoint, Rt0StartError::NonintegralMidpoint),
        (open_seam, Rt0StartError::NonperiodicParents),
        (coarse_source_range, Rt0StartError::CoarseSourceRange),
        (nonconservative, Rt0StartError::NonconservativeSources),
        (
            over_budget,
            Rt0StartError::Repair(Rt0RepairRefusal::OverAbsoluteBudget),
        ),
    ] {
        let Err(refusal) = start_rt0_episode(unsupported) else {
            panic!("expected refusal before any unsupported remesh was installed");
        };
        assert_eq!(refusal.reason(), reason);
        assert_eq!(refusal.work().limit(), 5);
        assert_eq!(refusal.work().remaining(), 4);
        assert_eq!(refusal.work().spent(), 1);
    }

    nonintegral_midpoint.work_limit = 0;
    let refusal = start_rt0_episode(nonintegral_midpoint).unwrap_err();
    assert_eq!(refusal.reason(), Rt0StartError::WorkExhausted);
    assert_eq!(refusal.work().spent(), 0);
}

#[test]
fn transport_accepts_the_maximum_amount_and_refuses_the_next_overflow() {
    let west = faces(3, 1, 0, 0);
    let request = Rt0EpisodeInput {
        west,
        east: faces(1, 3, 0, 0),
        west_amount: u32::MAX - 8,
        east_amount: 16,
        candidate: Rt0Patch {
            coarse: west,
            lower_left: faces(1, 2, 0, 0),
            lower_right: faces(2, 3, 0, 0),
            upper_right: faces(2, 3, 0, 0),
            upper_left: faces(1, 2, 0, 0),
        },
        fine_sources: Rt0FineSources {
            lower_left: 2,
            lower_right: 2,
            upper_right: 2,
            upper_left: 2,
        },
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: 0,
        },
        threshold: Rt0Threshold {
            numerator: 6,
            denominator: 1,
        },
        ..input(Rt0Guard { lower: 5, upper: 6 })
    };
    let next = step_below_guard(start(request));
    let before = next.state().clone();
    assert_eq!(before.cut().tick(), 1);
    assert_eq!(amounts(before.cut().amounts()), [u32::MAX, 2, 2, 2, 2]);
    assert_eq!(before.cut().stock(), STOCK);
    assert_eq!(
        total(before.cut().amounts(), before.cut().stock()),
        u64::from(request.west_amount) + u64::from(request.east_amount) + u64::from(STOCK)
    );
    assert_eq!(before.work().spent(), 2);

    let Rt0EpisodeProgress::Refused { restart, reason } = step_rt0_episode(next) else {
        panic!("expected the next coarse inflow to exceed u32::MAX");
    };
    assert_eq!(reason, Rt0StepRefusal::AmountRange);
    let state = restart.state();
    assert_eq!(state.cut(), before.cut());
    assert_eq!(state.repair(), before.repair());
    assert_eq!(state.guard(), before.guard());
    assert_eq!(state.work().limit(), before.work().limit());
    assert_eq!(state.work().remaining(), 2);
    assert_eq!(state.work().spent(), 3);
}

#[test]
fn range_refusals_return_the_prior_cut_and_charge_the_attempt() {
    let guard = Rt0Guard {
        lower: 327_679,
        upper: GUARDED_AMOUNT,
    };
    let max_deposit = Rt0EpisodeInput {
        stock: u32::MAX - GUARDED_AMOUNT,
        ..input(guard)
    };
    let at_fire = step_below_guard(start(max_deposit));
    let Rt0EpisodeProgress::Fired(event) = step_rt0_episode(at_fire) else {
        panic!("expected the stock deposit to reach u32::MAX exactly");
    };
    assert_eq!(event.guarded_amount(), GUARDED_AMOUNT);
    assert_eq!(event.state().cut().amounts().lower_left, u32::MAX);
    assert_eq!(event.state().cut().stock(), 0);
    assert_eq!(event.state().work().spent(), 3);

    let mut underflow = input(guard);
    underflow.east_amount = 0;
    let overflow = Rt0EpisodeInput {
        stock: max_deposit.stock + 1,
        ..max_deposit
    };
    let underflow = start(underflow);
    let overflow = step_below_guard(start(overflow));
    for (episode, expected) in [
        (underflow, Rt0StepRefusal::AmountRange),
        (overflow, Rt0StepRefusal::DepositRange),
    ] {
        let before = episode.state().clone();
        let Rt0EpisodeProgress::Refused { restart, reason } = step_rt0_episode(episode) else {
            panic!("expected a paid range refusal");
        };
        assert_eq!(reason, expected);
        let state = restart.state();
        assert_eq!(state.cut(), before.cut());
        assert_eq!(state.repair(), before.repair());
        assert_eq!(state.guard(), before.guard());
        assert_eq!(state.work().limit(), before.work().limit());
        assert_eq!(state.work().remaining() + 1, before.work().remaining());
        assert_eq!(state.work().spent(), before.work().spent() + 1);
    }
}

const PARENT: Rt0Faces = faces(16_384, 16_384, 0, 0);

/// The fields of `input` that a later window proposes.
fn window_of(input: Rt0EpisodeInput) -> Rt0Window {
    Rt0Window {
        stock: input.stock,
        candidate: input.candidate,
        fine_sources: input.fine_sources,
        budget: input.budget,
        guard: input.guard,
        threshold: input.threshold,
    }
}

/// The start input with its window fields taken from `window`.
fn with_window(input: Rt0EpisodeInput, window: Rt0Window) -> Rt0EpisodeInput {
    Rt0EpisodeInput {
        stock: window.stock,
        candidate: window.candidate,
        fine_sources: window.fine_sources,
        budget: window.budget,
        guard: window.guard,
        threshold: window.threshold,
        ..input
    }
}

fn window(guard: Rt0Guard) -> Rt0Window {
    window_of(input(guard))
}

const FIRING_GUARD: Rt0Guard = Rt0Guard {
    lower: 327_679,
    upper: GUARDED_AMOUNT,
};
const INITIAL_TOTAL: u64 = 5 * PARENT_AMOUNT as u64 + STOCK as u64;
const SECOND_STOCK: u32 = 131_072;

/// A second window with the same certified flux, a fresh stock and an integer threshold.
fn second_window(threshold: u32) -> Rt0Window {
    Rt0Window {
        stock: SECOND_STOCK,
        guard: Rt0Guard {
            lower: threshold - 1,
            upper: threshold,
        },
        threshold: Rt0Threshold {
            numerator: threshold,
            denominator: 1,
        },
        ..window(FIRING_GUARD)
    }
}

fn fire(episode: Rt0Episode) -> Rt0Event {
    let Rt0EpisodeProgress::Fired(event) = step_rt0_episode(episode) else {
        panic!("expected the slab to fire");
    };
    event
}

fn close(event: Rt0Event) -> Rt0Closed {
    let Ok(closed) = close_rt0_event(event) else {
        panic!("expected the fired cut to coarsen");
    };
    closed
}

fn reopen(closed: Rt0Closed, window: Rt0Window) -> Rt0Episode {
    let Ok(episode) = reopen_rt0_episode(closed, window) else {
        panic!("expected the closed cut to refine under the new window");
    };
    episode
}

/// Every observable of a closed cut.
type ClosedWords = (Rt0Faces, Rt0Faces, u32, u32, u32, Rt0Work);

fn closed_words(closed: &Rt0Closed) -> ClosedWords {
    (
        closed.west(),
        closed.east(),
        closed.west_amount(),
        closed.east_amount(),
        closed.tick(),
        closed.work(),
    )
}

/// The returned cut equals the prior one except for `debit` more spent credits.
fn assert_returned(closed: &Rt0Closed, before: ClosedWords, debit: u16) {
    let (west, east, west_amount, east_amount, tick, work) = before;
    assert_eq!(closed.west(), west);
    assert_eq!(closed.east(), east);
    assert_eq!(closed.west_amount(), west_amount);
    assert_eq!(closed.east_amount(), east_amount);
    assert_eq!(closed.tick(), tick);
    assert_eq!(closed.work().limit(), work.limit());
    assert_eq!(closed.work().spent(), work.spent() + debit);
}

fn closed_total(closed: &Rt0Closed) -> u64 {
    u64::from(closed.west_amount()) + u64::from(closed.east_amount())
}

/// The returned state equals the prior one except for exactly one more debit.
fn assert_debited(after: &Rt0EpisodeState, before: &Rt0EpisodeState) {
    assert_eq!(after.cut(), before.cut());
    assert_eq!(after.repair(), before.repair());
    assert_eq!(after.guard(), before.guard());
    assert_eq!(after.threshold(), before.threshold());
    assert_eq!(after.work().limit(), before.work().limit());
    assert_eq!(after.work().spent(), before.work().spent() + 1);
}

fn eight_credit_cycle() -> Rt0Closed {
    let mut first = input(FIRING_GUARD);
    first.work_limit = 8;
    let event = fire(step_below_guard(start(first)));
    assert_eq!(event.state().cut().tick(), 2);
    assert_eq!(event.state().cut().amounts().lower_left, 393_216);
    assert_eq!(event.state().work().spent(), 3);
    close(event)
}

#[test]
fn two_windows_close_and_reopen_under_one_ledger_and_clock() {
    let first = eight_credit_cycle();
    assert_eq!(first.west(), PARENT);
    assert_eq!(first.east(), PARENT);
    assert_eq!(first.west_amount(), PARENT_AMOUNT);
    assert_eq!(first.east_amount(), 1_114_112);
    assert_eq!(first.tick(), 2);
    assert_eq!(first.work().limit(), 8);
    assert_eq!(first.work().spent(), 4);
    assert_eq!(closed_total(&first), INITIAL_TOTAL);

    let live = reopen(first, second_window(344_064));
    let state = live.state().clone();
    assert_eq!(state.cut().tick(), 2);
    assert_eq!(
        amounts(state.cut().amounts()),
        [PARENT_AMOUNT, 278_528, 278_528, 278_528, 278_528]
    );
    assert_eq!(state.cut().stock(), SECOND_STOCK);
    assert_eq!(state.repair().squared_mismatch_numerator(), MISMATCH);
    assert_eq!(state.repair().request().target.lower_left.east, 16_384);
    assert_eq!(state.work().spent(), 5);
    assert_eq!(
        total(state.cut().amounts(), state.cut().stock()),
        INITIAL_TOTAL + u64::from(SECOND_STOCK)
    );

    let live = step_below_guard(live);
    assert_eq!(live.state().cut().tick(), 3);
    assert_eq!(live.state().cut().amounts().lower_left, 311_296);
    assert_eq!(live.state().cut().amounts().lower_right, 245_760);
    assert_eq!(live.state().work().spent(), 6);

    let event = fire(live);
    let fired = event.state().clone();
    assert_eq!(event.guarded_amount(), 344_064);
    assert_eq!(fired.cut().tick(), 4);
    assert_eq!(
        amounts(fired.cut().amounts()),
        [PARENT_AMOUNT, 475_136, 212_992, 278_528, 278_528]
    );
    assert_eq!(fired.cut().stock(), 0);
    assert_eq!(fired.repair(), state.repair());
    assert_eq!(fired.work().spent(), 7);

    let second = close(event);
    assert_eq!(second.west(), PARENT);
    assert_eq!(second.east(), PARENT);
    assert_eq!(second.west_amount(), PARENT_AMOUNT);
    assert_eq!(second.east_amount(), 1_245_184);
    assert_eq!(second.tick(), 4);
    assert_eq!(second.work().spent(), 8);
    assert_eq!(second.work().remaining(), 0);
    assert_eq!(
        closed_total(&second),
        INITIAL_TOTAL + u64::from(SECOND_STOCK)
    );

    let words = closed_words(&second);
    let Err(Rt0ReopenRefusal { closed, reason }) =
        reopen_rt0_episode(second, second_window(376_832))
    else {
        panic!("expected an exhausted ledger to refuse the reopen");
    };
    assert_eq!(reason, Rt0StartError::WorkExhausted);
    assert_eq!(closed_words(&closed), words);
}

#[test]
fn closing_without_credit_returns_the_event_unchanged() {
    let live = step_below_guard(step_below_guard(reopen(
        eight_credit_cycle(),
        second_window(376_832),
    )));
    let event = fire(live);
    let fired = event.state().clone();
    assert_eq!(fired.cut().tick(), 5);
    assert_eq!(fired.cut().amounts().lower_left, 376_832 + SECOND_STOCK);
    assert_eq!(fired.work().remaining(), 0);

    let Err(Rt0CloseRefusal { event, reason }) = close_rt0_event(event) else {
        panic!("expected a close without credit to be refused");
    };
    assert_eq!(reason, Rt0CloseError::WorkExhausted);
    assert_eq!(event.state(), &fired);
    assert_eq!(event.guarded_amount(), 376_832);
}

#[test]
fn a_child_sum_of_exactly_u32_max_closes() {
    // The four east children hold 4 * PARENT_AMOUNT plus the stock at fire.
    let mut request = input(FIRING_GUARD);
    request.stock = u32::MAX - 4 * PARENT_AMOUNT;
    let event = fire(step_below_guard(start(request)));
    let fired = event.state().clone();
    assert_eq!(
        fired.cut().amounts().lower_left,
        GUARDED_AMOUNT + request.stock
    );

    let closed = close(event);
    assert_eq!(closed.east_amount(), u32::MAX);
    assert_eq!(closed.west_amount(), PARENT_AMOUNT);
    assert_eq!(
        closed_total(&closed),
        total(fired.cut().amounts(), fired.cut().stock())
    );
    assert_eq!(closed.tick(), fired.cut().tick());
    assert_eq!(closed.work().spent(), fired.work().spent() + 1);
}

#[test]
fn a_child_sum_beyond_u32_is_a_paid_close_refusal() {
    let mut request = input(FIRING_GUARD);
    request.stock = u32::MAX - GUARDED_AMOUNT;
    let event = fire(step_below_guard(start(request)));
    assert_eq!(event.state().cut().amounts().lower_left, u32::MAX);
    let fired = event.state().clone();

    let Err(Rt0CloseRefusal { event, reason }) = close_rt0_event(event) else {
        panic!("expected the east children to exceed one amount word");
    };
    assert_eq!(reason, Rt0CloseError::AmountRange);
    assert_debited(event.state(), &fired);
    assert_eq!(event.guarded_amount(), GUARDED_AMOUNT);

    let retried = event.state().clone();
    let Err(Rt0CloseRefusal { event, reason }) = close_rt0_event(event) else {
        panic!("expected the retry to be refused again");
    };
    assert_eq!(reason, Rt0CloseError::AmountRange);
    assert_debited(event.state(), &retried);
    assert_eq!(event.state().work().remaining(), 0);

    let exhausted = event.state().clone();
    let Err(Rt0CloseRefusal { event, reason }) = close_rt0_event(event) else {
        panic!("expected refusal without credit");
    };
    assert_eq!(reason, Rt0CloseError::WorkExhausted);
    assert_eq!(event.state(), &exhausted);
}

#[test]
fn refused_reopens_are_paid_and_return_the_closed_cut() {
    let closed = eight_credit_cycle();
    let before = closed_words(&closed);
    let open_guard = Rt0Window {
        guard: Rt0Guard {
            lower: 278_528,
            upper: 344_064,
        },
        ..second_window(344_064)
    };
    let Err(Rt0ReopenRefusal { closed, reason }) = reopen_rt0_episode(closed, open_guard) else {
        panic!("expected a guard open at the new quarter to be refused");
    };
    assert_eq!(reason, Rt0StartError::GuardInitiallyOpen);
    assert_returned(&closed, before, 1);

    let live = reopen(closed, second_window(344_064));
    assert_eq!(live.state().cut().tick(), 2);
    assert_eq!(live.state().work().spent(), 6);
}

#[test]
fn stock_65537_reopens_with_the_extra_word_on_the_lower_right() {
    let mut uneven = input(FIRING_GUARD);
    uneven.stock = STOCK + 1;
    uneven.work_limit = 8;
    let event = fire(step_below_guard(start(uneven)));
    assert_eq!(event.state().cut().amounts().lower_left, 393_217);
    let closed = close(event);
    assert_eq!(closed.east_amount(), 1_114_113);
    assert_eq!(closed_total(&closed), INITIAL_TOTAL + 1);

    let live = reopen(closed, second_window(344_064));
    let state = live.state();
    assert_eq!(
        amounts(state.cut().amounts()),
        [PARENT_AMOUNT, 278_528, 278_529, 278_528, 278_528]
    );
    assert_eq!(state.cut().tick(), 2);
    assert_eq!(state.work().spent(), 5);

    let event = fire(step_below_guard(live));
    assert_eq!(event.guarded_amount(), 344_064);
    assert_eq!(event.state().cut().tick(), 4);
    assert_eq!(
        amounts(event.state().cut().amounts()),
        [PARENT_AMOUNT, 475_136, 212_993, 278_528, 278_528]
    );
    let closed = close(event);
    assert_eq!(closed.east_amount(), 1_245_185);
    assert_eq!(closed_total(&closed), 1_507_329);
    assert_eq!(closed.work().spent(), 8);
}

#[test]
fn a_reopen_admits_a_fractional_threshold_inside_the_new_band() {
    let fractional = Rt0Threshold {
        numerator: 688_127,
        denominator: 2,
    };
    let proposal = Rt0Window {
        threshold: fractional,
        ..second_window(344_064)
    };
    let live = reopen(eight_credit_cycle(), proposal);
    assert_eq!(live.state().threshold(), fractional);
    assert_eq!(live.state().guard(), proposal.guard);
    assert_eq!(live.state().cut().tick(), 2);
    assert_eq!(live.state().work().spent(), 5);

    let event = fire(step_below_guard(live));
    assert_eq!(event.guarded_amount(), 344_064);
    assert_eq!(event.state().threshold(), fractional);
    assert_eq!(event.state().cut().tick(), 4);
    assert_eq!(
        event.state().cut().amounts().lower_left,
        344_064 + SECOND_STOCK
    );
    assert_eq!(event.state().work().spent(), 7);
}

/// The y-constant witness with x-indexed nodal words for the fixture's mismatch.
const STEP_NODES: [[i32; 5]; 7] = [
    [0; 5], [0; 5], [0; 5], [512; 5], [2048; 5], [3584; 5], [4096; 5],
];

const fn witnessed(factor: u16) -> Rt0RepairBudget {
    Rt0RepairBudget::Witnessed {
        factor,
        witness: Rt0WeakWitness { nodes: STEP_NODES },
    }
}

#[test]
fn witnessed_windows_are_retained_at_start_and_reopen_and_refused_below_the_boundary() {
    // The step witness scores half the mismatch, 15 * 2^28 against 2^29, so 363 is the least
    // factor that passes.
    let mut first = input(FIRING_GUARD);
    first.budget = witnessed(363);
    let live = start(first);
    assert_eq!(live.state().repair().request().budget, witnessed(363));
    assert_eq!(live.state().repair().squared_mismatch_numerator(), MISMATCH);
    assert_eq!(live.state().work().spent(), 1);

    first.budget = witnessed(362);
    let refusal = start_rt0_episode(first).unwrap_err();
    assert_eq!(
        refusal.reason(),
        Rt0StartError::Repair(Rt0RepairRefusal::InsufficientRelativeEvidence)
    );
    assert_eq!(refusal.work().spent(), 1);

    let closed = eight_credit_cycle();
    let before = closed_words(&closed);
    let under = Rt0Window {
        budget: witnessed(362),
        ..second_window(344_064)
    };
    let Err(Rt0ReopenRefusal { closed, reason }) = reopen_rt0_episode(closed, under) else {
        panic!("expected the witness below its boundary to be refused");
    };
    assert_eq!(
        reason,
        Rt0StartError::Repair(Rt0RepairRefusal::InsufficientRelativeEvidence)
    );
    assert_returned(&closed, before, 1);

    let live = reopen(
        closed,
        Rt0Window {
            budget: witnessed(363),
            ..second_window(344_064)
        },
    );
    assert_eq!(live.state().repair().request().budget, witnessed(363));
    assert_eq!(live.state().repair().squared_mismatch_numerator(), MISMATCH);
    assert_eq!(live.state().cut().tick(), 2);
    assert_eq!(live.state().work().spent(), 6);
}

#[test]
fn a_reopen_over_the_absolute_budget_is_a_paid_refusal() {
    let closed = eight_credit_cycle();
    let before = closed_words(&closed);
    let proposal = Rt0Window {
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: MISMATCH - 1,
        },
        ..second_window(344_064)
    };
    let Err(Rt0ReopenRefusal { closed, reason }) = reopen_rt0_episode(closed, proposal) else {
        panic!("expected the candidate over its budget to be refused");
    };
    assert_eq!(
        reason,
        Rt0StartError::Repair(Rt0RepairRefusal::OverAbsoluteBudget)
    );
    assert_returned(&closed, before, 1);
}

/// Periodic parents whose free faces all differ between west and east.
/// Periodicity forces `west.west == east.east` and `west.east == east.west`.
const DISTINCT_WEST: Rt0Faces = faces(4, 12, 2, 2);
const DISTINCT_EAST: Rt0Faces = faces(12, 4, -2, -2);

/// An admitted refinement, its exact squared mismatch, and its lower-left gain per tick.
#[derive(Clone, Copy, Debug)]
struct Flux {
    candidate: Rt0Patch,
    fine_sources: Rt0FineSources,
    squared_mismatch: u128,
    lower_left_gain: u32,
}

/// Two admitted refinements of the distinct parents with different interior faces.
fn distinct_flux(second: bool) -> Flux {
    if second {
        Flux {
            candidate: Rt0Patch {
                coarse: DISTINCT_WEST,
                lower_left: faces(12, 10, -2, -4),
                lower_right: faces(10, 4, -2, -2),
                upper_right: faces(8, 4, -2, -2),
                upper_left: faces(12, 8, -4, -2),
            },
            fine_sources: Rt0FineSources {
                lower_left: -8,
                lower_right: -12,
                upper_right: -8,
                upper_left: -4,
            },
            squared_mismatch: 16,
            lower_left_gain: 8,
        }
    } else {
        Flux {
            candidate: Rt0Patch {
                coarse: DISTINCT_WEST,
                lower_left: faces(12, 6, -2, -2),
                lower_right: faces(6, 4, -2, -2),
                upper_right: faces(8, 4, -2, -2),
                upper_left: faces(12, 8, -2, -2),
            },
            fine_sources: Rt0FineSources {
                lower_left: -12,
                lower_right: -4,
                upper_right: -8,
                upper_left: -8,
            },
            squared_mismatch: 8,
            lower_left_gain: 12,
        }
    }
}

/// A window on the distinct parents whose band fires on first contact with `threshold`.
fn distinct_window(flux: Flux, stock: u32, threshold: u32) -> Rt0Window {
    Rt0Window {
        stock,
        candidate: flux.candidate,
        fine_sources: flux.fine_sources,
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: flux.squared_mismatch,
        },
        guard: Rt0Guard {
            lower: threshold - flux.lower_left_gain + 1,
            upper: threshold,
        },
        threshold: Rt0Threshold {
            numerator: threshold,
            denominator: 1,
        },
    }
}

fn assert_faces(actual: Rt0Faces, expected: Rt0Faces) {
    assert_eq!(actual.west, expected.west);
    assert_eq!(actual.east, expected.east);
    assert_eq!(actual.south, expected.south);
    assert_eq!(actual.north, expected.north);
}

#[test]
fn distinct_parents_close_to_themselves_and_reopen_under_a_new_flux() {
    let first = distinct_flux(false);
    let second = distinct_flux(true);
    let mut request = with_window(input(FIRING_GUARD), distinct_window(first, 400, 262_168));
    request.west = DISTINCT_WEST;
    request.east = DISTINCT_EAST;
    request.work_limit = 8;
    let event = fire(step_below_guard(start(request)));
    let target = event.state().repair().request().target;
    assert_eq!(event.state().cut().tick(), 2);
    assert_eq!(
        amounts(event.state().cut().amounts()),
        [262_080, 262_568, 262_152, 262_160, 262_160]
    );

    let closed = close(event);
    assert_faces(closed.west(), DISTINCT_WEST);
    assert_faces(closed.east(), DISTINCT_EAST);
    assert_eq!(closed.west_amount(), 262_080);
    assert_eq!(closed.east_amount(), 1_049_040);
    assert_eq!(closed.tick(), 2);
    assert_eq!(closed.work().spent(), 4);

    let live = reopen(closed, distinct_window(second, 800, 262_276));
    let state = live.state();
    let admitted = state.repair().request();
    assert_eq!(admitted.candidate, second.candidate);
    assert_eq!(admitted.target, target);
    assert_eq!(
        admitted.data.lower_left_source,
        second.fine_sources.lower_left
    );
    assert_eq!(
        admitted.data.upper_left_source,
        second.fine_sources.upper_left
    );
    assert_eq!(state.repair().squared_mismatch_numerator(), 16);
    assert_eq!(
        amounts(state.cut().amounts()),
        [262_080, 262_260, 262_260, 262_260, 262_260]
    );
    assert_eq!(state.cut().tick(), 2);
    assert_eq!(state.work().spent(), 5);

    // The second flux moves the children by 8, 12, 8 and 4 words per tick.
    let live = step_below_guard(live);
    assert_eq!(live.state().cut().tick(), 3);
    assert_eq!(
        amounts(live.state().cut().amounts()),
        [262_048, 262_268, 262_272, 262_268, 262_264]
    );

    let event = fire(live);
    assert_eq!(event.guarded_amount(), 262_276);
    assert_eq!(event.state().cut().tick(), 4);
    assert_eq!(
        amounts(event.state().cut().amounts()),
        [262_016, 263_076, 262_284, 262_276, 262_268]
    );

    let closed = close(event);
    assert_faces(closed.west(), DISTINCT_WEST);
    assert_faces(closed.east(), DISTINCT_EAST);
    assert_eq!(closed.east_amount(), 1_049_904);
    assert_eq!(
        closed_total(&closed),
        u64::from(5 * PARENT_AMOUNT) + 400 + 800
    );
    assert_eq!(closed.tick(), 4);
    assert_eq!(closed.work().spent(), 8);
}

/// The certified flux of the symmetric parents used by the paired replay.
fn symmetric_flux() -> Flux {
    let request = input(FIRING_GUARD);
    Flux {
        candidate: request.candidate,
        fine_sources: request.fine_sources,
        squared_mismatch: MISMATCH,
        lower_left_gain: 32_768,
    }
}

/// A deliberate defect in an otherwise admissible window, or a witnessed budget at the
/// step witness's boundary factor or one below it.
#[derive(Clone, Copy, Debug)]
enum Fault {
    None,
    ReversedGuard,
    EmptyStock,
    ZeroDenominator,
    ThresholdAbove,
    Nonconservative,
    Inadmissible,
    OverBudget,
    Witnessed,
    UnderWitnessed,
}

/// One proposed window placed relative to the quarter of the cut it refines.
/// Most stocks keep the next east amount divisible by four.
#[derive(Clone, Copy, Debug)]
struct WindowPlan {
    stock: u32,
    lower_offset: i32,
    width: u32,
    denominator: u32,
    numerator_offset: u32,
    second_flux: bool,
    fault: Fault,
}

fn fault() -> impl Strategy<Value = Fault> {
    prop_oneof![
        12 => Just(Fault::None),
        1 => Just(Fault::ReversedGuard),
        1 => Just(Fault::EmptyStock),
        1 => Just(Fault::ZeroDenominator),
        1 => Just(Fault::ThresholdAbove),
        1 => Just(Fault::Nonconservative),
        1 => Just(Fault::Inadmissible),
        1 => Just(Fault::OverBudget),
        1 => Just(Fault::Witnessed),
        1 => Just(Fault::UnderWitnessed),
    ]
}

fn window_plan() -> impl Strategy<Value = WindowPlan> {
    (
        1u32..=50_000,
        prop_oneof![3 => Just(0u32), 1 => 1u32..=3],
        -40_000i32..=200_000,
        0u32..=40_000,
        1u32..=4,
        any::<u32>(),
        any::<bool>(),
        fault(),
    )
        .prop_map(
            |(
                quarter,
                remainder,
                lower_offset,
                width,
                denominator,
                numerator_offset,
                second_flux,
                fault,
            )| {
                WindowPlan {
                    stock: 4 * quarter + remainder,
                    lower_offset,
                    width,
                    denominator,
                    numerator_offset,
                    second_flux,
                    fault,
                }
            },
        )
}

fn cycle_case() -> impl Strategy<Value = (u16, bool, Vec<WindowPlan>)> {
    (
        0u16..=40,
        any::<bool>(),
        prop::collection::vec(window_plan(), 1..8),
    )
}

/// The window a plan proposes on a cut with the given quarter, and the exact squared
/// mismatch of its candidate. Offsets are drawn for a lower-left gain of 32768 words
/// per tick and scaled to the flux. On distinct parents the plan picks one of two fluxes.
fn planned_window(plan: WindowPlan, quarter: u32, distinct: bool) -> (Rt0Window, u128) {
    let flux = if distinct {
        distinct_flux(plan.second_flux)
    } else {
        symmetric_flux()
    };
    let gain = i64::from(flux.lower_left_gain);
    let scale = |words: i64| words * gain / 32_768;
    let lower =
        u32::try_from((i64::from(quarter) + scale(i64::from(plan.lower_offset))).max(0)).unwrap();
    let width = u32::try_from(scale(i64::from(plan.width))).unwrap();
    let span = u64::from(width) * u64::from(plan.denominator);
    let numerator = u64::from(lower) * u64::from(plan.denominator)
        + u64::from(plan.numerator_offset) % (span + 1);
    let mut window = Rt0Window {
        stock: plan.stock,
        candidate: flux.candidate,
        fine_sources: flux.fine_sources,
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: flux.squared_mismatch,
        },
        guard: Rt0Guard {
            lower,
            upper: lower + width,
        },
        threshold: Rt0Threshold {
            numerator: u32::try_from(numerator).unwrap(),
            denominator: plan.denominator,
        },
    };
    match plan.fault {
        Fault::None => {}
        Fault::ReversedGuard => {
            window.guard = Rt0Guard {
                lower: window.guard.upper + 1,
                upper: window.guard.lower,
            };
        }
        Fault::EmptyStock => window.stock = 0,
        Fault::ZeroDenominator => window.threshold.denominator = 0,
        Fault::ThresholdAbove => {
            let above = u64::from(window.guard.upper) * u64::from(window.threshold.denominator) + 1;
            window.threshold.numerator = u32::try_from(above).unwrap();
        }
        Fault::Nonconservative => window.fine_sources.lower_left += 2,
        Fault::Inadmissible => {
            window.fine_sources.lower_left += 2;
            window.fine_sources.lower_right -= 2;
        }
        Fault::OverBudget => {
            window.budget = Rt0RepairBudget::Absolute {
                max_squared_numerator: flux.squared_mismatch - 1,
            };
        }
        Fault::Witnessed => window.budget = witnessed(363),
        Fault::UnderWitnessed => window.budget = witnessed(362),
    }
    (window, flux.squared_mismatch)
}

fn net(faces: Rt0Faces) -> i64 {
    i64::from(faces.east) - i64::from(faces.west) + i64::from(faces.north) - i64::from(faces.south)
}

/// The divergence, exterior trace, and interface equations of RT₀ admission.
fn admits(west: Rt0Faces, east: Rt0Faces, window: Rt0Window) -> bool {
    let c = window.candidate;
    let s = window.fine_sources;
    net(c.coarse) == net(west)
        && 2 * net(c.lower_left) == i64::from(s.lower_left)
        && 2 * net(c.lower_right) == i64::from(s.lower_right)
        && 2 * net(c.upper_right) == i64::from(s.upper_right)
        && 2 * net(c.upper_left) == i64::from(s.upper_left)
        && c.coarse.west == west.west
        && c.coarse.south == west.south
        && c.coarse.north == west.north
        && c.lower_right.east == east.east
        && c.upper_right.east == east.east
        && c.lower_left.south == east.south
        && c.lower_right.south == east.south
        && c.upper_left.north == east.north
        && c.upper_right.north == east.north
        && c.coarse.east == c.lower_left.west
        && c.coarse.east == c.upper_left.west
        && c.lower_left.east == c.lower_right.west
        && c.upper_left.east == c.upper_right.west
        && c.lower_left.north == c.upper_left.south
        && c.lower_right.north == c.upper_right.south
}

/// The RT₀ restriction of the parents: the west parent on the coarse cell and the east
/// parent's affine field on its four children.
fn prolonged(west: Rt0Faces, east: Rt0Faces) -> Rt0Patch {
    let x = (east.west + east.east) / 2;
    let y = (east.south + east.north) / 2;
    Rt0Patch {
        coarse: west,
        lower_left: faces(east.west, x, east.south, y),
        lower_right: faces(x, east.east, east.south, y),
        upper_right: faces(x, east.east, y, east.north),
        upper_left: faces(east.west, x, y, east.north),
    }
}

/// The outcome of opening `window` on these parents, by the first failing check in the
/// order proved by `open_refusal_iff`. `mismatch` is the candidate's squared mismatch.
fn expected_open(
    west: Rt0Faces,
    east: Rt0Faces,
    east_amount: u32,
    window: Rt0Window,
    remaining: u16,
    mismatch: u128,
) -> Result<(), Rt0StartError> {
    let guard = window.guard;
    let threshold = window.threshold;
    let numerator = u64::from(threshold.numerator);
    let denominator = u64::from(threshold.denominator);
    let fine = window.fine_sources;
    let fine_total = i64::from(fine.lower_left)
        + i64::from(fine.lower_right)
        + i64::from(fine.upper_right)
        + i64::from(fine.upper_left);
    if remaining == 0 {
        Err(Rt0StartError::WorkExhausted)
    } else if guard.lower > guard.upper {
        Err(Rt0StartError::InvalidGuard)
    } else if window.stock == 0 {
        Err(Rt0StartError::EmptyStock)
    } else if east_amount / 4 >= guard.lower {
        Err(Rt0StartError::GuardInitiallyOpen)
    } else if denominator == 0 {
        Err(Rt0StartError::InvalidThreshold)
    } else if numerator < u64::from(guard.lower) * denominator
        || numerator > u64::from(guard.upper) * denominator
    {
        Err(Rt0StartError::ThresholdOutsideGuard)
    } else if west.east != east.west
        || west.west != east.east
        || west.south != west.north
        || east.south != east.north
    {
        Err(Rt0StartError::NonperiodicParents)
    } else if (i64::from(east.west) + i64::from(east.east)) % 2 != 0
        || (i64::from(east.south) + i64::from(east.north)) % 2 != 0
    {
        Err(Rt0StartError::NonintegralMidpoint)
    } else if i32::try_from(net(west)).is_err() {
        Err(Rt0StartError::CoarseSourceRange)
    } else if fine_total != 4 * net(east) {
        Err(Rt0StartError::NonconservativeSources)
    } else if !admits(west, east, window) {
        Err(Rt0StartError::Repair(
            Rt0RepairRefusal::InadmissibleCandidate,
        ))
    } else {
        match window.budget {
            Rt0RepairBudget::Absolute {
                max_squared_numerator,
            } if mismatch > max_squared_numerator => {
                Err(Rt0StartError::Repair(Rt0RepairRefusal::OverAbsoluteBudget))
            }
            Rt0RepairBudget::Absolute { .. } => Ok(()),
            Rt0RepairBudget::Witnessed { factor, witness } => {
                let target = prolonged(west, east);
                let score =
                    super::rt0_repair::oracle_score(target, window.candidate, witness.nodes);
                let mismatch = i128::try_from(mismatch).unwrap();
                if mismatch * 15 * 256 * 256 <= i128::from(factor).pow(2) * score.max(0) {
                    Ok(())
                } else {
                    Err(Rt0StartError::Repair(
                        Rt0RepairRefusal::InsufficientRelativeEvidence,
                    ))
                }
            }
            Rt0RepairBudget::Relative { .. } => unreachable!("plans use no fixed witness"),
        }
    }
}

/// A test-only copy of the open check order before this kernel: the same checks, with a
/// refusal of every east amount not divisible by four after the stock check, here `None`.
fn landed_open(
    west: Rt0Faces,
    east: Rt0Faces,
    east_amount: u32,
    window: Rt0Window,
    remaining: u16,
    mismatch: u128,
) -> Result<(), Option<Rt0StartError>> {
    let reached_split =
        remaining > 0 && window.guard.lower <= window.guard.upper && window.stock > 0;
    if reached_split && !east_amount.is_multiple_of(4) {
        return Err(None);
    }
    expected_open(west, east, east_amount, window, remaining, mismatch).map_err(Some)
}

/// The outcome of closing a fired cut with these amounts and remaining credit.
fn expected_close(amounts: Rt0Amounts, remaining: u16) -> Result<u32, Rt0CloseError> {
    if remaining == 0 {
        return Err(Rt0CloseError::WorkExhausted);
    }
    let sum = u64::from(amounts.lower_left)
        + u64::from(amounts.lower_right)
        + u64::from(amounts.upper_right)
        + u64::from(amounts.upper_left);
    u32::try_from(sum).map_err(|_| Rt0CloseError::AmountRange)
}

fn record(coverage: &mut BTreeMap<String, u32>, class: String) {
    *coverage.entry(class).or_default() += 1;
}

fn assert_live_ledger(state: &Rt0EpisodeState, inventory: u64) {
    assert_eq!(total(state.cut().amounts(), state.cut().stock()), inventory);
    assert!(state.cut().stock() > 0);
    let threshold = state.threshold();
    assert!(
        u64::from(state.cut().amounts().lower_left) * u64::from(threshold.denominator)
            < u64::from(threshold.numerator)
    );
    assert!(u32::from(state.work().spent()) > state.cut().tick());
}

/// Drives windows through step, close, and reopen until work or plans run out. Every
/// start, close, and reopen outcome must equal the oracle's and is counted by class.
fn cycle_invariants(
    work_limit: u16,
    distinct: bool,
    plans: &[WindowPlan],
    coverage: &mut BTreeMap<String, u32>,
) {
    let (first, later) = plans.split_first().unwrap();
    let mut request = input(FIRING_GUARD);
    if distinct {
        request.west = DISTINCT_WEST;
        request.east = DISTINCT_EAST;
    }
    let (first_window, first_mismatch) = planned_window(*first, PARENT_AMOUNT, distinct);
    request = with_window(request, first_window);
    request.work_limit = work_limit;
    let expected = expected_open(
        request.west,
        request.east,
        request.east_amount,
        first_window,
        work_limit,
        first_mismatch,
    );
    let mut later = later.iter();
    let mut inventory = u64::from(5 * PARENT_AMOUNT);
    let mut live = match start_rt0_episode(request) {
        Ok(live) => {
            assert_eq!(expected, Ok(()));
            record(coverage, "start ok".into());
            live
        }
        Err(refusal) => {
            assert_eq!(Err(refusal.reason()), expected);
            record(coverage, format!("start {:?}", refusal.reason()));
            assert_eq!(refusal.work().spent(), u16::from(work_limit > 0));
            return;
        }
    };
    inventory += u64::from(request.stock);
    loop {
        let event = loop {
            let before = live.state().clone();
            assert_live_ledger(&before, inventory);
            match step_rt0_episode(live) {
                Rt0EpisodeProgress::Advanced(next) => {
                    assert_eq!(next.state().cut().tick(), before.cut().tick() + 1);
                    assert_eq!(next.state().work().spent(), before.work().spent() + 1);
                    live = next;
                }
                Rt0EpisodeProgress::Refused { restart, reason } => {
                    if reason == Rt0StepRefusal::WorkExhausted {
                        assert_eq!(restart.state(), &before);
                        return;
                    }
                    assert_debited(restart.state(), &before);
                    live = restart;
                }
                Rt0EpisodeProgress::Fired(event) => break event,
            }
        };
        let fired = event.state().clone();
        let guarded = event.guarded_amount();
        assert_eq!(total(fired.cut().amounts(), fired.cut().stock()), inventory);
        assert_eq!(fired.cut().stock(), 0);
        assert!(u32::from(fired.work().spent()) > fired.cut().tick());
        let expected = expected_close(fired.cut().amounts(), fired.work().remaining());
        let mut closed = match close_rt0_event(event) {
            Ok(closed) => {
                assert_eq!(expected, Ok(closed.east_amount()));
                record(coverage, "close ok".into());
                closed
            }
            Err(Rt0CloseRefusal { event, reason }) => {
                assert_eq!(Err(reason), expected);
                record(coverage, format!("close {reason:?}"));
                assert_eq!(event.guarded_amount(), guarded);
                if reason == Rt0CloseError::WorkExhausted {
                    assert_eq!(event.state(), &fired);
                } else {
                    assert_debited(event.state(), &fired);
                }
                return;
            }
        };
        assert_eq!((closed.west(), closed.east()), (request.west, request.east));
        assert_eq!(closed_total(&closed), inventory);
        assert_eq!(closed.tick(), fired.cut().tick());
        assert_eq!(closed.work().spent(), fired.work().spent() + 1);
        assert!(u32::from(closed.work().spent()) > closed.tick());
        live = loop {
            let Some(plan) = later.next() else {
                return;
            };
            let (window, mismatch) = planned_window(*plan, closed.east_amount() / 4, distinct);
            let expected = expected_open(
                closed.west(),
                closed.east(),
                closed.east_amount(),
                window,
                closed.work().remaining(),
                mismatch,
            );
            let before = closed_words(&closed);
            match reopen_rt0_episode(closed, window) {
                Ok(next) => {
                    assert_eq!(expected, Ok(()));
                    record(coverage, "reopen ok".into());
                    let (.., tick, work) = before;
                    let state = next.state();
                    assert_eq!(state.cut().tick(), tick);
                    assert_eq!(state.work().limit(), work.limit());
                    assert_eq!(state.work().spent(), work.spent() + 1);
                    inventory += u64::from(window.stock);
                    break next;
                }
                Err(Rt0ReopenRefusal {
                    closed: returned,
                    reason,
                }) => {
                    assert_eq!(Err(reason), expected);
                    record(coverage, format!("reopen {reason:?}"));
                    if reason == Rt0StartError::WorkExhausted {
                        assert_eq!(closed_words(&returned), before);
                        return;
                    }
                    assert_returned(&returned, before, 1);
                    closed = returned;
                }
            }
        };
    }
}

proptest! {
    #[test]
    fn cycles_conserve_deposits_and_pay_for_the_clock(
        (work_limit, distinct, plans) in cycle_case(),
    ) {
        cycle_invariants(work_limit, distinct, &plans, &mut BTreeMap::new());
    }
}

/// A fixed-seed run of the property generator reaches every outcome class it is meant to
/// exercise, so no class can vanish silently.
#[test]
fn the_cycle_property_reaches_every_outcome_class() {
    let config = Config {
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let strategy = cycle_case();
    let mut coverage = BTreeMap::new();
    for _ in 0..2_000 {
        let (work_limit, distinct, plans) = strategy.new_tree(&mut runner).unwrap().current();
        cycle_invariants(work_limit, distinct, &plans, &mut coverage);
    }
    for class in COVERED_CLASSES {
        assert!(
            coverage.contains_key(class),
            "{class} unreached: {coverage:?}"
        );
    }
}

/// Every class the fixed-seed run reaches. The generated amounts and parents cannot reach
/// close `AmountRange` or the three parent checks. `a_child_sum_beyond_u32_is_a_paid_close_refusal`
/// and `unsupported_splits_retain_the_paid_startup_check` cover those.
const COVERED_CLASSES: [&str; 24] = [
    "start ok",
    "start WorkExhausted",
    "start InvalidGuard",
    "start EmptyStock",
    "start GuardInitiallyOpen",
    "start InvalidThreshold",
    "start ThresholdOutsideGuard",
    "start NonconservativeSources",
    "start Repair(InadmissibleCandidate)",
    "start Repair(OverAbsoluteBudget)",
    "start Repair(InsufficientRelativeEvidence)",
    "close ok",
    "close WorkExhausted",
    "reopen ok",
    "reopen WorkExhausted",
    "reopen InvalidGuard",
    "reopen EmptyStock",
    "reopen GuardInitiallyOpen",
    "reopen InvalidThreshold",
    "reopen ThresholdOutsideGuard",
    "reopen NonconservativeSources",
    "reopen Repair(InadmissibleCandidate)",
    "reopen Repair(OverAbsoluteBudget)",
    "reopen Repair(InsufficientRelativeEvidence)",
];

/// Zero parents: every window refines them with four free interior words.
const ZERO: Rt0Faces = faces(0, 0, 0, 0);

/// The admitted candidate on parents `west` and `east` with interior words `f`: lower-left
/// east and lower-right west, lower-left north and upper-left south, lower-right north and
/// upper-right south, upper-left east and upper-right west.
fn interior_family(west: Rt0Faces, east: Rt0Faces, f: [i32; 4]) -> (Rt0Patch, Rt0FineSources) {
    let candidate = Rt0Patch {
        coarse: west,
        lower_left: faces(east.west, f[0], east.south, f[1]),
        lower_right: faces(f[0], east.east, east.south, f[2]),
        upper_right: faces(f[3], east.east, f[2], east.north),
        upper_left: faces(east.west, f[3], f[1], east.north),
    };
    let source = |cell: Rt0Faces| i32::try_from(2 * net(cell)).unwrap();
    let sources = Rt0FineSources {
        lower_left: source(candidate.lower_left),
        lower_right: source(candidate.lower_right),
        upper_right: source(candidate.upper_right),
        upper_left: source(candidate.upper_left),
    };
    (candidate, sources)
}

/// A window on the zero parents with interior words `f`, any budget, and a singleton band.
fn zero_parent_input(east_amount: u32, f: [i32; 4], guard: Rt0Guard) -> Rt0EpisodeInput {
    let (candidate, fine_sources) = interior_family(ZERO, ZERO, f);
    Rt0EpisodeInput {
        west: ZERO,
        east: ZERO,
        west_amount: 0,
        east_amount,
        stock: 1,
        candidate,
        fine_sources,
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: u128::MAX,
        },
        guard,
        threshold: Rt0Threshold {
            numerator: guard.lower,
            denominator: 1,
        },
        work_limit: 4,
    }
}

/// The child amounts that the kernel installs for an east amount `e`.
fn split_of(e: u32) -> [u32; 4] {
    let lower = e / 4 + 1;
    let live = start(zero_parent_input(
        e,
        [0; 4],
        Rt0Guard {
            lower,
            upper: lower,
        },
    ));
    let words = live.state().cut().amounts();
    [
        words.lower_left,
        words.lower_right,
        words.upper_right,
        words.upper_left,
    ]
}

proptest! {
    #[test]
    fn the_split_keeps_the_parent_and_puts_the_guarded_child_last(e in any::<u32>()) {
        let children = split_of(e);
        prop_assert_eq!(children.iter().map(|&c| u64::from(c)).sum::<u64>(), u64::from(e));
        prop_assert_eq!(children[0], e / 4);
        for (rank, &child) in children.iter().enumerate().skip(1) {
            let rank = u32::try_from(rank).unwrap();
            prop_assert_eq!(child, e / 4 + u32::from(e % 4 >= rank));
        }
    }

    #[test]
    fn the_split_is_monotone_in_the_parent(e in 0..u32::MAX) {
        let before = split_of(e);
        let after = split_of(e + 1);
        for (low, high) in before.iter().zip(after.iter()) {
            prop_assert!(low <= high);
        }
        let grown: u32 = before.iter().zip(after.iter()).map(|(low, high)| high - low).sum();
        prop_assert_eq!(grown, 1);
    }
}

#[test]
fn the_split_covers_both_ends_of_the_amount_word() {
    assert_eq!(split_of(0), [0, 0, 0, 0]);
    assert_eq!(split_of(1), [0, 1, 0, 0]);
    assert_eq!(split_of(2), [0, 1, 1, 0]);
    assert_eq!(split_of(3), [0, 1, 1, 1]);
    assert_eq!(split_of(4), [1, 1, 1, 1]);
    let quarter = (u32::MAX - 3) / 4;
    assert_eq!(
        split_of(u32::MAX),
        [quarter, quarter + 1, quarter + 1, quarter + 1]
    );
    assert_eq!(quarter + 1, 1 << 30);
}

/// A live owner on the zero parents, its first-slab observables, and the stock.
#[derive(Clone, Copy, Debug)]
struct SlabCase {
    east_amount: u32,
    f: [i32; 4],
    lift: u32,
    width: u32,
    denominator: u32,
    numerator_offset: u32,
    stock: u32,
}

fn slab_case() -> impl Strategy<Value = SlabCase> {
    (
        prop_oneof![3 => 0u32..=4_000_000, 1 => 0u32..=40],
        prop::array::uniform4(-6i32..=6),
        1u32..=40,
        0u32..=40,
        1u32..=7,
        any::<u32>(),
        prop_oneof![3 => 1u32..=1_000, 1 => (u32::MAX - 40)..=u32::MAX],
    )
        .prop_map(
            |(east_amount, f, lift, width, denominator, numerator_offset, stock)| SlabCase {
                east_amount,
                f,
                lift,
                width,
                denominator,
                numerator_offset,
                stock,
            },
        )
}

/// The input of a slab case: band `[q + lift, q + lift + width]` and a threshold in it.
fn slab_input(case: SlabCase) -> Rt0EpisodeInput {
    let lower = case.east_amount / 4 + case.lift;
    let guard = Rt0Guard {
        lower,
        upper: lower + case.width,
    };
    let span = u64::from(case.width) * u64::from(case.denominator);
    let numerator = u64::from(lower) * u64::from(case.denominator)
        + u64::from(case.numerator_offset) % (span + 1);
    Rt0EpisodeInput {
        stock: case.stock,
        threshold: Rt0Threshold {
            numerator: u32::try_from(numerator).unwrap(),
            denominator: case.denominator,
        },
        work_limit: 3,
        ..zero_parent_input(case.east_amount, case.f, guard)
    }
}

/// The five transported amounts of the installed flux, or `None` outside `u32`.
fn transported(state: &Rt0EpisodeState) -> Option<[u32; 5]> {
    let flux = state.repair().request().candidate;
    let rates = [
        4 * net(flux.coarse),
        2 * net(flux.lower_left),
        2 * net(flux.lower_right),
        2 * net(flux.upper_right),
        2 * net(flux.upper_left),
    ];
    let mut out = [0u32; 5];
    for (slot, (amount, rate)) in out
        .iter_mut()
        .zip(amounts(state.cut().amounts()).into_iter().zip(rates))
    {
        *slot = u32::try_from(i64::from(amount) - rate).ok()?;
    }
    Some(out)
}

/// The step result predicted by a decision rule from the observables of a live owner.
#[derive(Debug, PartialEq, Eq)]
enum Predicted {
    Exhausted,
    AmountRange,
    Ambiguous,
    DepositRange,
    Advance,
    Fire,
}

/// Exact rule of this kernel, or with `landed` the band rule of a test-only copy of the
/// step before it.
fn predicted_step(state: &Rt0EpisodeState, landed: bool) -> Predicted {
    if state.work().remaining() == 0 {
        return Predicted::Exhausted;
    }
    let Some(trial) = transported(state) else {
        return Predicted::AmountRange;
    };
    let e = trial[1];
    let threshold = state.threshold();
    let advance = if landed {
        if e >= state.guard().lower && e < state.guard().upper {
            return Predicted::Ambiguous;
        }
        e < state.guard().lower
    } else {
        u64::from(e) * u64::from(threshold.denominator) < u64::from(threshold.numerator)
    };
    if advance {
        Predicted::Advance
    } else if e.checked_add(state.cut().stock()).is_none() {
        Predicted::DepositRange
    } else {
        Predicted::Fire
    }
}

/// The whole returned owner of a step equals the result of the transport, decision, deposit and
/// debit rules shared by this kernel and the previous one, for the observed outcome class.
fn assert_step_effects(before: &Rt0EpisodeState, progress: &Rt0EpisodeProgress) {
    match progress {
        Rt0EpisodeProgress::Advanced(next) => {
            let state = next.state();
            assert_eq!(Some(amounts(state.cut().amounts())), transported(before));
            assert_eq!(state.cut().tick(), before.cut().tick() + 1);
            assert_eq!(state.cut().stock(), before.cut().stock());
            assert_eq!(state.repair(), before.repair());
            assert_eq!(state.guard(), before.guard());
            assert_eq!(state.threshold(), before.threshold());
            assert_eq!(state.work().limit(), before.work().limit());
            assert_eq!(state.work().spent(), before.work().spent() + 1);
        }
        Rt0EpisodeProgress::Fired(event) => {
            let state = event.state();
            let mut trial = transported(before).unwrap();
            assert_eq!(event.guarded_amount(), trial[1]);
            trial[1] += before.cut().stock();
            assert_eq!(amounts(state.cut().amounts()), trial);
            assert_eq!(state.cut().tick(), before.cut().tick() + 1);
            assert_eq!(state.cut().stock(), 0);
            assert_eq!(state.repair(), before.repair());
            assert_eq!(state.guard(), before.guard());
            assert_eq!(state.threshold(), before.threshold());
            assert_eq!(state.work().limit(), before.work().limit());
            assert_eq!(state.work().spent(), before.work().spent() + 1);
        }
        Rt0EpisodeProgress::Refused { restart, reason } => {
            if *reason == Rt0StepRefusal::WorkExhausted {
                assert_eq!(restart.state(), before);
            } else {
                assert_debited(restart.state(), before);
            }
        }
    }
}

fn observed_step(progress: &Rt0EpisodeProgress) -> Predicted {
    match progress {
        Rt0EpisodeProgress::Advanced(_) => Predicted::Advance,
        Rt0EpisodeProgress::Fired(_) => Predicted::Fire,
        Rt0EpisodeProgress::Refused { reason, .. } => match reason {
            Rt0StepRefusal::WorkExhausted => Predicted::Exhausted,
            Rt0StepRefusal::AmountRange => Predicted::AmountRange,
            Rt0StepRefusal::DepositRange => Predicted::DepositRange,
        },
    }
}

proptest! {
    #[test]
    fn the_step_decision_is_the_exact_rational_comparison(case in slab_case()) {
        let mut live = start(slab_input(case));
        for _ in 0..3 {
            let state = live.state().clone();
            let progress = step_rt0_episode(live);
            prop_assert_eq!(observed_step(&progress), predicted_step(&state, false));
            assert_step_effects(&state, &progress);
            if let Rt0EpisodeProgress::Fired(event) = &progress {
                let trial = transported(&state).unwrap();
                prop_assert_eq!(event.guarded_amount(), trial[1]);
            }
            match progress {
                Rt0EpisodeProgress::Advanced(next) => live = next,
                Rt0EpisodeProgress::Refused { restart, .. } => live = restart,
                Rt0EpisodeProgress::Fired(_) => break,
            }
        }
    }

    #[test]
    fn landed_decisive_steps_and_successful_opens_are_unchanged(
        case in slab_case(),
        uneven in 0u32..=3,
        reversed in any::<bool>(),
    ) {
        let mut request = slab_input(case);
        request.east_amount = request.east_amount.saturating_add(uneven);
        if reversed {
            request.guard = Rt0Guard {
                lower: request.guard.upper + 1,
                upper: request.guard.lower,
            };
        }
        let window = window_of(request);
        let landed = landed_open(request.west, request.east, request.east_amount, window, 3, 0);
        let opened = start_rt0_episode(request);
        match (landed, &opened) {
            (Ok(()), Ok(live)) => {
                let quarter = request.east_amount / 4;
                let state = live.state();
                prop_assert_eq!(
                    amounts(state.cut().amounts()),
                    [0, quarter, quarter, quarter, quarter]
                );
                prop_assert_eq!(state.cut().tick(), 0);
                prop_assert_eq!(state.cut().stock(), request.stock);
                prop_assert_eq!(state.guard(), request.guard);
                prop_assert_eq!(state.threshold(), request.threshold);
                prop_assert_eq!(state.work().limit(), request.work_limit);
                prop_assert_eq!(state.work().spent(), 1);
            }
            (Err(Some(reason)), Err(refusal)) => prop_assert_eq!(refusal.reason(), reason),
            (Err(None), _) => {
                prop_assert_eq!(
                    opened.as_ref().map(|_| ()).map_err(|refusal| refusal.reason()),
                    expected_open(request.west, request.east, request.east_amount, window, 3, 0)
                );
            }
            (landed, opened) => prop_assert!(false, "{landed:?} against {opened:?}"),
        }
        let Ok(mut live) = opened else {
            return Ok(());
        };
        for _ in 0..3 {
            let state = live.state().clone();
            let progress = step_rt0_episode(live);
            let observed = observed_step(&progress);
            assert_step_effects(&state, &progress);
            match predicted_step(&state, true) {
                Predicted::Ambiguous => prop_assert!(matches!(
                    observed,
                    Predicted::Advance | Predicted::Fire | Predicted::DepositRange
                )),
                decisive => prop_assert_eq!(observed, decisive),
            }
            match progress {
                Rt0EpisodeProgress::Advanced(next) => live = next,
                Rt0EpisodeProgress::Refused { restart, .. } => live = restart,
                Rt0EpisodeProgress::Fired(_) => break,
            }
        }
    }
}

/// The east-nine origin: parents with west net -2, a field with guarded rate 2, and a
/// singleton band at 5. Its absolute budget is the exact mismatch 6.
fn east_nine_input() -> Rt0EpisodeInput {
    let west = faces(2, 0, 0, 0);
    let east = faces(0, 2, 0, 0);
    let (candidate, fine_sources) = interior_family(west, east, [0, -1, 0, 0]);
    Rt0EpisodeInput {
        west,
        east,
        west_amount: 0,
        east_amount: 16,
        stock: 1,
        candidate,
        fine_sources,
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: 6,
        },
        guard: Rt0Guard { lower: 5, upper: 5 },
        threshold: Rt0Threshold {
            numerator: 5,
            denominator: 1,
        },
        work_limit: 16,
    }
}

/// The west-drain origin: parents with west net 2, so the west cell loses 8 words per tick.
fn west_drain_input() -> Rt0EpisodeInput {
    let west = faces(0, 2, 0, 0);
    let east = faces(2, 0, 0, 0);
    let (candidate, fine_sources) = interior_family(west, east, [1, 0, 1, 1]);
    Rt0EpisodeInput {
        west,
        east,
        west_amount: 8,
        east_amount: 8,
        stock: 4,
        candidate,
        fine_sources,
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: 2,
        },
        guard: Rt0Guard { lower: 3, upper: 3 },
        threshold: Rt0Threshold {
            numerator: 3,
            denominator: 1,
        },
        work_limit: 16,
    }
}

/// A successor window on parents `west` and `east` with interior words `f` and a singleton
/// band at `threshold`.
fn successor(west: Rt0Faces, east: Rt0Faces, f: [i32; 4], threshold: u32) -> Rt0Window {
    let (candidate, fine_sources) = interior_family(west, east, f);
    Rt0Window {
        stock: 1,
        candidate,
        fine_sources,
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: u128::MAX,
        },
        guard: Rt0Guard {
            lower: threshold,
            upper: threshold,
        },
        threshold: Rt0Threshold {
            numerator: threshold,
            denominator: 1,
        },
    }
}

/// Every interior word vector with entries in `[-2, 2]`.
fn interior_words() -> impl Iterator<Item = [i32; 4]> {
    (0..625).map(|index: i32| {
        let digit = |place: i32| (index / 5i32.pow(place as u32)) % 5 - 2;
        [digit(0), digit(1), digit(2), digit(3)]
    })
}

/// A fixed-seed run of the slab generator reaches every exact step outcome and, under the
/// test-only copy of the band rule, the ambiguous endpoints that the exact rule now decides.
#[test]
fn the_slab_property_reaches_every_step_outcome() {
    let config = Config {
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let strategy = slab_case();
    let mut exact = BTreeMap::new();
    let mut landed = BTreeMap::new();
    for _ in 0..2_000 {
        let case = strategy.new_tree(&mut runner).unwrap().current();
        let mut live = start(slab_input(case));
        for _ in 0..3 {
            let state = live.state().clone();
            let progress = step_rt0_episode(live);
            let observed = observed_step(&progress);
            assert_eq!(observed, predicted_step(&state, false), "{case:?}");
            record(&mut exact, format!("{observed:?}"));
            record(&mut landed, format!("{:?}", predicted_step(&state, true)));
            match progress {
                Rt0EpisodeProgress::Advanced(next) => live = next,
                Rt0EpisodeProgress::Refused { restart, .. } => live = restart,
                Rt0EpisodeProgress::Fired(_) => break,
            }
        }
    }
    for class in [
        "Exhausted",
        "AmountRange",
        "DepositRange",
        "Advance",
        "Fire",
    ] {
        assert!(exact.contains_key(class), "{class} unreached: {exact:?}");
    }
    assert!(
        landed.contains_key("Ambiguous"),
        "no ambiguous endpoint: {landed:?}"
    );
}

#[test]
fn an_endpoint_inside_the_band_at_the_threshold_fires_or_refuses_the_deposit() {
    // The guarded child gains 2 words per tick from 10 to 12, inside the band [11, 13] that
    // encloses 23 / 2. The band rule left 12 undecided; 12 * 2 >= 23 takes the fire branch.
    let request = Rt0EpisodeInput {
        stock: u32::MAX - 11,
        threshold: Rt0Threshold {
            numerator: 23,
            denominator: 2,
        },
        ..zero_parent_input(
            40,
            [-1, 0, -1, 0],
            Rt0Guard {
                lower: 11,
                upper: 13,
            },
        )
    };
    let live = start(request);
    let before = live.state().clone();
    assert_eq!(amounts(before.cut().amounts()), [0, 10, 10, 10, 10]);
    let Rt0EpisodeProgress::Refused { restart, reason } = step_rt0_episode(live) else {
        panic!("expected the overflowing deposit to be refused");
    };
    assert_eq!(reason, Rt0StepRefusal::DepositRange);
    assert_debited(restart.state(), &before);

    let event = fire(start(Rt0EpisodeInput {
        stock: 1,
        ..request
    }));
    assert_eq!(event.guarded_amount(), 12);
    assert_eq!(amounts(event.state().cut().amounts()), [0, 13, 10, 8, 10]);
}

/// Runs a live owner until it fires or refuses, and reports whether it fired.
fn fires_before_refusal(mut live: Rt0Episode) -> bool {
    loop {
        match step_rt0_episode(live) {
            Rt0EpisodeProgress::Advanced(next) => live = next,
            Rt0EpisodeProgress::Fired(_) => return true,
            Rt0EpisodeProgress::Refused { .. } => return false,
        }
    }
}

#[test]
fn the_step_widens_products_of_maximum_words() {
    // Threshold u32::MAX / u32::MAX is one word. The guarded endpoint 2 gives the product
    // 2 * u32::MAX, which exceeds u32 and must fire; a product wrapped in u32 would advance.
    let request = Rt0EpisodeInput {
        east_amount: 0,
        guard: Rt0Guard { lower: 1, upper: 3 },
        threshold: Rt0Threshold {
            numerator: u32::MAX,
            denominator: u32::MAX,
        },
        ..west_drain_input()
    };
    let event = fire(start(request));
    assert_eq!(event.guarded_amount(), 2);
    assert_eq!(amounts(event.state().cut().amounts()), [0, 6, 0, 4, 2]);

    // With denominator (u32::MAX - 1) / 2 the product 2 * d is one below u32::MAX.
    let below = Rt0EpisodeInput {
        threshold: Rt0Threshold {
            numerator: u32::MAX,
            denominator: (u32::MAX - 1) / 2,
        },
        ..request
    };
    let live = step_below_guard(start(below));
    assert_eq!(live.state().cut().amounts().lower_left, 2);
}

#[test]
fn no_tested_successor_of_the_east_nine_cut_fires() {
    let request = east_nine_input();
    let sources = request.fine_sources;
    assert_eq!(
        [
            sources.lower_left,
            sources.lower_right,
            sources.upper_right,
            sources.upper_left
        ],
        [-2, 4, 4, 2]
    );
    let over = Rt0EpisodeInput {
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: 5,
        },
        ..request
    };
    assert_eq!(
        start_rt0_episode(over).unwrap_err().reason(),
        Rt0StartError::Repair(Rt0RepairRefusal::OverAbsoluteBudget)
    );
    let event = fire(start(request));
    assert_eq!(event.state().cut().tick(), 1);
    assert_eq!(amounts(event.state().cut().amounts()), [8, 7, 0, 0, 2]);
    let closed = close(event);
    assert_eq!((closed.west_amount(), closed.east_amount()), (8, 9));

    // Each successor loses 8 east words per tick from 9, and a positive guarded rate is even.
    let mut opened = 0;
    for f in interior_words() {
        let closed = close(fire(start(request)));
        let window = successor(request.west, request.east, f, 3);
        if let Ok(live) = reopen_rt0_episode(closed, window) {
            opened += 1;
            assert_eq!(amounts(live.state().cut().amounts()), [8, 2, 3, 2, 2]);
            assert!(!fires_before_refusal(live));
        }
    }
    assert_eq!(opened, 625);
}

#[test]
fn each_tested_successor_step_of_the_west_drain_cut_refuses() {
    let request = west_drain_input();
    let event = fire(start(request));
    assert_eq!(event.state().cut().tick(), 1);
    assert_eq!(amounts(event.state().cut().amounts()), [0, 8, 2, 6, 4]);
    let closed = close(event);
    assert_eq!((closed.west_amount(), closed.east_amount()), (0, 20));

    let mut opened = 0;
    for f in interior_words() {
        let closed = close(fire(start(request)));
        let window = successor(request.west, request.east, f, 6);
        if let Ok(live) = reopen_rt0_episode(closed, window) {
            opened += 1;
            assert_eq!(amounts(live.state().cut().amounts()), [0, 5, 5, 5, 5]);
            let before = live.state().clone();
            let Rt0EpisodeProgress::Refused { restart, reason } = step_rt0_episode(live) else {
                panic!("expected the drained west cell to refuse the step");
            };
            assert_eq!(reason, Rt0StepRefusal::AmountRange);
            assert_debited(restart.state(), &before);
        }
    }
    assert_eq!(opened, 625);
}

/// What running a live owner with every step and the close paid returns, within `cap` slabs.
#[derive(Debug, PartialEq, Eq)]
enum Run {
    Closes { ticks: u32 },
    AmountRange,
    DepositRange,
    CloseRange,
    NoFireWithin,
}

fn run_paid(mut live: Rt0Episode, cap: u32) -> Run {
    for ticks in 1..=cap {
        match step_rt0_episode(live) {
            Rt0EpisodeProgress::Advanced(next) => live = next,
            Rt0EpisodeProgress::Fired(event) => {
                return match close_rt0_event(event) {
                    Ok(_) => Run::Closes { ticks },
                    Err(refusal) => {
                        assert_eq!(refusal.reason, Rt0CloseError::AmountRange);
                        Run::CloseRange
                    }
                };
            }
            Rt0EpisodeProgress::Refused { reason, .. } => {
                return match reason {
                    Rt0StepRefusal::AmountRange => Run::AmountRange,
                    Rt0StepRefusal::DepositRange => Run::DepositRange,
                    Rt0StepRefusal::WorkExhausted => panic!("the run is paid"),
                };
            }
        }
    }
    Run::NoFireWithin
}

/// Where the guarded endpoint first reaches the threshold, read from the certified lower-left
/// source rather than from the forecast: each slab moves the guarded amount by minus that source.
#[derive(Debug, PartialEq, Eq)]
enum Horizon {
    Within(u32),
    Beyond,
    Never,
}

/// The first slab in `1..=cap` whose guarded endpoint reaches the threshold; otherwise `Beyond`
/// when the guarded amount rises, since it then reaches the threshold on a later slab, and
/// `Never` when it does not rise.
fn guard_horizon(live: &Rt0Episode, cap: u32) -> Horizon {
    let state = live.state();
    let guarded = i128::from(state.cut().amounts().lower_left);
    let gain = -i128::from(state.repair().request().data.lower_left_source);
    let threshold = state.threshold();
    let reaches = |slab: u32| {
        (guarded + i128::from(slab) * gain) * i128::from(threshold.denominator)
            >= i128::from(threshold.numerator)
    };
    if let Some(slab) = (1..=cap).find(|&slab| reaches(slab)) {
        Horizon::Within(slab)
    } else if gain > 0 {
        Horizon::Beyond
    } else {
        Horizon::Never
    }
}

/// The forecast agrees exactly with a paid run of at most `cap` slabs and with the guard horizon.
/// A first firing slab beyond `cap` is compared on the slabs the run reaches. Returns the
/// horizon and the run.
fn assert_forecast_agrees(live: Rt0Episode, cap: u32) -> (Horizon, Run) {
    let forecast = forecast_rt0_window(&live);
    let horizon = guard_horizon(&live, cap);
    let before = live.state().clone();
    let run = run_paid(live, cap);
    match horizon {
        Horizon::Never => {
            assert_eq!(forecast, Rt0Forecast::NonprogressingGuard, "{before:?}");
            assert!(
                matches!(run, Run::NoFireWithin | Run::AmountRange),
                "{run:?}"
            );
        }
        Horizon::Beyond => match run {
            Run::AmountRange => {
                assert_eq!(forecast, Rt0Forecast::PredictedAmountRange, "{before:?}");
            }
            Run::NoFireWithin => assert!(
                match forecast {
                    Rt0Forecast::Completes { ticks } => ticks > i128::from(cap),
                    Rt0Forecast::NonprogressingGuard => false,
                    _ => true,
                },
                "{forecast:?} {before:?}"
            ),
            other => panic!("no slab within the cap fires, but the run returned {other:?}"),
        },
        Horizon::Within(slab) => {
            let expected = match run {
                Run::Closes { ticks } => {
                    assert_eq!(ticks, slab, "{before:?}");
                    Rt0Forecast::Completes {
                        ticks: i128::from(slab),
                    }
                }
                Run::AmountRange => Rt0Forecast::PredictedAmountRange,
                Run::DepositRange => Rt0Forecast::PredictedDepositRange,
                Run::CloseRange => Rt0Forecast::PredictedCloseRange,
                Run::NoFireWithin => panic!("the guard reaches its threshold on slab {slab}"),
            };
            assert_eq!(forecast, expected, "{before:?}");
        }
    }
    (horizon, run)
}

/// A window on one of three parent pairs (zero west net, west net `2`, west net `-2`) with
/// interior words, amounts, stock and a threshold drawn around the guarded path.
#[derive(Clone, Copy, Debug)]
struct ForecastCase {
    parents: u8,
    f: [i32; 4],
    west_amount: u32,
    east_amount: u32,
    stock: u32,
    lift: u32,
    width: u32,
    denominator: u32,
    numerator_offset: u32,
}

fn word() -> impl Strategy<Value = u32> {
    prop_oneof![
        2 => 0u32..=64,
        1 => 0u32..=4_000_000,
        1 => (u32::MAX - 64)..=u32::MAX,
    ]
}

fn forecast_case() -> impl Strategy<Value = ForecastCase> {
    (
        0u8..3,
        prop::array::uniform4(-4i32..=4),
        word(),
        word(),
        prop_oneof![2 => 1u32..=64, 1 => (u32::MAX - 64)..=u32::MAX],
        (1u32..=24, 0u32..=24),
        prop_oneof![3 => 1u32..=7, 1 => (u32::MAX - 7)..=u32::MAX],
        any::<u32>(),
    )
        .prop_map(
            |(
                parents,
                f,
                west_amount,
                east_amount,
                stock,
                (lift, width),
                denominator,
                numerator_offset,
            )| {
                ForecastCase {
                    parents,
                    f,
                    west_amount,
                    east_amount,
                    stock,
                    lift,
                    width,
                    denominator,
                    numerator_offset,
                }
            },
        )
}

/// The input of a forecast case, or `None` when its threshold numerator leaves `u32`.
fn forecast_input(case: ForecastCase) -> Option<Rt0EpisodeInput> {
    let (west, east) = match case.parents {
        0 => (ZERO, ZERO),
        1 => (faces(0, 2, 0, 0), faces(2, 0, 0, 0)),
        _ => (faces(2, 0, 0, 0), faces(0, 2, 0, 0)),
    };
    let (candidate, fine_sources) = interior_family(west, east, case.f);
    let lower = case.east_amount / 4 + case.lift;
    let span = u64::from(case.width) * u64::from(case.denominator);
    let numerator = u64::from(lower) * u64::from(case.denominator)
        + u64::from(case.numerator_offset) % (span + 1);
    Some(Rt0EpisodeInput {
        west,
        east,
        west_amount: case.west_amount,
        east_amount: case.east_amount,
        stock: case.stock,
        candidate,
        fine_sources,
        budget: Rt0RepairBudget::Absolute {
            max_squared_numerator: u128::MAX,
        },
        guard: Rt0Guard {
            lower,
            upper: lower + case.width,
        },
        threshold: Rt0Threshold {
            numerator: u32::try_from(numerator).ok()?,
            denominator: case.denominator,
        },
        work_limit: u16::MAX,
    })
}

proptest! {
    #[test]
    fn the_forecast_agrees_with_the_paid_run(case in forecast_case()) {
        let Some(request) = forecast_input(case) else {
            return Ok(());
        };
        let Ok(live) = start_rt0_episode(request) else {
            return Ok(());
        };
        assert_forecast_agrees(live, 64);
    }
}

/// A fixed-seed run of the forecast generator reaches every forecast variant, and a paid
/// `AmountRange` refusal both before a firing slab and without one.
#[test]
fn the_forecast_property_reaches_every_variant() {
    let config = Config {
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let strategy = forecast_case();
    let mut coverage = BTreeMap::new();
    for _ in 0..4_000 {
        let case = strategy.new_tree(&mut runner).unwrap().current();
        let Some(request) = forecast_input(case) else {
            continue;
        };
        let Ok(live) = start_rt0_episode(request) else {
            continue;
        };
        let class = match forecast_rt0_window(&live) {
            Rt0Forecast::Completes { .. } => "Completes",
            Rt0Forecast::NonprogressingGuard => "NonprogressingGuard",
            Rt0Forecast::PredictedAmountRange => "PredictedAmountRange",
            Rt0Forecast::PredictedDepositRange => "PredictedDepositRange",
            Rt0Forecast::PredictedCloseRange => "PredictedCloseRange",
        };
        record(&mut coverage, class.into());
        match assert_forecast_agrees(live, 64) {
            (Horizon::Within(_), Run::AmountRange) => {
                record(&mut coverage, "AmountRange before a firing slab".into());
            }
            (Horizon::Never, Run::AmountRange) => {
                record(&mut coverage, "AmountRange without a firing slab".into());
            }
            _ => {}
        }
    }
    for class in [
        "Completes",
        "NonprogressingGuard",
        "PredictedAmountRange",
        "PredictedDepositRange",
        "PredictedCloseRange",
        "AmountRange before a firing slab",
        "AmountRange without a firing slab",
    ] {
        assert!(
            coverage.contains_key(class),
            "{class} unreached: {coverage:?}"
        );
    }
}

#[test]
fn the_forecast_replays_the_named_vectors() {
    // Paired replay: the guarded child gains 32768 per slab from 262144 to 327680.
    let live = start(input(FIRING_GUARD));
    assert_eq!(
        forecast_rt0_window(&live),
        Rt0Forecast::Completes { ticks: 2 }
    );
    let live = step_below_guard(live);
    assert_eq!(
        forecast_rt0_window(&live),
        Rt0Forecast::Completes { ticks: 1 }
    );

    // Fractional threshold 655361 / 2: the slab at the lower word advances, the next fires.
    let mut fractional = input(Rt0Guard {
        lower: GUARDED_AMOUNT - 1,
        upper: GUARDED_AMOUNT + 1,
    });
    fractional.threshold.numerator += 1;
    let live = start(fractional);
    assert_eq!(
        forecast_rt0_window(&live),
        Rt0Forecast::Completes { ticks: 3 }
    );
    assert_forecast_agrees(live, 8);

    // The zero field never reaches its threshold.
    let zero = start(zero_parent_input(
        0,
        [0; 4],
        Rt0Guard { lower: 1, upper: 1 },
    ));
    assert_eq!(forecast_rt0_window(&zero), Rt0Forecast::NonprogressingGuard);
    assert_forecast_agrees(zero, 3);

    // The guard stays at zero while another child would leave u32: the forecast is
    // NonprogressingGuard, and the first paid step refuses with AmountRange.
    let stalled = start(zero_parent_input(
        0,
        [0, 0, 1, 0],
        Rt0Guard { lower: 1, upper: 1 },
    ));
    assert_eq!(
        forecast_rt0_window(&stalled),
        Rt0Forecast::NonprogressingGuard
    );
    assert_eq!(guard_horizon(&stalled, 8), Horizon::Never);
    assert!(matches!(
        step_rt0_episode(stalled),
        Rt0EpisodeProgress::Refused {
            reason: Rt0StepRefusal::AmountRange,
            ..
        }
    ));

    // The guard reaches its threshold on slab 3 (2, 4, 6, 8 against 7), but the lower-right
    // child leaves u32 on slab 2 (2, 0, -2): the forecast is PredictedAmountRange.
    let blocked = start(zero_parent_input(
        8,
        [-1, 0, 0, 0],
        Rt0Guard { lower: 7, upper: 7 },
    ));
    assert_eq!(
        forecast_rt0_window(&blocked),
        Rt0Forecast::PredictedAmountRange
    );
    assert_eq!(guard_horizon(&blocked, 8), Horizon::Within(3));
    let Rt0EpisodeProgress::Advanced(blocked) = step_rt0_episode(blocked) else {
        panic!("expected the first slab to advance");
    };
    assert!(matches!(
        step_rt0_episode(blocked),
        Rt0EpisodeProgress::Refused {
            reason: Rt0StepRefusal::AmountRange,
            ..
        }
    ));

    // The forecast does not read the work ledger: from 131072 the guarded child gains 2 per slab
    // and reaches 262144 on slab 65536, beyond every u16 ledger, under either work limit.
    for work_limit in [1, u16::MAX] {
        let long = start(Rt0EpisodeInput {
            work_limit,
            ..zero_parent_input(
                524_288,
                [-1, 0, 0, 0],
                Rt0Guard {
                    lower: 262_144,
                    upper: 262_144,
                },
            )
        });
        assert_eq!(
            forecast_rt0_window(&long),
            Rt0Forecast::Completes { ticks: 65_536 }
        );
        if work_limit == 1 {
            assert!(matches!(
                step_rt0_episode(long),
                Rt0EpisodeProgress::Refused {
                    reason: Rt0StepRefusal::WorkExhausted,
                    ..
                }
            ));
        }
    }

    // The merge window fires with a fitting deposit; its children then sum to 2^32.
    let quarter = (u32::MAX - 3) / 4;
    let merge = Rt0EpisodeInput {
        stock: 4,
        ..zero_parent_input(
            u32::MAX - 3,
            [-1, 0, 0, 0],
            Rt0Guard {
                lower: quarter + 1,
                upper: quarter + 1,
            },
        )
    };
    let live = start(merge);
    assert_eq!(forecast_rt0_window(&live), Rt0Forecast::PredictedCloseRange);
    let event = fire(live);
    let Err(refusal) = close_rt0_event(event) else {
        panic!("expected the four children to exceed one word");
    };
    assert_eq!(refusal.reason, Rt0CloseError::AmountRange);

    // The in-band endpoint at the threshold with an overflowing deposit.
    let deposit = Rt0EpisodeInput {
        stock: u32::MAX - 11,
        threshold: Rt0Threshold {
            numerator: 23,
            denominator: 2,
        },
        ..zero_parent_input(
            40,
            [-1, 0, -1, 0],
            Rt0Guard {
                lower: 11,
                upper: 13,
            },
        )
    };
    let live = start(deposit);
    assert_eq!(
        forecast_rt0_window(&live),
        Rt0Forecast::PredictedDepositRange
    );
    assert_forecast_agrees(live, 4);

    // The maximum-word product 2 * u32::MAX at threshold u32::MAX / u32::MAX.
    let maximum = Rt0EpisodeInput {
        east_amount: 0,
        guard: Rt0Guard { lower: 1, upper: 3 },
        threshold: Rt0Threshold {
            numerator: u32::MAX,
            denominator: u32::MAX,
        },
        ..west_drain_input()
    };
    let live = start(maximum);
    assert_eq!(
        forecast_rt0_window(&live),
        Rt0Forecast::Completes { ticks: 1 }
    );
    assert_forecast_agrees(live, 4);
}

#[test]
fn the_forecast_separates_the_east_nine_and_west_drain_cuts() {
    // The first windows complete on their first slab.
    let east_nine = start(east_nine_input());
    assert_eq!(
        forecast_rt0_window(&east_nine),
        Rt0Forecast::Completes { ticks: 1 }
    );
    let west_drain = start(west_drain_input());
    assert_eq!(
        forecast_rt0_window(&west_drain),
        Rt0Forecast::Completes { ticks: 1 }
    );

    // No tested successor of either closed cut is forecast to fire within range.
    for f in interior_words() {
        let request = east_nine_input();
        let closed = close(fire(start(request)));
        if let Ok(live) = reopen_rt0_episode(closed, successor(request.west, request.east, f, 3)) {
            let forecast = forecast_rt0_window(&live);
            assert!(matches!(
                forecast,
                Rt0Forecast::NonprogressingGuard | Rt0Forecast::PredictedAmountRange
            ));
            assert_forecast_agrees(live, 4);
        }
        let request = west_drain_input();
        let closed = close(fire(start(request)));
        if let Ok(live) = reopen_rt0_episode(closed, successor(request.west, request.east, f, 6)) {
            let forecast = forecast_rt0_window(&live);
            assert!(matches!(
                forecast,
                Rt0Forecast::NonprogressingGuard | Rt0Forecast::PredictedAmountRange
            ));
            assert_forecast_agrees(live, 4);
        }
    }
}

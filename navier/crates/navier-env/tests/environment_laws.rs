//! One law suite over the [`Environment`] trait, instantiated for every domain.
//!
//! A new domain needs a [`Domain`] fixture and one `laws!` line.

use std::collections::HashSet;
use std::fmt::Debug;

use hce::{CanonicalId, OwnerCounters, Verdict, WorkBudget, WorkUsage};
use navier_env::*;
use proptest::collection::vec;
use proptest::prelude::{Just, Strategy, prop_oneof};
use proptest::test_runner::{Config, TestRunner};
#[cfg(feature = "certificates")]
use {
    navier::barrier::{Pair, Scalar},
    navier::residue_sign::{Modulus, Scale, Sign},
    navier_arith::unit_sign::{UNIT_SIGN_COEFFICIENTS, UnitPoint},
    num_rational::BigRational,
    num_traits::Signed,
};

/// What the laws need to know about one environment.
trait Domain {
    type Env: Environment<
            Task: Clone,
            Action: Clone + Debug,
            Observation: PartialEq + Debug,
            Verdict: PartialEq + Debug,
        >;

    const TAG: &'static str;

    /// Distinct seeds give distinct tasks.
    fn episode(seed: u64) -> Episode<Self::Env>;

    fn env(task: Task<Self>, budget: WorkBudget) -> Self::Env;

    /// Whether `verdict` settles, with a receipt naming `task`.
    fn settles(task: &Task<Self>, verdict: &Outcome<Self>) -> bool;

    fn is_refused(verdict: &Outcome<Self>) -> bool;

    /// Whether the step was refused because the episode is over.
    fn is_closed(verdict: &Outcome<Self>) -> bool;

    /// Whether `view` shows exactly the refusal of `verdict`, or none.
    fn shows_refusal(view: &View<Self>, verdict: &Outcome<Self>) -> bool;

    /// `view` with `last_refusal` cleared: all that may move once the episode
    /// is over.
    fn without_refusal(view: View<Self>) -> View<Self>;

    /// `view` with the status and its readings of the meter cleared: what a
    /// refusal may also move while the episode runs.
    fn without_meter(view: View<Self>) -> View<Self>;

    /// Reward of `verdict` through the task-bound grader of `assigned`.
    fn reward(
        assigned: &Task<Self>,
        verdict: &Outcome<Self>,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> f64;
}

type Task<D> = <<D as Domain>::Env as Environment>::Task;
type Action<D> = <<D as Domain>::Env as Environment>::Action;
type Outcome<D> = <<D as Domain>::Env as Environment>::Verdict;
type View<D> = <<D as Domain>::Env as Environment>::Observation;
type Step<D> = StepOutcome<View<D>, Outcome<D>>;

struct Episode<E: Environment> {
    task: E::Task,
    /// Settles the task when played alone, in order.
    honest: Vec<E::Action>,
    /// Malformed, foreign, premature, or merely unhelpful: played alone, each
    /// leaves the episode open.
    hostile: Vec<E::Action>,
}

const TIERS: [Difficulty; 3] = [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard];

/// Ample for every honest episode, finite in every dimension.
const AMPLE: WorkBudget = WorkBudget::new(1 << 40, 1 << 30, 64);

/// Steps `env`, checking what every step must keep: exact accounting, no free
/// attempt, no trace left by a refusal, and no effect once the episode is done.
fn step<D: Domain>(env: &mut D::Env, action: &Action<D>) -> Step<D> {
    let before = shown::<D>(env);
    let out = env.step(action.clone());
    let after = shown::<D>(env);
    assert_eq!(
        (&out.observation, out.status, out.total_usage),
        (&after.view, after.status, after.usage)
    );
    assert_eq!(
        (out.remaining, out.counters),
        (after.remaining, after.counters)
    );
    assert_eq!(
        (&after.task_id, after.budget),
        (&before.task_id, before.budget)
    );

    let (c, was) = (out.counters, before.counters);
    assert_eq!(c.attempted, c.committed + c.cancelled + c.refused);
    assert_eq!(
        before.usage.checked_add(out.step_usage),
        Some(out.total_usage)
    );
    assert_eq!(
        out.total_usage.checked_add(out.remaining).unwrap(),
        WorkUsage {
            read_words: before.budget.max_read_words,
            rounds: before.budget.max_rounds,
            actions: before.budget.max_actions,
        }
    );
    if out.status != EpisodeStatus::Settled {
        let truncated = out.status == EpisodeStatus::Truncated;
        assert_eq!(truncated, out.remaining.actions == 0, "{action:?}");
    }

    let refused = D::is_refused(&out.verdict);
    assert!(D::shows_refusal(&out.observation, &out.verdict));
    assert_eq!(D::is_closed(&out.verdict), before.status.is_done());
    if D::settles(env.task(), &out.verdict) {
        assert_eq!(out.status, EpisodeStatus::Settled);
    }

    let view = D::without_refusal(after.view);
    let old_view = D::without_refusal(before.view);
    if before.status.is_done() {
        assert_eq!(
            (out.status, out.total_usage, c, out.step_usage, view),
            (before.status, before.usage, was, WorkUsage::ZERO, old_view),
            "a done episode absorbs {action:?}"
        );
    } else {
        // With the sum above, exactly one of the three counters moves.
        assert_eq!(c.attempted, was.attempted + 1);
        assert_eq!(c.refused, was.refused + u64::from(refused), "{action:?}");
        assert!(c.committed >= was.committed && c.cancelled >= was.cancelled);
        assert_eq!(out.step_usage.actions, 1, "no free attempt: {action:?}");
        if refused {
            assert_ne!(out.status, EpisodeStatus::Settled, "{action:?}");
            assert_eq!(
                D::without_meter(view),
                D::without_meter(old_view),
                "a refusal moved the state: {action:?}"
            );
        }
    }
    out
}

/// Everything an environment shows without being stepped.
#[derive(Debug, PartialEq)]
struct Shown<V> {
    task_id: CanonicalId,
    view: V,
    status: EpisodeStatus,
    budget: WorkBudget,
    usage: WorkUsage,
    remaining: WorkUsage,
    counters: OwnerCounters,
}

fn shown<D: Domain>(env: &D::Env) -> Shown<View<D>> {
    Shown {
        task_id: env.task_id().clone(),
        view: env.observation(),
        status: env.status(),
        budget: env.budget(),
        usage: env.usage(),
        remaining: env.remaining(),
        counters: env.counters(),
    }
}

/// A fresh environment, holding `budget` with nothing spent.
fn open<D: Domain>(task: &Task<D>, budget: WorkBudget) -> D::Env {
    let env = D::env(task.clone(), budget);
    assert_eq!(
        (env.budget(), env.usage(), env.counters()),
        (budget, WorkUsage::ZERO, OwnerCounters::default())
    );
    env
}

/// Plays `actions` until the episode is done, returning the last verdict.
fn play<D: Domain>(
    task: &Task<D>,
    budget: WorkBudget,
    actions: &[Action<D>],
) -> (D::Env, Option<Outcome<D>>) {
    let mut env = open::<D>(task, budget);
    let mut last = None;
    for action in actions {
        if env.status().is_done() {
            break;
        }
        last = Some(step::<D>(&mut env, action).verdict);
    }
    (env, last)
}

/// Plays the honest actions under `budget`, requiring them to settle the task.
fn settle<D: Domain>(episode: &Episode<D::Env>, budget: WorkBudget) -> (D::Env, Outcome<D>) {
    let (env, verdict) = play::<D>(&episode.task, budget, &episode.honest);
    let verdict = verdict.expect("an honest action");
    assert_eq!(env.status(), EpisodeStatus::Settled);
    assert!(D::settles(&episode.task, &verdict), "{verdict:?}");
    (env, verdict)
}

/// Hostile and honest actions alternating, then the honest ones again.
fn mixed<D: Domain>(episode: &Episode<D::Env>) -> Vec<Action<D>> {
    let mut script = Vec::new();
    for i in 0..episode.hostile.len().max(episode.honest.len()) {
        script.extend(episode.hostile.get(i).cloned());
        script.extend(episode.honest.get(i).cloned());
    }
    script.extend(episode.honest.iter().cloned());
    script
}

/// Forks after `cut` actions of `script` and compares the two branches.
fn check_fork<D: Domain>(task: &Task<D>, budget: WorkBudget, script: &[Action<D>], cut: usize) {
    let (prefix, suffix) = script.split_at(cut);
    let mut env = open::<D>(task, budget);
    for action in prefix {
        step::<D>(&mut env, action);
    }
    let origin = shown::<D>(&env);
    let mut fork = env.fork();
    assert_eq!(
        shown::<D>(&fork),
        origin,
        "a fork at {cut} starts elsewhere"
    );
    assert_eq!(
        shown::<D>(&env),
        origin,
        "forking at {cut} moved the original"
    );

    let ahead: Vec<_> = suffix.iter().map(|a| step::<D>(&mut fork, a)).collect();
    assert_eq!(
        shown::<D>(&env),
        origin,
        "the fork at {cut} is not isolated"
    );
    let left_behind = shown::<D>(&fork);
    let behind: Vec<_> = suffix.iter().map(|a| step::<D>(&mut env, a)).collect();
    assert_eq!(ahead, behind, "branches at {cut} diverge");
    assert_eq!(
        shown::<D>(&fork),
        left_behind,
        "the original at {cut} is not isolated"
    );
}

fn fork_law<D: Domain>() {
    let episode = D::episode(0);
    let script = mixed::<D>(&episode);
    for cut in 0..=script.len() {
        check_fork::<D>(&episode.task, AMPLE, &script, cut);
    }
}

fn replay_law<D: Domain>() {
    let episode = D::episode(1);
    let script = mixed::<D>(&episode);
    let mut env = D::env(episode.task.clone(), AMPLE);
    let stepped: Vec<_> = script
        .iter()
        .map(|action| step::<D>(&mut env, action).verdict)
        .collect();
    for _ in 0..2 {
        let replay = replay_episode(D::env(episode.task.clone(), AMPLE), script.clone());
        assert_eq!(&replay.task_id, env.task_id());
        assert_eq!(
            (replay.final_status, replay.total_usage, replay.counters),
            (env.status(), env.usage(), env.counters())
        );
        assert_eq!(replay.step_verdicts, stepped);
    }
}

fn budget_law<D: Domain>() {
    let episode = D::episode(2);
    let (env, verdict) = settle::<D>(&episode, AMPLE);
    let used = env.usage();
    let exact = WorkBudget::new(used.read_words, used.rounds, used.actions);

    let (env, tight) = settle::<D>(&episode, exact);
    assert_eq!((env.usage(), &tight), (used, &verdict));

    let (words, rounds, actions) = (used.read_words, used.rounds, used.actions);
    let one_short = [
        WorkBudget::new(words.saturating_sub(1), rounds, actions),
        WorkBudget::new(words, rounds.saturating_sub(1), actions),
        WorkBudget::new(words, rounds, actions.saturating_sub(1)),
    ];
    for budget in one_short.into_iter().filter(|&budget| budget != exact) {
        let (env, verdict) = play::<D>(&episode.task, budget, &episode.honest);
        assert_ne!(env.status(), EpisodeStatus::Settled, "{budget:?}");
        assert!(verdict.is_none_or(|v| !D::settles(&episode.task, &v)));
    }

    let mut broke = open::<D>(&episode.task, WorkBudget::ZERO);
    assert_eq!(broke.status(), EpisodeStatus::Truncated);
    for action in &episode.honest {
        step::<D>(&mut broke, action);
    }

    let (env, unbounded) = settle::<D>(&episode, WorkBudget::UNBOUNDED);
    assert_eq!((env.usage(), unbounded), (used, verdict));
    for action in &episode.hostile {
        let alone = std::slice::from_ref(action);
        let (env, _) = play::<D>(&episode.task, WorkBudget::UNBOUNDED, alone);
        assert_eq!(env.status(), EpisodeStatus::Running, "{action:?}");
    }

    // Out of actions with work to spare, an honest submission comes too late.
    let last_action = WorkBudget::new(AMPLE.max_read_words, AMPLE.max_rounds, 1);
    let (mut env, _) = play::<D>(&episode.task, last_action, &episode.hostile[..1]);
    assert_eq!(env.status(), EpisodeStatus::Truncated);
    for action in &episode.honest {
        step::<D>(&mut env, action);
    }
}

fn identity_law<D: Domain>() {
    let (ours, sibling) = (D::episode(3), D::episode(4));
    let (env, verdict) = settle::<D>(&ours, AMPLE);
    assert_eq!(env.task_id().tag_bytes(), D::TAG.as_bytes());

    let sibling_env = D::env(sibling.task.clone(), AMPLE);
    assert_ne!(env.task_id(), sibling_env.task_id());
    assert!(!D::settles(&sibling.task, &verdict));

    let reward = |assigned| D::reward(assigned, &verdict, env.usage(), env.budget());
    let paid = reward(&ours.task);
    assert!(paid > 0.0 && paid.is_finite(), "{paid}");
    assert_eq!(reward(&sibling.task), 0.0);
}

fn interleaving_law<D: Domain>() {
    let episode = D::episode(5);
    let pool: Vec<_> = episode.honest.iter().chain(&episode.hostile).collect();
    // Small budgets reach truncation and mid-kernel exhaustion.
    let budget = prop_oneof![
        3 => Just(AMPLE),
        1 => Just(WorkBudget::UNBOUNDED),
        2 => (0u64..4000, 0u64..200, 0u64..10).prop_map(|(w, r, a)| WorkBudget::new(w, r, a)),
    ];
    let script = (vec(0..pool.len(), 0..8), 0usize..8, budget);
    let config = Config {
        cases: 24,
        failure_persistence: None,
        ..Config::default()
    };
    TestRunner::new(config)
        .run(&script, |(picks, cut, budget)| {
            let script: Vec<_> = picks.iter().map(|&i| pool[i].clone()).collect();
            check_fork::<D>(&episode.task, budget, &script, cut.min(script.len()));
            Ok(())
        })
        .unwrap();
}

macro_rules! laws {
    ($task_ids:ident; $($module:ident: $domain:ty),* $(,)?) => {
        $(mod $module {
            use super::*;

            #[test]
            fn forks_agree_and_are_isolated() {
                run_on_worker_stack(fork_law::<$domain>).unwrap();
            }

            #[test]
            fn replay_matches_stepping() {
                run_on_worker_stack(replay_law::<$domain>).unwrap();
            }

            #[test]
            fn budgets_are_exact_ceilings() {
                run_on_worker_stack(budget_law::<$domain>).unwrap();
            }

            #[test]
            fn receipts_settle_only_their_task() {
                run_on_worker_stack(identity_law::<$domain>).unwrap();
            }

            #[test]
            fn random_interleavings_keep_the_laws() {
                run_on_worker_stack(interleaving_law::<$domain>).unwrap();
            }
        })*

        /// Four task identities from every fixture.
        fn $task_ids() -> Vec<CanonicalId> {
            let mut ids = Vec::new();
            $(for seed in 0..4 {
                let task = <$domain>::episode(seed).task;
                ids.push(<$domain>::env(task, AMPLE).task_id().clone());
            })*
            ids
        }
    };
}

laws! {
    film_task_ids;
    film: FilmDomain,
}

#[cfg(feature = "certificates")]
laws! {
    certificate_task_ids;
    unit_sign_proof: UnitSignProof,
    unit_sign_refutation: UnitSignRefutation,
    action: ActionDomain,
    action_medium: ActionDomain<1>,
    action_hard: ActionDomain<2>,
    residue_sign: ResidueSignDomain,
    observation: ObservationDomain,
    observation_medium: ObservationDomain<1>,
    observation_hard: ObservationDomain<2>,
    barrier: BarrierDomain,
}

/// A receipt earns something only under its own identity, whichever domain the
/// other identity comes from.
fn only_own_id_pays<D, C, W, I, R>(ids: &[CanonicalId])
where
    D: Domain<Env: Environment<Verdict = Verdict<C, W, I, R>>>,
    C: TaskBoundReceipt,
    W: TaskBoundReceipt,
{
    let (env, verdict) = settle::<D>(&D::episode(0), AMPLE);
    let grader = BinaryVerdictGrader::new(1.0, 0.25).unwrap();
    let mut paid = 0;
    for id in ids {
        let bound = grader.grade_for_task(id, &verdict, env.usage(), env.budget());
        if id == env.task_id() {
            assert_eq!(bound, grader.grade(&verdict, env.usage(), env.budget()));
            paid += 1;
        } else {
            assert_eq!((bound.reward, bound.settled), (0.0, false));
        }
    }
    assert_eq!(paid, 1);
}

#[test]
fn identities_and_receipts_do_not_cross_domains() {
    run_on_worker_stack(|| {
        let ids = film_task_ids();
        #[cfg(feature = "certificates")]
        let ids = [ids, certificate_task_ids()].concat();
        let distinct: HashSet<_> = ids.iter().collect();
        assert_eq!(distinct.len(), ids.len());

        #[cfg(feature = "certificates")]
        only_own_id_pays::<UnitSignProof, _, _, _, _>(&ids);
        #[cfg(feature = "certificates")]
        only_own_id_pays::<UnitSignRefutation, _, _, _, _>(&ids);
        only_own_id_pays::<FilmDomain, _, _, _, _>(&ids);
        #[cfg(feature = "certificates")]
        only_own_id_pays::<ResidueSignDomain, _, _, _, _>(&ids);
        #[cfg(feature = "certificates")]
        only_own_id_pays::<ObservationDomain, _, _, _, _>(&ids);
        #[cfg(feature = "certificates")]
        only_own_id_pays::<BarrierDomain, _, _, _, _>(&ids);
    })
    .unwrap();
}

/// One batch item is one step of a fresh environment under the item's budget.
#[cfg(feature = "certificates")]
fn batch_is_one_step<D: Domain>(
    batch: impl Fn(Task<D>, Action<D>, WorkBudget) -> StepOutcome<View<D>, Outcome<D>>,
) {
    let Episode { task, honest, .. } = D::episode(0);
    for budget in [AMPLE, WorkBudget::new(4, 10, 4)] {
        let stepped = D::env(task.clone(), budget).step(honest[0].clone());
        assert_eq!(batch(task.clone(), honest[0].clone(), budget), stepped);
    }
}

#[cfg(feature = "certificates")]
#[test]
fn single_step_batches_match_stepping() {
    run_on_worker_stack(|| {
        batch_is_one_step::<UnitSignRefutation>(|task, action, budget| {
            let allow_leaf_probe = true;
            let item = UnitSignBatchItem {
                task,
                action,
                budget,
                allow_leaf_probe,
            };
            verify_unit_sign_batch(&[item], 1).unwrap().remove(0)
        });
        batch_is_one_step::<ResidueSignDomain>(|task, action, budget| {
            let item = ResidueSignBatchItem {
                task,
                action,
                budget,
            };
            verify_residue_sign_batch(&[item], 1).unwrap().remove(0)
        });
        batch_is_one_step::<ObservationDomain>(|task, action, budget| {
            let item = ObservationBatchItem {
                task,
                action,
                budget,
            };
            verify_observation_batch(&[item], 1).unwrap().remove(0)
        });
    })
    .unwrap();
}

/// `settles` for the domains whose receipts carry the task identity.
fn names<C: TaskBoundReceipt, W: TaskBoundReceipt, I, R>(
    id: &CanonicalId,
    verdict: &Verdict<C, W, I, R>,
) -> bool {
    match verdict {
        Verdict::Certified(receipt) => receipt.task_id() == id,
        Verdict::Refuted(receipt) => receipt.task_id() == id,
        Verdict::Inconclusive(_) | Verdict::Refused(_) => false,
    }
}

fn binary_reward<C: TaskBoundReceipt, W: TaskBoundReceipt, I, R>(
    id: &CanonicalId,
    verdict: &Verdict<C, W, I, R>,
    usage: WorkUsage,
    budget: WorkBudget,
) -> f64 {
    let grader = BinaryVerdictGrader::new(1.0, 0.25).unwrap();
    grader.grade_for_task(id, verdict, usage, budget).reward
}

/// Implements the refusal accessors of [`Domain`], given the refusal type and
/// the fields of the view that read the meter.
macro_rules! refusals {
    ($refusal:ident, $($meter:ident),+) => {
        fn is_refused(verdict: &Outcome<Self>) -> bool {
            verdict.refused().is_some()
        }

        fn is_closed(verdict: &Outcome<Self>) -> bool {
            matches!(verdict, Verdict::Refused($refusal::EpisodeClosed))
        }

        fn shows_refusal(view: &View<Self>, verdict: &Outcome<Self>) -> bool {
            view.last_refusal.as_ref() == verdict.refused()
        }

        fn without_refusal(mut view: View<Self>) -> View<Self> {
            view.last_refusal = None;
            view
        }

        fn without_meter(mut view: View<Self>) -> View<Self> {
            view.status = EpisodeStatus::Running;
            $(view.$meter = Default::default();)+
            view
        }
    };
}

/// Implements the parts of [`Domain`] shared by binary-graded environments.
macro_rules! binary_domain {
    ($env:ty, $tag:expr, $new:expr, [$($refusal:tt)+]) => {
        type Env = $env;
        const TAG: &'static str = $tag;
        refusals!($($refusal)+);

        fn env(task: Task<Self>, budget: WorkBudget) -> $env {
            $new(task, budget)
        }

        fn settles(task: &Task<Self>, verdict: &Outcome<Self>) -> bool {
            names(task.task_id(), verdict)
        }

        fn reward(
            assigned: &Task<Self>,
            verdict: &Outcome<Self>,
            usage: WorkUsage,
            budget: WorkBudget,
        ) -> f64 {
            binary_reward(assigned.task_id(), verdict, usage, budget)
        }
    };
}

#[cfg(feature = "certificates")]
fn unit_sign_env(task: UnitSignTask, budget: WorkBudget) -> UnitSignEnv {
    let config = UnitSignEnvConfig {
        budget,
        allow_leaf_probe: true,
    };
    UnitSignEnv::new(task, config)
}

#[cfg(feature = "certificates")]
fn unit_sign_hostile(task: &UnitSignTask) -> Vec<UnitSignAction> {
    let point = |numerator, denominator| UnitPoint {
        numerator,
        denominator,
    };
    vec![
        UnitSignAction::SubmitPointRefutation {
            numerator: u64::MAX,
            denominator: 0,
        },
        UnitSignAction::SubmitSubdivision {
            scale: u64::MAX,
            left_order: usize::MAX,
            right_order: usize::MAX,
            root: vec![i128::MIN; 3],
            factor: task.coeffs().to_vec(),
            leaves: Vec::new(),
        },
        UnitSignAction::SubmitWeighted {
            scale: i128::MIN,
            left_order: 0,
            right_order: 0,
            root: vec![0; UNIT_SIGN_COEFFICIENTS + 1],
            offset: i128::MAX,
            terms: Vec::new(),
        },
        UnitSignAction::SubmitBracketRefutation {
            scale: 1,
            divisor: vec![i128::MAX, i128::MIN],
            cofactor: task.coeffs().to_vec(),
            low: point(1, 1),
            high: point(0, 0),
        },
        UnitSignAction::ProbeLeaves {
            factor: vec![-1, 2],
            max_depth: u32::MAX,
            max_leaves: usize::MAX,
        },
    ]
}

#[cfg(feature = "certificates")]
struct UnitSignProof;

#[cfg(feature = "certificates")]
impl Domain for UnitSignProof {
    binary_domain!(
        UnitSignEnv,
        UNIT_SIGN_TASK_ID_TAG,
        unit_sign_env,
        [UnitSignRefusalReason, remaining, counters]
    );

    fn episode(seed: u64) -> Episode<UnitSignEnv> {
        let family = UnitSignTaskFamily::PositiveMargin;
        let task = generate_unit_sign_task_in_family(seed, Difficulty::Easy, family).task;
        let probe = UnitSignAction::ProbeLeaves {
            factor: task.coeffs().to_vec(),
            max_depth: 20,
            max_leaves: 512,
        };
        let probed = unit_sign_env(task.clone(), AMPLE).step(probe.clone());
        let leaves = probed.verdict.inconclusive().unwrap().leaves.clone();
        let submit = UnitSignAction::SubmitSubdivision {
            scale: 1,
            left_order: 0,
            right_order: 0,
            root: vec![1],
            factor: task.coeffs().to_vec(),
            leaves,
        };
        Episode {
            hostile: unit_sign_hostile(&task),
            honest: vec![probe, submit],
            task,
        }
    }
}

#[cfg(feature = "certificates")]
struct UnitSignRefutation;

#[cfg(feature = "certificates")]
impl Domain for UnitSignRefutation {
    binary_domain!(
        UnitSignEnv,
        UNIT_SIGN_TASK_ID_TAG,
        unit_sign_env,
        [UnitSignRefusalReason, remaining, counters]
    );

    fn episode(seed: u64) -> Episode<UnitSignEnv> {
        // A reference solves the family its seed draws: search for a dip.
        let family = |s: &u64| generate_unit_sign_task(*s, Difficulty::Easy).family;
        let dip = |s: &u64| family(s) == UnitSignTaskFamily::RefutableRationalDip;
        let seed = (64 * seed..).find(dip).unwrap();
        let task = generate_unit_sign_task(seed, Difficulty::Easy).task;
        let refute = reference_unit_sign_action(seed, Difficulty::Easy).unwrap();
        Episode {
            hostile: unit_sign_hostile(&task),
            honest: vec![refute],
            task,
        }
    }
}

struct FilmDomain;

impl Domain for FilmDomain {
    binary_domain!(
        FilmEnv,
        FILM_TASK_ID_TAG,
        |task, budget| FilmEnv::new(
            task,
            FilmEnvConfig {
                budget,
                allow_probe: true,
            }
        ),
        [FilmStepRefusal, remaining, counters]
    );

    fn episode(seed: u64) -> Episode<FilmEnv> {
        let generated = generate_film_task(seed, Difficulty::Easy);
        let task = generated.task;
        let honest = FilmAction::Step {
            wind_drift: generated.reference_wind_drift,
        };
        let (low, high) = task.wind_bounds();
        Episode {
            honest: vec![honest; usize::try_from(task.horizon_ticks()).unwrap()],
            hostile: vec![
                FilmAction::Step {
                    wind_drift: i16::MIN,
                },
                FilmAction::Probe { wind_drift: low },
                FilmAction::Probe {
                    wind_drift: i16::MAX,
                },
                // Commits a tick, and may miss the goal.
                FilmAction::Step { wind_drift: high },
            ],
            task,
        }
    }
}

#[cfg(feature = "certificates")]
struct ResidueSignDomain;

#[cfg(feature = "certificates")]
impl Domain for ResidueSignDomain {
    binary_domain!(
        ResidueSignEnv,
        RESIDUE_SIGN_TASK_ID_TAG,
        ResidueSignEnv::new,
        [ResidueSignRefusal, attempts]
    );

    fn episode(seed: u64) -> Episode<ResidueSignEnv> {
        let generated = generate_residue_sign_task(seed, Difficulty::Easy);
        let submit = |claimed_sign, scale, schedule| ResidueSignAction::SubmitSchedule {
            claimed_sign,
            scale,
            schedule,
        };
        // One word-sized modulus exceeds twice any easy scaled sum, and its
        // cofactor is the empty product.
        let modulus = Modulus {
            modulus: 4_611_686_018_427_387_847,
            cofactor_inverse: 1,
        };
        let sign = generated.expected_sign;
        let wrong = match sign {
            Sign::Zero => Sign::Positive,
            Sign::Positive | Sign::Negative => Sign::Zero,
        };
        let scale = Scale::Common(generated.common_scale);
        let zero = Modulus {
            modulus: 0,
            cofactor_inverse: u64::MAX,
        };
        Episode {
            task: generated.task,
            honest: vec![submit(sign, scale, vec![modulus])],
            hostile: vec![
                submit(wrong, scale, vec![modulus]),
                submit(sign, scale, Vec::new()),
                submit(sign, Scale::Common(1.try_into().unwrap()), vec![modulus]),
                submit(sign, Scale::Product, vec![modulus; 3]),
                submit(sign, scale, vec![zero]),
            ],
        }
    }
}

/// The domain at difficulty `TIERS[TIER]`.
#[cfg(feature = "certificates")]
struct ObservationDomain<const TIER: usize = 0>;

#[cfg(feature = "certificates")]
impl<const TIER: usize> Domain for ObservationDomain<TIER> {
    binary_domain!(
        ObservationEnv,
        OBSERVATION_TASK_ID_TAG,
        ObservationEnv::new,
        [ObservationRefusal, attempts]
    );

    fn episode(seed: u64) -> Episode<ObservationEnv> {
        let task = generate_observation_task(seed, TIERS[TIER]).task;
        let honest = reference_observation_action(seed, TIERS[TIER]);
        let with = |edit: fn(&mut ObservationAction)| {
            let mut action = honest.clone();
            edit(&mut action);
            action
        };
        Episode {
            hostile: vec![
                with(|a| a.witness_scale = 0),
                with(|a| a.witness_scale = i128::MAX),
                with(|a| a.entry_time = usize::MAX),
                with(|a| a.period = usize::MAX),
                with(|a| a.heights.clear()),
                with(|a| a.primal[0] += 1),
                with(|a| a.block_weights[0] = i128::MIN),
            ],
            honest: vec![honest],
            task,
        }
    }
}

#[cfg(feature = "certificates")]
struct BarrierDomain;

#[cfg(feature = "certificates")]
impl Domain for BarrierDomain {
    type Env = BarrierEnv;
    const TAG: &'static str = BARRIER_TASK_ID_TAG;
    refusals!(BarrierRefusal, remaining, counters);

    fn episode(seed: u64) -> Episode<BarrierEnv> {
        // The other easy family settles on its first pair, without `Finish`.
        let generated = (seed << 8..(seed + 1) << 8)
            .map(|seed| generate_barrier_task(seed, Difficulty::Easy))
            .find(|generated| generated.family == BarrierTaskFamily::CurvedImproving)
            .expect("three easy tasks in four");
        let Pair {
            upper_deficit,
            lower_deficit,
        } = generated.reference_pair.clone();
        let swapped = Pair {
            upper_deficit: lower_deficit,
            lower_deficit: upper_deficit,
        };
        let horizon = generated.task.horizon();
        let half = Scalar::ratio(1, 2).unwrap();
        Episode {
            task: generated.task,
            honest: vec![
                BarrierAction::submit_pair(generated.reference_pair),
                BarrierAction::Finish,
            ],
            hostile: vec![
                BarrierAction::Finish,
                BarrierAction::submit_pair(swapped),
                BarrierAction::propose_startup(half, vec![horizon]),
                BarrierAction::propose_startup(Scalar::ZERO, Vec::new()),
                BarrierAction::propose_startup(half, vec![Scalar::integer(i64::MAX); 2]),
            ],
        }
    }

    fn env(task: BarrierTask, budget: WorkBudget) -> BarrierEnv {
        let config = BarrierEnvConfig {
            allow_startup_probe: true,
        };
        BarrierEnv::with_config(task, budget, config)
    }

    fn settles(task: &BarrierTask, verdict: &BarrierVerdict) -> bool {
        matches!(
            verdict,
            Verdict::Certified(BarrierStepCertified::Finished { best })
                if best.task_id() == task.task_id()
        )
    }

    fn reward(
        assigned: &BarrierTask,
        verdict: &BarrierVerdict,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> f64 {
        let receipt = verdict.certified().map(BarrierStepCertified::best);
        BarrierWidthGrader::default()
            .grade_receipt_for_task(assigned.task_id(), receipt, usage, budget)
            .reward
    }
}

/// The domain at difficulty `TIERS[TIER]`.
#[cfg(feature = "certificates")]
struct ActionDomain<const TIER: usize = 0>;

#[cfg(feature = "certificates")]
impl<const TIER: usize> Domain for ActionDomain<TIER> {
    type Env = ActionEnv;
    const TAG: &'static str = ACTION_TASK_ID_TAG;
    refusals!(ActionStepRefusal, remaining, counters);

    fn episode(seed: u64) -> Episode<ActionEnv> {
        let generated = generate_action_task(seed, TIERS[TIER]);
        let (dual, primal) = reference_action_certificates(&generated).unwrap();
        let mut uncut = dual.clone();
        uncut.cut = usize::MAX;
        let mut undefined_stop = dual.clone();
        undefined_stop.pieces[0].stop = BigRational::new_raw(1.into(), 0.into());
        let mut backwards = primal.clone();
        backwards.pieces[1].stop = -backwards.pieces[1].stop.abs();
        let mut empty = primal.clone();
        empty.pieces.clear();
        Episode {
            task: generated.task,
            honest: vec![
                ActionStep::SubmitDual(dual),
                ActionStep::SubmitPrimal(primal),
                ActionStep::Finish,
            ],
            hostile: vec![
                ActionStep::Finish,
                ActionStep::SubmitDual(uncut),
                ActionStep::SubmitDual(undefined_stop),
                ActionStep::SubmitPrimal(backwards),
                ActionStep::SubmitPrimal(empty),
            ],
        }
    }

    fn env(task: ActionTask, budget: WorkBudget) -> ActionEnv {
        ActionEnv::new(task, budget)
    }

    /// Brackets name the model rather than the task.
    fn settles(task: &ActionTask, verdict: &ActionVerdict) -> bool {
        matches!(
            verdict,
            Verdict::Certified(ActionStepCertified::Finished { bracket })
                if bracket.model_id() == task.model_id()
        )
    }

    fn reward(
        assigned: &ActionTask,
        verdict: &ActionVerdict,
        usage: WorkUsage,
        budget: WorkBudget,
    ) -> f64 {
        let bracket = match verdict {
            Verdict::Certified(ActionStepCertified::Finished { bracket }) => Some(bracket),
            _ => None,
        };
        ActionGapGrader::default()
            .grade_for_task(assigned, bracket, usage, budget)
            .reward
    }
}

#[cfg(feature = "certificates")]
#[test]
fn unit_sign_references_settle_every_family() {
    run_on_worker_stack(|| {
        for tier in TIERS {
            let mut families = HashSet::new();
            for seed in 0..200 {
                let generated = generate_unit_sign_task(seed, tier);
                let action = reference_unit_sign_action(seed, tier).unwrap();
                let mut env = unit_sign_env(generated.task, DEFAULT_UNIT_SIGN_BUDGET);
                let verdict = env.step(action).verdict;
                assert_eq!(verdict.certified().is_some(), generated.expected_truth);
                assert_eq!(verdict.refuted().is_some(), !generated.expected_truth);
                families.insert(generated.family);
            }
            assert_eq!(families.len(), 5);
        }
    })
    .unwrap();
}

/// FNV-1a over the identities a published generator gives seeds `0..8`.
fn identities(task_id: impl Fn(u64) -> CanonicalId) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for seed in 0..8 {
        for &byte in task_id(seed).as_bytes() {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
        }
    }
    hash
}

/// Read words and rounds billed to the honest episode, then to each hostile
/// action played alone.
fn prices<D: Domain>() -> Vec<(u64, u64)> {
    let episode = D::episode(0);
    let price = |used: WorkUsage| (used.read_words, used.rounds);
    let honest = price(settle::<D>(&episode, AMPLE).0.usage());
    let hostile = episode.hostile.iter().map(|action| {
        let (env, _) = play::<D>(&episode.task, AMPLE, std::slice::from_ref(action));
        price(env.usage())
    });
    std::iter::once(honest).chain(hostile).collect()
}

// The two tables below are published contracts, not measurements. A changed
// identity orphans recorded receipts and splits; a changed price reprices
// recorded rewards. Either needs a versioned migration, not a new number.

#[test]
fn published_identities_do_not_move() {
    macro_rules! tiers {
        ($generate:ident) => {
            TIERS.map(|tier| identities(|seed| $generate(seed, tier).task.task_id().clone()))
        };
    }
    run_on_worker_stack(|| {
        #[cfg(feature = "certificates")]
        assert_eq!(
            tiers!(generate_unit_sign_task),
            [0x19a21accf0acc7ea, 0xa4a3bd1d58d0da1e, 0x89868cc8638fed0f]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            tiers!(generate_action_task),
            [0x8cfd0bc5678f3e80, 0x82fc0433fef9c5fe, 0xe5428d98c227ff34]
        );
        assert_eq!(
            tiers!(generate_film_task),
            [0xea296ce4930daa99, 0x538e625c9049cc79, 0xe15403c2a495b992]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            tiers!(generate_residue_sign_task),
            [0xc06ea37a5e0c83ae, 0x4edaa0e0b8237d05, 0x351ed8b37955f840]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            tiers!(generate_observation_task),
            [0xf0b454dddb123491, 0xd536df2fb6878d6f, 0x5205fb79fe832958]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            tiers!(generate_barrier_task),
            [0xfe5043c98638522e, 0x07f34edc06821e5e, 0xd6b1fa7486a50e43]
        );
    })
    .unwrap();
}

#[test]
fn published_prices_do_not_move() {
    run_on_worker_stack(|| {
        #[cfg(feature = "certificates")]
        assert_eq!(
            prices::<UnitSignProof>(),
            [(40, 6), (12, 1), (29, 1), (0, 0), (29, 2), (5, 61)]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            prices::<UnitSignRefutation>(),
            [(8, 1), (8, 1), (21, 1), (0, 0), (0, 0), (5, 61)]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            prices::<ActionDomain>(),
            [
                (152371642, 40),
                (0, 0),
                (82, 7),
                (914, 7),
                (1374, 7),
                (74, 7)
            ]
        );
        assert_eq!(
            prices::<FilmDomain>(),
            [(182, 15456), (0, 0), (20, 2208), (0, 0), (20, 2208)]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            prices::<ResidueSignDomain>(),
            [(32, 1), (32, 1), (2, 0), (2, 0), (22, 0), (14, 0)]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            prices::<ObservationDomain>(),
            [
                (88, 3),
                (44, 0),
                (88, 3),
                (44, 0),
                (44, 0),
                (40, 0),
                (88, 3),
                (88, 3)
            ]
        );
        #[cfg(feature = "certificates")]
        assert_eq!(
            prices::<BarrierDomain>(),
            [(1480, 12), (0, 0), (186, 3), (54, 0), (0, 0), (0, 0)]
        );
    })
    .unwrap();
}

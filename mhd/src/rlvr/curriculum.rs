//! Deterministic, integer-exact per-family RLVR curriculum scheduler.
//!
//! Tracks sliding-window verified episode counts independently for all five [`TaskKind`]
//! families, promoting `Easy -> Medium -> Hard` and optionally demoting with hysteresis
//! while issuing monotonic, non-reused indices per `(family, difficulty)` within the
//! split's disjoint 62-bit seed namespace (`derive_split_seed`).

use std::collections::VecDeque;

use super::{
    Difficulty, EpisodeVerdict, EvalSplit, RlvrEnv, RlvrError, TaskKind, VerdictKind,
    derive_split_seed,
    json::{JsonWriter, difficulty_str, task_kind_str},
};

/// Maximum sliding window size admitted by [`CurriculumConfig`].
pub const MAX_CURRICULUM_WINDOW: usize = 256;

const ALL_KINDS: [TaskKind; 5] = [
    TaskKind::AdaptiveWhistler,
    TaskKind::ResistiveControl,
    TaskKind::BranchWitnessSynthesis,
    TaskKind::MaterialWaveDesign,
    TaskKind::StokesShearControl,
];

/// Integer-exact promotion and optional hysteresis demotion thresholds for [`CurriculumScheduler`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CurriculumConfig {
    /// Sliding window length per task family (`1..=MAX_CURRICULUM_WINDOW`).
    pub window_size: usize,
    /// Minimum verified episodes in a full window required to promote (`1..=window_size`).
    pub promote_min_verified: usize,
    /// Optional maximum verified episodes in a full window at or below which difficulty demotes.
    /// When `Some(limit)`, must satisfy `limit < promote_min_verified` to enforce hysteresis.
    pub demote_max_verified: Option<usize>,
}

impl CurriculumConfig {
    /// Validate window bounds and promotion/demotion hysteresis invariants.
    pub fn validate(self) -> Result<(), RlvrError> {
        if self.window_size == 0 || self.window_size > MAX_CURRICULUM_WINDOW {
            return Err(RlvrError::InvalidTask);
        }
        if self.promote_min_verified == 0 || self.promote_min_verified > self.window_size {
            return Err(RlvrError::InvalidTask);
        }
        if let Some(demote) = self.demote_max_verified
            && demote >= self.promote_min_verified
        {
            return Err(RlvrError::InvalidTask);
        }
        Ok(())
    }
}

/// Outcome returned by [`CurriculumScheduler::record_outcome`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CurriculumTransition {
    /// Task family remained at its current difficulty tier.
    Unchanged(Difficulty),
    /// Task family mastered a full window and promoted to a harder difficulty tier.
    Promoted {
        /// Prior difficulty tier.
        from: Difficulty,
        /// Newly active difficulty tier.
        to: Difficulty,
    },
    /// Task family dropped at or below the hysteresis floor and demoted to an easier tier.
    Demoted {
        /// Prior difficulty tier.
        from: Difficulty,
        /// Newly active difficulty tier.
        to: Difficulty,
    },
    /// Completed episode came from a prior difficulty tier after a promotion or demotion and
    /// was ignored so stale completions cannot prematurely advance or demote the active tier.
    StaleIgnored {
        /// Difficulty tier of the completed episode.
        episode_difficulty: Difficulty,
        /// Currently active difficulty tier for the family.
        active_difficulty: Difficulty,
    },
}

/// Snapshot of one task family's current curriculum state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FamilyCurriculumStatus {
    /// Task family.
    pub kind: TaskKind,
    /// Currently active difficulty tier.
    pub difficulty: Difficulty,
    /// Episodes currently held in the sliding window (`0..=window_size`).
    pub window_filled: usize,
    /// Verified episodes inside the active sliding window.
    pub window_verified: usize,
    /// Total non-cancelled episodes recorded across the lifetime of this scheduler.
    pub episodes_recorded: u64,
    /// Total verified episodes recorded across the lifetime of this scheduler.
    pub verified_total: u64,
    /// Number of difficulty promotions performed.
    pub promotions: u32,
    /// Number of difficulty demotions performed.
    pub demotions: u32,
}

#[derive(Clone, Debug)]
struct FamilyTrack {
    difficulty: Difficulty,
    window: VecDeque<bool>,
    window_verified: usize,
    next_index: [u64; 3],
    generation: u64,
    episodes_recorded: u64,
    verified_total: u64,
    promotions: u32,
    demotions: u32,
}

impl FamilyTrack {
    fn new(window_size: usize) -> Result<Self, RlvrError> {
        let mut window = VecDeque::new();
        window
            .try_reserve_exact(window_size)
            .map_err(|_| RlvrError::Allocation)?;
        Ok(Self {
            difficulty: Difficulty::Easy,
            window,
            window_verified: 0,
            next_index: [0; 3],
            generation: 0,
            episodes_recorded: 0,
            verified_total: 0,
            promotions: 0,
            demotions: 0,
        })
    }

    fn clear_window(&mut self) {
        self.window.clear();
        self.window_verified = 0;
    }
}

/// Deterministic, split-safe per-family RLVR curriculum scheduler.
#[derive(Clone, Debug)]
pub struct CurriculumScheduler {
    split: EvalSplit,
    config: CurriculumConfig,
    tracks: [FamilyTrack; 5],
}

impl CurriculumScheduler {
    /// Create a new curriculum scheduler for `split` starting every family at [`Difficulty::Easy`].
    pub fn new(split: EvalSplit, config: CurriculumConfig) -> Result<Self, RlvrError> {
        config.validate()?;
        let tracks = [
            FamilyTrack::new(config.window_size)?,
            FamilyTrack::new(config.window_size)?,
            FamilyTrack::new(config.window_size)?,
            FamilyTrack::new(config.window_size)?,
            FamilyTrack::new(config.window_size)?,
        ];
        Ok(Self {
            split,
            config,
            tracks,
        })
    }

    /// Configured disjoint evaluation split used for seed derivation.
    pub const fn split(&self) -> EvalSplit {
        self.split
    }

    /// Active integer-exact curriculum thresholds.
    pub const fn config(&self) -> CurriculumConfig {
        self.config
    }

    /// Current difficulty tier for `kind`.
    pub fn difficulty(&self, kind: TaskKind) -> Difficulty {
        self.tracks[usize::from(kind.tag())].difficulty
    }

    /// Inspect the current curriculum status snapshot for `kind`.
    pub fn status(&self, kind: TaskKind) -> FamilyCurriculumStatus {
        let t = &self.tracks[usize::from(kind.tag())];
        FamilyCurriculumStatus {
            kind,
            difficulty: t.difficulty,
            window_filled: t.window.len(),
            window_verified: t.window_verified,
            episodes_recorded: t.episodes_recorded,
            verified_total: t.verified_total,
            promotions: t.promotions,
            demotions: t.demotions,
        }
    }

    /// Allocate the next monotonic, non-reused `(difficulty, index, seed)` triple for `kind`
    /// within the configured split's disjoint 62-bit seed namespace.
    pub fn next_episode(&mut self, kind: TaskKind) -> Result<(Difficulty, u64, u64), RlvrError> {
        let track = &mut self.tracks[usize::from(kind.tag())];
        let diff = track.difficulty;
        let slot = &mut track.next_index[usize::from(diff.tag())];
        let index = *slot;
        let next = index.checked_add(1).ok_or(RlvrError::InvalidTask)?;
        let seed = derive_split_seed(self.split, kind, diff, index);
        *slot = next;
        Ok((diff, index, seed))
    }

    /// Construct the next split-safe [`RlvrEnv`] for `kind` at its active curriculum tier.
    pub fn next_env(&mut self, kind: TaskKind) -> Result<RlvrEnv, RlvrError> {
        let (diff, index, seed, _gen) = self.peek_next_episode(kind)?;
        let env = RlvrEnv::from_seed(kind, diff, seed)?;
        self.commit_next_episode(kind, diff, index);
        Ok(env)
    }

    pub(super) fn peek_next_episode(
        &self,
        kind: TaskKind,
    ) -> Result<(Difficulty, u64, u64, u64), RlvrError> {
        let track = &self.tracks[usize::from(kind.tag())];
        let diff = track.difficulty;
        let index = track.next_index[usize::from(diff.tag())];
        let _ = index.checked_add(1).ok_or(RlvrError::InvalidTask)?;
        let seed = derive_split_seed(self.split, kind, diff, index);
        Ok((diff, index, seed, track.generation))
    }

    pub(super) fn commit_next_episode(
        &mut self,
        kind: TaskKind,
        diff: Difficulty,
        expected_index: u64,
    ) {
        let slot = &mut self.tracks[usize::from(kind.tag())].next_index[usize::from(diff.tag())];
        debug_assert_eq!(*slot, expected_index);
        *slot = expected_index + 1;
    }

    /// Preview recording an episode outcome tagged with `issued_generation` without mutating state.
    ///
    /// Rejects stale outcomes whose generation does not match the family's current transition
    /// generation (preventing ABA credit across promote-then-demote cycles).
    pub(super) fn preview_outcome_with_generation(
        &self,
        kind: TaskKind,
        episode_difficulty: Difficulty,
        issued_generation: u64,
        verdict: &EpisodeVerdict,
    ) -> Result<(CurriculumTransition, FamilyCurriculumStatus), RlvrError> {
        if matches!(verdict.verdict, VerdictKind::Cancelled) {
            return Err(RlvrError::CancelledTranscript);
        }
        let track = &self.tracks[usize::from(kind.tag())];
        let mut status = self.status(kind);
        if issued_generation != track.generation || episode_difficulty != track.difficulty {
            return Ok((
                CurriculumTransition::StaleIgnored {
                    episode_difficulty,
                    active_difficulty: track.difficulty,
                },
                status,
            ));
        }

        let verified = verdict.verified;
        let mut window_verified = track.window_verified;
        let window_filled = if track.window.len() == self.config.window_size {
            if track.window.front().copied().unwrap_or(false) {
                window_verified -= 1;
            }
            self.config.window_size
        } else {
            track.window.len() + 1
        };
        if verified {
            window_verified += 1;
            status.verified_total = status.verified_total.saturating_add(1);
        }
        status.episodes_recorded = status.episodes_recorded.saturating_add(1);

        if window_filled >= self.config.window_size {
            if window_verified >= self.config.promote_min_verified
                && let Some(harder) = next_harder(track.difficulty)
            {
                let from = track.difficulty;
                status.difficulty = harder;
                status.window_filled = 0;
                status.window_verified = 0;
                status.promotions = status.promotions.saturating_add(1);
                return Ok((CurriculumTransition::Promoted { from, to: harder }, status));
            }
            if let Some(demote_max) = self.config.demote_max_verified
                && window_verified <= demote_max
                && let Some(easier) = next_easier(track.difficulty)
            {
                let from = track.difficulty;
                status.difficulty = easier;
                status.window_filled = 0;
                status.window_verified = 0;
                status.demotions = status.demotions.saturating_add(1);
                return Ok((CurriculumTransition::Demoted { from, to: easier }, status));
            }
        }

        status.window_filled = window_filled;
        status.window_verified = window_verified;
        Ok((CurriculumTransition::Unchanged(track.difficulty), status))
    }

    pub(super) fn record_outcome_with_generation(
        &mut self,
        kind: TaskKind,
        episode_difficulty: Difficulty,
        issued_generation: u64,
        verdict: &EpisodeVerdict,
    ) -> Result<CurriculumTransition, RlvrError> {
        if matches!(verdict.verdict, VerdictKind::Cancelled) {
            return Err(RlvrError::CancelledTranscript);
        }
        let track = &self.tracks[usize::from(kind.tag())];
        if issued_generation != track.generation || episode_difficulty != track.difficulty {
            return Ok(CurriculumTransition::StaleIgnored {
                episode_difficulty,
                active_difficulty: track.difficulty,
            });
        }
        self.record_outcome(kind, episode_difficulty, verdict)
    }

    /// Record a completed episode verdict for `(kind, episode_difficulty)` and apply exact window
    /// promotion/demotion rules.
    ///
    /// Pass `env.task().difficulty` (or the difficulty returned by [`Self::next_episode`]) as
    /// `episode_difficulty`. If the family has already promoted or demoted to a different tier
    /// since the episode was issued, returns [`CurriculumTransition::StaleIgnored`] without
    /// mutating the active window or counters. Rejects cancelled episodes (`VerdictKind::Cancelled`)
    /// with [`RlvrError::CancelledTranscript`] so external cancellation cannot skew curriculum
    /// mastery or trigger spurious demotion.
    pub fn record_outcome(
        &mut self,
        kind: TaskKind,
        episode_difficulty: Difficulty,
        verdict: &EpisodeVerdict,
    ) -> Result<CurriculumTransition, RlvrError> {
        if matches!(verdict.verdict, VerdictKind::Cancelled) {
            return Err(RlvrError::CancelledTranscript);
        }
        let track = &mut self.tracks[usize::from(kind.tag())];
        if episode_difficulty != track.difficulty {
            return Ok(CurriculumTransition::StaleIgnored {
                episode_difficulty,
                active_difficulty: track.difficulty,
            });
        }
        let verified = verdict.verified;
        if track.window.len() == self.config.window_size
            && let Some(evicted) = track.window.pop_front()
            && evicted
        {
            track.window_verified -= 1;
        }
        track.window.push_back(verified);
        if verified {
            track.window_verified += 1;
            track.verified_total = track.verified_total.saturating_add(1);
        }
        track.episodes_recorded = track.episodes_recorded.saturating_add(1);

        if track.window.len() < self.config.window_size {
            return Ok(CurriculumTransition::Unchanged(track.difficulty));
        }

        if track.window_verified >= self.config.promote_min_verified
            && let Some(harder) = next_harder(track.difficulty)
        {
            let from = track.difficulty;
            track.difficulty = harder;
            track.generation = track.generation.wrapping_add(1);
            track.promotions = track.promotions.saturating_add(1);
            track.clear_window();
            return Ok(CurriculumTransition::Promoted { from, to: harder });
        }

        if let Some(demote_max) = self.config.demote_max_verified
            && track.window_verified <= demote_max
            && let Some(easier) = next_easier(track.difficulty)
        {
            let from = track.difficulty;
            track.difficulty = easier;
            track.generation = track.generation.wrapping_add(1);
            track.demotions = track.demotions.saturating_add(1);
            track.clear_window();
            return Ok(CurriculumTransition::Demoted { from, to: easier });
        }

        Ok(CurriculumTransition::Unchanged(track.difficulty))
    }

    /// Serialize the full per-family curriculum status into strict RFC 8259 JSON.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let mut w = JsonWriter::new(512)?;
        write_curriculum_status(&mut w, self)?;
        Ok(w.finish())
    }
}

pub(super) fn write_curriculum_status(
    w: &mut JsonWriter,
    sched: &CurriculumScheduler,
) -> Result<(), RlvrError> {
    write_curriculum_status_with_override(w, sched, None)
}

pub(super) fn write_curriculum_status_with_override(
    w: &mut JsonWriter,
    sched: &CurriculumScheduler,
    override_family: Option<FamilyCurriculumStatus>,
) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "split")?;
    w.write_str(sched.split.as_str())?;
    w.write_key(&mut first, "window_size")?;
    w.write_u64(sched.config.window_size as u64)?;
    w.write_key(&mut first, "promote_min_verified")?;
    w.write_u64(sched.config.promote_min_verified as u64)?;
    w.write_key(&mut first, "demote_max_verified")?;
    match sched.config.demote_max_verified {
        Some(d) => w.write_u64(d as u64)?,
        None => w.write_null()?,
    }
    w.write_key(&mut first, "families")?;
    w.push_char('[')?;
    for (i, kind) in ALL_KINDS.into_iter().enumerate() {
        if i > 0 {
            w.push_char(',')?;
        }
        let st = match override_family {
            Some(ov) if ov.kind == kind => ov,
            _ => sched.status(kind),
        };
        w.push_char('{')?;
        let mut f = true;
        w.write_key(&mut f, "kind")?;
        w.write_str(task_kind_str(st.kind))?;
        w.write_key(&mut f, "difficulty")?;
        w.write_str(difficulty_str(st.difficulty))?;
        w.write_key(&mut f, "window_filled")?;
        w.write_u64(st.window_filled as u64)?;
        w.write_key(&mut f, "window_verified")?;
        w.write_u64(st.window_verified as u64)?;
        w.write_key(&mut f, "episodes_recorded")?;
        w.write_u64(st.episodes_recorded)?;
        w.write_key(&mut f, "verified_total")?;
        w.write_u64(st.verified_total)?;
        w.write_key(&mut f, "promotions")?;
        w.write_u64(u64::from(st.promotions))?;
        w.write_key(&mut f, "demotions")?;
        w.write_u64(u64::from(st.demotions))?;
        w.push_char('}')?;
    }
    w.push_char(']')?;
    w.push_char('}')
}

const fn next_harder(diff: Difficulty) -> Option<Difficulty> {
    match diff {
        Difficulty::Easy => Some(Difficulty::Medium),
        Difficulty::Medium => Some(Difficulty::Hard),
        Difficulty::Hard => None,
    }
}

const fn next_easier(diff: Difficulty) -> Option<Difficulty> {
    match diff {
        Difficulty::Easy => None,
        Difficulty::Medium => Some(Difficulty::Easy),
        Difficulty::Hard => Some(Difficulty::Medium),
    }
}

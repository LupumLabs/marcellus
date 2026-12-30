//! Deterministic batched and parallel RLVR environment runner (`VecEnv`).

use std::{sync::Mutex, thread};

use super::{
    Action, Difficulty, EpisodeVerdict, MAX_TRANSCRIPT_ACTIONS, Observation, RlvrEnv, RlvrError,
    StepOutcome, TaskKind, Transcript,
};

/// Maximum number of environments admitted in a single [`VecEnv`].
pub const MAX_VEC_ENVS: usize = 256;

/// Batched RLVR environment runner supporting GRPO sibling branching and deterministic thread stepping.
#[derive(Debug)]
pub struct VecEnv {
    envs: Vec<RlvrEnv>,
}

impl VecEnv {
    /// Construct a batch of environments from a slice of deterministic seeds.
    pub fn from_seeds(
        kind: TaskKind,
        difficulty: Difficulty,
        seeds: &[u64],
    ) -> Result<Self, RlvrError> {
        if seeds.is_empty() || seeds.len() > MAX_VEC_ENVS {
            return Err(RlvrError::BatchSize {
                count: seeds.len(),
                max: MAX_VEC_ENVS,
            });
        }
        let mut envs = Vec::new();
        envs.try_reserve_exact(seeds.len())
            .map_err(|_| RlvrError::Allocation)?;
        for &seed in seeds {
            envs.push(RlvrEnv::from_seed(kind, difficulty, seed)?);
        }
        Ok(Self { envs })
    }

    /// Fork `group_size` independent sibling environments from `base`, sharing `Arc<HallCtModel>`.
    ///
    /// Designed for GRPO, RLOO, best-of-N, and tree-search rollouts branching from an identical state.
    pub fn fork_group(base: &RlvrEnv, group_size: usize) -> Result<Self, RlvrError> {
        if group_size == 0 || group_size > MAX_VEC_ENVS {
            return Err(RlvrError::BatchSize {
                count: group_size,
                max: MAX_VEC_ENVS,
            });
        }
        let mut envs = Vec::new();
        envs.try_reserve_exact(group_size)
            .map_err(|_| RlvrError::Allocation)?;
        for _ in 0..group_size {
            envs.push(base.fork()?);
        }
        Ok(Self { envs })
    }

    /// Number of environments in this batch.
    pub fn len(&self) -> usize {
        self.envs.len()
    }

    /// Return `true` iff the batch contains zero environments.
    pub fn is_empty(&self) -> bool {
        self.envs.is_empty()
    }

    /// Inspect all environments in index order.
    pub fn envs(&self) -> &[RlvrEnv] {
        &self.envs
    }

    /// Mutably borrow all environments in index order.
    pub fn envs_mut(&mut self) -> &mut [RlvrEnv] {
        &mut self.envs
    }

    /// Reset every environment in place and return initial observations in index order.
    pub fn reset_all(&mut self) -> Result<Vec<Observation>, RlvrError> {
        let mut out = Vec::new();
        out.try_reserve_exact(self.envs.len())
            .map_err(|_| RlvrError::Allocation)?;
        for env in &mut self.envs {
            out.push(env.reset()?);
        }
        Ok(out)
    }

    /// Step all environments with one action per lane, using up to `max_threads` worker threads.
    ///
    /// Preflights batch length, nested action resource caps, transcript capacities, and all
    /// output storage before mutating any lane so preflight errors fail atomically regardless
    /// of `max_threads`. Returns one ordered `Result<StepOutcome, RlvrError>` per lane so a
    /// runtime error on one lane never discards successful transitions on sibling lanes; an
    /// unexpected worker panic still surfaces as [`RlvrError::WorkerPanicked`] after joining
    /// all spawned threads (sibling lanes may already have advanced).
    /// If the operating system refuses to spawn additional threads, remaining chunks execute
    /// inline on the calling thread without panicking. Results are strictly deterministic and
    /// bit-identical regardless of `max_threads`.
    pub fn step_batch(
        &mut self,
        actions: Vec<Action>,
        max_threads: usize,
    ) -> Result<Vec<Result<StepOutcome, RlvrError>>, RlvrError> {
        if actions.len() != self.envs.len() {
            return Err(RlvrError::BatchMismatch {
                expected: self.envs.len(),
                actual: actions.len(),
            });
        }
        // Atomic preflight across all lanes before mutating any environment.
        for (env, action) in self.envs.iter().zip(&actions) {
            action.check_resource_caps()?;
            if env.recorded_action_count() >= MAX_TRANSCRIPT_ACTIONS {
                return Err(RlvrError::TranscriptFull);
            }
        }

        let count = self.envs.len();
        let workers = super::effective_worker_count(max_threads, count);

        // Pre-reserve final flattened output buffer before any lane mutates.
        let mut out = Vec::new();
        out.try_reserve_exact(count)
            .map_err(|_| RlvrError::Allocation)?;

        if workers <= 1 {
            for (env, action) in self.envs.iter_mut().zip(actions) {
                out.push(env.step(action));
            }
            return Ok(out);
        }

        let chunk_size = count.div_ceil(workers);
        let mut action_iter = actions.into_iter();
        let mut action_chunks: Vec<Vec<Action>> = Vec::new();
        action_chunks
            .try_reserve_exact(workers)
            .map_err(|_| RlvrError::Allocation)?;
        for _ in 0..workers {
            let remaining = action_iter.len().min(chunk_size);
            if remaining == 0 {
                break;
            }
            let mut chunk = Vec::new();
            chunk
                .try_reserve_exact(remaining)
                .map_err(|_| RlvrError::Allocation)?;
            chunk.extend(action_iter.by_ref().take(remaining));
            action_chunks.push(chunk);
        }

        let num_chunks = action_chunks.len();
        let mut chunk_results: Vec<Vec<Result<StepOutcome, RlvrError>>> = Vec::new();
        chunk_results
            .try_reserve_exact(num_chunks)
            .map_err(|_| RlvrError::Allocation)?;

        let mut env_chunks: Vec<&mut [RlvrEnv]> = Vec::new();
        env_chunks
            .try_reserve_exact(num_chunks)
            .map_err(|_| RlvrError::Allocation)?;
        env_chunks.extend(self.envs.chunks_mut(chunk_size));

        type LaneRes = Result<StepOutcome, RlvrError>;
        type ChunkWork<'a> = (&'a mut [RlvrEnv], Vec<Action>, Vec<LaneRes>);

        // Pre-allocate per-chunk output vectors and wrap each chunk once so a failed OS thread
        // spawn cleanly hands ownership back for inline execution with zero post-mutation alloc.
        let mut work_slots: Vec<Mutex<Option<ChunkWork<'_>>>> = Vec::new();
        work_slots
            .try_reserve_exact(num_chunks)
            .map_err(|_| RlvrError::Allocation)?;
        for (env_chunk, act_chunk) in env_chunks.into_iter().zip(action_chunks) {
            let mut local_out = Vec::new();
            local_out
                .try_reserve_exact(act_chunk.len())
                .map_err(|_| RlvrError::Allocation)?;
            work_slots.push(Mutex::new(Some((env_chunk, act_chunk, local_out))));
        }

        enum Slot<'scope> {
            Spawned(thread::ScopedJoinHandle<'scope, Vec<LaneRes>>),
            Inline(Vec<LaneRes>),
        }

        let scope_res: Result<(), RlvrError> = thread::scope(|scope| {
            let mut slots: Vec<Slot<'_>> = Vec::new();
            slots
                .try_reserve_exact(num_chunks.saturating_sub(1))
                .map_err(|_| RlvrError::Allocation)?;

            let mut spawn_exhausted = false;
            // Spawn workers for chunks 1..num_chunks first so chunk 0 executes concurrently on the caller thread.
            for work in work_slots.iter().skip(1) {
                if spawn_exhausted {
                    let (env_chunk, act_chunk, local_out) = work
                        .lock()
                        .expect("uncontended slot")
                        .take()
                        .expect("work item present");
                    slots.push(Slot::Inline(step_chunk(env_chunk, act_chunk, local_out)));
                    continue;
                }
                match thread::Builder::new().spawn_scoped(scope, move || {
                    let (env_chunk, act_chunk, local_out) = work
                        .lock()
                        .expect("uncontended slot")
                        .take()
                        .expect("work item present");
                    step_chunk(env_chunk, act_chunk, local_out)
                }) {
                    Ok(handle) => slots.push(Slot::Spawned(handle)),
                    Err(_) => {
                        spawn_exhausted = true;
                        let (env_chunk, act_chunk, local_out) = work
                            .lock()
                            .expect("uncontended slot")
                            .take()
                            .expect("work item present");
                        slots.push(Slot::Inline(step_chunk(env_chunk, act_chunk, local_out)));
                    }
                }
            }

            let (env0, act0, out0) = work_slots[0]
                .lock()
                .expect("uncontended slot")
                .take()
                .expect("chunk 0 present");
            chunk_results.push(step_chunk(env0, act0, out0));

            let mut any_panic = false;
            for slot in slots {
                match slot {
                    Slot::Spawned(handle) => match handle.join() {
                        Ok(res) => chunk_results.push(res),
                        Err(_) => any_panic = true,
                    },
                    Slot::Inline(res) => chunk_results.push(res),
                }
            }
            if any_panic {
                return Err(RlvrError::WorkerPanicked);
            }
            Ok(())
        });
        scope_res?;

        for res in chunk_results {
            out.extend(res);
        }
        Ok(out)
    }

    /// Collect current [`EpisodeVerdict`] records for every lane in index order.
    pub fn verdicts(&self) -> Vec<EpisodeVerdict> {
        self.envs.iter().map(RlvrEnv::verdict).collect()
    }

    /// Export canonical [`Transcript`] records for every lane in index order.
    pub fn transcripts(&self) -> Result<Vec<Transcript>, RlvrError> {
        let mut out = Vec::new();
        out.try_reserve_exact(self.envs.len())
            .map_err(|_| RlvrError::Allocation)?;
        for env in &self.envs {
            out.push(env.transcript()?);
        }
        Ok(out)
    }
}

fn step_chunk(
    env_chunk: &mut [RlvrEnv],
    act_chunk: Vec<Action>,
    mut out: Vec<Result<StepOutcome, RlvrError>>,
) -> Vec<Result<StepOutcome, RlvrError>> {
    for (env, action) in env_chunk.iter_mut().zip(act_chunk) {
        out.push(env.step(action));
    }
    out
}

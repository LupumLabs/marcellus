import Navier.HangingFaceFluxSource.RT0Episode.Liveness

/-! The west amount along runs of the native episode API.

Admission fixes the coarse cell of every installed candidate to the origin's west parent
(`StartedRequest.coarse`), and a run never changes its parents. Each committed tick therefore
moves `4 * netWord origin.west` amount words out of the west cell, and the other returns of a
run change neither the west amount nor the clock. `Reach.west_affine`: on every owner of a run,
the west amount is the origin's west amount less `4 * netWord origin.west` times the clock.
`Reach.drain_ticks`: when `netWord origin.west` is positive, the clock of every owner of a run
is at most the origin's west amount divided by `4 * netWord origin.west`.
`Reach.step_refuses_drained`: a step with remaining work on a live owner of a run whose west
amount is below `4 * netWord origin.west` refuses with `AmountRange`.

Controls. `drain_replay_dead`: a run from `drainInput` (west parent net `2`, west amount `8`)
fires at tick one and closes with west amount `0` and east amount `20`. The same repair reopens
that closed cut with a singleton band and threshold `6`, and the next step refuses with
`AmountRange`; a step on the owner returned by each successful reopen of that closed cut refuses
with `AmountRange`. `zero_field_ticks`: from `zeroInput` (zero parents, zero field, west amount
`0`) a run reaches clock `29` with west amount `0` there. With west parent net zero the
bound of `Reach.drain_ticks` would read clock at most zero, since integer division by zero is
zero, so its positive-net hypothesis cannot be dropped. -/

open Aeneas Aeneas.Std Result WP
open NavierRt0RepairSource

namespace Navier.HangingFaceFluxSource.RT0Episode

open RT0Repair (netWord)

set_option autoImplicit false

/-- The west amount an owner in this phase carries. -/
def Phase.westAmount : Phase → U32
  | .live _ e => e.state.cut.amounts.coarse
  | .fired _ ev => ev.state.cut.amounts.coarse
  | .closed c => c.west_amount

/-- The installed candidate of a live owner has the coarse faces of its window's west parent. -/
theorem Live.coarse_west {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (h : Live input live) : live.state.repair.request.candidate.coarse = input.west :=
  h.request.coarse h.admitted

/-- Each `Next` step from a phase that satisfies its invariant keeps the west amount affine in
the clock with slope `-4 * netWord origin.west`. -/
theorem Next.west_affine {origin : episode.Rt0EpisodeInput} {released released' cost : ℕ}
    {phase phase' : Phase} (good : phase.Good origin released)
    (affine : (phase.westAmount.val : ℤ) =
      origin.west_amount.val - 4 * netWord origin.west * phase.tick.val)
    (step : Next (released, phase) cost (released', phase')) :
    (phase'.westAmount.val : ℤ) =
      origin.west_amount.val - 4 * netWord origin.west * phase'.tick.val := by
  cases step with
  | advance returned =>
    obtain ⟨c, h⟩ := good
    have spec := step_spec _ h.tick_bound
    rw [returned, WP.spec_ok] at spec
    cases spec with
    | advanced _ transported _ nextTick =>
      have coarse := transported.1
      rw [h.coarse_west, c.west] at coarse
      simp only [Phase.westAmount, Phase.tick] at affine ⊢
      rw [coarse, affine, nextTick]
      push_cast
      ring
  | stepRefused returned =>
    obtain ⟨_, h⟩ := good
    have spec := step_spec _ h.tick_bound
    rw [returned, WP.spec_ok] at spec
    cases spec <;> exact affine
  | narrowed returned =>
    obtain ⟨_, _, _, _, rfl⟩ := narrow_guard_accepts_iff.mp returned
    exact affine
  | narrowRefused returned =>
    rw [narrow_refused_owner returned]
    exact affine
  | fire returned =>
    obtain ⟨c, h⟩ := good
    have spec := step_spec _ h.tick_bound
    rw [returned, WP.spec_ok] at spec
    cases spec with
    | fired _ transported _ _ nextTick =>
      have coarse := transported.1
      rw [h.coarse_west, c.west] at coarse
      simp only [Phase.westAmount, Phase.tick] at affine ⊢
      rw [coarse, affine, nextTick]
      push_cast
      ring
  | closeRefused returned =>
    obtain ⟨shape, _⟩ := close_refused returned
    simp only [Phase.westAmount, Phase.tick] at affine ⊢
    rw [shape]
    exact affine
  | close returned =>
    cases close_sound returned with
    | closed => exact affine
  | reopenRefused returned =>
    obtain ⟨owner, _⟩ := reopen_refused returned
    simp only [Phase.westAmount, Phase.tick] at affine ⊢
    rw [owner]
    exact affine
  | @reopen _ closed window _ returned =>
    have spec := reopen_spec closed window
    rw [returned, WP.spec_ok] at spec
    simp only [Phase.westAmount, Phase.tick] at affine ⊢
    rw [spec.cut.west, spec.cut.tick]
    exact affine

/-- Every owner of a run carries the origin's west amount less `4 * netWord origin.west`
times its clock. -/
theorem Reach.west_affine {origin : episode.Rt0EpisodeInput} {released : ℕ} {phase : Phase}
    (reach : Reach origin released phase) :
    (phase.westAmount.val : ℤ) =
      origin.west_amount.val - 4 * netWord origin.west * phase.tick.val := by
  induction reach with
  | @start live returned =>
    have h := startup_sound returned
    simp only [Phase.westAmount, Phase.tick]
    rw [h.cut.west, h.cut.tick]
    simp
  | next prior step ih => exact Next.west_affine prior.good ih step

/-- With a positive west parent net, the clock of every owner of a run is at most the origin's
west amount divided by `4 * netWord origin.west`. -/
theorem Reach.drain_ticks {origin : episode.Rt0EpisodeInput} {released : ℕ} {phase : Phase}
    (reach : Reach origin released phase) (positive : 0 < netWord origin.west) :
    (phase.tick.val : ℤ) ≤ origin.west_amount.val / (4 * netWord origin.west) := by
  have affine := reach.west_affine
  have nonneg : (0 : ℤ) ≤ phase.westAmount.val := Int.natCast_nonneg _
  rw [Int.le_ediv_iff_mul_le (by omega)]
  nlinarith

/-- A step with remaining work on a live owner of a run whose west amount is below
`4 * netWord origin.west` refuses with `AmountRange`. -/
theorem Reach.step_refuses_drained {origin : episode.Rt0EpisodeInput} {released : ℕ}
    {input : episode.Rt0EpisodeInput} {live : episode.Rt0Episode}
    (reach : Reach origin released (.live input live))
    (credit : 0 < live.state.work.remaining.val)
    (drained : (live.state.cut.amounts.coarse.val : ℤ) < 4 * netWord origin.west) :
    ∃ restart, episode.step_rt0_episode live = ok (.Refused restart .AmountRange) := by
  obtain ⟨c, h⟩ := reach.good
  have coarse : live.state.repair.request.candidate.coarse = origin.west :=
    h.coarse_west.trans c.west
  obtain ⟨progress, returned, sound⟩ := spec_imp_exists (step_spec live h.tick_bound)
  rw [returned]
  have low {trial : episode.Rt0Amounts}
      (transported : AdvancesAmounts live.state.repair.request.candidate live.state.cut.amounts
        trial) : False := by
    have moved := transported.1
    rw [coarse] at moved
    have nonneg : (0 : ℤ) ≤ trial.coarse.val := Int.natCast_nonneg _
    omega
  cases sound with
  | exhausted empty =>
    have zero : live.state.work.remaining.val = 0 := by rw [empty]; rfl
    omega
  | amountRange => exact ⟨_, rfl⟩
  | depositRange _ transported => exact (low transported).elim
  | advanced _ transported => exact (low transported).elim
  | fired _ transported => exact (low transported).elim

/-! ## The drain control -/

def drainWest : leaf.Rt0Faces := ⟨0#i32, 2#i32, 0#i32, 0#i32⟩

def drainEast : leaf.Rt0Faces := ⟨2#i32, 0#i32, 0#i32, 0#i32⟩

def drainTarget : leaf.Rt0Patch :=
  ⟨drainWest, ⟨2#i32, 1#i32, 0#i32, 0#i32⟩, ⟨1#i32, 0#i32, 0#i32, 0#i32⟩,
    ⟨1#i32, 0#i32, 0#i32, 0#i32⟩, ⟨2#i32, 1#i32, 0#i32, 0#i32⟩⟩

/-- The interior words of the target with lower-right north and upper-right south set to one. -/
def drainCandidate : leaf.Rt0Patch :=
  ⟨drainWest, ⟨2#i32, 1#i32, 0#i32, 0#i32⟩, ⟨1#i32, 0#i32, 0#i32, 1#i32⟩,
    ⟨1#i32, 0#i32, 1#i32, 0#i32⟩, ⟨2#i32, 1#i32, 0#i32, 0#i32⟩⟩

def drainSources : episode.Rt0FineSources := ⟨(-2)#i32, 0#i32, (-4)#i32, (-2)#i32⟩

def drainGuard : episode.Rt0Guard := ⟨3#u32, 3#u32⟩

def drainThreshold : episode.Rt0Threshold := ⟨3#u32, 1#u32⟩

/-- West parent net `2`, amounts `8` and `8`, stock `4`, threshold `3`, twelve credits. -/
def drainInput : episode.Rt0EpisodeInput where
  west := drainWest
  east := drainEast
  west_amount := 8#u32
  east_amount := 8#u32
  stock := 4#u32
  candidate := drainCandidate
  fine_sources := drainSources
  budget := .Absolute 2#u128
  guard := drainGuard
  threshold := drainThreshold
  work_limit := 12#u16

def drainRepair : leaf.CertifiedRt0Repair where
  request := {
    data := {
      coarse_source := 2#i32
      lower_left_source := (-2)#i32
      lower_right_source := 0#i32
      upper_right_source := (-4)#i32
      upper_left_source := (-2)#i32
      coarse_west := 0#i32
      coarse_south := 0#i32
      coarse_north := 0#i32
      lower_right_east := 0#i32
      upper_right_east := 0#i32
      lower_left_south := 0#i32
      lower_right_south := 0#i32
      upper_left_north := 0#i32
      upper_right_north := 0#i32 }
    target := drainTarget
    candidate := drainCandidate
    budget := .Absolute 2#u128 }
  squared_mismatch_numerator := 2#u128

def drainLive : episode.Rt0Episode :=
  ⟨⟨drainRepair, ⟨⟨8#u32, 2#u32, 2#u32, 2#u32, 2#u32⟩, 0#u32, 4#u32⟩, drainGuard,
    drainThreshold, ⟨12#u16, 11#u16⟩⟩⟩

def drainEvent : episode.Rt0Event :=
  ⟨⟨drainRepair, ⟨⟨0#u32, 8#u32, 2#u32, 6#u32, 4#u32⟩, 1#u32, 0#u32⟩, drainGuard,
    drainThreshold, ⟨12#u16, 10#u16⟩⟩, 4#u32⟩

def drainClosed : episode.Rt0Closed :=
  ⟨drainWest, drainEast, 0#u32, 20#u32, 1#u32, ⟨12#u16, 9#u16⟩⟩

/-- The drain repair again, with stock `1`, a singleton band and threshold `6`. -/
def drainWindow : episode.Rt0Window where
  stock := 1#u32
  candidate := drainCandidate
  fine_sources := drainSources
  budget := .Absolute 2#u128
  guard := ⟨6#u32, 6#u32⟩
  threshold := ⟨6#u32, 1#u32⟩

def drainReopened : episode.Rt0Episode :=
  ⟨⟨drainRepair, ⟨⟨0#u32, 5#u32, 5#u32, 5#u32, 5#u32⟩, 1#u32, 1#u32⟩, ⟨6#u32, 6#u32⟩,
    ⟨6#u32, 1#u32⟩, ⟨12#u16, 8#u16⟩⟩⟩

private theorem prolong_drain :
    episode.prolong_flux drainWest drainEast = ok (some drainTarget) := by
  simp only [episode.prolong_flux, episode.midpoint, HDiv.hDiv, IScalar.div,
    IScalar.min_IScalarTy_I64_eq, I64.min_eq]
  rfl

/-- The drain origin opens at the absolute budget `2`, fires on its first slab with lower-left
amount `4`, and closes with west amount `0` and east amount `20` at tick one. -/
theorem drain_replay :
    episode.start_rt0_episode drainInput = ok (.Ok drainLive) ∧
      episode.step_rt0_episode drainLive = ok (.Fired drainEvent) ∧
      episode.close_rt0_event drainEvent = ok (.Ok drainClosed) := by
  refine ⟨?_, rfl, rfl⟩
  simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request, drainInput,
    prolong_drain]
  rfl

/-- The closed drain cut is the owner of a run from `drainInput` with released stock `4`, west
amount `0` and an east amount divisible by four. `drainWindow` reopens it with quarters `5`,
and the next step refuses with `AmountRange`. For every window, a step on the owner that a
successful reopen returns refuses with `AmountRange`. -/
theorem drain_replay_dead :
    Reach drainInput 4 (.closed drainClosed) ∧ drainClosed.west_amount.val = 0 ∧
      drainClosed.east_amount.val % 4 = 0 ∧
      episode.reopen_rt0_episode drainClosed drainWindow = ok (.Ok drainReopened) ∧
      episode.step_rt0_episode drainReopened =
        ok (.Refused ⟨debited drainReopened.state 7#u16⟩ .AmountRange) ∧
      ∀ (window : episode.Rt0Window) (live : episode.Rt0Episode),
        episode.reopen_rt0_episode drainClosed window = ok (.Ok live) →
        ∃ restart, episode.step_rt0_episode live = ok (.Refused restart .AmountRange) := by
  obtain ⟨started, fired, closing⟩ := drain_replay
  have reach : Reach drainInput 4 (.closed drainClosed) :=
    ((Reach.start started).next (.fire fired)).next (.close closing)
  have reopened :
      episode.reopen_rt0_episode drainClosed drainWindow = ok (.Ok drainReopened) := by
    simp only [episode.reopen_rt0_episode, episode.open_window, episode.repair_request,
      drainClosed, prolong_drain]
    rfl
  refine ⟨reach, rfl, rfl, reopened, rfl, fun window live returned => ?_⟩
  have opened := reach.next (.reopen returned)
  obtain ⟨_, _, _, paid⟩ := live_of_reopen reach.good.clock returned
  have spec := reopen_spec drainClosed window
  rw [returned, WP.spec_ok] at spec
  apply opened.step_refuses_drained
  · change _ + 1 = 9 at paid
    omega
  · rw [spec.cut.west]
    change ((0 : ℕ) : ℤ) < 4 * netWord drainWest
    decide

/-! ## The zero-field control -/

def zeroFaces : leaf.Rt0Faces := ⟨0#i32, 0#i32, 0#i32, 0#i32⟩

def zeroPatch : leaf.Rt0Patch := ⟨zeroFaces, zeroFaces, zeroFaces, zeroFaces, zeroFaces⟩

def zeroGuard : episode.Rt0Guard := ⟨1#u32, 1#u32⟩

/-- Zero parents and field, zero amounts, stock `1`, threshold `1`, thirty credits. -/
def zeroInput : episode.Rt0EpisodeInput where
  west := zeroFaces
  east := zeroFaces
  west_amount := 0#u32
  east_amount := 0#u32
  stock := 1#u32
  candidate := zeroPatch
  fine_sources := ⟨0#i32, 0#i32, 0#i32, 0#i32⟩
  budget := .Absolute 0#u128
  guard := zeroGuard
  threshold := ⟨1#u32, 1#u32⟩
  work_limit := 30#u16

def zeroRepair : leaf.CertifiedRt0Repair where
  request := {
    data := ⟨0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32,
      0#i32, 0#i32, 0#i32⟩
    target := zeroPatch
    candidate := zeroPatch
    budget := .Absolute 0#u128 }
  squared_mismatch_numerator := 0#u128

def zeroLive : episode.Rt0Episode :=
  ⟨⟨zeroRepair, ⟨⟨0#u32, 0#u32, 0#u32, 0#u32, 0#u32⟩, 0#u32, 1#u32⟩, zeroGuard,
    ⟨1#u32, 1#u32⟩, ⟨30#u16, 29#u16⟩⟩⟩

private theorem prolong_zero : episode.prolong_flux zeroFaces zeroFaces = ok (some zeroPatch) := by
  simp only [episode.prolong_flux, episode.midpoint, HDiv.hDiv, IScalar.div,
    IScalar.min_IScalarTy_I64_eq, I64.min_eq]
  rfl

private theorem zero_start : episode.start_rt0_episode zeroInput = ok (.Ok zeroLive) := by
  simp only [episode.start_rt0_episode, episode.open_window, episode.repair_request, zeroInput,
    prolong_zero]
  rfl

private theorem netWord_zero : netWord zeroFaces = 0 := rfl

/-- A zero-field owner of the zero run with clock `n`. -/
private def ZeroAt (n : ℕ) (live : episode.Rt0Episode) : Prop :=
  Reach zeroInput 0 (.live zeroInput live) ∧ live.state.cut.tick.val = n ∧
    live.state.work.remaining.val = 29 - n ∧ live.state.repair.request.candidate = zeroPatch ∧
    live.state.threshold = ⟨1#u32, 1#u32⟩ ∧ live.state.cut.amounts.coarse.val = 0 ∧
    live.state.cut.amounts.lower_left.val = 0 ∧ live.state.cut.amounts.lower_right.val = 0 ∧
    live.state.cut.amounts.upper_right.val = 0 ∧ live.state.cut.amounts.upper_left.val = 0

private theorem zero_steps : ∀ n, n ≤ 29 → ∃ live, ZeroAt n live
  | 0, _ => ⟨zeroLive, .start zero_start, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n + 1, bound => by
    obtain ⟨live, reach, tick, remaining, candidate, threshold, w, ll, lr, ur, ul⟩ :=
      zero_steps n (by omega)
    obtain ⟨progress, returned, sound⟩ :=
      spec_imp_exists (step_spec live reach.live.tick_bound)
    have zeroNet (f : leaf.Rt0Faces) (hf : f = zeroFaces) : netWord f = 0 := by
      rw [hf, netWord_zero]
    have llNet : netWord live.state.repair.request.candidate.lower_left = 0 :=
      zeroNet _ (by rw [candidate]; rfl)
    have below (trial : episode.Rt0Amounts) (zero : trial.lower_left.val = 0) :
        BelowThreshold live.state.threshold trial.lower_left := by
      unfold BelowThreshold
      rw [threshold, zero]
      decide
    cases sound with
    | exhausted empty =>
      have zero : live.state.work.remaining.val = 0 := by rw [empty]; rfl
      omega
    | amountRange _ outside =>
      unfold TransportOutOfRange OutsideAmountWord at outside
      rw [candidate] at outside
      simp only [w, ll, lr, ur, ul, zeroPatch, netWord_zero] at outside
      norm_num at outside
      exact absurd outside (not_lt.mpr (Int.natCast_nonneg _))
    | depositRange _ transported above =>
      have moved := transported.2.1
      rw [llNet, ll] at moved
      exact (above (below _ (by omega))).elim
    | fired _ transported above =>
      have moved := transported.2.1
      rw [llNet, ll] at moved
      exact (above (below _ (by omega))).elim
    | advanced paid transported _ nextTick =>
      obtain ⟨hw, hll, hlr, hur, hul⟩ := transported
      rw [candidate] at hw hll hlr hur hul
      simp only [zeroPatch, netWord_zero, w, ll, lr, ur, ul] at hw hll hlr hur hul
      refine ⟨_, reach.next (.advance returned), ?_, ?_, candidate, threshold, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (dsimp only [debited]; omega)

/-- From the zero origin, with west amount `0` and west parent net `0`, a run reaches clock
`29`, and its west amount is `0` there. -/
theorem zero_field_ticks :
    zeroInput.west_amount.val = 0 ∧ netWord zeroInput.west = 0 ∧
      ∃ live, Reach zeroInput 0 (.live zeroInput live) ∧ live.state.cut.tick.val = 29 ∧
        live.state.cut.amounts.coarse.val = 0 := by
  obtain ⟨live, reach, tick, _, _, _, west, _⟩ := zero_steps 29 le_rfl
  exact ⟨rfl, rfl, live, reach, tick, west⟩

end Navier.HangingFaceFluxSource.RT0Episode

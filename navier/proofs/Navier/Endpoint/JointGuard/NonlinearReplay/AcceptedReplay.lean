import Navier.Endpoint.JointGuard.NonlinearReplay.Schedule

/-! The forcing comparison for checked nonlinear steps on the registered meshes.
A route generates both states and checks each flux against its own incoming nonlinear state. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay

open DirectionalBenchmark.Replay
open Set

set_option autoImplicit false

noncomputable section

abbrev ReplayCells (blocks : ℕ+) (shifted : Bool) := (scheduledVolumeMesh blocks shifted).Cell → ℝ
abbrev ReplayParameter := Set.Icc (0 : ℝ) (1 / 20)

/-- The physical face coordinate uses the registered integer face numerator. -/
def scheduledFacePosition (blocks : ℕ+) (shifted : Bool)
    (f : (scheduledVolumeMesh blocks shifted).Face) : ℝ :=
  (registeredFace (cellCount blocks) shifted f.val : ℝ) / ((3 * cellCount blocks : ℕ) : ℝ)

private theorem faceUnit_pos (blocks : ℕ+) : (0 : ℝ) < ((3 * cellCount blocks : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos (by decide) (cellCount_pos blocks))

theorem scheduledFacePosition_mem (blocks : ℕ+) (shifted : Bool)
    (f : (scheduledVolumeMesh blocks shifted).Face) : scheduledFacePosition blocks shifted f ∈ Icc 0 1 := by
  have index : f.val ≤ cellCount blocks := by
    rw [← scheduledVolumeMesh_count blocks shifted]
    exact Nat.le_of_lt_succ f.isLt
  have lastFace : registeredFace (cellCount blocks) shifted f.val ≤ 3 * cellCount blocks := by
    rw [← registeredFace_last (cellCount blocks) shifted]
    exact (registeredFace_strictMono (cellCount blocks) shifted).monotone index
  exact ⟨div_nonneg (Nat.cast_nonneg _) (faceUnit_pos blocks).le,
    (div_le_iff₀ (faceUnit_pos blocks)).2 (by simpa only [one_mul] using Nat.cast_le.mpr lastFace)⟩

/-- The affine comparison uses the physical source flux at every registered face. -/
def affineFaceFlux (blocks : ℕ+) (shifted : Bool)
    (f : (scheduledVolumeMesh blocks shifted).Face) : ℝ :=
  let x := scheduledFacePosition blocks shifted f
  x * (1 - x) / 2

theorem affineFaceFlux_mem (blocks : ℕ+) (shifted : Bool)
    (f : (scheduledVolumeMesh blocks shifted).Face) : affineFaceFlux blocks shifted f ∈ Icc 0 (1 / 8) := by
  let x := scheduledFacePosition blocks shifted f
  have hx := scheduledFacePosition_mem blocks shifted f
  change 0 ≤ x * (1 - x) / 2 ∧ x * (1 - x) / 2 ≤ 1 / 8
  exact ⟨div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by norm_num),
    by nlinarith only [sq_nonneg (x - 1 / 2)]⟩

@[simp] theorem affineFaceFlux_left (blocks : ℕ+) (shifted : Bool) :
    affineFaceFlux blocks shifted 0 = 0 := by
  simp [affineFaceFlux, scheduledFacePosition]

@[simp] theorem affineFaceFlux_right (blocks : ℕ+) (shifted : Bool) :
    affineFaceFlux blocks shifted (Fin.last ((scheduledVolumeMesh blocks shifted).interiorFaces + 1)) = 0 := by
  have endpoint : scheduledFacePosition blocks shifted
      (Fin.last ((scheduledVolumeMesh blocks shifted).interiorFaces + 1)) = 1 := by
    unfold scheduledFacePosition
    rw [Fin.val_last, scheduledVolumeMesh_count, registeredFace_last, div_self (faceUnit_pos blocks).ne']
  simp [affineFaceFlux, endpoint]

/-- The two face positions of a cell differ by the registered physical volume. -/
theorem scheduledCellWidth_eq_volume (blocks : ℕ+) (shifted : Bool)
    (i : (scheduledVolumeMesh blocks shifted).Cell) :
    scheduledFacePosition blocks shifted i.succ - scheduledFacePosition blocks shifted i.castSucc =
      (scheduledVolumeMesh blocks shifted).volume i := by
  let N := (scheduledVolumeMesh blocks shifted).interiorFaces + 1
  have hN : N = cellCount blocks := scheduledVolumeMesh_count blocks shifted
  let cell := registeredCell N (Nat.succ_pos _) shifted i
  have left : cell.left = registeredFace (cellCount blocks) shifted i.val := by
    rw [← hN]
    exact (registeredCell_endpoints N _ shifted i).1
  have right : cell.right = registeredFace (cellCount blocks) shifted (i.val + 1) := by
    rw [← hN]
    exact (registeredCell_endpoints N _ shifted i).2
  have ordered : cell.left ≤ cell.right := (registeredCell_left_lt_right N _ shifted i).le
  change _ = ((cell.right - cell.left : ℕ) : ℝ) / (3 * (N : ℝ))
  unfold scheduledFacePosition
  rw [Fin.val_succ, Fin.val_castSucc, ← right, ← left, Nat.cast_sub ordered, ← hN]
  push_cast
  ring

/-- The affine flux difference is the exact cell average of the affine source times the duration. -/
theorem affine_fluxIncrement_eq_source (blocks : ℕ+) (shifted : Bool) (elapsed : ℝ)
    (i : (scheduledVolumeMesh blocks shifted).Cell) :
    fluxIncrement (scheduledVolumeMesh blocks shifted) elapsed (affineFaceFlux blocks shifted) i =
      elapsed * ((scheduledFacePosition blocks shifted i.castSucc +
        scheduledFacePosition blocks shifted i.succ - 1) / 2) := by
  let left := scheduledFacePosition blocks shifted i.castSucc
  let right := scheduledFacePosition blocks shifted i.succ
  have width : right - left = (scheduledVolumeMesh blocks shifted).volume i :=
    scheduledCellWidth_eq_volume blocks shifted i
  have positive : 0 < right - left := width ▸ (scheduledVolumeMesh blocks shifted).volume_pos i
  change elapsed * (left * (1 - left) / 2 - right * (1 - right) / 2) /
    (scheduledVolumeMesh blocks shifted).volume i = elapsed * ((left + right - 1) / 2)
  rw [← width]
  field_simp [positive.ne']
  ring

/-- These are the exact manufactured initial cell averages on the uniform mesh. -/
def registeredReplayInitial (blocks : ℕ+) (a b : ℝ) : ReplayCells blocks false :=
  registeredInitial ((scheduledVolumeMesh blocks false).interiorFaces + 1)
    (Nat.succ_pos _) a b

theorem registeredReplayInitial_is_cell_average (blocks : ℕ+) (a b : ℝ)
    (i : (scheduledVolumeMesh blocks false).Cell) :
    let N := (scheduledVolumeMesh blocks false).interiorFaces + 1
    registeredReplayInitial blocks a b i =
      cellAverage (DirectionalBenchmark.density a b 0)
        (physicalCellLeft N (Nat.succ_pos _) false i) (physicalCellRight N (Nat.succ_pos _) false i) :=
  registeredInitial_is_cell_average _ _ a b i

/-- Both numerical states use the same mesh. -/
structure ReplayStates (blocks : ℕ+) (shifted : Bool) where
  nonlinear : ReplayCells blocks shifted
  affine : ReplayCells blocks shifted

def ReplayStates.remap {blocks : ℕ+} {shifted : Bool} (states : ReplayStates blocks shifted) :
    ReplayStates blocks (!shifted) :=
  let R := registeredSwitch (cellCount blocks - 1) shifted
  ⟨R.overlap.remap states.nonlinear, R.overlap.remap states.affine⟩

def replayWindow (blocks : ℕ+) : ℝ := 1 / (cellCount blocks : ℝ)

theorem replayWindow_pos (blocks : ℕ+) : 0 < replayWindow blocks :=
  div_pos zero_lt_one (Nat.cast_pos.mpr (cellCount_pos blocks))

/-- The ideal interior flux uses the actual adjacent incoming cell averages. -/
def idealInteriorFlux {blocks : ℕ+} {shifted : Bool} (lambda : ℝ)
    (states : ReplayStates blocks shifted) (f : Fin (scheduledVolumeMesh blocks shifted).interiorFaces) : ℝ :=
  let q := affineFaceFlux blocks shifted f.succ.castSucc
  q + laxFriedrichsAdditional lambda q (states.nonlinear f.castSucc) (states.nonlinear f.succ)

/-- A checked flux array belongs to one tick, mesh and incoming nonlinear state.
Its boundary entries are exact and its interior entries satisfy the rounding enclosure. -/
structure AcceptedStep (blocks : ℕ+) (lambda : ReplayParameter) (tick : ℕ) (shifted : Bool)
    (incoming : ReplayStates blocks shifted) where
  beforeHorizon : tick < cellCount blocks
  flux : (scheduledVolumeMesh blocks shifted).Face → ℝ
  left_zero : flux 0 = 0
  right_zero : flux (Fin.last ((scheduledVolumeMesh blocks shifted).interiorFaces + 1)) = 0
  tube : ∀ i, |incoming.nonlinear i - 1| ≤ tubeRadius (tickTime blocks tick)
  rounding : ∀ f : Fin (scheduledVolumeMesh blocks shifted).interiorFaces,
    |flux f.succ.castSucc - idealInteriorFlux lambda incoming f| ≤ fluxRounding

namespace AcceptedStep

variable {blocks : ℕ+} {lambda : ReplayParameter} {tick : ℕ} {shifted : Bool}
  {incoming : ReplayStates blocks shifted}

private theorem tickRate_nonneg (blocks : ℕ+) (tick : ℕ) :
    0 ≤ faceRate (tubeRadius (tickTime blocks tick)) := by
  unfold faceRate tubeRadius tickTime
  positivity

/-- The forcing flux is derived from the accepted nonlinear flux and registered affine source. -/
def toScheduled (step : AcceptedStep blocks lambda tick shifted incoming) : ScheduledStep blocks tick shifted where
  forcing :=
    { duration := replayWindow blocks
      duration_nonneg := (replayWindow_pos blocks).le
      flux := step.flux - affineFaceFlux blocks shifted
      left_zero := by simp only [Pi.sub_apply, step.left_zero, affineFaceFlux_left, sub_self]
      right_zero := by simp only [Pi.sub_apply, step.right_zero, affineFaceFlux_right, sub_self]
      faceBound := (1 / 20) * faceRate (tubeRadius (tickTime blocks tick)) + fluxRounding
      faceBound_nonneg := add_nonneg
        (mul_nonneg (by norm_num) (tickRate_nonneg blocks tick)) (by unfold fluxRounding; positivity)
      fluxBound := by
        intro f
        have q := affineFaceFlux_mem blocks shifted f.succ.castSucc
        have bound := abs_accepted_laxFriedrichs_difference_le lambda.property.1 q.1 q.2
          (step.tube f.castSucc) (step.tube f.succ) (step.rounding f)
        exact bound.trans (add_le_add (mul_le_mul_of_nonneg_right lambda.property.2
          (tickRate_nonneg blocks tick)) le_rfl) }
  beforeHorizon := step.beforeHorizon
  duration_eq := rfl
  faceBound_le := le_rfl

private def update (step : AcceptedStep blocks lambda tick shifted incoming) (elapsed : ℝ) :
    ReplayStates blocks shifted :=
  ⟨incoming.nonlinear + fluxIncrement (scheduledVolumeMesh blocks shifted) elapsed step.flux,
    incoming.affine +
      fluxIncrement (scheduledVolumeMesh blocks shifted) elapsed (affineFaceFlux blocks shifted)⟩

def fullStates (step : AcceptedStep blocks lambda tick shifted incoming) : ReplayStates blocks shifted :=
  step.update (replayWindow blocks)

def partialStates (step : AcceptedStep blocks lambda tick shifted incoming)
    (elapsed : Set.Icc (0 : ℝ) (replayWindow blocks)) : ReplayStates blocks shifted :=
  step.update elapsed

/-- A zero-duration query reads the incoming representation. -/
theorem partialStates_zero (step : AcceptedStep blocks lambda tick shifted incoming) :
    step.partialStates ⟨0, le_rfl, (replayWindow_pos blocks).le⟩ = incoming := by
  have zero (flux : (scheduledVolumeMesh blocks shifted).Face → ℝ) :
      fluxIncrement (scheduledVolumeMesh blocks shifted) 0 flux = 0 := by
    funext i
    simp [fluxIncrement]
  change ReplayStates.mk (incoming.nonlinear + fluxIncrement _ 0 step.flux)
    (incoming.affine + fluxIncrement _ 0 (affineFaceFlux blocks shifted)) = incoming
  simp only [zero, add_zero]

/-- The query at a full window is exactly the left trace of the next cut. -/
theorem partialStates_full (step : AcceptedStep blocks lambda tick shifted incoming) :
    step.partialStates ⟨replayWindow blocks, (replayWindow_pos blocks).le, le_rfl⟩ = step.fullStates :=
  rfl

end AcceptedStep

/-- The route starts with common initial averages. Each constructor fixes the outgoing states
from the checked flux and the permitted mesh action. -/
inductive AcceptedReplay (blocks : ℕ+) (lambda : ReplayParameter) (initial : ReplayCells blocks false) :
    (tick : ℕ) → (shifted : Bool) → ReplayStates blocks shifted → Type
  | start : AcceptedReplay blocks lambda initial 0 false ⟨initial, initial⟩
  | stay {tick shifted incoming} (prior : AcceptedReplay blocks lambda initial tick shifted incoming)
      (step : AcceptedStep blocks lambda tick shifted incoming) :
      AcceptedReplay blocks lambda initial (tick + 1) shifted step.fullStates
  | switch {tick shifted incoming} (prior : AcceptedReplay blocks lambda initial tick shifted incoming)
      (step : AcceptedStep blocks lambda tick shifted incoming) (interior : tick + 1 < cellCount blocks) :
      AcceptedReplay blocks lambda initial (tick + 1) (!shifted) step.fullStates.remap

namespace AcceptedReplay

variable {blocks : ℕ+} {lambda : ReplayParameter} {initial : ReplayCells blocks false}
  {tick : ℕ} {shifted : Bool} {states : ReplayStates blocks shifted}

def toScheduled : {tick : ℕ} → {shifted : Bool} → {states : ReplayStates blocks shifted} →
    AcceptedReplay blocks lambda initial tick shifted states → ScheduledPrefix blocks tick shifted
  | _, _, _, .start => .start
  | _, _, _, .stay prior step => .stay prior.toScheduled step.toScheduled
  | _, _, _, .switch prior step interior => .switch prior.toScheduled step.toScheduled interior

/-- The common-route error is a consequence of the two generated state recurrences. -/
theorem error_eq (run : AcceptedReplay blocks lambda initial tick shifted states) :
    states.nonlinear - states.affine = run.toScheduled.toForcingRun.error := by
  induction run with
  | start => simp [toScheduled, ScheduledPrefix.toForcingRun, ForcingRun.error]
  | stay prior step ih =>
    exact prior.toScheduled.toForcingRun.error_step_pair step.toScheduled.forcing _ _ _ _ ih rfl
  | @switch tick shifted incoming prior step interior ih =>
    have full := prior.toScheduled.toForcingRun.error_step_pair step.toScheduled.forcing
      incoming.nonlinear incoming.affine step.flux (affineFaceFlux blocks shifted) ih rfl
    exact ((prior.stay step).toScheduled.toForcingRun).error_remap_pair
      (registeredSwitch (cellCount blocks - 1) shifted) step.fullStates.nonlinear step.fullStates.affine full

def partialRun (prior : AcceptedReplay blocks lambda initial tick shifted states)
    (step : AcceptedStep blocks lambda tick shifted states)
    (elapsed : Set.Icc (0 : ℝ) (replayWindow blocks)) : ForcingRun (scheduledVolumeMesh blocks shifted) :=
  prior.toScheduled.partialRun step.toScheduled elapsed

theorem partial_error_eq (prior : AcceptedReplay blocks lambda initial tick shifted states)
    (step : AcceptedStep blocks lambda tick shifted states)
    (elapsed : Set.Icc (0 : ℝ) (replayWindow blocks)) :
    (step.partialStates elapsed).nonlinear - (step.partialStates elapsed).affine =
      (prior.partialRun step elapsed).error :=
  prior.toScheduled.toForcingRun.error_step_pair (step.toScheduled.forcing.truncate elapsed)
    states.nonlinear states.affine step.flux (affineFaceFlux blocks shifted) prior.error_eq rfl

/-- The accepted bracket bound binds both numerical guard readings to the generated replay. -/
theorem bracket_bounds (run : AcceptedReplay blocks lambda initial tick shifted states)
    (before : tickTime blocks tick ≤ 5 / 8) (affinePhysical physical : ℝ)
    (baseGap : (79 / 8000 : ℝ) ≤ affinePhysical)
    (affineError :
      |registeredGuardDifference (cellCount blocks - 1) shifted states.affine - affinePhysical| ≤
        run.toScheduled.affineCutCharge)
    (physicalError : |physical - affinePhysical| ≤ physicalBridgeBudget) :
    let numerical := registeredGuardDifference (cellCount blocks - 1) shifted states.nonlinear
    bracketLowerGap blocks ≤ numerical ∧ numerical - physical ≤ bracketUpperError blocks ∧
      bracketReserve blocks ≤ physical :=
  run.toScheduled.bracket_bounds (run.toScheduled.elapsed_eq.trans_le before) states.nonlinear states.affine
    run.error_eq affinePhysical physical baseGap affineError physicalError

/-- The partial query uses the same accepted flux and only its elapsed duration. -/
theorem partial_bracket_bounds (prior : AcceptedReplay blocks lambda initial tick shifted states)
    (step : AcceptedStep blocks lambda tick shifted states) (elapsed : Set.Icc (0 : ℝ) (replayWindow blocks))
    (before : tickTime blocks tick + (elapsed : ℝ) ≤ 5 / 8) (affinePhysical physical : ℝ)
    (baseGap : (79 / 8000 : ℝ) ≤ affinePhysical)
    (affineError :
      |registeredGuardDifference (cellCount blocks - 1) shifted (step.partialStates elapsed).affine -
        affinePhysical| ≤ prior.toScheduled.affineCutCharge)
    (physicalError : |physical - affinePhysical| ≤ physicalBridgeBudget) :
    let numerical := registeredGuardDifference (cellCount blocks - 1) shifted (step.partialStates elapsed).nonlinear
    bracketLowerGap blocks ≤ numerical ∧ numerical - physical ≤ bracketUpperError blocks ∧
      bracketReserve blocks ≤ physical :=
  prior.toScheduled.partial_bracket_bounds step.toScheduled elapsed
    ((prior.toScheduled.partialRun_elapsed_eq step.toScheduled elapsed).trans_le before)
    (step.partialStates elapsed).nonlinear (step.partialStates elapsed).affine
    (prior.partial_error_eq step elapsed) affinePhysical physical baseGap affineError physicalError

/-- Both accepted cut traces use the same generated end-of-step pair and clock. -/
theorem bracket_cut_gap_errors (prior : AcceptedReplay blocks lambda initial tick shifted states)
    (step : AcceptedStep blocks lambda tick shifted states) (interior : tick + 1 < cellCount blocks)
    (before : tickTime blocks (tick + 1) ≤ 5 / 8) :
    (prior.switch step interior).toScheduled.toForcingRun.elapsed =
      (prior.stay step).toScheduled.toForcingRun.elapsed ∧
    |registeredGuardDifference (cellCount blocks - 1) shifted step.fullStates.nonlinear -
      registeredGuardDifference (cellCount blocks - 1) shifted step.fullStates.affine| ≤
        differenceForcingBudget (5 / 8) ∧
    |registeredGuardDifference (cellCount blocks - 1) (!shifted) step.fullStates.remap.nonlinear -
      registeredGuardDifference (cellCount blocks - 1) (!shifted) step.fullStates.remap.affine| ≤
        differenceForcingBudget (5 / 8) :=
  registered_bracket_cut_bounds (prior.stay step).toScheduled.toForcingRun
    (prior.stay step).toScheduled.respectsTube
    ((prior.stay step).toScheduled.elapsed_eq.trans_le before)
    step.fullStates.nonlinear step.fullStates.affine (prior.stay step).error_eq

end AcceptedReplay

end

end Navier.Endpoint.JointGuard.NonlinearReplay

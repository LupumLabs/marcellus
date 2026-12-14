import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.EvolutionConsistency
import Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.Interpolation

/-! Cumulative error and exact mass follow each prefix of the accepted shared-flux replay. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

open Set MeasureTheory DirectionalBenchmark.Replay RegisteredBudget

noncomputable section

private theorem face_cases (mesh : VolumeMesh) {P : mesh.Face → Prop}
    (left : P 0) (right : P (Fin.last (mesh.interiorFaces + 1)))
    (inner : ∀ i : Fin mesh.interiorFaces, P i.castSucc.succ) (j : mesh.Face) : P j := by
  refine Fin.lastCases right (fun k => ?_) j
  refine Fin.cases ?_ (fun i => ?_) k
  · exact left
  · exact inner i

private theorem tickTime_add_window (blocks : ℕ+) (tick : ℕ) :
    tickTime blocks (tick + 1) = tickTime blocks tick + replayWindow blocks := by
  simp only [tickTime, replayWindow, Nat.cast_add, Nat.cast_one, add_div]

theorem tickTime_mem {blocks : ℕ+} {tick : ℕ} (within : tick ≤ cellCount blocks) :
    tickTime blocks tick ∈ Icc 0 1 :=
  ⟨by unfold tickTime; positivity,
    (div_le_one (Nat.cast_pos.mpr (cellCount_pos blocks))).mpr (Nat.cast_le.mpr within)⟩

theorem partial_time_mem {blocks : ℕ+} {shifted : Bool} {tick : ℕ} {lambda : ReplayParameter}
    {incoming : ReplayStates blocks shifted} (step : AcceptedStep blocks lambda tick shifted incoming)
    (s : Icc (0 : ℝ) (replayWindow blocks)) : tickTime blocks tick + s ∈ Icc 0 1 := by
  have next := (tickTime_mem (Nat.succ_le_of_lt step.beforeHorizon)).2
  rw [tickTime_add_window] at next
  exact ⟨add_nonneg (tickTime_mem step.beforeHorizon.le).1 s.property.1,
    (add_le_add (le_refl (tickTime blocks tick)) s.property.2).trans next⟩

private theorem mass_after_step {blocks : ℕ+} {shifted : Bool} {tick : ℕ} {lambda : ReplayParameter}
    {incoming : ReplayStates blocks shifted} (step : AcceptedStep blocks lambda tick shifted incoming)
    (s : Icc (0 : ℝ) (replayWindow blocks)) :
    let mesh := scheduledVolumeMesh blocks shifted
    primitive mesh (step.partialStates s).nonlinear (Fin.last (mesh.interiorFaces + 1)) =
      primitive mesh incoming.nonlinear (Fin.last (mesh.interiorFaces + 1)) := by
  let mesh := scheduledVolumeMesh blocks shifted
  change primitive mesh (incoming.nonlinear + fluxIncrement mesh s step.flux) _ = _
  rw [primitive_euler, step.left_zero, step.right_zero, sub_self, mul_zero, add_zero]

private theorem initial_prefix {blocks : ℕ+} {lambda : ℝ}
    (ref : SmoothPrimitive lambda) {a b : ℝ}
    (initial : ∀ x ∈ Icc 0 1, ref.density 0 x = DirectionalBenchmark.density a b 0 x)
    (j : (scheduledVolumeMesh blocks false).Face) :
    primitive (scheduledVolumeMesh blocks false) (registeredReplayInitial blocks a b) j =
      ref.cumulative 0 (scheduledFacePosition blocks false j) := by
  have exactAverages : registeredReplayInitial blocks a b = ref.registeredCellAverage blocks false 0 := by
    funext i
    let p := scheduledPartition blocks false
    rw [registeredReplayInitial_is_cell_average, ← registeredPartition_left, ← registeredPartition_right,
      SmoothPrimitive.registeredCellAverage, ← scheduledPartition_face, ← scheduledPartition_face]
    change cellAverage (DirectionalBenchmark.density a b 0) (p.left i) (p.right i) =
      cellAverage (ref.density 0) (p.left i) (p.right i)
    unfold cellAverage
    congr 1
    apply intervalIntegral.integral_congr
    intro x within
    rw [uIcc_of_le (p.left_lt_right i).le] at within
    exact (initial x ⟨(p.left_nonneg i).trans within.1, within.2.trans (p.right_le_one i)⟩).symm
  rw [exactAverages]
  exact ref.primitive_registeredCellAverage blocks false (by simp) j

private theorem step_bound {blocks : ℕ+} {shifted : Bool} {tick : ℕ} {lambda : ReplayParameter}
    {incoming : ReplayStates blocks shifted} (ref : SmoothPrimitive lambda.val)
    (hmin : 1/40 ≤ lambda.val) (step : AcceptedStep blocks lambda tick shifted incoming)
    {rounding : ℝ} (nonnegative : 0 ≤ rounding) (precise : StepRoundsWithin step rounding)
    (s : Icc (0 : ℝ) (replayWindow blocks)) {E : ℝ}
    (prior : ∀ j, |primitive (scheduledVolumeMesh blocks shifted) incoming.nonlinear j -
      ref.cumulative (tickTime blocks tick) (scheduledFacePosition blocks shifted j)| ≤ E)
    (j : (scheduledVolumeMesh blocks shifted).Face) :
    |primitive (scheduledVolumeMesh blocks shifted) (step.partialStates s).nonlinear j -
      ref.cumulative (tickTime blocks tick + s) (scheduledFacePosition blocks shifted j)| ≤
      E + (s : ℝ) * (3341 / (120000 * (cellCount blocks : ℝ)) +
        1 / (500 * (cellCount blocks : ℝ)) + rounding) := by
  let mesh := scheduledVolumeMesh blocks shifted
  let t := tickTime blocks tick
  have ht := tickTime_mem step.beforeHorizon.le
  have hts := partial_time_mem step s
  have charge : 0 ≤ (s : ℝ) * (3341 / (120000 * (cellCount blocks : ℝ)) +
      1 / (500 * (cellCount blocks : ℝ)) + rounding) := by
    have := s.property.1
    positivity
  refine face_cases mesh (P := fun j =>
    |primitive mesh (step.partialStates s).nonlinear j -
      ref.cumulative (t + s) (scheduledFacePosition blocks shifted j)| ≤
        E + (s : ℝ) * (3341 / (120000 * (cellCount blocks : ℝ)) +
          1 / (500 * (cellCount blocks : ℝ)) + rounding)) ?_ ?_ (fun i => ?_) j
  · have bound := prior 0
    simp only [primitive, Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty,
      scheduledPosition_zero, ref.cumulative_zero] at bound ⊢
    exact bound.trans (le_add_of_nonneg_right charge)
  · rw [mass_after_step step s, scheduledPosition_last, ref.cumulative_one hts]
    have bound := prior (Fin.last (mesh.interiorFaces + 1))
    rw [scheduledPosition_last, ref.cumulative_one ht] at bound
    exact bound.trans (le_add_of_nonneg_right charge)
  · let w := ref.referenceNodes blocks shifted t i
    have earlier : nodalError (primitiveNodes mesh incoming.nonlinear i) w ≤ E :=
      max_le (prior i.castSucc.castSucc) (max_le (prior i.castSucc.succ) (prior i.succ.succ))
    have defect := ref.accepted_evolution_defect step precise hmin i s
    have timeCharge : (s : ℝ)^2 / 500 ≤ (s : ℝ) * (1 / (500 * (cellCount blocks : ℝ))) := by
      have product := mul_le_mul_of_nonneg_left s.property.2 s.property.1
      unfold replayWindow at product
      calc
        _ ≤ ((s : ℝ) * (1 / (cellCount blocks : ℝ))) / 500 :=
          div_le_div_of_nonneg_right (by simpa only [pow_two] using product) (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ nodalError (primitiveNodes mesh incoming.nonlinear i) w +
           (s : ℝ) * (3341 / (120000 * (cellCount blocks : ℝ)) + rounding) + (s : ℝ)^2/500 := defect
      _ ≤ E + (s : ℝ) * (3341 / (120000 * (cellCount blocks : ℝ)) + rounding) +
           (s : ℝ) * (1 / (500 * (cellCount blocks : ℝ))) := by gcongr
      _ = _ := by ring

private theorem switch_bound {blocks : ℕ+} {shifted : Bool} {lambda : ReplayParameter}
    (ref : SmoothPrimitive lambda.val) (states : ReplayStates blocks shifted)
    {t E : ℝ} (ht : t ∈ Icc 0 1)
    (prior : ∀ j, |primitive (scheduledVolumeMesh blocks shifted) states.nonlinear j -
      ref.cumulative t (scheduledFacePosition blocks shifted j)| ≤ E)
    (j : (scheduledVolumeMesh blocks (!shifted)).Face) :
    |primitive (scheduledVolumeMesh blocks (!shifted)) states.remap.nonlinear j -
      ref.cumulative t (scheduledFacePosition blocks (!shifted) j)| ≤
      E + 13 / (60 * (cellCount blocks : ℝ)^2) := by
  let mesh (s : Bool) := scheduledVolumeMesh blocks s
  have hcharge : (0 : ℝ) ≤ 13 / (60 * (cellCount blocks : ℝ)^2) := by positivity
  refine face_cases (mesh (!shifted)) (P := fun j =>
    |primitive (mesh (!shifted)) states.remap.nonlinear j -
      ref.cumulative t (scheduledFacePosition blocks (!shifted) j)| ≤
        E + 13 / (60 * (cellCount blocks : ℝ)^2)) ?_ ?_ (fun i => ?_) j
  · have bound := prior 0
    simp only [primitive, Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty,
      scheduledPosition_zero, ref.cumulative_zero] at bound ⊢
    exact bound.trans (le_add_of_nonneg_right hcharge)
  · have bound := prior (Fin.last ((mesh shifted).interiorFaces + 1))
    rw [scheduledPosition_last, ref.cumulative_one ht] at bound
    rw [scheduledPosition_last, ref.cumulative_one ht]
    exact (registered_remap_last (cellCount blocks - 1) shifted states.nonlinear).symm ▸
      bound.trans (le_add_of_nonneg_right hcharge)
  · have second (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt (ref.density t) (ref.slope t x) x :=
      (ref.density_space t ht x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have localBound := smooth_registered_switch (cellCount blocks - 1) shifted states.nonlinear
      (ref.cumulative_continuous_space ht) (fun _ hx => ref.cumulative_hasDerivAt ht hx) second
      (fun x hx => ref.slope_bound t ht x ⟨hx.1.le, hx.2.le⟩)
      (error := E) (fun k => (scheduledPartition_face blocks shifted k).symm ▸ prior k)
      i.succ (by simp)
    rw [← scheduledPartition_face]
    exact localBound.trans_eq (by rw [Nat.sub_add_cancel (cellCount_pos blocks)])

/-- Count actual switches in the admitted prefix, independently of the actor choosing them. -/
def switchCount {blocks : ℕ+} {lambda : ReplayParameter} {initial : ReplayCells blocks false}
    {tick : ℕ} {shifted : Bool} {states : ReplayStates blocks shifted}
    (run : AcceptedReplay blocks lambda initial tick shifted states) : ℕ :=
  run.toScheduled.cutIndices.card

theorem switchCount_le_tick {blocks : ℕ+} {lambda : ReplayParameter} {initial : ReplayCells blocks false}
    {tick : ℕ} {shifted : Bool} {states : ReplayStates blocks shifted}
    (run : AcceptedReplay blocks lambda initial tick shifted states) : switchCount run ≤ tick := by
  simpa only [switchCount, Finset.card_range] using Finset.card_le_card run.toScheduled.cutIndices_subset_range

/-- Refine the rounding budget using the same fluxes as the admitted replay. -/
def ReplayRoundsWithin {blocks : ℕ+} {lambda : ReplayParameter} {initial : ReplayCells blocks false}
    (rounding : ℝ) : {tick : ℕ} → {shifted : Bool} → {states : ReplayStates blocks shifted} →
      AcceptedReplay blocks lambda initial tick shifted states → Prop
  | _, _, _, .start => True
  | _, _, _, .stay prior step => ReplayRoundsWithin rounding prior ∧ StepRoundsWithin step rounding
  | _, _, _, .switch prior step _ => ReplayRoundsWithin rounding prior ∧ StepRoundsWithin step rounding

theorem replay_rounds_within_default {blocks : ℕ+} {lambda : ReplayParameter} {initial : ReplayCells blocks false}
    {tick : ℕ} {shifted : Bool} {states : ReplayStates blocks shifted}
    (run : AcceptedReplay blocks lambda initial tick shifted states) : ReplayRoundsWithin fluxRounding run := by
  induction run with
  | start => trivial
  | stay _ step ih => exact ⟨ih, step.rounding⟩
  | switch _ step _ ih => exact ⟨ih, step.rounding⟩

/-- Prefix induction covers every registered cut representation and every legal route. -/
theorem prefix_bounds {blocks : ℕ+} {lambda : ReplayParameter}
    (ref : SmoothPrimitive lambda.val) {a b : ℝ} (hmin : 1/40 ≤ lambda.val)
    (initial : ∀ x ∈ Icc 0 1, ref.density 0 x = DirectionalBenchmark.density a b 0 x)
    {tick : ℕ} {shifted : Bool} {states : ReplayStates blocks shifted}
    (run : AcceptedReplay blocks lambda (registeredReplayInitial blocks a b) tick shifted states)
    {rounding : ℝ} (nonnegative : 0 ≤ rounding) (precise : ReplayRoundsWithin rounding run) :
    let mesh := scheduledVolumeMesh blocks shifted
    primitive mesh states.nonlinear (Fin.last (mesh.interiorFaces + 1)) = 1 ∧
    ∀ j, |primitive mesh states.nonlinear j -
      ref.cumulative (tickTime blocks tick) (scheduledFacePosition blocks shifted j)| ≤
      nodalBudget (cellCount blocks) (tickTime blocks tick) (switchCount run) rounding := by
  let full : Icc (0 : ℝ) (replayWindow blocks) := ⟨replayWindow blocks, (replayWindow_pos blocks).le, le_rfl⟩
  induction run with
  | start =>
    dsimp only
    constructor
    · rw [initial_prefix ref initial, scheduledPosition_last, ref.cumulative_one (by simp)]
    · intro j
      rw [initial_prefix ref initial]
      simp [tickTime, switchCount, AcceptedReplay.toScheduled, ScheduledPrefix.cutIndices, nodalBudget]
  | @stay tick shifted incoming prior step ih =>
    rcases ih precise.1 with ⟨mass, bound⟩
    dsimp only
    constructor
    · exact (mass_after_step step full).trans mass
    · intro j
      have advanced := step_bound ref hmin step nonnegative precise.2 full bound j
      rw [tickTime_add_window, show switchCount (prior.stay step) = switchCount prior from rfl]
      exact advanced.trans_eq (by unfold nodalBudget; ring)
  | @switch tick shifted incoming prior step interior ih =>
    rcases ih precise.1 with ⟨mass, bound⟩
    dsimp only
    constructor
    · exact (registered_remap_last (cellCount blocks - 1) shifted step.fullStates.nonlinear).trans
        ((mass_after_step step full).trans mass)
    · intro j
      have advanced k := step_bound ref hmin step nonnegative precise.2 full bound k
      have advancedAtCut k :
          |primitive (scheduledVolumeMesh blocks shifted) step.fullStates.nonlinear k -
            ref.cumulative (tickTime blocks (tick + 1)) (scheduledFacePosition blocks shifted k)| ≤
            nodalBudget (cellCount blocks) (tickTime blocks tick) (switchCount prior) rounding +
              replayWindow blocks * (3341 / (120000 * (cellCount blocks : ℝ)) +
                1 / (500 * (cellCount blocks : ℝ)) + rounding) := by
        rw [tickTime_add_window]
        exact advanced k
      have transfer := switch_bound ref step.fullStates (tickTime_mem interior.le) advancedAtCut j
      have count : switchCount (prior.switch step interior) = switchCount prior + 1 := by
        apply Finset.card_insert_of_notMem
        exact prior.toScheduled.nextCut_fresh
      rw [tickTime_add_window, count] at ⊢
      rw [tickTime_add_window] at transfer
      exact transfer.trans_eq (by unfold nodalBudget; push_cast; ring)

/-- Partial time uses the actual step's frozen flux array, including its completed incoming cut. -/
theorem partial_bounds {blocks : ℕ+} {lambda : ReplayParameter}
    (ref : SmoothPrimitive lambda.val) {a b : ℝ} (hmin : 1/40 ≤ lambda.val)
    (initial : ∀ x ∈ Icc 0 1, ref.density 0 x = DirectionalBenchmark.density a b 0 x)
    {tick : ℕ} {shifted : Bool} {states : ReplayStates blocks shifted}
    (run : AcceptedReplay blocks lambda (registeredReplayInitial blocks a b) tick shifted states)
    (step : AcceptedStep blocks lambda tick shifted states)
    {rounding : ℝ} (nonnegative : 0 ≤ rounding) (precise : ReplayRoundsWithin rounding run)
    (stepPrecise : StepRoundsWithin step rounding)
    (s : Icc (0 : ℝ) (replayWindow blocks)) :
    let mesh := scheduledVolumeMesh blocks shifted
    let t := tickTime blocks tick + s
    let v := (step.partialStates s).nonlinear
    primitive mesh v (Fin.last (mesh.interiorFaces + 1)) = 1 ∧
    ∀ j, |primitive mesh v j - ref.cumulative t (scheduledFacePosition blocks shifted j)| ≤
      nodalBudget (cellCount blocks) t (switchCount run) rounding := by
  obtain ⟨mass, bound⟩ := prefix_bounds ref hmin initial run nonnegative precise
  constructor
  · exact (mass_after_step step s).trans mass
  · intro j
    exact (step_bound ref hmin step nonnegative stepPrecise s bound j).trans_eq (by unfold nodalBudget; ring)

end
end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

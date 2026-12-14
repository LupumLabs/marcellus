import Navier.Semantics.FreeSurfaceSourceJoin
import Navier.Semantics.FreeSurfaceSourceStateCertificate

/-! Finite actual executions and conditional physical prefix bounds. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourcePrefix

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace FreeSurfaceCellCertificate
  FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate FreeSurfaceSourceCell FreeSurfaceSourceDual
  FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin FreeSurfaceSourceStateCertificate
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

noncomputable section

structure ExecutionView {owner final : free_surface.Producer}
    {budget remaining : free_surface.UpdateBudget} {packets : List (Slice Std.U8)}
    {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining) where
  length_eq : packets.length = receipts.length
  owners : Fin (receipts.length + 1) → free_surface.Producer
  credits : Fin (receipts.length + 1) → free_surface.UpdateBudget
  owner_first : owners 0 = owner
  owner_last : owners (Fin.last receipts.length) = final
  credit_first : credits 0 = budget
  credit_last : credits (Fin.last receipts.length) = remaining
  invariant : ∀ i, Success.OwnerInvariant (owners i)
  actual : ∀ i : Fin receipts.length,
    free_surface.commit.Producer.advance (owners i.castSucc)
      (packets[i.val]'(by omega)) (credits i.castSucc) =
        ok (.Ok receipts[i.val], owners i.succ, credits i.succ)
  admitted : ∀ i : Fin receipts.length,
    Admission.PacketAdmitted (packets[i.val]'(by omega)) (owners i.castSucc).sequence
      (owners i.castSucc).current.force
  meaning : ∀ i : Fin receipts.length,
    Success.ReceiptMeaning (owners i.castSucc) (packets[i.val]'(by omega)) receipts[i.val]

theorem execution_view {owner final : free_surface.Producer}
    {budget remaining : free_surface.UpdateBudget} {packets : List (Slice Std.U8)}
    {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget packets receipts final remaining) :
    Success.OwnerInvariant owner →
      Success.LegalPrefix owner.sequence owner.current.force (SuccessWindow.events owner.ledger) packets →
      packets.length ≤ budget.remaining.val → Nonempty (ExecutionView execution) := by
  induction execution with
  | nil owner budget =>
    intro invariant _ _
    exact ⟨⟨rfl, fun _ => owner, fun _ => budget, rfl, rfl, rfl, rfl,
      fun _ => invariant, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | @cons owner after final budget debited remaining bytes rest receipt receipts actual meaning tail ih =>
    intro invariant legal available
    obtain ⟨admitted, window, legalTail⟩ := legal
    have positive : 0 < budget.remaining.val := by simp only [List.length_cons] at available; omega
    have nextWindow : (SuccessWindow.events owner.ledger).tail.sum + (Success.swap bytes).toNat ≤ 4 := by
      simpa only [Success.nextEvents, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] using window
    obtain ⟨expected, next, debit, called, nextInvariant, _, _, forceAfter, sequenceAfter,
        historyAfter, spent, _⟩ := Success.step_total owner bytes budget invariant admitted positive nextWindow
    have same := Result.ok.inj (actual.symm.trans called)
    have receiptSame : receipt = expected := core.result.Result.Ok.inj (congrArg Prod.fst same)
    have ownerSame : after = next := congrArg (fun x => x.2.1) same
    have creditSame : debited = debit := congrArg (fun x => x.2.2) same
    subst expected next debit
    have sequence : after.sequence = Success.nextSequence owner.sequence := UScalar.eq_of_val_eq sequenceAfter
    have nextLegal : Success.LegalPrefix after.sequence after.current.force
        (SuccessWindow.events after.ledger) rest := by
      rw [sequence, forceAfter, historyAfter]
      exact legalTail
    obtain ⟨view⟩ := ih nextInvariant nextLegal (by simp only [List.length_cons] at available; omega)
    refine ⟨{ length_eq := by simpa using congrArg Nat.succ view.length_eq
              owners := Fin.cases owner view.owners
              credits := Fin.cases budget view.credits
              owner_first := rfl
              owner_last := by simpa [Fin.last] using view.owner_last
              credit_first := rfl
              credit_last := by simpa [Fin.last] using view.credit_last
              invariant := Fin.cases invariant view.invariant
              actual := ?_
              admitted := ?_
              meaning := ?_ }⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change free_surface.commit.Producer.advance owner bytes budget =
          ok (.Ok receipt, view.owners 0, view.credits 0)
        simpa only [view.owner_first, view.credit_first] using actual
      · simpa using view.actual j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using admitted
      · simpa using view.admitted j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using meaning
      · simpa using view.meaning j


namespace ExecutionView

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

abbrev receipt (_view : ExecutionView execution) (i : Fin receipts.length) : free_surface.CellReceipt :=
  receipts[i.val]

abbrev packet (view : ExecutionView execution) (i : Fin receipts.length) : Slice Std.U8 :=
  packets[i.val]'(by have := view.length_eq; omega)

def parameters (view : ExecutionView execution) (i : Fin receipts.length) :
    Success.ParametersAdmitted (view.receipt i).reconstruction.parameters :=
  (receipt_bounds _ _ _ (view.invariant i.castSucc) (view.admitted i) (view.meaning i)).parameters

abbrev point (view : ExecutionView execution) (i : Fin receipts.length) : Point :=
  actualPhysicalPoint (view.receipt i).reconstruction (view.parameters i)

/-- Modal comparisons use the same tuple with only the source box restriction forgotten. -/
abbrev positivePoint (view : ExecutionView execution) (i : Fin receipts.length) :
    FreeSurfacePhysical.PositivePoint :=
  actualPositivePoint (view.receipt i).reconstruction (view.parameters i)

theorem owner_parameters (view : ExecutionView execution) (i : Fin (receipts.length + 1)) :
    (view.owners i).parameters = owner.parameters := by
  induction i using Fin.induction with
  | zero => rw [view.owner_first]
  | succ i ih =>
    exact (advance_committed_state _ _ _ _ _ _ (view.invariant i.castSucc).2.2.2.1
      (view.actual i)).1.trans ih

theorem receipt_parameters (view : ExecutionView execution) (i : Fin receipts.length) :
    (view.receipt i).reconstruction.parameters = owner.parameters := by
  obtain ⟨_, _, _, _, same, _⟩ := view.meaning i
  exact same.trans (view.owner_parameters i.castSucc)

theorem point_eq (view : ExecutionView execution) (i j : Fin receipts.length) :
    view.point i = view.point j := by
  apply Subtype.ext
  change physicalParameters (view.receipt i).reconstruction.parameters =
    physicalParameters (view.receipt j).reconstruction.parameters
  rw [view.receipt_parameters i, view.receipt_parameters j]

theorem positivePoint_eq (view : ExecutionView execution) (i j : Fin receipts.length) :
    view.positivePoint i = view.positivePoint j :=
  congrArg FreeSurfaceHilbert.toPositivePoint (view.point_eq i j)

def transport (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (i : Fin receipts.length) : X (view.point i) ≃ₗᵢ[ℝ] X (view.point ⟨0, nonempty⟩) :=
  stateTransport (view.point_eq i ⟨0, nonempty⟩)

end ExecutionView

def cellStart (start : ℝ) (index : ℕ) : ℝ := start + (index : ℝ) * step

theorem cellStart_zero (start : ℝ) : cellStart start 0 = start := by simp [cellStart]

theorem cellStart_succ (start : ℝ) (index : ℕ) :
    cellStart start (index + 1) = cellStart start index + step := by
  push_cast [cellStart]
  ring

theorem cellStart_mono (start : ℝ) {first second : ℕ} (ordered : first ≤ second) :
    cellStart start first ≤ cellStart start second := by
  unfold cellStart
  have cast : (first : ℝ) ≤ second := by exact_mod_cast ordered
  exact add_le_add_right (mul_le_mul_of_nonneg_right cast (show (0 : ℝ) ≤ step by norm_num [step])) start

theorem stateTransport_trans {first second third : Point} (firstEq : first = second)
    (secondEq : second = third) (state : X first) :
    stateTransport secondEq (stateTransport firstEq state) = stateTransport (firstEq.trans secondEq) state := by
  subst second third
  rfl

section Prefix

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

def prefixSource (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (i : Fin receipts.length) (t : ℝ) : X (view.point ⟨0, nonempty⟩) :=
  view.transport nonempty i
    (sourceState (view.receipt i).reconstruction (view.parameters i) (cellStart start i.val) t)

def prefixOldBoundary (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (i : Fin receipts.length) : X (view.point ⟨0, nonempty⟩) :=
  view.transport nonempty i (boundaryX (view.receipt i).reconstruction (view.parameters i)
    (view.receipt i).reconstruction.old_chart)

structure ReferenceEvidence (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) : Prop where
  continuous : ContinuousOn U (Icc start (cellStart start receipts.length))
  memLp : ∀ i, MemLp (reference i) 2 (cellMeasure (cellStart start i.val))
  weak : ∀ i, HasWeakTimeDerivative (view.point i) (cellStart start i.val)
    (cellStart start i.val + step) (reference i)
      (fun t => -coupledForm (view.point i) (reference i t) + momentumInsert (view.point i)
        (announcedForceDual (view.receipt i).reconstruction (view.parameters i) (cellStart start i.val) t))
  represents : ∀ i, U =ᵐ[cellMeasure (cellStart start i.val)]
    fun t => view.transport nonempty i (stateInclusion (view.point i) (reference i t))

private theorem cell_subset (start : ℝ) (i : Fin receipts.length) :
    Icc (cellStart start i.val) (cellStart start i.val + step) ⊆
      Icc start (cellStart start receipts.length) := by
  intro t inside
  have lower : start ≤ cellStart start i.val := by
    simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le i.val)
  have upper : cellStart start i.val + step ≤ cellStart start receipts.length := by
    rw [← cellStart_succ]
    exact cellStart_mono start i.isLt
  exact ⟨lower.trans inside.1, inside.2.trans upper⟩

private theorem cell_post (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U)
    (i : Fin receipts.length) (t : ℝ) (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    ‖U t - prefixSource view nonempty start i t‖ ≤
      Real.sqrt (‖U (cellStart start i.val) - prefixSource view nonempty start i (cellStart start i.val)‖ ^ 2 +
        ((view.receipt i).charge.residual_squared.val : ℝ) / 2 ^ 81) +
          ((view.receipt i).charge.kinematic.val : ℝ) / 2 ^ 64 := by
  let T := view.transport nonempty i
  obtain ⟨Q, _, _, bound, unique⟩ := receipt_exact_load_state (view.owners i.castSucc) (view.packet i) (view.receipt i) (view.invariant i.castSucc)
    (view.admitted i) (view.meaning i) (cellStart start i.val) (reference i) (evidence.memLp i) (evidence.weak i)
  have continuous := T.symm.continuous.comp_continuousOn (evidence.continuous.mono (cell_subset start i))
  have ae : (fun t => T.symm (U t)) =ᵐ[cellMeasure (cellStart start i.val)]
      fun t => stateInclusion (view.point i) (reference i t) := by
    filter_upwards [evidence.represents i] with x hx
    rw [hx]
    exact T.symm_apply_apply _
  have same := unique _ continuous ae
  have atStart : cellStart start i.val ∈ Icc (cellStart start i.val) (cellStart start i.val + step) :=
    ⟨le_rfl, by norm_num [step]⟩
  have result := bound t inside
  rw [← same inside, ← same atStart] at result
  have changeNorm (x : ℝ) (source : X (view.point i)) :
      ‖T.symm (U x) - source‖ = ‖U x - T source‖ := by
    calc
      _ = ‖T (T.symm (U x) - source)‖ := (T.norm_map _).symm
      _ = _ := by rw [map_sub, T.apply_symm_apply]
  dsimp only [Function.comp_apply] at result
  rw [changeNorm, changeNorm] at result
  exact result

private theorem cell_pre (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U)
    (i : Fin receipts.length) (t : ℝ) (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    ‖U t - prefixSource view nonempty start i t‖ ≤
      Real.sqrt (‖U (cellStart start i.val) - prefixOldBoundary view nonempty i‖ ^ 2 +
        ((view.receipt i).charge.residual_squared.val : ℝ) / 2 ^ 81) +
          (((view.receipt i).charge.kinematic.val : ℝ) + (view.receipt i).charge.jump.val) / 2 ^ 64 := by
  let T := view.transport nonempty i
  obtain ⟨Q, _, _, bound, unique⟩ := receipt_pre_remap_state (view.owners i.castSucc) (view.packet i) (view.receipt i) (view.invariant i.castSucc)
    (view.admitted i) (view.meaning i) (cellStart start i.val) (reference i) (evidence.memLp i) (evidence.weak i)
  have continuous := T.symm.continuous.comp_continuousOn (evidence.continuous.mono (cell_subset start i))
  have ae : (fun t => T.symm (U t)) =ᵐ[cellMeasure (cellStart start i.val)]
      fun t => stateInclusion (view.point i) (reference i t) := by
    filter_upwards [evidence.represents i] with x hx
    rw [hx]
    exact T.symm_apply_apply _
  have same := unique _ continuous ae
  have atStart : cellStart start i.val ∈ Icc (cellStart start i.val) (cellStart start i.val + step) :=
    ⟨le_rfl, by norm_num [step]⟩
  have result := bound t inside
  rw [← same inside, ← same atStart] at result
  have changeNorm (x : ℝ) (source : X (view.point i)) :
      ‖T.symm (U x) - source‖ = ‖U x - T source‖ := by
    calc
      _ = ‖T (T.symm (U x) - source)‖ := (T.norm_map _).symm
      _ = _ := by rw [map_sub, T.apply_symm_apply]
  dsimp only [Function.comp_apply] at result
  rw [changeNorm, changeNorm] at result
  exact result


theorem adjacent_source_join (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (index : ℕ) (inside : index + 1 < receipts.length) :
    prefixSource view nonempty start ⟨index, by omega⟩ (cellStart start (index + 1)) =
      prefixOldBoundary view nonempty ⟨index + 1, inside⟩ := by
  let first : Fin receipts.length := ⟨index, by omega⟩
  let second : Fin receipts.length := ⟨index + 1, inside⟩
  obtain ⟨same, joined, _, _, _, _⟩ := consecutive_source_join
    (view.owners first.castSucc) (view.owners first.succ) (view.owners second.succ)
    (view.packet first) (view.packet second) (view.credits first.castSucc) (view.credits second.castSucc)
    (view.credits first.succ) (view.credits second.succ) (view.receipt first) (view.receipt second)
    (view.invariant first.castSucc) (view.invariant second.castSucc) (view.admitted first) (view.admitted second)
    (view.actual first) (view.actual second) (view.meaning first) (view.meaning second) (cellStart start index)
  rw [cellStart_succ]
  change view.transport nonempty first _ = view.transport nonempty second _
  calc
    _ = view.transport nonempty second (stateTransport same
        (sourceState (view.receipt first).reconstruction (view.parameters first)
          (cellStart start index) (cellStart start index + step))) := by
      exact (stateTransport_trans same (view.point_eq second ⟨0, nonempty⟩) _).symm
    _ = _ := congrArg (view.transport nonempty second) joined

def residualSum (receipts : List free_surface.CellReceipt) (count : ℕ) : ℕ :=
  ((receipts.take count).map fun receipt => receipt.charge.residual_squared.val).sum

def kinematicSum (receipts : List free_surface.CellReceipt) (count : ℕ) : ℕ :=
  ((receipts.take count).map fun receipt => receipt.charge.kinematic.val).sum

def internalJumpSum (receipts : List free_surface.CellReceipt) (lastIndex : ℕ) : ℕ :=
  ((receipts.drop 1 |>.take lastIndex).map fun receipt => receipt.charge.jump.val).sum

def allJumpSum (receipts : List free_surface.CellReceipt) (count : ℕ) : ℕ :=
  ((receipts.take count).map fun receipt => receipt.charge.jump.val).sum

theorem residualSum_succ (receipts : List free_surface.CellReceipt) (index : ℕ) (inside : index < receipts.length) :
    residualSum receipts (index + 1) = residualSum receipts index + receipts[index].charge.residual_squared.val := by
  simp only [residualSum, List.take_succ_eq_append_getElem inside, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem kinematicSum_succ (receipts : List free_surface.CellReceipt) (index : ℕ) (inside : index < receipts.length) :
    kinematicSum receipts (index + 1) = kinematicSum receipts index + receipts[index].charge.kinematic.val := by
  simp only [kinematicSum, List.take_succ_eq_append_getElem inside, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem internalJumpSum_succ (receipts : List free_surface.CellReceipt) (index : ℕ)
    (inside : index + 1 < receipts.length) :
    internalJumpSum receipts (index + 1) = internalJumpSum receipts index + receipts[index + 1].charge.jump.val := by
  have tailInside : index < (receipts.drop 1).length := by simp only [List.length_drop]; omega
  simp only [internalJumpSum, List.take_succ_eq_append_getElem tailInside, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.getElem_drop, Nat.add_comm 1 index]

theorem allJumpSum_first (receipts : List free_surface.CellReceipt) (index : ℕ)
    (inside : index < receipts.length) :
    allJumpSum receipts (index + 1) = receipts[0].charge.jump.val + internalJumpSum receipts index := by
  cases receipts with
  | nil => simp at inside
  | cons head tail => simp [allJumpSum, internalJumpSum, List.take_succ_cons]

private theorem radius_step (initial firstResidual secondResidual additive : ℝ)
    (firstNonnegative : 0 ≤ firstResidual) (secondNonnegative : 0 ≤ secondResidual)
    (additiveNonnegative : 0 ≤ additive) :
    Real.sqrt ((Real.sqrt (initial ^ 2 + firstResidual) + additive) ^ 2 + secondResidual) ≤
      Real.sqrt (initial ^ 2 + firstResidual + secondResidual) + additive := by
  calc
    _ ≤ Real.sqrt ((Real.sqrt (initial ^ 2 + firstResidual)) ^ 2 + secondResidual) + additive :=
      radius_add_bound additiveNonnegative secondNonnegative
    _ = _ := by rw [Real.sq_sqrt (add_nonneg (sq_nonneg initial) firstNonnegative)]

theorem prefix_post_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U) :
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixSource view nonempty start i t‖ ≤
        Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
          (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
            ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64 := by
  have inductionBound : ∀ index, ∀ inside : index < receipts.length,
      ∀ t ∈ Icc (cellStart start index) (cellStart start index + step),
      ‖U t - prefixSource view nonempty start ⟨index, inside⟩ t‖ ≤
        Real.sqrt (‖U start - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
          (residualSum receipts (index + 1) : ℝ) / 2 ^ 81) +
            ((kinematicSum receipts (index + 1) : ℝ) + internalJumpSum receipts index) / 2 ^ 64 := by
    intro index
    induction index with
    | zero =>
      intro inside t ht
      have single := cell_post view nonempty start reference U evidence ⟨0, inside⟩ t ht
      have firstResidual : residualSum receipts 1 = receipts[0].charge.residual_squared.val := by
        simpa only [residualSum, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] using
          residualSum_succ receipts 0 inside
      have firstKinematic : kinematicSum receipts 1 = receipts[0].charge.kinematic.val := by
        simpa only [kinematicSum, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] using
          kinematicSum_succ receipts 0 inside
      simpa only [cellStart_zero, firstResidual, firstKinematic, internalJumpSum, List.take_zero,
        List.map_nil, List.sum_nil, Nat.cast_zero, add_zero, ExecutionView.receipt] using single
    | succ index ih =>
      intro inside t ht
      have previousInside : index < receipts.length := by omega
      have previous := ih previousInside (cellStart start index + step)
        ⟨by norm_num [step], le_rfl⟩
      have joined := adjacent_source_join view nonempty start index inside
      rw [cellStart_succ] at joined
      have current := cell_pre view nonempty start reference U evidence ⟨index + 1, inside⟩ t ht
      rw [← joined, cellStart_succ] at current
      have firstNonnegative : 0 ≤ (residualSum receipts (index + 1) : ℝ) / 2 ^ 81 := by positivity
      have secondNonnegative : 0 ≤ ((view.receipt ⟨index + 1, inside⟩).charge.residual_squared.val : ℝ) / 2 ^ 81 := by positivity
      have additiveNonnegative : 0 ≤ ((kinematicSum receipts (index + 1) : ℝ) + internalJumpSum receipts index) / 2 ^ 64 := by positivity
      have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) additiveNonnegative)).2 previous
      have radius := (Real.sqrt_le_sqrt (add_le_add square le_rfl)).trans
        (radius_step _ _ _ _ firstNonnegative secondNonnegative additiveNonnegative)
      have combined := current.trans (add_le_add radius le_rfl)
      rw [residualSum_succ receipts (index + 1) inside, kinematicSum_succ receipts (index + 1) inside,
        internalJumpSum_succ receipts index inside]
      push_cast
      have residualNormalization (initial : ℝ) :
          initial ^ 2 + (residualSum receipts (index + 1) : ℝ) / 2 ^ 81 +
            ((view.receipt ⟨index + 1, inside⟩).charge.residual_squared.val : ℝ) / 2 ^ 81 =
          initial ^ 2 + ((residualSum receipts (index + 1) : ℝ) +
            (view.receipt ⟨index + 1, inside⟩).charge.residual_squared.val) / 2 ^ 81 := by ring
      rw [residualNormalization] at combined
      convert combined using 1 <;> first | rfl | ring
  intro i t inside
  exact inductionBound i.val i.isLt t inside


theorem prefix_pre_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (reference : (i : Fin receipts.length) → ℝ → W (view.point i))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (evidence : ReferenceEvidence view nonempty start reference U) :
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixSource view nonempty start i t‖ ≤
        Real.sqrt (‖U start - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
          (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
            ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64 := by
  intro i t inside
  let first : Fin receipts.length := ⟨0, nonempty⟩
  let T := view.transport nonempty first
  have jumpCap := receipt_boundaryX_jump_bound (view.owners first.castSucc) (view.packet first)
    (view.receipt first) (view.invariant first.castSucc) (view.admitted first) (view.meaning first)
  have transportedJump : ‖prefixSource view nonempty start first start - prefixOldBoundary view nonempty first‖ ≤
      ((view.receipt first).charge.jump.val : ℝ) / 2 ^ 64 := by
    change ‖T (sourceState _ _ (cellStart start 0) start) - T (boundaryX _ _ _)‖ ≤ _
    rw [cellStart_zero, sourceState_cell_start, ← map_sub, T.norm_map]
    exact jumpCap
  have initialBound : ‖U start - prefixSource view nonempty start first start‖ ≤
      ‖U start - prefixOldBoundary view nonempty first‖ + ((view.receipt first).charge.jump.val : ℝ) / 2 ^ 64 :=
    (FreeSurfaceWeakStability.same_reference_jump_bound _ (U start)
      (prefixOldBoundary view nonempty first) (prefixSource view nonempty start first start)).trans
        (add_le_add le_rfl transportedJump)
  have jumpNonnegative : 0 ≤ ((view.receipt first).charge.jump.val : ℝ) / 2 ^ 64 := by positivity
  have residualNonnegative : 0 ≤ (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81 := by positivity
  have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) jumpNonnegative)).2 initialBound
  have radius := (Real.sqrt_le_sqrt (add_le_add square le_rfl)).trans
    (radius_add_bound jumpNonnegative residualNonnegative)
  have combined := (prefix_post_bound view nonempty start reference U evidence i t inside).trans
    (add_le_add radius le_rfl)
  rw [allJumpSum_first receipts i.val i.isLt]
  push_cast
  convert combined using 1 <;> first | rfl | ring

theorem internalJumpSum_no_swap (view : ExecutionView execution)
    (noSwap : ∀ i : Fin receipts.length, Success.swap (view.packet i) = false)
    (index : ℕ) (inside : index < receipts.length) : internalJumpSum receipts index = 0 := by
  induction index with
  | zero => rfl
  | succ index ih =>
    rw [internalJumpSum_succ receipts index inside, ih (by omega)]
    have zero := (FreeSurfaceSourceCharges.receipt_charge_words _ _ _ (view.meaning ⟨index + 1, inside⟩)).2.2
    have swapFalse : Success.swap (packets[index + 1]'(by have := view.length_eq; omega)) = false := noSwap ⟨index + 1, inside⟩
    simpa only [swapFalse, Bool.false_eq_true, ↓reduceIte, ExecutionView.receipt, Nat.zero_add] using zero

end Prefix

theorem empty_execution {owner final : free_surface.Producer}
    {budget remaining : free_surface.UpdateBudget} {receipts : List free_surface.CellReceipt}
    (execution : Success.Executed owner budget [] receipts final remaining) :
    receipts = [] ∧ final = owner ∧ remaining = budget := by
  cases execution
  exact ⟨rfl, rfl, rfl⟩

theorem empty_sums (count : ℕ) : residualSum [] count = 0 ∧ kinematicSum [] count = 0 ∧
    internalJumpSum [] count = 0 ∧ allJumpSum [] count = 0 := by
  simp [residualSum, kinematicSum, internalJumpSum, allJumpSum]

theorem legal_prefix_view (packets : List (Slice Std.U8)) (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner)
    (legal : Success.LegalPrefix owner.sequence owner.current.force (SuccessWindow.events owner.ledger) packets)
    (available : packets.length ≤ budget.remaining.val) :
    ∃ receipts final remaining, ∃ execution : Success.Executed owner budget packets receipts final remaining,
      Nonempty (ExecutionView execution) := by
  obtain ⟨receipts, final, remaining, execution, _⟩ := Success.prefix_total packets owner budget invariant legal available
  exact ⟨receipts, final, remaining, execution, execution_view execution invariant legal available⟩

end
end Navier.Semantics.FreeSurfaceSourcePrefix

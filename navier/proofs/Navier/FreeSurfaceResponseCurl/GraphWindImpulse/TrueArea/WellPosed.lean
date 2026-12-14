import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.WellPosedEnergy
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.RealWake
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Every joined successor has real implicit stages on the physical rows. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Continuation
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseSource Capture
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Navier.Semantics FreeSurfaceModeStateSpace
open Wake (CheckedCell CheckedWake SplitState)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

private theorem zeroLoad_idempotent (c : WindCell) : c.zeroLoad.zeroLoad = c.zeroLoad := rfl

private theorem rate_smul_zero (method : Method) (dt t : ℝ)
    (x : Fin 2 → Coefficients) (j : Fin 2) :
    Temporal.rate method dt 0 (fun i => t • x i) j = t • Temporal.rate method dt 0 x j := by
  cases method with
  | BackwardEuler =>
    simp only [Temporal.rate, eulerRate]
    module
  | RadauIIA =>
    fin_cases j <;> norm_num [Temporal.rate, radauRate, radauNumerator] <;> module

private theorem homogeneousRow_smul (c : WindCell) (t : ℝ) (x : RealStages)
    (m : Fin 3) (j : Fin 2) (r : Fin 17) (ph : Fin 2) :
    c.zeroLoad.physicalStageRow 0 (t • x) m j r ph =
      t * c.zeroLoad.physicalStageRow 0 x m j r ph := by
  unfold WindCell.physicalStageRow
  rw [WindCell.zeroLoad_load]
  unfold WindCell.physicalRow
  dsimp only [WindCell.zeroLoad]
  simp only [Pi.smul_apply, Pi.zero_apply, rate_smul_zero, value_smul,
    physical_zero_load, fullResidual, ContinuousLinearMap.map_smul, ContinuousLinearMap.zero_comp,
    sub_zero, add_apply, smul_apply, smul_eq_mul, mul_add]

private def stageRows (c : WindCell) (x : RealStages) : RealStages := by
  classical
  exact fun j m r ph =>
    if j.val < stageCount c.method ∧ c.ActiveRow r then
      c.zeroLoad.physicalStageRow 0 x m j r ph
    else x j m r ph

/-- The square stage map includes identity rows for inactive coordinates.
The corresponding right hand side is zero, so padding stays canonical. -/
private def stageMap (c : WindCell) : RealStages →ₗ[ℝ] RealStages where
  toFun := stageRows c
  map_add' x y := by
    classical
    funext j m r ph
    by_cases active : j.val < stageCount c.method ∧ c.ActiveRow r
    · have diff := physicalStageRow_sub c.zeroLoad (0 : RealState) 0 (x + y) x m j r ph
      simp only [sub_self, Pi.add_apply, add_sub_cancel_left, zeroLoad_idempotent] at diff
      simp only [stageRows, Pi.add_apply, if_pos active]
      linarith only [diff]
    · simp only [stageRows, Pi.add_apply, if_neg active]
  map_smul' t x := by
    classical
    funext j m r ph
    by_cases active : j.val < stageCount c.method ∧ c.ActiveRow r
    · simp only [stageRows, if_pos active, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
        homogeneousRow_smul]
    · simp only [stageRows, if_neg active, Pi.smul_apply, RingHom.id_apply]

private theorem stageMap_injective (c : WindCell) (band : c.frequency = responseBand.frequency)
    (inverse : CheckedInverse c.parameters c.order) (time : 0 < (c.duration : ℝ)) :
    Function.Injective (stageMap c) := by
  classical
  have kernel (x : RealStages) (null : stageMap c x = 0) : x = 0 := by
    have row_zero (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2) :
        stageRows c x j m r ph = 0 :=
      congrArg (fun z : RealStages => z j m r ph) null
    have fits : RealHomogeneous c 0 x := by
      intro m j r ph timeActive rowActive
      have active : j.val < stageCount c.method ∧ c.ActiveRow r := ⟨timeActive, rowActive⟩
      simpa only [stageRows, if_pos active] using row_zero j m r ph
    funext j m r ph
    by_cases active : j.val < stageCount c.method ∧ c.ActiveRow r
    · exact homogeneous_active_zero c band inverse x fits time j m r ph active.1 active.2
    · simpa only [stageRows, if_neg active, Pi.zero_apply] using row_zero j m r ph
  intro x y equal
  exact sub_eq_zero.mp (kernel (x - y) (by rw [map_sub, equal, sub_self]))

/-- Used only on implicit stages. The unused Backward Euler stage and all
inactive vertical coefficients are filled with zero. -/
def ZeroStagePadding (c : WindCell) (x : RealStages) : Prop :=
  ∀ (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2),
    ¬ (j.val < stageCount c.method ∧ c.ActiveRow r) → x j m r ph = 0

private def stageRhs (c : WindCell) (old : RealState) : RealStages := by
  classical
  exact fun j m r ph =>
    if j.val < stageCount c.method ∧ c.ActiveRow r then
      -c.physicalStageRow old 0 m j r ph
    else 0

/-- Every real old state admits implicit stages driven by the original affine
Cartesian load. The assumptions concern only the kinetic mass and duration. -/
theorem realForced_exists (c : WindCell) (band : c.frequency = responseBand.frequency)
    (inverse : CheckedInverse c.parameters c.order) (time : 0 < (c.duration : ℝ))
    (old : RealState) :
    ∃ x : RealStages, RealForced c old x ∧ ZeroStagePadding c x := by
  classical
  obtain ⟨x, solution⟩ := LinearMap.surjective_of_injective
    (stageMap_injective c band inverse time) (stageRhs c old)
  have equation (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2) :
      stageRows c x j m r ph = stageRhs c old j m r ph :=
    congrArg (fun z : RealStages => z j m r ph) solution
  refine ⟨x, ?_, ?_⟩
  · intro m j r ph timeActive rowActive
    have row := equation j m r ph
    simp only [stageRows, stageRhs, if_pos (And.intro timeActive rowActive)] at row
    have diff := physicalStageRow_sub c old old x 0 m j r ph
    simp only [sub_self, Pi.zero_apply, sub_zero] at diff
    linarith only [row, diff]
  · intro j m r ph inactive
    simpa only [stageRows, stageRhs, if_neg inactive] using equation j m r ph

/-- Arbitrary real solutions agree on all active stage coordinates regardless
of their padding. -/
theorem realForced_active_unique (c : WindCell) (band : c.frequency = responseBand.frequency)
    (inverse : CheckedInverse c.parameters c.order) (time : 0 < (c.duration : ℝ))
    {old : RealState} {x y : RealStages} (a : RealForced c old x) (b : RealForced c old y)
    (j : Fin 2) (m : Fin 3) (r : Fin 17) (ph : Fin 2)
    (stage : j.val < stageCount c.method) (row : c.ActiveRow r) :
    x j m r ph = y j m r ph := by
  have diff := real_forced_sub a b
  rw [sub_self] at diff
  exact sub_eq_zero.mp
    (homogeneous_active_zero c band inverse _ diff time j m r ph stage row)

theorem realHomogeneous_exists (c : WindCell) (band : c.frequency = responseBand.frequency)
    (inverse : CheckedInverse c.parameters c.order) (time : 0 < (c.duration : ℝ))
    (old : RealState) :
    ∃ x : RealStages, RealHomogeneous c old x ∧ ZeroStagePadding c x :=
  realForced_exists c.zeroLoad band inverse time old

/-- The receipt contact preserves both operands of the physical mass check. -/
def CheckedInverse.forSuccessor {previous : Receipt} {admitted : AdmittedParameters previous}
    (inverse : CheckedInverse (sourceWindCell previous admitted).parameters (receiptOrder previous))
    (cell : CheckedCell) (contact : ReceiptContact previous cell.receipt) :
    CheckedInverse cell.wind.parameters cell.wind.order := by
  let next := Meaning.Domain.parameters (self := cell.receipt) cell.domain
  have common : Wake.slab (sourceWindCell previous admitted) = Wake.slab cell.wind :=
    Wake.sourceSlab_contact contact admitted next
  change CheckedInverse (Wake.slab cell.wind).parameters (Wake.slab cell.wind).order
  rw [← congrArg Wake.Slab.parameters common, ← congrArg Wake.Slab.order common]
  exact inverse

/-- The same active mass check applies through the joined suffix. Every initial
real wake, including the true-area impulse, has a path of solved stages. -/
theorem realWake_exists {previous : Receipt} {cubicOld : SplitState} {cells : List CheckedCell}
    (cubic : CheckedWake previous cubicOld cells) (admitted : AdmittedParameters previous)
    (inverse : CheckedInverse (sourceWindCell previous admitted).parameters (receiptOrder previous))
    (old : RealState) : ∃ path : RealPath cells, RealWake old path := by
  induction cubic generalizing old with
  | nil => exact ⟨.nil, trivial⟩
  | @cons previous cubicOld cell tail contact _ _ ih =>
    let next := Meaning.Domain.parameters (self := cell.receipt) cell.domain
    let localInverse := inverse.forSuccessor cell contact
    obtain ⟨stages, fits, _⟩ := realHomogeneous_exists cell.wind rfl localInverse cell.duration_pos old
    obtain ⟨path, rest⟩ := ih next localInverse (realEndState cell.wind stages)
    exact ⟨.cons stages path, fits, rest⟩

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

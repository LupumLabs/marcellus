import Max.Arithmetic.FiniteReturnHistory
import Max.Arithmetic.FiniteReturnCalibration
import Mathlib.Data.Fintype.EquivFin

/-! # Exact upper-bound decisions for stationary histories -/

namespace Max.FiniteReturnLumping

open scoped BigOperators

set_option autoImplicit false

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]

namespace Model

variable (M : Model S B)

/-- A rational bound on stationary whole-history TV, with no history enumeration. -/
def stationaryHistoryUpper (n : ℕ) : ℚ :=
  min 1 ((n : ℚ) * ((n : ℚ) - 1) * M.meanSquaredRowTV)

theorem stationaryHistoryUpper_sound (balance : M.DetailedBalance) (n : ℕ) :
    M.historyTV n ≤ M.stationaryHistoryUpper n :=
  le_min (M.historyTV_le_one balance n) (M.historyTV_le_meanSquaredRowTV balance n)

/-- Replay the row errors using grouped hidden and coarse rows. -/
private def indexedMeanSquaredRowTV {h b : ℕ}
    (states : { f : Fin h → S // Function.Bijective f }) (labels : B ≃ Fin b) : ℚ :=
  let calibration := M.indexedCalibration states labels
  ∑ i : Fin h,
    let hiddenRow := calibration.hiddenToBlock.get i
    let coarseRow := calibration.coarse.get (calibration.blockIndex.get i)
    M.pi (states.val i) * ((∑ j : Fin b, |hiddenRow.get j - coarseRow.get j|) / 2)^2

private theorem indexedMeanSquaredRowTV_eq {h b : ℕ}
    (states : { f : Fin h → S // Function.Bijective f }) (labels : B ≃ Fin b) :
    M.indexedMeanSquaredRowTV states labels = M.meanSquaredRowTV := by
  simp only [indexedMeanSquaredRowTV, meanSquaredRowTV, M.indexedCalibration_hiddenToBlock_get,
    M.indexedCalibration_coarse_get, M.indexedCalibration_blockIndex_get, Equiv.symm_apply_apply]
  calc
    _ = ∑ i : Fin h, M.pi (states.val i) * (M.rowL1 (states.val i) / 2)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      have same := labels.symm.sum_comp (fun c => |M.e (states.val i) c|)
      simp only [Model.e] at same
      rw [same]
      rfl
    _ = _ := (Equiv.ofBijective states.val states.property).sum_comp
      (fun i => M.pi i * (M.rowL1 i / 2)^2)

/-- Enumeration-independent executable replay of the stationary squared row error. -/
def cachedMeanSquaredRowTV : ℚ :=
  (Fintype.truncFinBijection S).lift
    (fun states => (Fintype.truncEquivFin B).lift (M.indexedMeanSquaredRowTV states)
      (fun e f => (M.indexedMeanSquaredRowTV_eq states e).trans
        (M.indexedMeanSquaredRowTV_eq states f).symm))
    (by
      intro states states'
      induction Fintype.truncEquivFin B using Trunc.induction_on with
      | _ labels =>
        exact (M.indexedMeanSquaredRowTV_eq states labels).trans
          (M.indexedMeanSquaredRowTV_eq states' labels).symm)

theorem cachedMeanSquaredRowTV_eq : M.cachedMeanSquaredRowTV = M.meanSquaredRowTV := by
  unfold cachedMeanSquaredRowTV
  induction Fintype.truncFinBijection S using Trunc.induction_on with
  | _ states =>
    rw [Trunc.lift_mk]
    induction Fintype.truncEquivFin B using Trunc.induction_on with
    | _ labels => exact M.indexedMeanSquaredRowTV_eq states labels

/-- The first two horizons have an exact zero bound after input validation. -/
private def replayHistoryUpper (n : ℕ) : ℚ :=
  if n ≤ 1 then 0 else min 1 ((n : ℚ) * ((n : ℚ) - 1) * M.cachedMeanSquaredRowTV)

@[simp] private theorem replayHistoryUpper_eq (n : ℕ) :
    M.replayHistoryUpper n = M.stationaryHistoryUpper n := by
  cases n with
  | zero => simp [replayHistoryUpper, stationaryHistoryUpper]
  | succ n => cases n <;> simp [replayHistoryUpper, stationaryHistoryUpper, cachedMeanSquaredRowTV_eq]

end Model

/-- Outcomes of an upper-bound check for the specified stationary horizon. -/
inductive HistoryVerdict where
  | invalidEvidence
  | certified (upper : ℚ)
  | unresolved (upper : ℚ)
  deriving DecidableEq

/-- A valid bound above the request's tolerance leaves the question unresolved. -/
def checkStationaryHistory (P : S → S → ℚ) (pi : S → ℚ) (block : S → B)
    (n : ℕ) (tolerance : ℚ) : HistoryVerdict :=
  if 0 ≤ tolerance then
    match Model.ofData? P pi block with
    | none => .invalidEvidence
    | some M =>
        if M.DetailedBalance then
          let upper := M.replayHistoryUpper n
          if upper ≤ tolerance then .certified upper else .unresolved upper
        else .invalidEvidence
  else .invalidEvidence

theorem checkStationaryHistory_model_iff (M : Model S B) (n : ℕ) (tolerance upper : ℚ) :
    checkStationaryHistory M.P M.pi M.block n tolerance = .certified upper ↔
      0 ≤ tolerance ∧ M.DetailedBalance ∧ M.stationaryHistoryUpper n ≤ tolerance ∧
      M.stationaryHistoryUpper n = upper := by
  by_cases htol : 0 ≤ tolerance
  · by_cases hbal : M.DetailedBalance
    · by_cases hupper : M.stationaryHistoryUpper n ≤ tolerance <;>
        simp [checkStationaryHistory, htol, hbal, hupper]
    · simp [checkStationaryHistory, htol, hbal]
  · simp [checkStationaryHistory, htol]

/-- A successful raw-input replay certifies the history of the original registered model. -/
theorem checkStationaryHistory_certified {P : S → S → ℚ} {pi : S → ℚ} {block : S → B}
    {n : ℕ} {tolerance upper : ℚ} (result : checkStationaryHistory P pi block n tolerance = .certified upper) :
    ∃ M : Model S B, M.P = P ∧ M.pi = pi ∧ M.block = block ∧ M.DetailedBalance ∧
      M.historyTV n ≤ upper ∧ upper ≤ tolerance := by
  cases he : Model.ofData? P pi block with
  | none =>
    by_cases htol : 0 ≤ tolerance <;> simp [checkStationaryHistory, he, htol] at result
  | some M =>
    obtain ⟨hP, hpi, hblock⟩ := Model.ofData?_inputs he
    have exactInput : checkStationaryHistory M.P M.pi M.block n tolerance = .certified upper := by
      rwa [hP, hpi, hblock]
    obtain ⟨_, hbal, passes, value⟩ :=
      (checkStationaryHistory_model_iff M n tolerance upper).mp exactInput
    exact ⟨M, hP, hpi, hblock, hbal, value ▸ M.stationaryHistoryUpper_sound hbal n, value ▸ passes⟩

end Max.FiniteReturnLumping

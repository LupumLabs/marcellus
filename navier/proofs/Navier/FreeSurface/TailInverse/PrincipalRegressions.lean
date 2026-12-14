import Navier.FreeSurface.TailInverse.Principal
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.NormNum

/-! Examples for the two-sided inverse criterion. -/

open scoped ENNReal

set_option autoImplicit false

namespace Navier.FreeSurface.TailInverse

theorem correctedDefect_equality_can_be_singular :
    ‖(0 : ℝ) ^ (0 + 1 : ℕ)‖ + ‖principalCorrection (0 : ℝ) 0 * (-1)‖ = 1 ∧
      ¬ IsUnit ((1 : ℝ) + 0 + (-1)) := by
  norm_num [principalCorrection]

private noncomputable def shear : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0

@[simp] private theorem shear_apply (x : ℝ × ℝ) : shear x = (2 * x.2, 0) := by
  simp [shear]

/-- A second power can certify a principal part whose operator norm exceeds one. -/
theorem principalPower_can_certify_large_operator :
    ∃ T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), 2 ≤ ‖T‖ ∧ T ^ 2 = 0 ∧
      ∃ G : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
        G * (1 + T) = 1 ∧ (1 + T) * G = 1 ∧ ‖G‖ ≤ ‖principalCorrection T 1‖ := by
  have hnorm : (2 : ℝ) ≤ ‖shear‖ := by
    simpa [Prod.norm_def] using shear.le_opNorm ((0, 1) : ℝ × ℝ)
  have hnilpotent : shear ^ 2 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change shear (shear x) = 0
    simp
  refine ⟨shear, hnorm, hnilpotent, ?_⟩
  have hpower : ‖shear ^ (1 + 1 : ℕ)‖ ≤ 0 := by
    change ‖shear ^ 2‖ ≤ 0
    simp [hnilpotent]
  simpa using exists_principalCorrectedInverse shear 0 1 (p := 0) (lower := 0)
    hpower (by simp) (by norm_num)

local notation "Sequence" => lp (fun _ : ℕ => ℝ) ∞

private def readCoordinate (index : ℕ → Option ℕ) (x : Sequence) (n : ℕ) : ℝ :=
  ((index n).map x).getD 0

private theorem norm_readCoordinate_le (index : ℕ → Option ℕ) (x : Sequence) (n : ℕ) :
    ‖readCoordinate index x n‖ ≤ ‖x‖ := by
  cases h : index n with
  | none => simp [readCoordinate, h, norm_nonneg]
  | some j => simpa [readCoordinate, h] using lp.norm_apply_le_norm ENNReal.top_ne_zero x j

private noncomputable def coordinateMap (index : ℕ → Option ℕ) : Sequence →L[ℝ] Sequence :=
  (show Sequence →ₗ[ℝ] Sequence from {
    toFun := fun x => ⟨readCoordinate index x, memℓp_infty <| by
      refine ⟨‖x‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact norm_readCoordinate_le index x n⟩
    map_add' := by
      intro x y
      apply lp.ext
      funext n
      change readCoordinate index (x + y) n =
        readCoordinate index x n + readCoordinate index y n
      cases h : index n <;> simp [readCoordinate, h]
    map_smul' := by
      intro c x
      apply lp.ext
      funext n
      change readCoordinate index (c • x) n = c • readCoordinate index x n
      cases h : index n <;> simp [readCoordinate, h]
  }).mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le' ‖x‖ (norm_readCoordinate_le index x)

private def rightShiftIndex : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

/-- Deleting and inserting a leading coordinate give zero left defect on a Banach space.
The preconditioner has a kernel and the normalized operator misses sequences with nonzero head. -/
theorem zero_left_defect_can_be_singular :
    ∃ C A : Sequence →L[ℝ] Sequence,
      ‖1 - C * A‖ = 0 ∧ ¬ Function.Injective C ∧ ¬ Function.Surjective A := by
  let C := coordinateMap fun n => some (n + 1)
  let A := coordinateMap rightShiftIndex
  have hcomp : C * A = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    rfl
  let head : Sequence := lp.single ∞ 0 1
  refine ⟨C, A, by rw [hcomp, sub_self, norm_zero], ?_, ?_⟩
  · intro hinj
    have hhead : C head = C 0 := by
      apply lp.ext
      funext n
      change head (n + 1) = 0
      exact lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n)
    have heq : head 0 = (0 : Sequence) 0 := congrArg (fun x : Sequence => x 0) (hinj hhead)
    simp [head] at heq
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj head
    have heq : (0 : ℝ) = head 0 := congrArg (fun y : Sequence => y 0) hx
    simp [head] at heq

end Navier.FreeSurface.TailInverse

import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoAppend
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchAxis

/-! # Model a constant background at the base point

The approximation can cancel any residual force by placing
a test charge sufficiently far away. Its contribution to the
unsigned inverse cubes may be made arbitrarily small.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoField

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open JointThreeExclude BranchCuspPopulation
open JointTwoAppend
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 2 ↪ Fin n} {a : Space} {u : ℝ} {m : ℕ}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

theorem supply (off : ∀ i, x ≠ p i) (v : Space) (err : 0 < δ) :
    ∃ (a : Space) (u : ℝ), gap p x ≤ dist x a ∧ |u| / dist x a^3 ≤ δ ∧
      (u / dist x a^3) • (x-a) = -v := by
  by_cases h : v = 0
  · exact ⟨p 0,0,nearest p x 0,by simpa using err.le,by simp [h]⟩
  have hv := norm_pos_iff.mpr h
  let t := max (gap p x/‖v‖) δ⁻¹
  let z := x + t • v
  have ht : 0 < t := (inv_pos.mpr err).trans_le (le_max_right ..)
  have far : gap p x ≤ dist x z := by
    rw [show z = x+t • v from rfl,dist_self_add_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (div_le_iff₀ hv).mp (le_max_left ..)
  have hz := (gap_pos off).trans_le far
  refine ⟨z,t⁻¹*dist x z^3,far,?_,?_⟩
  · rw [abs_of_pos (by positivity),mul_div_cancel_right₀ _ (pow_pos hz 3).ne']
    exact inv_le_of_inv_le₀ err (le_max_right ..)
  rw [mul_div_cancel_right₀ _ (pow_pos hz 3).ne',show x-z = -(t • v) by unfold z; abel,
    smul_neg,inv_smul_smul₀ ht.ne']

def three (ι : Fin 2 ↪ Fin n) : Fin 3 ↪ Fin (n+1) :=
  ⟨Fin.cons 0 (fun i => (ι i).succ),Fin.cons_injective_iff.mpr
    ⟨by rintro ⟨i,h⟩; exact Fin.succ_ne_zero _ h,
      fun _ _ h => ι.injective (Fin.succ_injective _ h)⟩⟩

omit [NeZero n] in
theorem support (sub : ∀ i ∉ Set.range ι, Q i = 0) (u : ℝ) :
    ∀ i ∉ Set.range (three ι), append u Q i = 0 := by
  intro i
  cases i using Fin.cases with
  | zero => exact fun no => (no ⟨0,rfl⟩).elim
  | succ i =>
    intro no
    rw [append,Fin.cons_succ]
    exact sub i (by rintro ⟨t,rfl⟩; exact no ⟨t.succ,by simp [three]⟩)

theorem signed {e : Fin 3 ↪ Fin n} (h : Model e p q Q x δ) (low : δ ≤ tol m)
    (high : 2*tol m*slope p q x ≤ |JointBatchAxis.total p q x|) :
    tol m ≤ |total e p q Q x| := by
  have le := h.error (a := fun _ => 1) (R := 1) (by simp)
  simp only [action,mul_one,← Finset.sum_div] at le
  change |total e p q Q x - JointBatchAxis.total p q x / slope p q x| ≤ δ at le
  rw [abs_sub_comm] at le
  have l := (abs_sub_abs_le_abs_sub _ _).trans le
  rw [abs_div,abs_of_pos h.sp] at l
  linarith only [l,low,(le_div_iff₀ h.sp).mpr high]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoField

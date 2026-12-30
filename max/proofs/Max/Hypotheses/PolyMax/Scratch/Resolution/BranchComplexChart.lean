import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexBounds
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexInverse

/-! # A complex lift of the physical transverse coordinate map

The correction is the physical Taylor error acted on by the same
two-mode inverse as in the real chart. On a complex box eight times
the original reach its Lipschitz constant is at most three eighths.
This pays the real interval and its fivefold outer circle at once.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexChart

open Electrostatics SplitScale BranchChartLine BranchComplexVector BranchComplexField
open BranchComplexInverse

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {z w : V}

def box (p : Fin n → Space) (x : Space) (M : ℕ) := 8*reach p x M
def ratio (M : ℕ) : ℝ := 1/(32768*2^M)

theorem ratios (M : ℕ) : ratio M ≤ 1/32 := by
  rw [ratio,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := M)]

theorem size (p : Fin n → Space) (x : Space) (M : ℕ) :
    box p x M = ratio M * gap p x := by
  unfold box ratio reach
  ring

theorem cost (le : L ≤ M) : 3*(2:ℝ)^L * (4096*ratio M) ≤ 1/2 := by
  rw [ratio,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le,
    show (0:ℝ) ≤ 2^M by positivity]

variable (C : Param p q x e L M)

def transform (C : Param p q x e L M) (z : V) :=
  z + lift C.B (remainder p q x z)

theorem keep (hz : ‖z‖ < box p x M) : ‖z‖ ≤ ratio M * gap p x :=
  hz.le.trans_eq (size p x M)

theorem comparison (hz : ‖z‖ < box p x M) (hw : ‖w‖ < box p x M) :
    ‖transform C z - transform C w - (z-w)‖ ≤ ‖z-w‖ / 2 := by
  have sp := Conditioned.slope_pos C.live C.root.1
  have err := BranchComplexBounds.lip C.root.1 q (ratios M) (keep hz) (keep hw)
  rw [transform,transform,add_sub_add_comm,add_sub_cancel_left,← map_sub]
  apply le_of_mul_le_mul_left _ sp
  refine (control sp.le C.inv.bound _).trans ?_
  apply (mul_le_mul_of_nonneg_left err (by positivity : (0:ℝ) ≤ 3*2^L)).trans
  linarith only [mul_le_mul_of_nonneg_right (cost C.le) (mul_nonneg sp.le (norm_nonneg (z-w)))]

theorem smooth (hz : ‖z‖ < box p x M) : DifferentiableAt ℂ (transform C) z := by
  have d := BranchComplexBounds.smooth C.root.1 q (ratios M) (keep hz)
  exact differentiableAt_id.add ((lift C.B).differentiableAt.comp z d)

abbrev Lift (C : Param p q x e L M) := Chart (transform C) (box p x M)

theorem exists_lift : Nonempty (Lift C) := by
  refine exists_chart ⟨?_,?_,fun _ _ => comparison C,fun _ => smooth C⟩
  · exact mul_pos (by norm_num) (reach_pos C.root.1 M)
  simp [transform,BranchComplexField.zero]

theorem real (h : Space) :
    transform C (embed h) = embed (C.P (x+h)) := by
  have eq := BranchChartMap.centered C.inv x (x+h)
  rw [BranchChartMap.zero C.root,sub_zero,add_sub_cancel_left] at eq
  rw [transform,physical C.root.1,BranchComplexVector.real,← map_add,C.coe,← eq]
  congr 1
  abel

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchComplexChart

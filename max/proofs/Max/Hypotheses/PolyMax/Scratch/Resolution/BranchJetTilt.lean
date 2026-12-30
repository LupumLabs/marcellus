import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetRefusal
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetCover

/-! # A different real plane repairs the physical equatorial failure

Replacing the second column by e₁+e₂ gives a pair of cubic rows
with explicit degree-two Bézout multipliers for both ends. All claims
use the same four-site array and the same centre as the failed frame.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTilt

open Polynomial Finset BranchJetZonal BranchJetFrame BranchJetPrimitive
open BranchFormPair BranchJetPrice BranchJetResultant
open BranchJetRefusal (sectionAt frame)

set_option autoImplicit false
noncomputable section

def tilted := frame 1 (by norm_num)

theorem section_eq : sectionAt tilted = C 3 * X^4 - C 18 * X^2 - C 13 := by
  refine Polynomial.funext fun t => ?_
  rw [tilted,BranchJetRefusal.evaluate]
  simp
  ring

def P : Polynomial ℝ := C 12 * X^3 - C 36 * X
def Q : Polynomial ℝ := -(C 36 * X^2) - C 52

theorem rows : derivative (sectionAt tilted) = P ∧ radial 3 (sectionAt tilted) = Q := by
  rw [section_eq,radial]
  norm_num [P,Q,derivative_pow]
  constructor <;> apply Polynomial.funext <;> intro t <;> simp <;> ring

theorem left : Solves 3 P Q 1 0 := by
  refine ⟨C (27/2080)*X,C (9/2080)*X^2 - C (1/52),?_,?_,?_,?_⟩
  · exact (natDegree_C_mul_le _ _).trans_lt (by simp)
  · apply lt_of_le_of_lt (natDegree_sub_le ..)
    apply max_lt
    · exact (natDegree_C_mul_le _ _).trans_lt (by simp)
    simp
  · apply Polynomial.funext
    intro t
    simp [P,Q]
    ring
  norm_num [cost,Finset.sum_range_succ,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem right : Solves 3 P Q 1 (width 3) := by
  refine ⟨C (1/12)*X^2 + C (13/160),C (-9/160)*X,?_,?_,?_,?_⟩
  · apply lt_of_le_of_lt (natDegree_add_le ..)
    apply max_lt
    · exact (natDegree_C_mul_le _ _).trans_lt (by simp)
    simp
  · exact (natDegree_C_mul_le _ _).trans_lt (by simp)
  · apply Polynomial.funext
    intro t
    norm_num [P,Q,width]
    ring
  norm_num [cost,Finset.sum_range_succ,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem accepted : Pair p q 0 1 3 tilted 1 := by
  change Resolves 3 (derivative (sectionAt tilted)) (radial 3 (sectionAt tilted)) 1
  rw [rows.1,rows.2]
  refine ⟨by decide,?_,?_,left,right⟩
  · apply le_trans (natDegree_sub_le ..)
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans (by simp))
  apply le_trans (natDegree_sub_le ..)
  rw [natDegree_neg]
  exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetTilt

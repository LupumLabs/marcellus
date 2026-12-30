import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rank
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependOpen

/-! # An eight-dimensional corner space

The observations are (0,0) and (0,4). The first marked site has distances
three and five. The second mark is the midpoint of the two observations.
This gives a full rank endpoint for a rational deformation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependExample

open Jet Rank Dipole Far Exclusion DependRays

set_option autoImplicit false
noncomputable section

def first : V := (3,0)
def second : V := (0,2)
def bottom : V := (0,0)
def top : V := (0,4)

theorem distinct : first ≠ second := by norm_num [first, second]

theorem opposite : Opposite first second bottom top := by
  rw [opposite_iff distinct]
  norm_num [area, first, second, bottom, top]

set_option maxHeartbeats 1800000 in
theorem independent : LinearIndependent ℝ (rows bottom top first second) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  have s₁ : √(9 : ℝ) = 3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  have s₂ : √(25 : ℝ) = 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  have s₃ : √(4 : ℝ) = 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [Prod.ext_iff] at h
  norm_num [Prod.ext_iff, Fin.sum_univ_succ, rows, source, first, second, bottom, top,
    atom, uniform, dipole, tangent, dot, outer, cross, radius, s₁, s₂, s₃] at h
  rcases h with ⟨⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩,⟨h₆,h₇⟩,h₈,h₉,h₁₀⟩
  fin_cases i <;> norm_num <;> linarith! only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependExample

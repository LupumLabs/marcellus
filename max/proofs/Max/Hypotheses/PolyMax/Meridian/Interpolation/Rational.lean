import Max.Hypotheses.PolyMax.Meridian.Interpolation.Normalize
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Descent of a normalized interpolation solution to the rationals

When the constraint matrix is rational, a rational linear retraction
preserves both its kernel and the unit normalization. Uniqueness then
forces every component of the real solution to be rational.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] (F : Family ι) {n : ℕ} {a : Fin n → ℝ}

theorem solve_rational (size : n = F.cost + 1) (inj : Function.Injective a)
    (inside : ∀ j, a j ∈ F.domain) (j : Fin n)
    (rat : ∀ r i, ∃ c : ℚ, F.row r (a i) = (c : ℝ)) :
    ∃ u : Fin n → ℚ, u j = 1 ∧ F.Realizes a (fun i => (u i : ℝ)) := by
  obtain ⟨q,unit,sol,unique⟩ := F.solve_at size inj inside j one_ne_zero
  obtain ⟨π,fix⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  let u := π ∘ q
  have u1 : u j = 1 := by simp [u,unit,fix]
  refine ⟨u,u1,?_⟩
  suffices (fun i => (u i : ℝ)) = q by rw [this]; exact sol
  apply unique
  · apply (F.prescribed_iff_rows inj inside).mpr
    intro r
    choose c hc using rat r
    have eq := (F.prescribed_iff_rows inj inside).mp sol.prescribed r
    have zero : ∑ i, u i * c i = 0 := by
      calc
        _ = π (∑ i, q i * F.row r (a i)) := by
          rw [map_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [hc, mul_comm (q i), ← Rat.smul_def, map_smul]
          exact mul_comm _ _
        _ = 0 := by rw [eq,map_zero]
    simp only [hc]
    exact_mod_cast zero
  · simp [u1]

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

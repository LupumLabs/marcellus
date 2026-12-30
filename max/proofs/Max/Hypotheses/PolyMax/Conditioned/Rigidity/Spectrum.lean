import Max.Hypotheses.PolyMax.Splitting.Coulomb
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Gain of a trace-free symmetric operator in three dimensions

If its smallest singular value is at least b, two eigenvalues with
the same sign force the opposite extreme to have magnitude at least 2b.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Rigidity

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private theorem extreme {D : Space →ₗ[ℝ] Space} {b : ℝ} (sym : D.IsSymmetric)
    (tr : LinearMap.trace ℝ Space D = 0) (gain : ∀ v, b * ‖v‖ ≤ ‖D v‖) :
    ∃ e : Space, ‖e‖ = 1 ∧ 2*b ≤ |⟪D e,e⟫| := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  let L := sym.eigenvalues dim
  let E := sym.eigenvectorBasis dim
  have eigen (i : Fin 3) : D (E i) = L i • E i := sym.apply_eigenvectorBasis dim i
  have total : L 0 + L 1 + L 2 = 0 := by
    rw [sym.trace_eq_sum_eigenvalues dim, Fin.sum_univ_three] at tr
    exact tr
  have order : Antitone L := sym.eigenvalues_antitone dim
  have mid : b ≤ |L 1| := by
    have h := gain (E 1)
    rwa [eigen, norm_smul, Real.norm_eq_abs, E.norm_eq_one, mul_one, mul_one] at h
  obtain ⟨i,hi⟩ : ∃ i, 2*b ≤ |L i| := by
    rcases le_total 0 (L 1) with pos | neg
    · rw [abs_of_nonneg pos] at mid
      exact ⟨2,by linarith [order (show (0 : Fin 3) ≤ 1 by decide), neg_le_abs (L 2)]⟩
    · rw [abs_of_nonpos neg] at mid
      exact ⟨0,by linarith [order (show (1 : Fin 3) ≤ 2 by decide), le_abs_self (L 0)]⟩
  refine ⟨E i,E.norm_eq_one i,?_⟩
  rwa [eigen, real_inner_smul_left, real_inner_self_eq_norm_sq, E.norm_eq_one, one_pow, mul_one]

theorem field_extreme {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {b : ℝ} (off : ∀ i, x ≠ p i) (gain : ∀ v, b * ‖v‖ ≤ ‖fderiv ℝ (field p q) x v‖) :
    ∃ e : Space, ‖e‖ = 1 ∧ 2*b ≤ |⟪fderiv ℝ (field p q) x e,e⟫| :=
  extreme (D := (fderiv ℝ (field p q) x).toLinearMap)
    (symmetric_fderiv_field off q) (trace_fderiv_field off q) gain

end
end Max.Hypotheses.PolyMax.Conditioned.Rigidity

import Max.Hypotheses.Electrostatics.KernelInterpolation
import Mathlib.Analysis.Complex.Liouville

/-! # Mixed Cauchy estimate for a product weight

Restrict a pair of entire functions to each complex line through zero.
The disk inequality bounds the product of the first factor at zero with
the second throughout a smaller polydisk. Differentiating once in each
coordinate costs one inverse radius per coordinate.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Metric

set_option autoImplicit false
noncomputable section

variable {a : ℕ} {F H : (Fin a → ℂ) → ℂ} {ρ M P : ℝ}

/-- Differentiate once for each position in the list, starting at the right. -/
def wordDeriv (H : (Fin a → ℂ) → ℂ) : List (Fin a) → (Fin a → ℂ) → ℂ
  | [] => H
  | i :: l => fun z => fderiv ℂ (wordDeriv H l) z (Pi.single i 1)

private theorem analytic_word (hH : ∀ z, AnalyticAt ℂ H z) (l : List (Fin a)) (z : Fin a → ℂ) :
    AnalyticAt ℂ (wordDeriv H l) z := by
  induction l with
  | nil => exact hH z
  | cons i l ih =>
    let e : Fin a → ℂ := Pi.single i 1
    exact ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp ih.fderiv

theorem hasDerivAt_word (hH : ∀ z, AnalyticAt ℂ H z) (i : Fin a) (l : List (Fin a))
    (z : Fin a → ℂ) (w : ℂ) :
    HasDerivAt (fun u : ℂ => wordDeriv H l (z + u • Pi.single i 1))
      (wordDeriv H (i :: l) (z + w • Pi.single i 1)) w := by
  let e : Fin a → ℂ := Pi.single i 1
  have hp : HasDerivAt (fun u : ℂ => z + u • e) e w := by
    simpa only [one_smul] using ((hasDerivAt_id' w).smul_const e).const_add z
  exact (analytic_word hH l _).differentiableAt.hasFDerivAt.comp_hasDerivAt w hp

theorem cauchy_word {C : ℝ} {A : ℂ} (hρ : 0 < ρ) (hH : ∀ z, AnalyticAt ℂ H z)
    (hC : ∀ z : Fin a → ℂ, (∀ i, ‖z i‖ ≤ ρ) → ‖A * H z‖ ≤ C)
    (l : List (Fin a)) (hl : l.Nodup) (z : Fin a → ℂ) (hz : ∀ i, ‖z i‖ ≤ ρ)
    (h0 : ∀ i ∈ l, z i = 0) : ‖A * wordDeriv H l z‖ ≤ C / ρ ^ l.length := by
  induction l generalizing z with
  | nil => simpa [wordDeriv] using hC z hz
  | cons i l ih =>
    let e : Fin a → ℂ := Pi.single i 1
    let p (w : ℂ) := z + w • e
    let g (w : ℂ) := A * wordDeriv H l (p w)
    have hg (w : ℂ) : HasDerivAt g (A * wordDeriv H (i :: l) (p w)) w :=
      (hasDerivAt_word hH i l z w).const_mul A
    have hgd : Differentiable ℂ g := fun w => (hg w).differentiableAt
    have hbound (w : ℂ) (hw : w ∈ sphere (0 : ℂ) ρ) : ‖g w‖ ≤ C / ρ ^ l.length := by
      apply ih (List.nodup_cons.mp hl).2 (p w)
      · intro j
        by_cases h : j = i
        · subst j
          simp [p, e, h0 i (by simp), mem_sphere_zero_iff_norm.mp hw]
        simpa [p, e, Pi.single_eq_of_ne h] using hz j
      · intro j hj
        have h : j ≠ i := by rintro rfl; exact (List.nodup_cons.mp hl).1 hj
        simp [p, e, Pi.single_eq_of_ne h, h0 j (List.mem_cons_of_mem _ hj)]
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hgd.diffContOnCl hbound
    rw [(hg 0).deriv] at h
    simpa [p, pow_succ, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

theorem mixed_interpolation (hρ : 0 < ρ) (hF : ∀ z, AnalyticAt ℂ F z)
    (hH : ∀ z, AnalyticAt ℂ H z) (h0 : ‖F 0‖ ≤ 1)
    (hP : ∀ z : Fin a → ℂ, (∀ i, ‖z i‖ ≤ 2 * ρ) → ‖F z * H z‖ ≤ P)
    (hM : ∀ z : Fin a → ℂ, (∀ i, ‖z i‖ ≤ 2 * ρ) → ‖H z‖ ≤ M) :
    (ρ ^ a * ‖F 0 * wordDeriv H (List.finRange a) 0‖) ^ 3 ≤ P * M ^ 2 := by
  have hp : 0 ≤ P := (norm_nonneg _).trans (hP 0 (by simp [hρ.le]))
  let C := (P * M ^ 2) ^ ((↑(3 : ℕ) : ℝ)⁻¹)
  have hc : 0 ≤ C := by unfold C; positivity
  have he : C ^ 3 = P * M ^ 2 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hs (z : Fin a → ℂ) (hz : ∀ i, ‖z i‖ ≤ ρ) : ‖F 0 * H z‖ ≤ C := by
    have hm (w : ℂ) (hw : ‖w‖ = 2) (i : Fin a) : ‖(w • z) i‖ ≤ 2 * ρ := by
      rw [Pi.smul_apply, norm_smul, hw]
      gcongr
      exact hz i
    have h : ‖F ((0 : ℂ) • z) * H ((1 : ℂ) • z)‖ ^ 3 ≤ P * M ^ 2 := by
      apply disk_interpolation (F := fun w => F (w • z)) (H := fun w => H (w • z))
      · exact fun w _ => (hF _).comp (f := fun u : ℂ => u • z) (by fun_prop)
      · exact fun w _ => (hH _).comp (f := fun u : ℂ => u • z) (by fun_prop)
      · simpa using h0
      · exact fun w hw => hP _ (hm w hw)
      · exact fun w hw => hM _ (hm w hw)
    rw [zero_smul, one_smul, ← he] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc (by decide : 3 ≠ 0)).mp h
  have hd := cauchy_word hρ hH hs (List.finRange a) (List.nodup_finRange a) 0
    (by simp [hρ.le]) (by simp)
  rw [List.length_finRange, le_div_iff₀ (by positivity), mul_comm] at hd
  exact (pow_le_pow_left₀ (by positivity) hd 3).trans_eq he

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

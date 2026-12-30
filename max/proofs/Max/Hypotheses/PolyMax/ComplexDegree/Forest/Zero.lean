import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Pole

/-! # Vanishing from the total degree of coordinate poles -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

variable {n k : ℕ} {s : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}
  {C : ℝ} {a : Fin n → ℂ}

private theorem bound_box {R : ℝ} (hr : 1 ≤ R) (hc : 0 ≤ C) (low : k < 3*n)
    (growth : ‖f a‖^2 * (∏ i, ‖a i‖)^3 ≤ C * ‖a‖^k)
    (box : ∀ i, R ≤ ‖a i‖ ∧ ‖a i‖ ≤ 2*R) : ‖f a‖^2 ≤ C*2^k/R := by
  have pos : 0 < R := by linarith
  have bot : R^n ≤ ∏ i, ‖a i‖ := by
    simpa using prod_le_prod (s := univ) (fun (i : Fin n) _ => pos.le)
      (fun i _ => (box i).1)
  have top := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*R)).mpr
    (fun i => (box i).2)
  rw [le_div_iff₀ pos]
  apply le_of_mul_le_mul_right _ (pow_pos pos k)
  calc
    _ = ‖f a‖^2 * R^(k+1) := by rw [pow_succ]; ring
    _ ≤ ‖f a‖^2 * (∏ i, ‖a i‖)^3 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (pow_le_pow_right₀ hr (show k+1 ≤ n*3 by omega)).trans ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) bot _
    _ ≤ C * ‖a‖^k := growth
    _ ≤ C * (2*R)^k := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Coordinate reflection rules out a first-order pole. If the remaining
growth has negative total degree, expanding the box forces zero. -/
theorem zero_of_growth (nz : ∀ a ∈ s, ∀ i, a i ≠ 0)
    (coord : ∀ a ∈ s, ∀ i, Reflected (fun z => f (slice a i z)) ∧
      ContinuousAt (fun z => f (slice a i z)) 1 ∧ ∀ᶠ z in cofinite, slice a i z ∈ s)
    (hc : 0 ≤ C) (low : k < 3*n)
    (growth : ∀ a ∈ s, ‖f a‖^2 * (∏ i, ‖a i‖)^3 ≤ C * ‖a‖^k) (ha : a ∈ s) :
    f a = 0 := by
  by_contra ne
  have pos : 0 < ‖f a‖^2 := pow_pos (norm_pos_iff.mpr ne) _
  let R := max (‖a‖+1) (C * 2^k / ‖f a‖^2 + 1)
  have one : 1 ≤ R := le_max_of_le_left (by linarith [norm_nonneg a])
  have pr : 0 < R := lt_of_lt_of_le zero_lt_one one
  have big : C * 2^k / ‖f a‖^2 < R := lt_of_lt_of_le (lt_add_one _) (le_max_right ..)
  have small : ‖f a‖ ≤ Real.sqrt (C*2^k/R) := by
    apply expand_box nz coord (fun b hb box =>
      Real.le_sqrt_of_sq_le (bound_box one hc low (growth _ hb) box)) pr univ _ ha
    · exact fun i _ => (norm_le_pi_norm a i).trans (le_max_of_le_left (by linarith))
    simp
  have le := (Real.le_sqrt (norm_nonneg _) (by positivity)).mp small
  rw [div_lt_iff₀ pos,mul_comm R] at big
  exact (not_lt_of_ge ((le_div_iff₀ pr).mp le)) big

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest

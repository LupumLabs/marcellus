import Max.Hypotheses.PolyMax.Meridian.Annihilation.Deriv
import Max.Hypotheses.PolyMax.Meridian.Layers

/-! # Annihilating line profiles forces vanishing spatial jets

A block of 2K+2 rows for a nonzero height annihilates every spatial
jet through K at both meridional points. The axis permits arbitrary block lengths. Its signed kernel is an
ordinary reciprocal distance power for blocks of even length.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Annihilation

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a q : Fin m → ℝ} {u b : ℝ} {K : ℕ}

private theorem field_eq (a q : Fin m → ℝ) :
    field (axis ∘ a) q = row a q 0 0 • id - row a q 0 1 • (fun _ => axis 1) := by
  funext y
  simp only [field, weight, Function.comp_apply, Pi.sub_apply, Pi.smul_apply', id_eq, row,
    pow_zero, mul_one, pow_one, sum_smul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sub, axis_smul (a i), smul_smul, div_mul_eq_mul_div]

theorem off_axis (hb : b ≠ 0) (h : Rows a q u b K) :
    ∀ k ≤ K, iteratedFDeriv ℝ k (field (axis ∘ a) q) (plane (u,b)) = 0 := by
  have away (i) : plane (u,b) ≠ axis (a i) := fun e => hb (congrArg (fun y : Space => y 1) e)
  intro k hk
  rw [field_eq, iteratedFDeriv_sub_apply (smooth away q 0 0 contDiff_id k)
    (smooth away q 0 1 contDiff_const k),
    h.jet away (p := 0) (l := 0) (k := k) (by omega) (by decide) contDiff_id,
    h.jet away (p := 0) (l := 1) (k := k) (by omega) (by decide) contDiff_const, sub_zero]

/-- Axial rows have one sign change across the center for odd lengths. -/
def axialKernel (d : ℝ) (length : ℕ) := d / |d| ^ 3 / d ^ (length - 1)

theorem axialKernel_even (d : ℝ) (K : ℕ) :
    axialKernel d (2*K+2) = (|d| ^ (2*K+3))⁻¹ := by
  by_cases hd : d = 0
  · simp [hd,axialKernel]
  rw [axialKernel, show 2*K+2-1 = 2*K+1 by omega, pow_succ,
    pow_add |d| (2*K) 3, (even_two_mul K).pow_abs]
  field_simp
  rw [pow_succ']

private theorem shifted {v : Fin m → ℝ} (h : ∀ l < K, ∑ i, q i * (a i^l * v i) = 0)
    (l j : ℕ) (hle : l+j < K) :
    ∑ i, q i * (a i^l * v i) * (u-a i)^j = 0 := by
  induction j generalizing l with
  | zero => simpa only [pow_zero,mul_one] using h l hle
  | succ j ih =>
    have van := congrArg₂ (fun r s : ℝ => u*r-s) (ih l (by omega)) (ih (l+1) (by omega))
    simp only [mul_zero,sub_zero,mul_sum,← sum_sub_distrib] at van
    rw [← van]
    exact sum_congr rfl fun _ _ => by ring

theorem axial (away : ∀ i, u ≠ a i)
    (h : ∀ l < K, ∑ i, q i * (a i^l * axialKernel (u-a i) K) = 0) :
    ∀ k < K, iteratedFDeriv ℝ k (field (axis ∘ a) q) (axis u) = 0 := by
  intro k hk
  rw [← Layers.axialMoment_eq_zero_iff away]
  have van := shifted (u := u) h 0 (K-1-k) (by omega)
  simp only [pow_zero,one_mul] at van
  rw [Layers.axialMoment, ← mul_zero ((-1 : ℝ)^k), ← van, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have ne := sub_ne_zero.mpr (away i)
  rw [neg_eq_neg_one_mul ((u-a i)⁻¹), mul_pow, inv_pow, axialKernel,
    pow_sub₀ _ ne (by omega : k ≤ K-1)]
  field_simp

theorem on_axis (away : ∀ i, u ≠ a i) (h : Rows a q u 0 K) :
    ∀ k ≤ 2*K+1, iteratedFDeriv ℝ k (field (axis ∘ a) q) (axis u) = 0 := by
  have e (t : ℝ) : dist (plane (u,0)) (axis t) = |u-t| :=
    (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by rw [dist_sq, sq_abs]; ring)
  refine fun k hk => axial (K := 2*K+2) away ?_ k (by omega)
  intro l hl
  simpa only [e,div_eq_mul_inv,mul_assoc,axialKernel_even] using h l (by omega)

end
end Max.Hypotheses.PolyMax.Meridian.Annihilation

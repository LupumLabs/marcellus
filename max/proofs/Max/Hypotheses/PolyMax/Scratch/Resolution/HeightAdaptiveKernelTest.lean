import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelSite

/-! # Detection implies a short band for any controlled test

For small first derivative the signed inner monopole must be small
unless the outer unsigned slope is sufficiently large. Detection gives
a lower bound on the monopole even for the kernel chosen separately at
each observation. The resulting two slope comparisons are exactly the
middle balance test of the annular cover.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelTest

open Electrostatics Conditioned HeightAnnulusSplit HeightAnnulusCases HeightAnnulusCover
open BranchSpectrum SplitScale HeightAdaptiveKernel NormedSpace Finset

set_option autoImplicit false
noncomputable section

variable {n K L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}
  {A : Finset (Fin n)} {F : Kernel} {C : ℝ}

theorem error (rad : gap p x = dist x c) (h : Split A p c x (tol L)) (q : Fin n → ℝ)
    (ctl : Control F C) :
    |response p q x F - monopole A q / dist x c^3 * F 1 (normalize (x-c))| ≤
      16*C*tol L * (mass A q / dist x c^3 + farSlope A p q c) := by
  rw [response,rad,monopole,sum_div,sum_mul,← sum_sub_distrib,← cost q A p c x,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  have close := rad.symm.trans_le (nearest p x i)
  by_cases mem : i ∈ A
  · rw [inside,if_pos mem,ref,if_pos mem,← dist_eq_norm]
    exact HeightAdaptiveKernelSite.near ctl h.ep h.pos close (h.near i mem) _
  rw [inside,if_neg mem,zero_div,zero_mul,sub_zero,ref,if_neg mem,← dist_eq_norm]
  exact HeightAdaptiveKernelSite.far ctl h.ep h.tiny h.pos close (h.far i mem) _

theorem estimate (rad : gap p x = dist x c) (h : Split A p c x (tol L)) (q : Fin n → ℝ)
    (pos : 0 < C) (ctl : Control F C) :
    |response p q x F| / C ≤ 2^28 * tol L * (mass A q / dist x c^3 + farSlope A p q c) +
      24 * (|monopole A q| / dist x c^3) := by
  have b := ctl.size 1 zero_le_one le_rfl _ (norm_normalize
    (sub_ne_zero.mpr (dist_pos.mp h.pos)))
  rw [mul_one] at b
  let z := monopole A q / dist x c^3 * F 1 (normalize (x-c))
  have main : |z| ≤ |monopole A q| / dist x c^3 * C := by
    rw [show z = _ from rfl,abs_mul,abs_div,abs_of_pos (pow_pos h.pos _)]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  have tri := abs_add_le (response p q x F - z) z
  rw [sub_add_cancel] at tri
  rw [div_le_iff₀ pos]
  apply (tri.trans (add_le_add (error rad h q ctl) main)).trans
  have a := mass_nonneg A q
  have b' := farSlope_nonneg A p q c
  have t := h.ep
  have d := h.pos
  linarith only [show 0 ≤ tol L*(mass A q / dist x c^3 + farSlope A p q c)*C by positivity,
    show 0 ≤ |monopole A q| / dist x c^3 * C by positivity]

theorem balanced (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (det : Detected p q x K) (flat : Flat p q x L) (threshold : K+10 ≤ L)
    (rad : gap p x = dist x c) (h : Split A p c x (tol L)) :
    0 < farSlope A p q c ∧ tol L * farSlope A p q c ≤ mass A q / dist x c^3 ∧
      tol L * (mass A q / dist x c^3) ≤ farSlope A p q c := by
  obtain ⟨C,F,pos,ctl,low⟩ := det
  have lo : slope p q x ≤ 2^K * (|response p q x F| / C) := by
    rw [← mul_div_assoc,le_div_iff₀ pos,mul_comm]
    exact low
  have hi : 1024*slope p q x ≤ 2^L * (|response p q x F| / C) := by
    apply (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 1024)).trans
    rw [← mul_assoc,show (1024:ℝ) = 2^10 by norm_num,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  rw [Flat,fderiv_field off] at flat
  exact HeightAnnulusBalance.scalar (div_nonneg (mass_nonneg A q) (by positivity))
    (farSlope_nonneg ..) (slope_pos live off) (h.compare q)
    (div_le_div_of_nonneg_right (monopole_le A q) (by positivity)) flat
    (HeightAnnulusBalance.monopole_bound h q) (estimate rad h q pos ctl) hi

theorem test (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (good : ¬ Flat p q x L ∨ Detected p q x K) (threshold : K+10 ≤ L) : Test p q L x := by
  intro c rad A h
  by_cases flat : Flat p q x L
  · exact Or.inr (Or.inl (balanced live root.1 (good.resolve_left (not_not.mpr flat))
      flat threshold rad h))
  exact classify h root flat

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelTest

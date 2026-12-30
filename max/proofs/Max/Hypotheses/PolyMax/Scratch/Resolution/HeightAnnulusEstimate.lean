import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSplit
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum

/-! # A scalar balance and an operator perturbation estimate

The radial field balance uses the signed monopole and the absolute
interior mass separately. The derivative test uses the unsigned
reference slope. This distinction keeps the estimates valid when
arbitrarily strong inner sources cancel in the leading monopole.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusEstimate

open Electrostatics Conditioned Conditioned.WeakSite HeightAnnulusSource HeightAnnulusSplit
open BranchSpectrum Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}
  {A : Finset (Fin n)} {ε : ℝ}

theorem linear_bound (h : Split A p c x ε) (q : Fin n → ℝ) :
    ‖linear A p q c‖ ≤ 4 * farSlope A p q c := by
  rw [linear,jacobian_eq,farSlope,Conditioned.slope,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  by_cases mem : i ∈ A
  · have zero : derivative (outside A q i) (c-p i) = 0 := by
      ext v : 1
      simp [derivative_apply,outside,mem]
    rw [zero]
    simp [outside,mem]
  have pos := h.positive i
  rw [ref,if_neg mem] at pos
  rw [dist_eq_norm]
  exact upper pos _

theorem field_bound (h : Split A p c x ε) (q : Fin n → ℝ) :
    ‖field p q x - (source (monopole A q) (x-c) + force A p q c)‖ ≤
      516 * (ε * (mass A q / dist x c^3) + farSlope A p q c) * dist x c := by
  rw [field_eq,← source_sum,← sum_sub_distrib,mass,sum_div,farSlope,Conditioned.slope,
    mul_sum,← sum_add_distrib,mul_sum,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have b := shift (h.positive i) (q i) h.tiny (h.move i)
  apply b.trans
  by_cases mem : i ∈ A
  · simp only [ref,if_pos mem,inside,outside,abs_zero,zero_div,add_zero,
      dist_sub_left,← dist_eq_norm]
    linarith only [mul_le_mul_of_nonneg_left (h.near i mem)
      (show 0 ≤ |q i| / dist x c^3 by positivity)]
  simp only [ref,if_neg mem,inside,outside,abs_zero,zero_div,mul_zero,zero_add,
    dist_sub_right,← dist_eq_norm,dist_comm c x,le_refl]

theorem radial (h : Split A p c x ε) (root : Equilibrium p q x) :
    |(|monopole A q| / dist x c^3) * dist x c - ‖force A p q c‖| ≤
      516 * (ε * (mass A q / dist x c^3) + farSlope A p q c) * dist x c := by
  have b := field_bound h q
  rw [root.2,zero_sub,norm_neg,← sub_neg_eq_add] at b
  have a := (abs_norm_sub_norm_le _ _).trans b
  rw [norm_neg,norm_source _ (sub_ne_zero.mpr (dist_pos.mp h.pos)),← dist_eq_norm] at a
  have pos := h.pos
  rwa [show |monopole A q| / dist x c^3 * dist x c = |monopole A q| / dist x c^2 by
    field_simp]

theorem error (h : Split A p c x ε) (q : Fin n → ℝ) :
    ‖jacobian p q x - (derivative (monopole A q) (x-c) + linear A p q c)‖ ≤
      16384 * ε * (mass A q / dist x c^3 + farSlope A p q c) := by
  rw [jacobian_eq,← derivative_sum,← sum_sub_distrib,← cost q A p c x,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  exact change (h.positive i) (q i) h.ep h.tiny (h.move i)

theorem gain (h : Split A p c x ε) (off : ∀ i, x ≠ p i) (strong : ¬Flat p q x L) :
    mass A q / dist x c^3 + farSlope A p q c <
      4*2^L * (16384 * ε * (mass A q / dist x c^3 + farSlope A p q c) +
        4 * (|monopole A q| / dist x c^3) + ‖linear A p q c‖) := by
  rw [Flat,fderiv_field off,not_le] at strong
  have pos : 0 < ‖x-c‖ := by rw [← dist_eq_norm]; exact h.pos
  have lo := upper pos (monopole A q)
  rw [← dist_eq_norm] at lo
  let D := derivative (monopole A q) (x-c)
  let B := linear A p q c
  have tri := norm_add_le (jacobian p q x - (D+B)) (D+B)
  rw [sub_add_cancel] at tri
  have le := tri.trans (add_le_add (error h q) ((norm_add_le ..).trans (add_le_add lo le_rfl)))
  linarith only [strong,h.compare q,mul_le_mul_of_nonneg_left le
    (by positivity : (0:ℝ) ≤ 2^L)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusEstimate

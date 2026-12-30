import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCases
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchRadial
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPeak

/-! # The cubic response of a separated observation

Freeze the nearby displacements at the centre. At relative separation
2^−(L+48), the signed monopole controls the axial cubic response with
error at most 2^28 times this separation times the reference slope.
The exterior group pays for the extra radial power directly.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusAngular

open Electrostatics Conditioned HeightAnnulusSplit HeightAnnulusCases
open BranchMoment NormedSpace Finset

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x e a : Space}
  {A : Finset (Fin n)}

def term (x e : Space) (b : ℝ) :=
  b / ‖x‖^4 * angular (normalize x) e e

theorem bound (pos : 0 < ‖x‖) (unit : ‖e‖ = 1) (b : ℝ) :
    |term x e b| ≤ |b| / ‖x‖^4 * 24 := by
  rw [term,abs_mul,abs_div,abs_of_pos (pow_pos pos 4)]
  exact mul_le_mul_of_nonneg_left
    (BranchAngle.bounded (norm_normalize (norm_pos_iff.mp pos)) unit unit) (by positivity)

theorem near (pos : 0 < dist x c) (small : dist c a ≤ tol L * dist x c)
    (unit : ‖e‖ = 1) (b : ℝ) :
    dist x c * |term (x-a) e b - term (x-c) e b| ≤
      2^28 * tol L * (|b| / dist x c^3) := by
  let d := L+30
  let sites := fun _ : Fin 1 => (0:Space)
  have off : ∀ i, x-c ≠ sites i := fun _ => sub_ne_zero.mpr (dist_pos.mp pos)
  have eq : SplitScale.gap sites (x-c) = dist x c := by
    apply le_antisymm
    · simpa [sites,dist_eq_norm] using SplitScale.nearest sites (x-c) 0
    apply le_inf'
    intro i _
    simp [sites,dist_eq_norm]
  have close : dist (x-c) (x-a) ≤ SplitScale.reach sites (x-c) (0+d) := by
    rw [dist_sub_left,BranchFlatNormal.radius,eq,zero_add,
      show d+18 = depth L by unfold d depth; omega,div_eq_inv_mul]
    exact small
  have ax := BranchCone.axis unit d
  have le := BranchRadial.term (q := fun _ => b) off close unit ax ax 0
  have same : normalize e = e := by simp [NormedSpace.normalize,unit]
  simp only [sites,sub_zero,dist_zero_right,same] at le
  apply (mul_le_mul_of_nonneg_left le pos.le).trans_eq
  rw [BranchAngle.width,tol,depth,show L+48 = d+18 by unfold d; omega,pow_add _ d 18,
    ← dist_eq_norm]
  field_simp
  norm_num

theorem far (pos : 0 < dist x c) (ep : 0 < tol L) (tiny : 8*tol L ≤ 1)
    (large : dist x c ≤ tol L * dist c a) (unit : ‖e‖ = 1) (b : ℝ) :
    dist x c * |term (x-a) e b| ≤ 2^28 * tol L * (|b| / dist c a^3) := by
  have cp := pos_of_mul_pos_right (pos.trans_le large) ep.le
  have lo : dist c a ≤ 2*dist x a := by
    linarith only [large,cp,mul_le_mul_of_nonneg_right tiny cp.le,dist_triangle_left c a x]
  have xp : 0 < dist x a := by linarith
  have bd := bound (show 0 < ‖x-a‖ by rw [← dist_eq_norm]; exact xp) unit b
  rw [← dist_eq_norm] at bd
  have cmp : |b| / dist x a^4 ≤ 16*(|b| / dist c a^4) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le lo 4) (abs_nonneg b)]
  have ub := bd.trans (mul_le_mul_of_nonneg_right cmp (by norm_num))
  apply (mul_le_mul large ub (abs_nonneg _) (by positivity)).trans
  field_simp
  linarith only [abs_nonneg b]

theorem error (h : Split A p c x (tol L)) (q : Fin n → ℝ) (unit : ‖e‖ = 1) :
    dist x c * |moment p q x e e - term (x-c) e (monopole A q)| ≤
      2^28 * tol L * (mass A q / dist x c^3 + farSlope A p q c) := by
  have eq : moment p q x e e = ∑ i, term (x-p i) e (q i) := by
    simp only [moment,term,dist_eq_norm]
  have add : term (x-c) e (monopole A q) = ∑ i, term (x-c) e (inside A q i) := by
    rw [term,monopole,sum_div,sum_mul]
    rfl
  rw [eq,add,← sum_sub_distrib,← cost q A p c x,mul_sum]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) h.pos.le).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases mem : i ∈ A
  · rw [inside,if_pos mem,ref,if_pos mem,← dist_eq_norm]
    exact near h.pos (h.near i mem) unit _
  rw [inside,if_neg mem,show term (x-c) e 0 = 0 by simp [term],sub_zero,
    ref,if_neg mem,← dist_eq_norm]
  exact far h.pos h.ep h.tiny (h.far i mem) unit _

theorem estimate (h : Split A p c x (tol L)) (q : Fin n → ℝ) (unit : ‖e‖ = 1) :
    dist x c * |moment p q x e e| ≤
      2^28 * tol L * (mass A q / dist x c^3 + farSlope A p q c) +
        24 * (|monopole A q| / dist x c^3) := by
  have pos := h.pos
  have b := bound (show 0 < ‖x-c‖ by rw [← dist_eq_norm]; exact pos) unit (monopole A q)
  rw [← dist_eq_norm] at b
  have hi := mul_le_mul_of_nonneg_left b pos.le
  rw [show dist x c * (|monopole A q| / dist x c^4 * 24) =
      24 * (|monopole A q| / dist x c^3) by field_simp] at hi
  have tri := abs_add_le (moment p q x e e - term (x-c) e (monopole A q))
    (term (x-c) e (monopole A q))
  rw [sub_add_cancel] at tri
  apply (mul_le_mul_of_nonneg_left tri pos.le).trans
  rw [mul_add]
  exact add_le_add (error h q unit) hi

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusAngular

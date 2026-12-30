import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSecant

/-! # Undoing a variable radial division

Let η and ξ be the current and anchored source displacements divided
by their positive axial coordinates t and s. If their divided difference
is E, the physical difference can still be represented by a matrix
polynomial in U/t and U/s. Its radial correction vanishes at the
anchor because the unit Coulomb kernel is homogeneous of degree −2.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentScale

open HeightLaurentSecant HeightMomentSecant Finset

set_option autoImplicit false
noncomputable section

variable {U t s z w : ℝ} {ξ η : Space} {E : Mat}

def correction (E : Mat) (ξ : Space) (z w : ℝ) (j : Fin 3) :=
  z^3 * (∑ k, E j k * ξ k) + z*w*(z+w) * field ξ j

def compress (E : Mat) (ξ : Space) (U z w : ℝ) (j k : Fin 3) :=
  (U^3)⁻¹ * (z^3 * E j k - if k = 0 then correction E ξ z w j else 0)

theorem diagonal (off : ξ ≠ 0) (up : 0 < U) (sp : 0 < s) (link : w*s = U)
    (h : ∀ j k, E j k = base ξ j k) (j k : Fin 3) :
    compress E ξ U w w j k = base (s • ξ) j k := by
  have eq : correction E ξ w w j = 0 := by
    simp only [correction,h,radial off]
    ring
  have ww : w = U/s := (eq_div_iff sp.ne').mpr link
  rw [compress,eq,ite_self,sub_zero,h,ww,scale_base sp]
  field_simp

private theorem factor (up : 0 < U) (tp : 0 < t) (sp : 0 < s) (left : z*t = U)
    (right : w*s = U) (a b c : ℝ) :
    (U^3)⁻¹ * (z^3 * (t*(a-b) + (t-s)*c) -
      (z^3*c + z*w*(z+w)*b)*(t-s)) = (t^2)⁻¹*a - (s^2)⁻¹*b := by
  rw [show z = U/t from (eq_div_iff tp.ne').mpr left,
    show w = U/s from (eq_div_iff sp.ne').mpr right]
  field_simp
  ring

theorem action (up : 0 < U) (tp : 0 < t) (sp : 0 < s) (left : z*t = U)
    (right : w*s = U) (j : Fin 3) (dx : Fin 3 → ℝ)
    (move : ∀ k, dx k = t*η k - s*ξ k) (axial : dx 0 = t-s)
    (secant : ∑ k, E j k * (η k - ξ k) = field η j - field ξ j) :
    ∑ k, compress E ξ U z w j k * dx k = field (t • η) j - field (s • ξ) j := by
  have split : ∑ k, E j k * dx k = t*(field η j - field ξ j) +
      (t-s)*(∑ k, E j k * ξ k) := by
    rw [← secant,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [move]
    ring
  simp only [compress,mul_assoc,sub_mul,ite_mul,zero_mul,sum_sub_distrib,← mul_sum,
    sum_ite_eq',mem_univ,if_true,axial]
  rw [split,rescale tp,rescale sp]
  exact factor up tp sp left right _ _ _

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentScale

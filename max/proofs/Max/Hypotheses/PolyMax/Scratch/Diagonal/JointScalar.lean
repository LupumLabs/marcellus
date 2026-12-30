import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHead

/-! # A uniform derivative comparison in one angular coordinate

Keep a separate row for the changing scale r. In the identity
(1 + r g)t = h + r e, both normalized errors have magnitude at most
one and r has magnitude at most one third. Derivatives are evaluated
on a common arbitrary vector.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointScalar

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {r g t h e : Space → ℝ} {x : Space}

theorem scalar {r g t e dr dg dt dh de S : ℝ}
    (hr : |r| ≤ 1/3) (hg : |g| ≤ 1) (he : |e| ≤ 1) (ht : |t| ≤ 1)
    (rb : |dr| ≤ S) (gb : |dg| ≤ S) (hb : |dh| ≤ S) (eb : |de| ≤ S)
    (eq : (1+r*g)*dt = dh + dr*(e-t*g) + r*(de-t*dg)) :
    |dt| ≤ 6*S := by
  have rg : |r*g| ≤ 1/3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg).trans hr
  have lo : 2/3 ≤ 1+r*g := by linarith only [(abs_le.mp rg).1]
  have lo' := mul_le_mul_of_nonneg_right lo (abs_nonneg dt)
  rw [← abs_of_pos (show 0 < 1+r*g by linarith only [lo]),← abs_mul,eq] at lo'
  have a : |e-t*g| ≤ 2 := by
    apply (abs_sub ..).trans
    rw [abs_mul]
    linarith only [he,(mul_le_of_le_one_left (abs_nonneg g) ht).trans hg]
  have b : |de-t*dg| ≤ 2*S := by
    apply (abs_sub ..).trans
    rw [abs_mul]
    linarith only [eb,(mul_le_of_le_one_left (abs_nonneg dg) ht).trans gb]
  have top := lo'.trans ((abs_add_le ..).trans (add_le_add
    (abs_add_le ..) (le_refl _)))
  rw [abs_mul,abs_mul] at top
  have z := (abs_nonneg _).trans rb
  linarith only [z,top,hb,mul_le_mul rb a (abs_nonneg _) z,
    mul_le_mul hr b (abs_nonneg _) (by norm_num)]

theorem derivative (rd : DifferentiableAt ℝ r x) (gd : DifferentiableAt ℝ g x)
    (td : DifferentiableAt ℝ t x) (hd : DifferentiableAt ℝ h x)
    (ed : DifferentiableAt ℝ e x)
    (eq : ∀ᶠ y in 𝓝 x, (1+r y*g y)*t y = h y + r y*e y) (v : Space) :
    (1+r x*g x)*fderiv ℝ t x v = fderiv ℝ h x v +
      fderiv ℝ r x v*(e x-t x*g x) + r x*(fderiv ℝ e x v-t x*fderiv ℝ g x v) := by
  have left := ((rd.hasFDerivAt.fun_mul gd.hasFDerivAt).const_add 1).fun_mul td.hasFDerivAt
  have right := hd.hasFDerivAt.add (rd.hasFDerivAt.fun_mul ed.hasFDerivAt)
  have same := DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq eq)) v
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul] at same
  linarith only [same]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointScalar

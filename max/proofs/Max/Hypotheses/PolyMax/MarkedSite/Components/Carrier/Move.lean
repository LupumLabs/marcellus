import Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier.Form

/-! # Changing the chart for a sphere or plane

About the center c, inversion interchanges the quadratic and constant
coefficients. This operation is an involution even when the carrier
passes through c. Only the pointwise identity excludes c.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

open EuclideanGeometry Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

private def translate (c : Space) (h : Form) : Form :=
  (h.1,h.2.1 + h.1 • c,h.2.2 + 2 * ⟪h.2.1,c⟫ + h.1 * ‖c‖^2)

private def swap (h : Form) : Form := (h.2.2,h.2.1,h.1)

def flip (c : Space) (h : Form) : Form :=
  translate c (swap (translate (-c) h))

private theorem translate_inv (c : Space) (h : Form) :
    translate (-c) (translate c h) = h := by
  simp only [translate,smul_neg,add_neg_cancel_right,norm_neg,inner_neg_right,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp
  ring

theorem flip_flip (c : Space) (h : Form) : flip c (flip c h) = h := by
  unfold flip
  rw [translate_inv,show swap (swap (translate (-c) h)) = translate (-c) h from rfl]
  simpa only [neg_neg] using translate_inv (-c) h

private theorem value_translate (x c : Space) (h : Form) :
    value x (translate c h) = value (x-c) h := by
  simp only [value,LinearMap.coe_mk,AddHom.coe_mk,translate,norm_sub_sq_real,
    inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_comm c x]
  ring

theorem inversion_identity {x c : Space} (ne : x ≠ c) (h : Form) :
    value x (flip c h) = dist x c ^ 2 * value (inversion c 1 x) h := by
  let y := inversion c 1 x
  have shifted : value y h = value (y-c) (translate (-c) h) := by
    rw [value_translate,sub_neg_eq_add,sub_add_cancel]
  have inv : y-c = (1 / dist x c)^2 • (x-c) := inversion_vsub_center c 1 x
  rw [flip,value_translate,shifted,inv]
  let u := translate (-c) h
  change value (x-c) (swap u) = dist x c ^ 2 * value ((1 / dist x c)^2 • (x-c)) u
  simp only [value,LinearMap.coe_mk,AddHom.coe_mk,swap,norm_smul,real_inner_smul_right,
    Real.norm_eq_abs,abs_sq,← dist_eq_norm]
  field_simp [dist_ne_zero.mpr ne]
  ring

private theorem translate_smul (c : Space) (t : ℝ) (h : Form) :
    translate c (t • h) = t • translate c h := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [translate,Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,smul_eq_mul]
  simp only [translate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  ring

def original (c : Space) (h : Form) := {x | value x (flip c h) = 0}

theorem original_scale (c : Space) (t : ℝ) (nt : t ≠ 0) (h : Form) :
    original c (t • h) = original c h := by
  have eq : flip c (t • h) = t • flip c h := by
    rw [flip,translate_smul,show ∀ y, swap (t • y) = t • swap y from fun _ => rfl,translate_smul]
    rfl
  simp [original,eq,nt]

theorem flip_ne (c : Space) {h : Form} (ne : h ≠ 0) : flip c h ≠ 0 := by
  have zero : flip c 0 = 0 := by simp [flip,translate,swap,Prod.mk_zero_zero]
  intro eq
  exact ne (by rw [← flip_flip c h,eq,zero])

end
end Max.Hypotheses.PolyMax.MarkedSite.Components.Carrier

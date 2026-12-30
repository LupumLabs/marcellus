import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOffband

/-! # Fill a weak direction with a multiple of the probe bearing

This linear correction changes only the coordinate along the target
line. The two-dimensional transverse test and the tilt control its
gain at the actual observation. No division by the weak eigenvalue or
derivative of the bearing is involved.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTilt

open Electrostatics Conditioned RaySurface RayAngle
open Resolution.BranchCone JointTailPlane JointTailChord
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {a : Plane}

def correction (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (a : Plane) (L : ℕ) :=
  (slope p q x / 2^L) • (innerSL ℝ e).smulRight (dir a)

def aug (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (a : Plane) (L : ℕ) :=
  fderiv ℝ (field p q) x + correction p q x e a L

theorem along (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (a : Plane) (L : ℕ)
    (v : Space) :
    correction p q x e a L v = (slope p q x / 2^L * ⟪e,v⟫) • dir a := by
  simp [correction,smul_smul]

theorem axial (h : Chart p q x e a L K) (v : Space) :
    slope p q x * |⟪e,v⟫| ≤ 2^(L+K) * (‖aug p q x e a L v‖ +
      ‖fderiv ℝ (field p q) x e‖ * ‖v‖) := by
  let D := fderiv ℝ (field p q) x
  let F := aug p q x e a L
  let A := correction p q x e a L
  have eq : A v = F v - D v := (add_sub_cancel_left ..).symm
  have ctrl : |⟪e,A v⟫| ≤ ‖F v‖ + ‖D e‖ * ‖v‖ := by
    rw [eq,inner_sub_right,← symmetric_fderiv_field h.off q]
    have hi := abs_real_inner_le_norm e (F v)
    rw [h.weak.1,one_mul] at hi
    exact (abs_sub _ _).trans (add_le_add hi (abs_real_inner_le_norm (D e) v))
  have sp := slope_pos h.live h.off
  unfold A at ctrl
  rw [along,real_inner_smul_right,abs_mul,abs_mul,abs_of_pos (by positivity :
    0 < slope p q x / 2^L)] at ctrl
  apply le_trans _ (mul_le_mul_of_nonneg_left ctrl (by positivity : (0:ℝ) ≤ 2^(L+K)))
  rw [pow_add]
  have paid := mul_le_mul_of_nonneg_left h.tilt
    (mul_nonneg sp.le (abs_nonneg ⟪e,v⟫))
  rw [mul_one] at paid
  exact paid.trans_eq (by field_simp)

theorem lateral (h : Chart p q x e a L K) (v : Space) :
    slope p q x * ‖v‖ ≤ 3 * (slope p q x * |⟪e,v⟫|) +
      2^L * (‖aug p q x e a L v‖ + ‖fderiv ℝ (field p q) x e‖ * ‖v‖) := by
  let D := fderiv ℝ (field p q) x
  let F := aug p q x e a L
  let A := correction p q x e a L
  have eq : D v = F v - A v := (add_sub_cancel_right ..).symm
  have sp := slope_pos h.live h.off
  have pa : 2^L * ‖A v‖ ≤ 2 * (slope p q x * |⟪e,v⟫|) := by
    unfold A
    rw [along,norm_smul,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by positivity : 0 < slope p q x / 2^L)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (RayRows.narrow h.sq) (by positivity)) (by positivity)).trans_eq
    field_simp
  have tri := norm_le_norm_sub_add v (⟪e,v⟫ • e)
  rw [norm_smul,Real.norm_eq_abs,h.weak.1,mul_one] at tri
  have high : ‖D (perp e v)‖ ≤ ‖F v‖ + ‖A v‖ + ‖D e‖ * ‖v‖ := by
    rw [perp,map_sub,map_smul,eq]
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,mul_comm ‖D e‖]
    have le := abs_real_inner_le_norm e v
    rw [h.weak.1,one_mul] at le
    exact add_le_add (norm_sub_le ..) (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  have bound := (h.trans _ (projection h.weak.1 v)).trans
    (mul_le_mul_of_nonneg_left high (by positivity))
  change ‖v‖ ≤ ‖perp e v‖ + |⟪e,v⟫| at tri
  change _ ≤ _ + 2^L * (‖F v‖ + ‖D e‖ * _)
  linarith only [mul_le_mul_of_nonneg_left tri sp.le,bound,pa]

theorem gain (h : Chart p q x e a L K) (v : Space) :
    slope p q x * ‖v‖ ≤ 2^(bits L K) * ‖aug p q x e a L v‖ := by
  have we := mul_le_mul_of_nonneg_right h.weak.2.le (norm_nonneg v)
  have ly := lateral h v
  have le := mul_le_mul_of_nonneg_right (show (2:ℝ)^L ≤ 2^(L+K) by
    gcongr <;> simp) (show 0 ≤ ‖aug p q x e a L v‖ +
      ‖fderiv ℝ (field p q) x e‖ * ‖v‖ by positivity)
  rw [bits,pow_add] at we ⊢
  linarith only [we,ly,le,axial h v,mul_nonneg
    (show 0 ≤ (2:ℝ)^(L+K) by positivity) (norm_nonneg (aug p q x e a L v))]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTilt

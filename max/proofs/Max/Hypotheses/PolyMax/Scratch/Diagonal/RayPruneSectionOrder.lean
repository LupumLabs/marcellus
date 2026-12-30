import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSpan

/-! # One axial order on the full annulus

A tilted bearing and one transverse witness put all collinear field
increments in the same double cone. The estimate applies to both
finite differences and derivatives, including at the annular faces.
It does not use the sign of the scalar field along the bearing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOrder

open Electrostatics Conditioned RaySurface RayAngle JointTailPlane JointTailChord
open Resolution.BranchCone RayPruneSectionWide
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Finset (Fin n)}
  {x c y z e v w : Space} {a : Plane} {t : ℝ}

theorem control (h : Chart p q x e a L K)
    (er : (2:ℝ)^(bits L K) * ‖w - fderiv ℝ (field p q) x v‖ ≤ slope p q x * ‖v‖ / 4)
    (line : w = t • dir a) : ‖v‖ ≤ 2 * |⟪e,v⟫| := by
  let D := fderiv ℝ (field p q) x
  have pos := (slope_pos h.live h.off).le
  have proj := abs_real_inner_le_norm e (w-D v)
  rw [h.weak.1,one_mul,inner_sub_right] at proj
  have axial : |⟪e,D v⟫| ≤ ‖D e‖ * ‖v‖ := by
    rw [← symmetric_fderiv_field h.off q]
    exact abs_real_inner_le_norm _ _
  have sub : |⟪e,w⟫| ≤ ‖w-D v‖ + ‖D e‖ * ‖v‖ :=
    by linarith only [abs_sub_abs_le_abs_sub ⟪e,w⟫ ⟪e,D v⟫,proj,axial]
  have lower : ‖w‖ ≤ 2 * (2:ℝ)^K * |⟪e,w⟫| := by
    rw [line,norm_smul,Real.norm_eq_abs,real_inner_smul_right,abs_mul]
    have bound := mul_le_mul_of_nonneg_left h.tilt (abs_nonneg t)
    linarith only [bound,mul_le_mul_of_nonneg_left (RayRows.narrow h.sq) (abs_nonneg t)]
  have total := mul_le_mul_of_nonneg_left (lower.trans
    (mul_le_mul_of_nonneg_left sub (by positivity))) (by positivity : (0:ℝ) ≤ 2^(L+1))
  have le : L+1 ≤ bits L K := by unfold bits; omega
  have weak : Weak p q x e (L+1) := by
    refine ⟨h.weak.1,lt_of_le_of_lt ?_ h.weak.2⟩
    gcongr
    norm_num
  have small : (2:ℝ)^(L+1) * ‖D v‖ ≤ slope p q x * ‖v‖ / 2 := by
    have other := mul_le_mul_of_nonneg_right h.weak.2.le (norm_nonneg v)
    have reach := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) (norm_nonneg (w-D v))
    have tri := norm_le_norm_sub_add (D v) w
    rw [norm_sub_rev] at tri
    have all := mul_le_mul_of_nonneg_left tri (by positivity : (0:ℝ) ≤ 2^(L+1))
    unfold D at total reach all ⊢
    simp only [bits,pow_add] at er other total reach all ⊢
    linarith only [er,other,total,reach,all,mul_nonneg pos (norm_nonneg v)]
  have narrow := aperture h.live h.off h.trans weak small
  have tri := norm_le_norm_sub_add v (⟪e,v⟫ • e)
  rw [norm_smul,Real.norm_eq_abs,h.weak.1,mul_one] at tri
  rw [pow_one,perp] at narrow
  linarith only [tri,narrow]

theorem lower (h : Chart p q x e a L K) (lay : RaySplit.Layout p x c s)
    (hx : Wide p q c s (bits L K) (dist x c))
    (hy : Wide p q c s (bits L K) (dist y c))
    (hz : Wide p q c s (bits L K) (dist z c))
    (diff : field p q z - field p q y = t • dir a) :
    dist y z ≤ 2 * |⟪e,z⟫-⟪e,y⟫| := by
  rw [dist_comm,dist_eq_norm,← inner_sub_right]
  apply control h _ diff
  exact (RayPruneSectionSpan.chord lay hx hy hz).trans (by
    have := slope_pos h.live h.off
    linarith only [mul_nonneg this.le (norm_nonneg (z-y))])

theorem derivative (h : Chart p q x e a L K) (lay : RaySplit.Layout p x c s)
    (hx : Wide p q c s (bits L K) (dist x c))
    (hy : Wide p q c s (bits L K) (dist y c))
    (diff : fderiv ℝ (field p q) y v = t • dir a) :
    ‖v‖ ≤ 2 * |⟪e,v⟫| := by
  apply control h _ diff
  have tri := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (field p q) y v)
    (base p q c s v) (fderiv ℝ (field p q) x v)
  rw [norm_sub_rev (base p q c s v)] at tri
  have both := mul_le_mul_of_nonneg_left tri (pos (bits L K)).le
  rw [mul_add] at both
  have cap := both.trans (add_le_add
    (RayPruneSectionDerivative.outer hy (Metric.mem_sphere.mpr rfl) v)
    (RayPruneSectionDerivative.outer hx (Metric.mem_sphere.mpr rfl) v))
  rw [depth,pow_add] at cap
  have bound := mul_le_mul_of_nonneg_right (RayPruneSectionExteriorCap.graded lay q)
    (norm_nonneg v)
  linarith only [cap,bound,mul_nonneg (RaySplit.grade_nonneg p q c s) (norm_nonneg v)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionOrder

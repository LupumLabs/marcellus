import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDerivative

/-! # Two actual contacts on every sphere of a wide annulus

A single tilted transverse observation controls the entire annulus.
The estimate uses a true Jacobian at that observation only. In
particular, neither the inner net charge nor the determinant of the
exterior matrix has to be bounded away from zero.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExteriorCap

open Electrostatics Conditioned RaySurface JointTailPlane JointTailChord JointTailTally
open RayPruneSectionModel RayPruneSectionWide RayPruneSectionTilt RayPruneSectionBearing
open Metric (sphere mem_sphere)

set_option autoImplicit false
noncomputable section

variable {n L K M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x c e : Space} {R : ℝ} {s : Finset (Fin n)} {a : Plane}

theorem cost_bound (here : Wide p q c s M (dist x c)) (sel : Wide p q c s M R)
    (v : Space) :
    depth M * (8192 * R * bill p q c R * ‖v‖ +
      ‖fderiv ℝ (field p q) x v - model p q c R v‖) ≤
      18738 * RaySplit.grade p q c s * ‖v‖ := by
  have a := RayPruneSectionDerivative.outer here (mem_sphere.mpr rfl) v
  have b := centre sel v
  have tri := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (field p q) x v)
    (base p q c s v) (model p q c R v)
  rw [norm_sub_rev (base p q c s v)] at tri
  have control := mul_le_mul_of_nonneg_left tri (pos M).le
  linarith only [a,b,control,mul_le_mul_of_nonneg_right (budget sel) (norm_nonneg v)]

theorem graded (lay : RaySplit.Layout p x c s) (q : Fin n → ℝ) :
    RaySplit.grade p q c s ≤ 65536 * slope p q x := by
  have h := (RaySplit.outer lay q).2
  rw [mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ lay.pos).mp h

theorem clear (lay : RaySplit.Layout p x c s) (here : Wide p q c s (bits L K) (dist x c))
    (sel : Wide p q c s (bits L K) R) (test : Chart p q x e a L K) :
    Clear p q c R (correction p q x e a L) := by
  refine ⟨sel.rp,RayPruneSectionWide.split sel,?_⟩
  intro v nz
  have positive := mul_pos (slope_pos test.live test.off) (norm_pos_iff.mpr nz)
  have limit := (cost_bound here sel v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (graded lay q) (by norm_num : (0:ℝ) ≤ 18738)) (norm_nonneg v))
  have g := gain test v
  have tri := norm_sub_norm_le (aug p q x e a L v)
    (model p q c R v + correction p q x e a L v)
  rw [aug,add_apply,add_sub_add_right_eq_sub] at tri
  rw [aug,add_apply] at g
  rw [depth,pow_add] at limit
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^(bits L K))
  linarith only [positive,g,limit,mul_le_mul_of_nonneg_left tri
    (by positivity : 0 ≤ (2:ℝ)^(bits L K))]

theorem two (lay : RaySplit.Layout p x c s) (here : Wide p q c s (bits L K) (dist x c))
    (sel : Wide p q c s (bits L K) R) (test : Chart p q x e a L K) :
    Capped p q (sphere c R) a 2 :=
  cap (clear lay here sel test)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExteriorCap

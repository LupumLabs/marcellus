import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneArray

/-! # Price for moving one signed charge inside the common plan

Use the nearer endpoint's inverse square times the relative edge
length capped at one. Both the field and its derivative are
controlled throughout the entire closed half-gap ball. The segment
between the two source positions need not avoid that ball.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneEdge

open Electrostatics RaySignedPair RayEuler

set_option autoImplicit false
noncomputable section

variable {x y a b : Space} {r g : ℝ}

def fee (s : ℝ) (x a b : Space) :=
  min (size s a b (radius x a b)) (|s| / radius x a b ^ 2)

theorem nonneg (s : ℝ) (x a b : Space) : 0 ≤ fee s x a b := by
  unfold fee size radius
  positivity

theorem atom (s : ℝ) (rp : 0 < r) (h : r/2 ≤ dist y a) :
    ‖force s y a‖ ≤ 4 * (|s| / r^2) ∧
      ∀ v, ‖jac s y a v‖ * r ≤ 32 * (|s| / r^2) * ‖v‖ := by
  have away := dist_pos.mp ((half_pos rp).trans_le h)
  constructor
  · rw [force,Conditioned.WeakSite.norm_source _ (sub_ne_zero.mpr away),← dist_eq_norm]
    refine (div_le_div_of_nonneg_left (abs_nonneg s) (by positivity)
      (pow_le_pow_left₀ (half_pos rp).le h 2)).trans_eq ?_
    rw [div_pow]
    ring
  intro v
  have pay : RayEuler.mass s y a ≤ |s| / (r/2)^3 :=
    div_le_div_of_nonneg_left (abs_nonneg s) (by positivity)
      (pow_le_pow_left₀ (half_pos rp).le h _)
  refine (mul_le_mul_of_nonneg_right ((RayEuler.norm_le away s v).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pay (norm_nonneg v))
      (by norm_num))) rp.le).trans_eq ?_
  field_simp
  ring

theorem direct (s : ℝ) (rp : 0 < r) (h : r/2 ≤ radius y a b) :
    ‖change s y a b‖ ≤ 64 * (|s| / r^2) ∧
      ∀ v, ‖response s y a b v‖ * r ≤ 384 * (|s| / r^2) * ‖v‖ := by
  obtain ⟨l,d⟩ := atom s rp (h.trans (min_le_left ..))
  obtain ⟨k,e⟩ := atom s rp (h.trans (min_le_right ..))
  refine ⟨(norm_sub_le ..).trans ?_,?_⟩
  · linarith only [l,k,show 0 ≤ |s| / r^2 by positivity]
  intro v
  rw [response,sub_apply]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le ..) rp.le).trans
  rw [add_mul]
  linarith only [d v,e v,show 0 ≤ |s| / r^2 * ‖v‖ by positivity]

theorem moved (s : ℝ) (rp : 0 < r) (h : r/2 ≤ radius y a b) :
    ‖change s y a b‖ ≤ 64 * size s a b r ∧
      ∀ v, ‖response s y a b v‖ * r ≤ 384 * size s a b r * ‖v‖ := by
  have eq : size s a b (r/2) = 8 * size s a b r := by
    rw [size,size,div_pow]
    ring
  obtain ⟨l,k⟩ := RaySignedPair.pair s (half_pos rp) h
  rw [eq] at l k
  refine ⟨by linarith only [l],fun v => ?_⟩
  refine (mul_le_mul_of_nonneg_right ((response s y a b).le_opNorm v) rp.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right k (norm_nonneg v)]

theorem pay (s : ℝ) (gp : 0 < g) (near : dist x y ≤ g/2) (h : g ≤ radius x a b) :
    ‖change s y a b‖ ≤ 64 * fee s x a b ∧
      ∀ v, ‖response s y a b v‖ * g ≤ 384 * fee s x a b * ‖v‖ := by
  have hp : radius x a b / 2 ≤ radius y a b := by
    have l : radius x a b ≤ dist x a := min_le_left ..
    have r : radius x a b ≤ dist x b := min_le_right ..
    exact le_min (by linarith only [l,h,near,dist_triangle x y a])
      (by linarith only [r,h,near,dist_triangle x y b])
  have low : ‖change s y a b‖ ≤ 64 * fee s x a b ∧
      ∀ v, ‖response s y a b v‖ * radius x a b ≤ 384 * fee s x a b * ‖v‖ := by
    unfold fee
    rcases min_choice (size s a b (radius x a b)) (|s| / radius x a b ^ 2) with e|e
    · rw [e]
      exact moved s (gp.trans_le h) hp
    rw [e]
    exact direct s (gp.trans_le h) hp
  exact ⟨low.1,fun v => (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (low.2 v)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneEdge

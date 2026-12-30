import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterGrid
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeControl

/-! # Physical fold eligibility from the first two derivatives

Let S be the unsigned slope, r the gap and κ the absolute cubic in
a unit kernel direction. The two tests are
8 S ‖H‖ ≤ 2ᴸ κ ‖J‖ and 8 S ≤ 2ᴸ r κ.
They use no field value or ray direction. At an ordinary spatial fold
the test holds at some finite level. A fixed shift of the level will
let the same universal constants control all comparison balls.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSignal

open Electrostatics Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayNormal RayClusterHessian RayClusterScale Conditioned
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L b : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e : Space} {C : ℝ}

def cubic (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) :=
  |⟪e,H p q x e e⟫|

structure Signal (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L : ℕ)
    (C : ℝ) (e : Space) : Prop where
  axis : Axis p q x e
  live : 0 < cubic p q x e
  width : 8*‖H p q x‖ * slope p q x ≤ 2^L * (cubic p q x e * ‖J p q x‖)
  rise : 8*C * slope p q x ≤ 2^L * (gap p x * cubic p q x e)

def passes (p : Fin n → Space) (q : Fin n → ℝ) (L : ℕ) (x : Space) :=
  Discriminant.critical p q x ∧ ∃ e, Signal p q x L 1 e

def angle (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) :=
  cubic p q x e / (8*‖H p q x‖)

theorem bounded (h : Signal p q x L C e) : cubic p q x e ≤ ‖H p q x‖ := by
  have v := RayExposeControl.estimate (H p q x) e e e
  rwa [h.axis.1,one_mul,mul_one,mul_one] at v

theorem pos (h : Signal p q x L C e) : 0 < angle p q x e :=
  div_pos h.live (mul_pos (by norm_num) (h.live.trans_le (bounded h)))

theorem small (h : Signal p q x L C e) : 8*angle p q x e ≤ 1 := by
  rw [angle,← mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num) (h.live.trans_le (bounded h)))]
  linarith only [bounded h]

theorem aperture (h : Signal p q x L C e) :
    8*angle p q x e * ‖H p q x‖ = cubic p q x e := by
  have low := h.live.trans_le (bounded h)
  rw [angle]
  field_simp

theorem width (h : Signal p q x L C e) :
    slope p q x ≤ 2^L * (angle p q x e * ‖J p q x‖) := by
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ) < 8 by norm_num)
    (h.live.trans_le (bounded h)))
  apply h.width.trans_eq
  rw [← aperture h]
  ring

theorem visible (off : ∀ i, x ≠ p i) (h : Signal p q x L C e) :
    Visible p q x L C := by
  constructor
  · apply (width h).trans
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (by linarith only [small h])) (by positivity)
  have hi := mul_le_mul_of_nonneg_left (bounded h) (gap_pos off).le
  have good := h.rise.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  linarith only [good,mul_nonneg (show (0:ℝ) ≤ 2^L by positivity)
    (mul_nonneg (gap_pos off).le (norm_nonneg (H p q x)))]

theorem raise (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (h : Signal p q x L 1 e) (le : C ≤ 2^b) : Signal p q x (L+b) C e := by
  refine ⟨h.axis,h.live,?_,?_⟩
  · rw [pow_add]
    refine h.width.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) (mul_nonneg h.live.le (norm_nonneg _)))
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_left h.rise (show (0:ℝ) ≤ 2^b by positivity),
    mul_le_mul_of_nonneg_right le (slope_pos active off).le]

theorem eventual (crit : Discriminant.critical p q x) (axis : Axis p q x e)
    (reg : J p q x ≠ 0) (live : ⟪e,H p q x e e⟫ ≠ 0) :
    ∀ᶠ k in Filter.atTop, passes p q k x := by
  have kp : 0 < cubic p q x e := abs_pos.mpr live
  have div := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have a := div.atTop_mul_const (mul_pos kp (norm_pos_iff.mpr reg))
  have b := div.atTop_mul_const (mul_pos (gap_pos crit.1) kp)
  filter_upwards [a.eventually (Filter.eventually_ge_atTop (8*‖H p q x‖ * slope p q x)),
    b.eventually (Filter.eventually_ge_atTop (8*1*slope p q x))]
    with k u v using ⟨crit,e,axis,kp,u,v⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldSignal

import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustCircle
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.WindowBlock

/-! # Exact elimination on the compact ray

For arbitrary physical weights, positivity against every planar source is
equivalent to a univariate family of seven principal minor inequalities,
with one scalar multiplier free at each radius. Neither the multiplier
nor the pivot is required to be regular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustRay

open Jet Schur WindowBlock
open Angular (twist test)
open RectRay (bounded)

set_option autoImplicit false
noncomputable section

variable {d θ : V} {k t u v : ℝ} {W : Data}

/-- The angular frame with coordinates u,v along d and its quarter turn. -/
def frame (d : V) (u v : ℝ) : V :=
  ((d.1 * u - d.2 * v) / radius d ^ 2, (d.2 * u + d.1 * v) / radius d ^ 2)

theorem along (hd : d ≠ 0) (u v : ℝ) : dot d (frame d u v) = u := by
  have h := radius_pos hd
  simp only [dot, frame]
  field_simp
  rw [radius_sq]
  ring

theorem across (hd : d ≠ 0) (u v : ℝ) : dot (twist d) (frame d u v) = v := by
  have h := radius_pos hd
  simp only [dot, frame, twist]
  field_simp
  rw [radius_sq]
  ring

theorem unit_frame (hd : d ≠ 0) (h : u ^ 2 + v ^ 2 = 1) :
    radius d * radius (frame d u v) = 1 := by
  have e (p : V) : (radius d * radius p) ^ 2 = dot d p ^ 2 + dot (twist d) p ^ 2 := by
    rw [mul_pow, radius_sq, radius_sq]
    simp only [dot, twist]
    ring
  have j := e (frame d u v)
  rw [along hd, across hd, h] at j
  have nn : 0 ≤ radius d * radius (frame d u v) := by unfold radius; positivity
  nlinarith

theorem interior (ht : 0 < t) : bounded t ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by nlinarith [RectRay.bounded_sq ht], by nlinarith [RectRay.bounded_sq ht]⟩

theorem onto (hk : k ∈ Set.Ioo (-1 : ℝ) 1) : ∃ t > 0, bounded t = k := by
  have a : 0 < 1 + k := by linarith [hk.1]
  have b : 0 < 1 - k := by linarith [hk.2]
  refine ⟨(1 + k) / (1 - k), div_pos a b, ?_⟩
  unfold bounded
  field_simp
  ring

/-- Pull back the third matrix coordinate from 1-k² to 1. -/
def slice (W : Data) (k : ℝ) : Block :=
  let B := matrix W k
  ⟨B.x, B.y, B.z, B.p * height k, B.q * height k, B.c * height k ^ 2⟩

theorem pull (W : Data) (k u v : ℝ) :
    form (slice W k) u v 1 = form (matrix W k) u v (height k) := by
  simp only [form, slice]
  ring

/-- The multiplier may vary freely with the compact radius. -/
def Test (W : Data) : Prop :=
  ∀ k ∈ Set.Ioo (-1 : ℝ) 1, ∃ l : ℝ, TrustMinors.Minors (TrustCircle.shift (slice W k) l)

theorem test_iff : Test W ↔ ∀ k ∈ Set.Ioo (-1 : ℝ) 1, ∀ u v : ℝ,
    u ^ 2 + v ^ 2 = 1 → 0 ≤ form (matrix W k) u v (height k) := by
  simp only [Test, ← TrustCircle.positive_iff, TrustCircle.Positive, pull]

/-- All angular directions really occur. This gives the converse to a
sufficient matrix test, including when every admissible shift is singular. -/
theorem positive_iff (hd : d ≠ 0) :
    Pencil.Positive d (test d (weights W)) ↔ Test W := by
  rw [test_iff]
  constructor
  · intro h k hk u v unit
    obtain ⟨t,ht,rfl⟩ := onto hk
    have e := evaluated W hd ht (unit_frame hd unit)
    rw [along hd, across hd] at e
    apply nonneg_of_mul_nonneg_right _ (show 0 < (t + 1) ^ 5 by positivity)
    rw [e]
    exact mul_nonneg (by norm_num) (h _ ht _ (unit_frame hd unit))
  intro h t ht θ hθ
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 16 by norm_num)
  rw [← evaluated _ hd ht hθ]
  exact mul_nonneg (by positivity) (h _ (interior ht) _ _ (Angular.unit hθ))

/-- Scalar contact at one compact ray. -/
def Touch (W : Data) (z : Ray) : Prop :=
  form (matrix W z.1) z.2.1 z.2.2 (height z.1) = 0

theorem touch_iff (hd : d ≠ 0) (ht : 0 < t) (hθ : radius d * radius θ = 1) :
    Touch W (ray d t θ) ↔ Pencil.value d (test d (weights W)) (t • θ) = 0 := by
  rw [Pencil.value_ray d _ ht hθ]
  have e := evaluated W hd ht hθ
  unfold Touch ray
  dsimp only
  rw [← mul_eq_zero_iff_left (show (t + 1) ^ 5 ≠ 0 by positivity), e,
    mul_eq_zero_iff_left (show (16 : ℝ) ≠ 0 by norm_num)]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustRay

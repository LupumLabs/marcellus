import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralBlock
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.RectRay

/-! # A global source test for a reciprocal pair with reflected angles

The two marked rays have coordinates (r,u,v) and (-r,u,-v) after the bounded
change of variable. The shift vanishes on every unit angular vector. A direct
polynomial identity proves vanishing at the two prescribed rays.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralRay

open Jet Inversion Pencil CentralPoly CentralBlock PackedBox
open Angular (Weights test twist)
open RectRay (bounded bounded_sq bounded_ne bounded_inv)

set_option autoImplicit false
noncomputable section

variable {d θ φ : Jet.V} {r u v t : ℝ}

/-- Equal matrix slots and opposite half-gradient slots for the two observations. -/
def weights (r u v : ℝ) : Weights :=
  let h := r ^ 2
  let B := r * v * b h u
  ⟨L h u - a h u, r * v * N h u - B, a h u, B, c h u, a h u, B, c h u⟩

/-- The unshifted quadratic on the angle circle. -/
def angle (W : Weights) (k x y : ℝ) : ℝ :=
  even (k ^ 2) * (W.a * x ^ 2 + W.c * y ^ 2) +
  (k * odd (k ^ 2)) * (2 * W.b * x * y) -
  lin (k ^ 2) * (2 * (W.m + W.a) * x) -
  (k * cross (k ^ 2)) * (2 * (W.n + W.b) * y) +
  flat (k ^ 2) * (2 * W.m + W.a)

theorem shifted (r u v k x y : ℝ) (circle : x ^ 2 + y ^ 2 = 1) :
    Schur.form (matrix (r ^ 2) u (k ^ 2) (k * r * v)) x y 1 =
      angle (weights r u v) k x y := by
  simp only [matrix, Schur.form, angle, weights, X, Y, Z, U, CentralPoly.V, F]
  linear_combination shift (r ^ 2) u (k ^ 2) * circle

private theorem compact (ht : 0 < t) :
    (t + 1) ^ 5 * even (bounded t ^ 2) = 16 * (1 + t ^ 5) ∧
    (t + 1) ^ 5 * (bounded t * odd (bounded t ^ 2)) = 16 * (t ^ 5 - 1) ∧
    (t + 1) ^ 5 * lin (bounded t ^ 2) = 16 * (t + t ^ 4) ∧
    (t + 1) ^ 5 * (bounded t * cross (bounded t ^ 2)) = 16 * (t ^ 4 - t) ∧
    (t + 1) ^ 5 * flat (bounded t ^ 2) = 16 * (t ^ 2 + t ^ 3) := by
  unfold even odd lin cross flat bounded
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Conversion for any pair of equal matrix slots. -/
theorem evaluated (W : Weights) (ha : W.u = W.a) (hb : W.v = W.b) (hc : W.w = W.c)
    (hd : d ≠ 0) (ht : 0 < t) (θ : Jet.V) :
    (t + 1) ^ 5 * angle W (bounded t) (dot d θ) (dot (twist d) θ) =
      16 * radial d (test d W) t θ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := compact ht
  rw [angle, Angular.expand hd, ha, hb, hc]
  rw [mul_add, mul_sub, mul_sub, mul_add]
  simp only [← mul_assoc ((t + 1) ^ 5)] at h₂ h₄ ⊢
  rw [h₁, h₂, h₃, h₄, h₅]
  ring

set_option maxHeartbeats 5500000 in
private theorem identity (h u : ℝ) :
    even h * (a h u * u ^ 2 + c h u * (1 - u ^ 2)) +
      2 * h * odd h * b h u * u * (1 - u ^ 2) -
      2 * lin h * L h u * u - 2 * h * cross h * N h u * (1 - u ^ 2) +
      flat h * (2 * L h u - a h u) = 0 := by
  unfold a b c high L N H even odd lin cross flat
  ring

/-- The two contacts impose no extra relation between r and the angular vector. -/
theorem contacts (r : ℝ) (circle : u ^ 2 + v ^ 2 = 1) :
    angle (weights r u v) r u v = 0 ∧ angle (weights r u v) (-r) u (-v) = 0 := by
  have e := identity (r ^ 2) u
  rw [show 1 - u ^ 2 = v ^ 2 by linarith] at e
  simp only [angle, weights, neg_sq]
  constructor <;> linear_combination e

theorem positive (hd : d ≠ 0) (p : Inside (r ^ 2) u) (circle : u ^ 2 + v ^ 2 = 1) :
    Pencil.Positive d (test d (weights r u v)) := by
  intro s hs ψ hψ
  have h := nonneg p circle (bounded_sq hs) (dot d ψ) (dot (twist d) ψ) 1
  rw [shifted _ _ _ _ _ _ (Angular.unit hψ)] at h
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 16)
  rw [← evaluated (weights r u v) rfl rfl rfl hd hs]
  exact mul_nonneg (by positivity) h

/-- Reciprocal ratios and reflected angular directions yield a global separator. -/
theorem fits (hd : d ≠ 0) (ht : 0 < t) (hn : t ≠ 1)
    (hθ : radius d * radius θ = 1) (hφ : radius d * radius φ = 1)
    (x₁ : dot d θ = u) (y₁ : dot (twist d) θ = v)
    (x₂ : dot d φ = u) (y₂ : dot (twist d) φ = -v) (nv : v ≠ 0) :
    Fits d (t • θ) ((1 / t) • φ) (test d (weights (bounded t) u v)) := by
  have circle := Angular.unit hθ
  rw [x₁, y₁] at circle
  have hv := sq_pos_of_ne_zero nv
  have p : Inside (bounded t ^ 2) u :=
    ⟨sq_pos_of_ne_zero (bounded_ne ht hn), bounded_sq ht, by nlinarith, by nlinarith⟩
  refine ⟨Angular.nonzero hd (CentralCheck.a_pos p), positive hd p circle, ?_⟩
  rw [value_ray d _ ht hθ, value_ray d _ (one_div_pos.mpr ht) hφ]
  have e₁ := evaluated (weights (bounded t) u v) rfl rfl rfl hd ht θ
  have e₂ := evaluated (weights (bounded t) u v) rfl rfl rfl hd (one_div_pos.mpr ht) φ
  obtain ⟨h₁, h₂⟩ := contacts (bounded t) circle
  rw [x₁, y₁, h₁, mul_zero] at e₁
  rw [bounded_inv ht, x₂, y₂, h₂, mul_zero] at e₂
  exact ⟨(mul_eq_zero.mp e₁.symm).resolve_left (by norm_num),
    (mul_eq_zero.mp e₂.symm).resolve_left (by norm_num)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.CentralRay

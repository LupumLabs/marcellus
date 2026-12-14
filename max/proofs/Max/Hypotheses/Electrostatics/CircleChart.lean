import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Rational coordinates on a circle with a prescribed omitted point

Choose a point on the circle that avoids every source. Using this as the
omitted point of the rational chart makes the leading coefficient of each
squared-distance numerator strictly positive.
-/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Circle coordinates relative to an orthonormal pair. -/
def circle (o e f : V) (R : ℝ) : Set V :=
  {p | ∃ x y : ℝ, x ^ 2 + y ^ 2 = R ^ 2 ∧ p = o + (x • e + y • f)}

/-- A circle of positive radius in an arbitrary affine two-plane. -/
def IsCircle (S : Set V) : Prop :=
  ∃ (o e f : V) (R : ℝ), 0 < R ∧ ‖e‖ = 1 ∧ ‖f‖ = 1 ∧
    inner ℝ e f = 0 ∧ S = circle o e f R

namespace IsCircle

private theorem parameters {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    (u = -1 ∧ v = 0) ∨
    ∃ t : ℝ, u = (1 - t ^ 2) / (1 + t ^ 2) ∧ v = 2 * t / (1 + t ^ 2) := by
  by_cases hu : 1 + u = 0
  · exact .inl ⟨by linarith, by nlinarith⟩
  right
  refine ⟨v / (1 + u), ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]
    field_simp
    linear_combination (u + 1) * h
  · rw [eq_div_iff (by positivity)]
    field_simp
    linear_combination v * h

private theorem unit_parameters (t : ℝ) :
    ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
  field_simp
  ring

/-- Rotate and scale the frame so that `o - a` is the chosen point. -/
private theorem reframe {R x y : ℝ} (hR : 0 < R) (h : x ^ 2 + y ^ 2 = R ^ 2)
    (o e f : V) :
    circle o e f R = circle o ((-x) • e + (-y) • f) ((-y) • e + x • f) 1 := by
  have rotate (u v : ℝ) :
      u • ((-x) • e + (-y) • f) + v • ((-y) • e + x • f) =
      (-x * u - y * v) • e + (-y * u + x * v) • f := by module
  ext p
  constructor
  · rintro ⟨r, s, hsq, rfl⟩
    let u := (-x * r - y * s) / R ^ 2
    let v := (-y * r + x * s) / R ^ 2
    have hu : -x * u - y * v = r := by
      unfold u v
      field_simp
      linear_combination r * h
    have hv : -y * u + x * v = s := by
      unfold u v
      field_simp
      linear_combination s * h
    refine ⟨u, v, ?_, by rw [rotate, hu, hv]⟩
    unfold u v
    field_simp
    linear_combination (r ^ 2 + s ^ 2) * h + R ^ 2 * hsq
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨_, _, ?_, by rw [rotate]⟩
    linear_combination (u ^ 2 + v ^ 2) * h + R ^ 2 * huv

/-- Every point can be chosen as the omitted point of a rational chart. -/
theorem chart {S : Set V} (hS : IsCircle S) {c : V} (hc : c ∈ S) :
    ∃ (o a b : V) (R : ℝ), 0 < R ∧ ‖a‖ = R ∧ ‖b‖ = R ∧ inner ℝ a b = 0 ∧
      c = o - a ∧ S = insert c (Set.range (fun t : ℝ =>
        o + (((1 - t ^ 2) / (1 + t ^ 2)) • a + ((2 * t) / (1 + t ^ 2)) • b))) := by
  obtain ⟨o, e, f, R, hR, he, hf, hef, rfl⟩ := hS
  obtain ⟨x, y, h, rfl⟩ := hc
  let a := (-x) • e + (-y) • f
  let b := (-y) • e + x • f
  have frame (r s u v : ℝ) :
      inner ℝ (r • e + s • f) (u • e + v • f) = r * u + s * v := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, hf, real_inner_comm e f, hef]
    ring
  have pole : o + (x • e + y • f) = o - a := by unfold a; module
  refine ⟨o, a, b, R, hR, ?_, ?_, ?_, pole, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
    rw [← real_inner_self_eq_norm_sq, frame]
    linear_combination h
  · apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
    rw [← real_inner_self_eq_norm_sq, frame]
    linear_combination h
  · rw [frame]
    ring
  rw [reframe hR h]
  change circle o a b 1 = _
  ext p
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    rw [one_pow] at huv
    rcases parameters huv with ⟨rfl, rfl⟩ | ⟨t, rfl, rfl⟩
    · exact Set.mem_insert_iff.mpr (.inl (by rw [pole]; module))
    · exact Set.mem_insert_iff.mpr (.inr ⟨t, rfl⟩)
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨-1, 0, by norm_num, by rw [pole]; module⟩
    · exact ⟨_, _, (unit_parameters t).trans (one_pow 2).symm, rfl⟩

end IsCircle
end
end Max.Hypotheses.Electrostatics

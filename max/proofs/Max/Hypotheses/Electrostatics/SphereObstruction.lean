import Max.Hypotheses.Electrostatics.SpherePolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! # An inverse-cube field cannot be a spherical polynomial

On a great circle write the coordinates as (t,s), with t along the field
point. Adding the identities at s and −s eliminates the odd part. The
remaining numerator is quadratic in t and divisible by a genuine cubic.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section

open Polynomial Module
open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n : ℕ} {f : V → ℝ}

/-- Reduction modulo s² = 1 − t² leaves two ordinary polynomials. -/
theorem circle_form (hf : f ∈ space V n) (e u : V) :
    ∃ A B : ℝ[X], ∀ t s : ℝ, s ^ 2 = 1 - t ^ 2 →
      f (t • e + s • u) = A.eval t + s * B.eval t := by
  refine Submodule.pow_induction_on_left (affine V) (C := fun g =>
    ∃ A B : ℝ[X], ∀ t s : ℝ, s ^ 2 = 1 - t ^ 2 →
      g (t • e + s • u) = A.eval t + s * B.eval t) ?_ ?_ ?_ hf
  · exact fun r => ⟨C r, 0, by simp⟩
  · intro g h hg hh
    obtain ⟨A, B, ha⟩ := hg
    obtain ⟨P, Q, hp⟩ := hh
    exact ⟨A + P, B + Q, fun t s hs => by simp [ha t s hs, hp t s hs]; ring⟩
  · intro g hg h ih
    obtain ⟨c, l, hl⟩ := mem_affine.mp hg
    obtain ⟨A, B, ha⟩ := ih
    let p := C c + C (l e) * X
    refine ⟨p * A + C (l u) * (1 - X ^ 2) * B, p * B + C (l u) * A, ?_⟩
    intro t s hs
    simp [hl, ha t s hs, p]
    linear_combination l u * B.eval t * hs

private theorem even_part {a b c d k : ℝ} (hd : d ≠ 0) (A B : ℝ[X])
    (h : ∀ t s : ℝ, s ^ 2 = 1 - t ^ 2 →
      (a - (t * b + s * c)) ^ 2 = (A.eval t + s * B.eval t) * (k - d * t) ^ 3) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let N := (C a - X * C b) ^ 2 + (1 - X ^ 2) * C c ^ 2
  let D := C k - C d * X
  have eq : N = D ^ 3 * A := by
    apply eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono
    rintro t ⟨lo, hi⟩
    let s := Real.sqrt (1 - t ^ 2)
    have hs : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    simp only [Set.mem_setOf_eq, N, D, eval_add, eval_sub, eval_pow, eval_C, eval_mul, eval_X,
      eval_one]
    linear_combination (h t s hs + h t (-s) (by rw [neg_sq, hs])) / 2 - c ^ 2 * hs
  have zero : N = 0 := by
    by_contra ne
    have deg : D.natDegree = 1 := by unfold D; compute_degree!
    have low := natDegree_le_of_dvd (show D ^ 3 ∣ N from ⟨A, eq⟩) ne
    rw [natDegree_pow, deg] at low
    have high : N.natDegree ≤ 2 := by unfold N; compute_degree
    omega
  have vanish (t : ℝ) := congrArg (eval t) zero
  have h0 := vanish 0
  have h1 := vanish 1
  simp [N] at h0 h1
  have ha : a = 0 := by nlinarith [sq_nonneg c]
  simp [ha] at h0 h1
  exact ⟨ha, h1, h0⟩

private theorem on_circle {x e u : V} {r : ℝ} (hr : r ≠ 0) (hx : x = r • e)
    (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (orth : inner ℝ e u = 0)
    (hf : f ∈ space V n) (c : ℝ) (l : V →ₗ[ℝ] ℝ)
    (eq : ∀ a, ‖a‖ = 1 → (c - l a) ^ 2 = f a * (‖x - a‖ ^ 2) ^ 3) :
    c = 0 ∧ l e = 0 ∧ l u = 0 := by
  obtain ⟨A, B, form⟩ := circle_form hf e u
  apply even_part (k := ‖x‖ ^ 2 + 1) (show 2 * r ≠ 0 from mul_ne_zero two_ne_zero hr) A B
  intro t s hs
  have unit : ‖t • e + s • u‖ = 1 := by
    have sq : ‖t • e + s • u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, orth,
        norm_smul, norm_smul, he, hu, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_one, mul_one, sq_abs, sq_abs, hs]
      ring
    nlinarith [norm_nonneg (t • e + s • u)]
  have proj : inner ℝ x (t • e + s • u) = r * t := by
    rw [hx, real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, orth]
    ring
  have dist : ‖x - (t • e + s • u)‖ ^ 2 = ‖x‖ ^ 2 + 1 - 2 * r * t := by
    rw [norm_sub_sq_real, unit, proj]
    ring
  simpa only [map_add, map_smul, smul_eq_mul, dist, form t s hs] using eq _ unit

/-- Even after clearing denominators and squaring, the spherical identity
forces the affine numerator to vanish. No division on the sphere is needed. -/
theorem obstruction (dim : 1 < finrank ℝ V) {x : V} (hx : x ≠ 0)
    (hf : f ∈ space V n) (c : ℝ) (l : V →ₗ[ℝ] ℝ)
    (eq : ∀ a, ‖a‖ = 1 → (c - l a) ^ 2 = f a * (‖x - a‖ ^ 2) ^ 3) : c = 0 ∧ l = 0 := by
  let e := ‖x‖⁻¹ • x
  have unit {z : V} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he : ‖e‖ = 1 := unit hx
  have scale : x = ‖x‖ • e := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm
  have test (z : V) (hz : z ∈ (ℝ ∙ e)ᗮ) (nz : z ≠ 0) : c = 0 ∧ l e = 0 ∧ l z = 0 := by
    have orth : inner ℝ e (‖z‖⁻¹ • z) = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz,
        mul_zero]
    obtain ⟨hc, h₁, h₂⟩ := on_circle (norm_ne_zero_iff.mpr hx) scale he (unit nz) orth hf c l eq
    rw [map_smul, smul_eq_mul] at h₂
    exact ⟨hc, h₁, (mul_eq_zero.mp h₂).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr nz))⟩
  have proper : (ℝ ∙ e)ᗮ ≠ ⊥ := by
    rw [Ne, Submodule.orthogonal_eq_bot_iff]
    intro top
    have rank := finrank_span_singleton (K := ℝ) (show e ≠ 0 by simp [← norm_ne_zero_iff, he])
    rw [top, finrank_top] at rank
    exact dim.ne rank.symm
  obtain ⟨z, hz, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot proper
  obtain ⟨hc, axis, _⟩ := test z hz nz
  refine ⟨hc, ?_⟩
  ext y
  obtain ⟨w, hw, v, hv, rfl⟩ := (ℝ ∙ e).exists_add_mem_mem_orthogonal y
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h : l v = 0 := by
    by_cases h : v = 0
    · rw [h, map_zero]
    exact (test v hv h).2.2
  simp [axis, h]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial

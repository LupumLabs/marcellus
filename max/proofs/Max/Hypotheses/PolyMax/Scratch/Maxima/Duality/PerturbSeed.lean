import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbAxis
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # Choosing the velocity of the observation and the new pole

A seed specifies a displacement d of the approximate maximum, a unit offset u
to the pole and its inverse-cube weight c. Moving by t d and placing charge
c t³ at x + t(d+u) cancels the first variation of the field at the displaced
centre. The Hessian at that centre tends to a strictly negative plane form.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbSeed

open Electrostatics Challenge Offplane Jet Actual PerturbAxis
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

/-- The exact first-order cancellation and the strict limiting Hessian test. -/
structure Seed (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) where
  u : Space
  d : Space
  c : ℝ
  unit : ‖u‖ = 1
  tangent : ⟪v, u⟫ = 0
  flat : ⟪v, d⟫ = 0
  pos : 0 < c
  eq : x ∈ equilibria q p
  cancel : fderiv ℝ (field p q) x d = c • u
  negative : ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
    iteratedFDeriv ℝ 2 (potential q p) x ![w, w] +
      c * (3 * ⟪w, u⟫ ^ 2 - ‖w‖ ^ 2) < 0

private theorem eigen {u : Space} {m d : ℝ} (unit : ‖u‖ = 1) (tangent : ⟪v, u⟫ = 0)
    (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b) (away : ∀ j, x ≠ p j)
    (form : ∀ w : Space, ⟪v, w⟫ = 0 →
      ⟪fderiv ℝ (field p q) x w, w⟫ = -(m + d) * ⟪w, w⟫ + 3 * d * ⟪w, u⟫ ^ 2) :
    fderiv ℝ (field p q) x u = (2 * d - m) • u := by
  let J := fderiv ℝ (field p q) x
  have tang : ⟪v, J u⟫ = 0 := by
    unfold J
    rw [fderiv_field away, jacobian_apply]
    simp [inner_sum, inner_sub_right, real_inner_smul_right, tangent, hx, level]
  have mixed (w : Space) (hw : ⟪v, w⟫ = 0) : ⟪J u, w⟫ = (2 * d - m) * ⟪u, w⟫ := by
    have a := form (w + u) (by rw [inner_add_right, hw, tangent, add_zero])
    have h := form u tangent
    have eq : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, unit, one_pow]
    have e : ⟪J w, u⟫ = ⟪J u, w⟫ :=
      (symmetric_fderiv_field away q w u).trans (real_inner_comm _ _)
    change ⟪J (w + u), w + u⟫ = _ at a
    simp only [map_add, inner_add_left, inner_add_right, eq, e, real_inner_comm w u] at a
    rw [eq] at h
    change ⟪J u, u⟫ = _ at h
    change ∀ w : Space, ⟪v, w⟫ = 0 → ⟪J w, w⟫ = _ at form
    rw [real_inner_comm w u]
    linarith only [a, form w hw, h]
  let z := J u - (2 * d - m) • u
  have hz : ⟪v, z⟫ = 0 := by simp [z, inner_sub_right, real_inner_smul_right, tang, tangent]
  apply sub_eq_zero.mp
  change z = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact (inner_sub_left ..).trans (by rw [real_inner_smul_left, mixed z hz, sub_self])

/-- A dominant critical jet at a nonsite in the plane supplies the data for
a single positive pole. The old physical Hessian may have a null direction. -/
theorem exists_seed (B : Axes v) (level : ∀ j, ⟪v, p j⟫ = b) (hx : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) (dom : Dominant (load (coord B ∘ p) (coord B x) q)) :
    Nonempty (Seed p q v x) := by
  obtain ⟨zero, neg⟩ := dom
  obtain ⟨A⟩ := exists_axis neg
  let u := vector B A.u
  let R := 2 * A.d - A.m
  have hp : 0 < R := A.rate_pos
  have eq : x ∈ equilibria q p := by
    rw [grad_eq B level hx, neg_eq_zero] at zero
    have ht : ⟪v, field p q x⟫ = 0 := by
      simp [field, inner_sum, real_inner_smul_right, inner_sub_right, hx, level]
    refine mem_iff.mpr ⟨away, ?_⟩
    rw [← vector_coord B ht, zero]
    simp [vector]
  have unit : ‖u‖ = 1 := by
    have h : ⟪u, u⟫ = 1 := by
      unfold u
      rw [← coord_dot, coord_vector, A.unit]
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg u]
  have tan : ⟪v, u⟫ = 0 := flat B _
  have eig : fderiv ℝ (field p q) x u = R • u := by
    apply eigen unit tan level hx away
    intro w hw
    have h := A.old (coord B w)
    rw [hess_eq B level hx away, vector_coord B hw, hessian_apply away,
      coord_dot, vector_coord B hw, coord_dot] at h
    unfold u
    linarith only [h]
  refine ⟨u, (A.strength / R) • u, A.strength, unit, tan, ?_, A.positive, eq, ?_, ?_⟩
  · rw [real_inner_smul_right, tan, mul_zero]
  · rw [map_smul, eig, smul_smul, div_mul_cancel₀ _ hp.ne']
  intro w hw nw
  have ne : coord B w ≠ 0 := by
    intro h
    exact nw (by rw [← vector_coord B hw, h]; simp [vector])
  have h := A.improves _ ne
  rw [hess_eq B level hx away, vector_coord B hw, coord_dot, coord_dot,
    vector_coord B hw, real_inner_self_eq_norm_sq] at h
  exact h

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbSeed

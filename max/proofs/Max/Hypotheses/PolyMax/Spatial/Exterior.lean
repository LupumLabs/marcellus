import Max.Hypotheses.PolyMax.Spatial.Exterior.Rank
import Max.Hypotheses.PolyMax.Spatial.Interior

/-! # Quadratic node counts for exterior equilibria

A signed rule exact at a point outside the sphere has quadratically
many active nodes when its total mass is nonzero. A second bound uses
only the nodes opposite in sign to that mass.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Spatial Planar Finset
open scoped RealInnerProductSpace

set_option autoImplicit false

variable {d : ℕ}

namespace Spatial

open Exterior

variable {ι : Type*} [Fintype ι] {u : ι → Space} {w : ι → ℝ} {a : Space}

private theorem rotate (h : Rule u w a d) (T : Space ≃ₗᵢ[ℝ] Space) :
    Rule (T ∘ u) w (T a) d := by
  intro z k hk
  let y : NullDirection := ⟨T.symm z.u, T.symm z.v,
    (T.symm.inner_map_map _ _).trans z.orthogonal, by simp [z.equal_norm]⟩
  have eq (x) : z.coord (T x) = y.coord x := by
    have inner (b : Space) : ⟪b,T x⟫ = ⟪T.symm b,x⟫ := by
      rw [← T.symm.inner_map_map b (T x), T.symm_apply_apply]
    simp only [NullDirection.coord_apply, inner, y]
  simp only [Function.comp_apply, eq]
  exact h y k hk

/-- Exterior cubature counts. The odd cutoff grants the even azimuthal
frequencies one additional coefficient. -/
theorem Rule.exterior_bounds (h : Rule u w a d) (unit : ∀ i, ‖u i‖ = 1)
    (outside : 1 < ‖a‖) (mass : ∑ i, w i ≠ 0) :
    (d/2)^2 + d%2 * (2*(d/4)+1) ≤ Fintype.card {i // w i ≠ 0} ∧
    (((d+1)/2)^2+1)/2 ≤ Fintype.card {i // (∑ j, w j) * w i < 0} := by
  let T := (ℝ ∙ (a - ‖a‖ • pole))ᗮ.reflection
  have e : T a = ‖a‖ • pole := Submodule.reflection_sub (by
    rw [norm_smul, unit_pole, mul_one, Real.norm_of_nonneg (norm_nonneg _)])
  have h' := rotate h T
  rw [e] at h'
  have u' (i) : ‖(T ∘ u) i‖ = 1 := (T.norm_map _).trans (unit i)
  exact ⟨pole_support u' h' outside mass, pole_opposite u' h' outside mass⟩

end Spatial

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x o : Space} {R : ℝ}

private theorem away_outside (radius : ∀ i, dist (p i) o = R) (outside : R < dist x o) :
    ∀ i, x ≠ p i := by
  rintro i rfl
  exact outside.ne (radius i).symm

/-- Field jets below d vanish at an exterior point of nonzero potential.
The two estimates count active strengths and opposite-sign strengths. -/
theorem Spatial.exterior_bounds (radius : ∀ i, dist (p i) o = R) (pos : 0 < R)
    (outside : R < dist x o) (mass : Kelvin.potential p q x ≠ 0)
    (zero : ∀ k < d, iteratedFDeriv ℝ k (field p q) x = 0) :
    (d/2)^2 + d%2 * (2*(d/4)+1) ≤ Fintype.card {i // q i ≠ 0} ∧
    (((d+1)/2)^2+1)/2 ≤ Fintype.card {i // Kelvin.potential p q x * q i < 0} := by
  have away := away_outside radius outside
  obtain ⟨u, a, unit, rad, rule⟩ := sphere_rule away radius pos zero
  have ha : 1 < ‖a‖ := by rwa [rad, one_lt_div pos]
  obtain ⟨all, opposite⟩ := rule.exterior_bounds unit ha mass
  constructor
  · refine all.trans_eq (Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_))
    simp [(dist_pos.mpr (away i)).ne']
  · refine opposite.trans_eq (Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_))
    change Kelvin.potential p q x * (q i / dist x (p i)) < 0 ↔ _
    rw [← mul_div_assoc, div_lt_iff₀ (dist_pos.mpr (away i)), zero_mul]

/-- A nonzero field jet and the next potential jet. The second cutoff
depends only on the number of strengths opposite in sign to the potential. -/
theorem exists_jet_outside_sphere (radius : ∀ i, dist (p i) o = R) (pos : 0 < R)
    (outside : R < dist x o) (mass : Kelvin.potential p q x ≠ 0) :
    ∃ k < min (2 * (Nat.sqrt (Fintype.card {i // q i ≠ 0}) + 1))
      (2 * Nat.sqrt (2 * Fintype.card {i // Kelvin.potential p q x * q i < 0}) + 1),
      iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  let m := Fintype.card {i // q i ≠ 0}
  let j := Fintype.card {i // Kelvin.potential p q x * q i < 0}
  let D := min (2 * (Nat.sqrt m + 1)) (2 * Nat.sqrt (2*j) + 1)
  have h : ¬ ∀ k < D, iteratedFDeriv ℝ k (field p q) x = 0 := by
    intro hz
    obtain ⟨all, opposite⟩ := Spatial.exterior_bounds radius pos outside mass hz
    have le : (D/2)^2 ≤ m := (Nat.le_add_right _ _).trans all
    have other : (((D+1)/2)^2+1)/2 ≤ j := opposite
    rcases min_choice (2 * (Nat.sqrt m + 1)) (2 * Nat.sqrt (2*j) + 1) with e | e
    · rw [show D = _ from e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at le
      exact (Nat.lt_succ_sqrt' m).not_ge le
    · rw [show (D+1)/2 = Nat.sqrt (2*j)+1 by unfold D; omega] at other
      have := Nat.lt_succ_sqrt' (2*j)
      rw [Nat.succ_eq_add_one] at this
      omega
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  exact ⟨k, hk, hne, (potential_jet_succ_eq_zero_iff (away_outside radius outside) q k).not.mpr hne⟩

end Max.Hypotheses.PolyMax

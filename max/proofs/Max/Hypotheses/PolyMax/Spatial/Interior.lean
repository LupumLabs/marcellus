import Max.Hypotheses.PolyMax.Spatial.Minimum
import Max.Hypotheses.PolyMax.Spatial.Spherical
import Mathlib.Data.Nat.Sqrt

/-! # Quadratic node counts for interior equilibria

Harmonic measure is strictly positive on nonzero polynomial squares.
Only the charges of the same sign as the potential are needed in the
count. Positive charges force the observation point into the interior.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Spatial Planar Finset

set_option autoImplicit false

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x o : Space} {R : ℝ}

/-- Normalize the inverted sites to the unit sphere and keep the
evaluation point. Its norm is the original relative radius. -/
theorem Spatial.sphere_rule (away : ∀ i, x ≠ p i)
    (radius : ∀ i, dist (p i) o = R) (pos : 0 < R)
    (zero : ∀ k < d, iteratedFDeriv ℝ k (field p q) x = 0) :
    ∃ (u : Fin n → Space) (a : Space), (∀ i, ‖u i‖ = 1) ∧ ‖a‖ = dist x o / R ∧
      Rule u (fun i => q i / dist x (p i)) a d := by
  let scale := ‖x - o‖ ^ 2 - R ^ 2
  let a := R⁻¹ • (x - o)
  let u (i) := R⁻¹ • (x - o - scale • invSite x (p i))
  refine ⟨u, a, fun i => ?_, ?_, ?_⟩
  · rw [show u i = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le,
      sphere_transform away radius i, inv_mul_cancel₀ pos.ne']
  · rw [show a = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le,
      ← dist_eq_norm, div_eq_inv_mul]
  have eq : u = fun i => (-(R⁻¹ * scale)) • (invSite x ∘ p) i + a := by
    ext i : 1
    simp only [u, a, smul_sub, smul_smul, neg_smul, Function.comp_apply]
    abel
  rw [eq]
  simpa only [smul_zero, zero_add] using (field_rule away zero).affine (-(R⁻¹ * scale)) a

private theorem away_inside (radius : ∀ i, dist (p i) o = R) (inside : dist x o < R) :
    ∀ i, x ≠ p i := by
  rintro i rfl
  exact inside.ne (radius i)

theorem Spatial.same_sign_bound (radius : ∀ i, dist (p i) o = R) (inside : dist x o < R)
    (mass : Kelvin.potential p q x ≠ 0)
    (zero : ∀ k < d, iteratedFDeriv ℝ k (field p q) x = 0) :
    (d / 2 + 1) ^ 2 ≤ Fintype.card {i // 0 < Kelvin.potential p q x * q i} := by
  have away := away_inside radius inside
  have pos := lt_of_le_of_lt dist_nonneg inside
  obtain ⟨u, a, unit, rad, rule⟩ := sphere_rule away radius pos zero
  have ha : ‖a‖ < 1 := by rwa [rad, div_lt_one pos]
  refine le_trans (rule.card_bound unit ha mass) (le_of_eq (Fintype.card_congr
    (Equiv.subtypeEquivRight fun i => ?_)))
  change 0 < Kelvin.potential p q x * (q i / dist x (p i)) ↔ _
  rw [← mul_div_assoc, div_pos_iff_of_pos_right (dist_pos.mpr (away i))]

/-- A signed interior rule with nonzero potential has a field jet of
order strictly below twice the integer square root of its same-sign count. -/
theorem exists_jet_inside_sphere (radius : ∀ i, dist (p i) o = R) (inside : dist x o < R)
    (mass : Kelvin.potential p q x ≠ 0) :
    ∃ k < 2 * Nat.sqrt (Fintype.card {i // 0 < Kelvin.potential p q x * q i}),
      iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  let m := Fintype.card {i // 0 < Kelvin.potential p q x * q i}
  have h : ¬ ∀ k < 2 * Nat.sqrt m, iteratedFDeriv ℝ k (field p q) x = 0 := by
    intro hz
    have bad := Spatial.same_sign_bound radius inside mass hz
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at bad
    exact (Nat.lt_succ_sqrt' m).not_ge bad
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  exact ⟨k, hk, hne, (potential_jet_succ_eq_zero_iff (away_inside radius inside) q k).not.mpr hne⟩

/-- For positive cospherical charges the bound holds at every equilibrium. -/
theorem exists_positive_spherical_jet [NeZero n] (pos : ∀ i, 0 < q i)
    (radius : ∀ i, dist (p i) o = R) (eq : Equilibrium p q x) :
    ∃ k < 2 * Nat.sqrt n, iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  have mass : 0 < Kelvin.potential p q x :=
    sum_pos (fun i _ => div_pos (pos i) (dist_pos.mpr (eq.1 i))) univ_nonempty
  obtain ⟨k, hk, jets⟩ := exists_jet_inside_sphere radius
    (equilibrium_inside_sphere pos radius eq) mass.ne'
  have le : Fintype.card {i // 0 < Kelvin.potential p q x * q i} ≤ n :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  exact ⟨k, hk.trans_le (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt le)), jets⟩

end Max.Hypotheses.PolyMax

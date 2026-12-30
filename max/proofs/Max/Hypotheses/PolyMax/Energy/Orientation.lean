import Max.Hypotheses.PolyMax.Energy.Cleared
import Max.Hypotheses.PolyMax.Energy.Derivative
import Max.Hypotheses.PolyMax.Energy.Exterior
import Max.Hypotheses.PolyMax.Index.Signed.Correction

/-! # Orientation of the cleared energy zeros

The three disjoint contributions are the negative site zeros, the
positive physical roots, and the reversed signs of the level fiber.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x a : Space}

theorem cleared_zero_iff :
    cleared p q a x = 0 ↔ x ∈ Set.range p ∨ Equilibrium p q x ∨ x ∈ fiber p q a := by
  by_cases site : x ∈ Set.range p
  · obtain ⟨i, rfl⟩ := site
    exact iff_of_true (cleared_site _ _ _ _) (Or.inl (Set.mem_range_self _))
  have away : ∀ i, x ≠ p i := fun i h => site ⟨i,h.symm⟩
  rw [or_iff_right site, cleared_eq q a away, smul_eq_zero,
    or_iff_right (pow_ne_zero _ (Index.factor_pos away).ne')]
  by_cases zero : field p q x = 0
  · exact iff_of_true (tilted_zero _ ⟨away, zero⟩) (Or.inl ⟨away, zero⟩)
  rw [tilted_zero_iff zero, or_iff_right (show ¬ Equilibrium p q x from fun h => zero h.2)]
  exact ⟨fun h => ⟨away, zero, h⟩, fun h => h.2.2⟩

theorem cleared_deriv (away : ∀ i, x ≠ p i) (zero : tilted p q a x = 0) :
    fderiv ℝ (cleared p q a) x =
      Index.factor p univ x ^ 2 • fderiv ℝ (tilted p q a) x := by
  have eq : cleared p q a =ᶠ[𝓝 x] fun y => Index.factor p univ y ^ 2 • tilted p q a y :=
    (eventually_all.mpr fun i => eventually_ne_nhds (away i)).mono fun _ h => cleared_eq q a h
  rw [eq.fderiv_eq, fderiv_fun_smul
    (((Index.contDiff_factor p univ).pow 2).differentiable (by norm_num) x)
    (diff_tilted q a away), zero]
  simp

theorem physical_sign (a : Space) (hx : Nondegenerate p q x) :
    0 < (fderiv ℝ (cleared p q a) x).det := by
  rw [cleared_deriv hx.1.1 (tilted_zero _ hx.1), Index.det_scale]
  exact mul_pos (pow_pos (pow_pos (Index.factor_pos hx.1.1) _) _) (equilibrium_det _ hx)

theorem fiber_sign (hx : x ∈ fiber p q a) :
    ∃ c : ℝ, c < 0 ∧ fderiv ℝ (cleared p q a) x = c • fderiv ℝ (level p q) x := by
  obtain ⟨away, nz, eq⟩ := hx
  rw [cleared_deriv away ((tilted_zero_iff nz).mpr eq), level_deriv away nz eq, smul_smul]
  exact ⟨_, mul_neg_of_pos_of_neg (pow_pos (Index.factor_pos away) _)
    (neg_neg_of_pos (pow_pos (norm_pos_iff.mpr nz) _)), rfl⟩

theorem cleared_regular (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (reg : ∀ y, Equilibrium p q y → Nondegenerate p q y) (ha : RegularLevel p q a)
    (x : Space) (hx : cleared p q a x = 0) :
    Function.Bijective (fderiv ℝ (cleared p q a) x) := by
  rw [← det_ne_iff_bijective]
  rcases cleared_zero_iff.mp hx with ⟨i,rfl⟩ | h | h
  · exact (det_cleared_site_neg hp hq _ _).ne
  · exact (physical_sign _ (reg _ h)).ne'
  obtain ⟨_, neg, eq⟩ := fiber_sign h
  rw [eq, Index.det_scale]
  exact mul_ne_zero (pow_ne_zero _ neg.ne) ((det_ne_iff_bijective _).mpr (ha x h))

theorem cleared_exterior (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0) (ha : a ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space, R ≤ ‖x‖ → 0 < ⟪cleared p q a x, a⟫ := by
  obtain ⟨R, pos, out⟩ := exterior far ha
  refine ⟨max R ((∑ i, ‖p i‖) + 1), lt_of_lt_of_le pos (le_max_left _ _), ?_⟩
  intro x hx
  obtain ⟨lo, hi⟩ := max_le_iff.mp hx
  have away (i) : x ≠ p i := by
    have le : ‖p i‖ ≤ ∑ j, ‖p j‖ := single_le_sum (fun j _ => norm_nonneg (p j)) (mem_univ i)
    exact fun eq => ((le.trans_lt (lt_add_one _)).trans_le hi).ne (congrArg norm eq.symm)
  rw [cleared_eq q a away, real_inner_smul_left]
  exact mul_pos (pow_pos (Index.factor_pos away) 2) (out x lo)

end
end Max.Hypotheses.PolyMax.Energy

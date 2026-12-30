import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustRay
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Far

/-! # Completeness of the eight angular coefficients

Annihilating the uniform fields is forced by the full source inequalities.
The angular gradient difference and two symmetric blocks give independent
coordinates on this annihilator for any two distinct observations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustBasis

open Jet Module WindowBlock TrustRay
open Angular (test twist cross)

set_option autoImplicit false
noncomputable section

/-- The two multiplier entries do not affect physical weights. -/
abbrev Eight := Fin 8 → ℝ

/-- Add two zeros for the unused shifts. -/
def extend (w : Eight) : Data := ![w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7,0,0]

/-- Retain the gradient difference and the two symmetric blocks. -/
def physical (W : Data) : Eight := ![W 0,W 1,W 2,W 3,W 4,W 5,W 6,W 7]

/-- The angular linear forms as a function of their coordinates. -/
def functional (d : V) : Eight →ₗ[ℝ] Dual ℝ Two where
  toFun w := test d ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7⟩
  map_add' w z := by
    apply LinearMap.ext
    intro J
    simp [test]
    ring
  map_smul' s w := by
    apply LinearMap.ext
    intro J
    simp [test]
    ring

/-- The two-dimensional space to annihilate. -/
def uniform : V →ₗ[ℝ] Two where
  toFun := Far.uniform
  map_add' p q := by simp [Far.uniform]
  map_smul' s p := by simp [Far.uniform]

variable {d : V} {W : Data} {L : Dual ℝ Two}

theorem apply_physical (d : V) (W : Data) :
    functional d (physical W) = test d (weights W) := rfl

private theorem pure (d z : V) : quad d (outer z) = dot d z ^ 2 := by
  rw [quad_outer]
  unfold dot
  ring

private theorem polar (d z : V) : cross d (outer z) = 2 * dot d z * dot (twist d) z := by
  simp only [cross, LinearMap.sub_apply, pure, dot, Prod.fst_add, Prod.snd_add]
  ring

/-- Inverse queries can read off the two gradient and six symmetric coefficients. -/
theorem injective (hd : d ≠ 0) : Function.Injective (functional d) := by
  rw [injective_iff_map_eq_zero]
  intro w h
  have p (r s u v a b : ℝ) := LinearMap.congr_fun h
    ((frame d r s, outer (frame d u v)), (0, outer (frame d a b)))
  simp only [functional, test, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, sub_zero, pure, polar, along hd, across hd] at p
  have h₀ := p 1 0 0 0 0 0
  have h₁ := p 0 1 0 0 0 0
  have h₂ := p 0 0 1 0 0 0
  have h₃ := p 0 0 1 1 0 0
  have h₄ := p 0 0 0 1 0 0
  have h₅ := p 0 0 0 0 1 0
  have h₆ := p 0 0 0 0 1 1
  have h₇ := p 0 0 0 0 0 1
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  funext i
  fin_cases i <;> simp <;> linarith

/-- The basis fills the eight-dimensional annihilator. -/
theorem range (hd : d ≠ 0) :
    (functional d).range = uniform.range.dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨p,rfl⟩
    simp [functional, test, uniform, Far.uniform, dot]
  have hi : Function.Injective uniform := fun _ _ e => congrArg (fun J : Two => J.1.1) e
  have sum := Subspace.finrank_add_finrank_dualAnnihilator_eq uniform.range
  rw [LinearMap.finrank_range_of_inj hi, dim_two] at sum
  rw [LinearMap.finrank_range_of_inj (injective hd)]
  norm_num [V, finrank_prod, Eight] at sum ⊢
  omega

/-- Every admissible functional has a realization, including at a rank drop. -/
theorem realize (hd : d ≠ 0) (h : ∀ p, L (Far.uniform p) = 0) :
    ∃ W : Data, test d (weights W) = L := by
  have m : L ∈ (functional d).range := by
    rw [range hd, Submodule.mem_dualAnnihilator]
    rintro _ ⟨p,rfl⟩
    exact h p
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp m
  exact ⟨extend w, hw⟩

/-- Nontriviality does not count the shift parameters. -/
theorem nonzero_iff (hd : d ≠ 0) : test d (weights W) ≠ 0 ↔ physical W ≠ 0 := by
  rw [← apply_physical, ← map_zero (functional d), (injective hd).ne_iff]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustBasis

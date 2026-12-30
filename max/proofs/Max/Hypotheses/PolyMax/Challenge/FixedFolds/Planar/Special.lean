import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Parallel

/-! # Two explicit planar fibers -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Set

variable {V : Submodule ℝ Space} {e v X : V}

private theorem flip (v X : Space) : tidal v (-X) = tidal v X := by
  rw [tidal_eq,tidal_eq,norm_neg,inner_neg_left]
  module

private theorem compare (dim : Module.finrank ℝ V ≤ 2) (nv : v ≠ 0)
    {X Y : V} (nx : X ≠ 0) (ny : Y ≠ 0) : tidal v X = tidal v Y ↔ Y = X ∨ Y = -X := by
  constructor
  · intro h
    exact (parallel dim X.property Y.property v.property (Submodule.coe_eq_zero.not.mpr nx)
      (Submodule.coe_eq_zero.not.mpr ny) (Submodule.coe_eq_zero.not.mpr nv) h).imp
      Subtype.ext Subtype.ext
  rintro (rfl|rfl)
  · rfl
  rw [Submodule.coe_neg,flip]

theorem same (dim : Module.finrank ℝ V ≤ 2) (ne : e ≠ 0) (nv : v ≠ 0) :
    locus e v v = {(1/2:ℝ) • e} := by
  ext X
  change _ ↔ X = _
  constructor
  · intro h
    have eq := (compare dim nv h.1 h.2.1).mp h.2.2
    rcases eq with e|e
    · exact (ne (sub_eq_self.mp e)).elim
    linear_combination (norm := module) (1/2:ℝ) • e
  rintro rfl
  have nx : (1/2:ℝ) • e ≠ 0 := smul_ne_zero (by norm_num) ne
  have eq : (1/2:ℝ) • e - e = -((1/2:ℝ) • e) := by module
  have ny := eq.symm ▸ neg_ne_zero.mpr nx
  exact ⟨nx,ny,(compare dim nv nx ny).mpr (Or.inr eq)⟩

theorem special (dim : Module.finrank ℝ V ≤ 2) (ne : e ≠ 0) (nv : v ≠ 0) :
    locus e v ((8:ℝ) • v) = {-e,(1/3:ℝ) • e} := by
  ext X
  have reduce (hx : X ≠ 0) (hy : X-e ≠ 0) :
      tidal v X = tidal ((8:ℝ) • (v:Space)) ((X:Space)-e) ↔
        (1/2:ℝ) • (X-e) = X ∨ (1/2:ℝ) • (X-e) = -X := by
    rw [← compare dim nv hx (smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) hy),
      Submodule.coe_smul_of_tower,Submodule.coe_sub,tidal_scale (by norm_num : (0:ℝ)<1/2),
      Five.scale]
    norm_num
  change _ ↔ X = -e ∨ X = (1/3:ℝ) • e
  constructor
  · intro h
    rcases (reduce h.1 h.2.1).mp h.2.2 with eq|eq
    · left
      linear_combination (norm := module) (-2:ℝ) • eq
    right
    linear_combination (norm := module) (2/3:ℝ) • eq
  rintro (rfl|rfl)
  · have hx := neg_ne_zero.mpr ne
    have hy : -e - e ≠ 0 := by
      rw [show -e - e = (-2:ℝ) • e by module]
      exact smul_ne_zero (by norm_num) ne
    exact ⟨hx,hy,(reduce hx hy).mpr (Or.inl (by module))⟩
  have hx := smul_ne_zero (by norm_num : (1/3:ℝ) ≠ 0) ne
  have hy : (1/3:ℝ) • e - e ≠ 0 := by
    rw [show (1/3:ℝ) • e - e = (-2/3:ℝ) • e by module]
    exact smul_ne_zero (by norm_num) ne
  exact ⟨hx,hy,(reduce hx hy).mpr (Or.inr (by module))⟩

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

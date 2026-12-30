import Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceEnergy

/-! # Robust slice rank on a finite real cube

A slice decomposition is encoded by three subspaces containing all
one-dimensional fibres of the corresponding three summands, each in
its own orientation. This allows a different cut for each block.
For the unit diagonal the squared Frobenius loss plus the total slice
budget is at least the number of labels. The empty sample is allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Slices

open Finset Projector Tensor SliceEnergy

set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I]

def Lines (V : Submodule ℝ (Euclid I)) (T : Cube I) : Prop :=
  ∀ i j, WithLp.toLp 2 (T i j) ∈ V

def Has (r : ℕ) (T : Cube I) : Prop :=
  ∃ (U V W : Submodule ℝ (Euclid I)) (A B C : Cube I),
    Module.finrank ℝ U + Module.finrank ℝ V + Module.finrank ℝ W ≤ r ∧
    Lines U A ∧ Lines V B ∧ Lines W C ∧ T = rotate A + rotate (rotate B) + C

variable {U V W : Submodule ℝ (Euclid I)} {A B C T : Cube I} {r : ℕ}

theorem vanish (h : Lines W C) : third (project Wᗮ) C = 0 := by
  funext i j
  change (Wᗮ.starProjection (WithLp.toLp 2 (C i j))).ofLp = 0
  rw [Submodule.starProjection_orthogonal_apply_eq_zero (h i j)]
  rfl

theorem erase (a : Lines U A) (b : Lines V B) (c : Lines W C) :
    cut U V W (rotate A + rotate (rotate B) + C) = 0 := by
  have hx : first (project Uᗮ) (rotate A) = 0 := by
    change rotate (third (project Uᗮ) A) = 0
    rw [vanish a,map_zero]
  have hy : second (project Vᗮ) (rotate (rotate B)) = 0 := by
    change rotate (rotate (third (project Vᗮ) B)) = 0
    rw [vanish b,map_zero,map_zero]
  simp only [cut,LinearMap.comp_apply,map_add,hx,map_zero,zero_add]
  rw [← xy,hy,map_zero,map_zero,zero_add,← yz,← xz,vanish c,map_zero,map_zero]

variable [DecidableEq I]

/-- Squared-error stability. All three families may use different cuts. -/
theorem robust (h : Has r T) : (Fintype.card I : ℝ) ≤ mass (delta - T) + r := by
  obtain ⟨U,V,W,A,B,C,cost,a,b,c,rfl⟩ := h
  have h₁ := lower U V W
  have h₂ := contract U V W (delta - (rotate A + rotate (rotate B) + C))
  rw [map_sub,erase a b c,sub_zero] at h₂
  have h₃ : (Module.finrank ℝ U : ℝ) + Module.finrank ℝ V + Module.finrank ℝ W ≤ r :=
    by exact_mod_cast cost
  linarith only [h₁,h₂,h₃]

theorem exact_bound (h : Has r (delta : Cube I)) : Fintype.card I ≤ r := by
  have bd := robust h
  simp [mass,energy] at bd
  exact bd

theorem integer (h : Has r T) (err : mass (delta - T) < 1) : Fintype.card I ≤ r := by
  by_contra! bad
  have step : (r : ℝ) + 1 ≤ Fintype.card I := by exact_mod_cast bad
  linarith only [robust h,err,step]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Slices

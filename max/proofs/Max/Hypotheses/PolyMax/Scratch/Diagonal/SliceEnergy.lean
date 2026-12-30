import Max.Hypotheses.PolyMax.Scratch.Diagonal.Tensor

/-! # The diagonal survives three inexpensive projections

On a unit diagonal, removing a subspace in one leg costs its dimension
in squared norm. Earlier cuts in other legs cannot increase the cost
since the projections commute and are contractions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceEnergy

open Finset Projector Tensor

set_option autoImplicit false
noncomputable section

variable {I : Type*} [Fintype I]

def cut (U V W : Submodule ℝ (Euclid I)) : Operator I :=
  (third (project Wᗮ)).comp ((second (project Vᗮ)).comp (first (project Uᗮ)))

theorem contract (U V W : Submodule ℝ (Euclid I)) (T : Cube I) :
    mass (cut U V W T) ≤ mass T := by
  simp only [cut,LinearMap.comp_apply]
  exact (contractZ _ W).trans ((contractY _ V).trans (contractX T U))

variable [DecidableEq I]

def delta : Cube I := fun i j => if i = j then Pi.single i 1 else 0

omit [Fintype I] in
theorem entry (i j k : I) :
    delta i j k = if i = j ∧ j = k then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [delta,Pi.single_apply,eq_comm]
  simp [delta,h]

omit [Fintype I] in
theorem cycle : rotate (delta : Cube I) = delta := by
  funext i j k
  change delta j k i = delta i j k
  have e : (j = k ∧ k = i) ↔ (i = j ∧ j = k) := by grind
  rw [entry,entry,if_congr e rfl rfl]

theorem total : mass (delta : Cube I) = Fintype.card I := by
  simp [mass,delta,energy,Pi.single_apply,ite_apply]

theorem costZ (V : Submodule ℝ (Euclid I)) :
    mass (third (project V) delta) = Module.finrank ℝ V := by
  rw [← cost,mass]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · change energy (project V (delta i i)) = _
    simp [delta]
  · intro j _ h
    change energy (project V (delta i j)) = 0
    simp [delta,h.symm,energy]
  · simp

theorem costX (V : Submodule ℝ (Euclid I)) :
    mass (first (project V) delta) = Module.finrank ℝ V := by
  simp only [first,LinearMap.comp_apply,turn,cycle,costZ]

theorem costY (V : Submodule ℝ (Euclid I)) :
    mass (second (project V) delta) = Module.finrank ℝ V := by
  simp only [second,LinearMap.comp_apply,turn,cycle,costZ]

theorem lower (U V W : Submodule ℝ (Euclid I)) :
    (Fintype.card I : ℝ) ≤ mass (cut U V W delta) + Module.finrank ℝ U +
      Module.finrank ℝ V + Module.finrank ℝ W := by
  have hu := partitionX delta U
  rw [total,costX] at hu
  have hv := partitionY (first (project Uᗮ) delta) V
  have hw := partition (second (project Vᗮ) (first (project Uᗮ) delta)) W
  have bv := contractX (second (project V) delta) U
  rw [xy,costY] at bv
  have bw := (contractY (first (project Uᗮ) (third (project W) delta)) V).trans
    (contractX _ U)
  rw [xz,yz,costZ] at bw
  simp only [cut,LinearMap.comp_apply]
  linarith only [hu,hv,hw,bv,bw]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceEnergy

import Mhd.Hall.Layer.Root

/-!
# Why the trial margin needs a correction

A zero trial has margin one and zero flux jumps. On the unit periodic
three-by-three slab a unit residual can nevertheless move the center to
a shear where an exact curl gives negative directional work.
-/

namespace Mhd.HallLayer.Obstruction

open HallAdjoint (hallCross dot)
open HallAdjoint.Periodic (cartesian Field pair)
open NativeHallGuide HallMidpoint HallTerminalObservation

noncomputable section

def grid : Grid (Site 3 3 1) := ⟨cartesian 3 3 1, (1, 1, 1), by norm_num⟩

def pulse (i : Fin 3) : ℝ := if i = 0 then -1 else 0

def shear : Density (Site 3 3 1) := field 3 1 0 pulse

private def potential : Density (Site 3 3 1) := fun p ↦
  (0, 0, if p.1 = 0 ∧ p.2.1 = 0 ∨ p.1 = 1 ∧ p.2.1 = 1 then 1 else 0)

def direction : Density (Site 3 3 1) := curl grid potential

private theorem norm_sq : nativeSize grid direction ^ 2 = 8 := by
  rw [nativeSize_sq]
  norm_num [metricPair, Grid.volume, pair, Fintype.sum_prod_type, Fin.sum_univ_three,
    dot, grid, cartesian, direction, potential, curl, Field.ofComponents, Field.x, Field.y,
    Field.z, Fin.add_def, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem work : metricPair grid shear (rate grid 1 direction) = -1 / 16 := by
  rw [rate, ← neg_one_smul ℝ (curl grid _), metricPair_smul_right, curl_adjoint,
    electricField, scatter_adjoint, shear, gathered_current_field (m := grid) rfl]
  norm_num [metricPair, Grid.volume, pair, Fintype.sum_prod_type, Fin.sum_univ_three,
    dot, hallCross, grid, pulse, cartesian, direction, potential, curl, current, gatherEdges,
    pairing, scatter, gatherFaces, Module.End.mul_apply, Field.ofComponents, Field.x, Field.y,
    Field.z, Fin.add_def, Fin.sub_def, -zero_sub, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

/-- The trial is zero, the initial field is the shear, and the guide is zero.
The exact midpoint is the shear itself. Despite the unit trial margin, the
work on a curl of two axial edges changes sign at the corrected center. -/
theorem trial_margin_fails :
    (∀ i : Fin 3, jump 1 0 i = 0) ∧
    (∑ i, (0 - pulse i) ^ 2) = 1 ∧
    DirectionalCoercive grid 1 512 0 1 ∧
    guidePreconditioner grid 1 0 512 shear = shear ∧
    midpointResidual grid 1 0 512 shear shear = 0 ∧
    direction ∈ LinearMap.range (curl grid) ∧
    nativeSize grid direction ^ 2 + (512 / 2) * metricPair grid shear (rate grid 1 direction) =
      -8 ∧
    ¬ DirectionalCoercive grid 1 512 shear 0 := by
  have solve : guidePreconditioner grid 1 0 512 shear = shear := by
    change guidePreconditioner grid (material 3 1 1) 0 512 (field 3 1 0 pulse) = _
    rw [guidePreconditioner_field (m := grid) rfl]
    simp [shear]
    rfl
  have ht : TransverseLayers grid shear := transverseLayers_field (m := grid) rfl 0 pulse
  have hk : Layered grid (1 : Site 3 3 1 → ℝ) := ⟨rfl, rfl⟩
  have hd : direction ∈ LinearMap.range (curl grid) := ⟨potential, rfl⟩
  refine ⟨?_, ?_, ?_, solve, ht.root hk solve, hd, ?_, ?_⟩
  · simp [jump, flux]
  · norm_num [Fin.sum_univ_three, pulse, show (2 : Fin 3) ≠ 0 by decide]
  · intro d _
    simp [metricPair, pair, dot]
  · norm_num [norm_sq, work]
  · intro h
    have := h direction hd
    norm_num [norm_sq, work] at this

/-- On a three-cycle the two differences share a neighbor. A factor of
two fails even after rounding the Euclidean radius up to five. -/
theorem three_cycle_jump :
    let k : Fin 3 → ℝ := ![1, 1, -1]
    let u : Fin 3 → ℝ := ![-2, -2, 4]
    (∀ i, |k i| = 1) ∧
      (∑ i, u i ^ 2) = 24 ∧ 4 ^ 2 < (∑ i, u i ^ 2) ∧ (∑ i, u i ^ 2) ≤ 5 ^ 2 ∧
      jump k u 0 = 12 ∧ 2 * 5 < |jump k u 0| := by
  intro k u
  have hj : jump k u 0 = 12 := by
    change (1 : ℝ) * (4 - -2) - 1 * (-2 - 4) = 12
    norm_num
  have hu : (∑ i, u i ^ 2) = 24 := by
    rw [Fin.sum_univ_three]
    change (-2 : ℝ) ^ 2 + (-2) ^ 2 + 4 ^ 2 = 24
    norm_num
  refine ⟨?_, hu, by norm_num [hu], by norm_num [hu], hj, by norm_num [hj]⟩
  intro i
  fin_cases i <;> norm_num [k]

/-- Four is forced for componentwise error transfer, already at unit
material and unit error. This is a supremum norm statement on the line. -/
theorem jump_factor_sharp {C : ℝ}
    (h : ∀ u : Fin 4 → ℝ, (∀ i, |u i| ≤ 1) → ∀ i, |jump 1 u i| ≤ C) :
    4 ≤ C := by
  let u : Fin 4 → ℝ := ![-1, -1, 1, 1]
  have hu : ∀ i, |u i| ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [u]
  have he : jump 1 u 0 = 4 := by
    change (1 : ℝ) * (1 - -1) - 1 * (-1 - 1) = 4
    norm_num
  simpa [he] using h u hu 0

end

end Mhd.HallLayer.Obstruction

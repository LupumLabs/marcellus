import Navier.GroundedPotential.Voxel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Conservation of the original grounded rows on an actual voxel mask. -/

namespace Navier.GroundedPotential

private def opposite : Face → Face
  | .xMin => .xMax
  | .xMax => .xMin
  | .yMin => .yMax
  | .yMax => .yMin
  | .zMin => .zMax
  | .zMax => .zMin

private theorem opposite_twice (face : Face) : opposite (opposite face) = face := by
  cases face <;> rfl

private theorem step_reverse {p q : Cell} {face : Face} (step : p.step face = some q) :
    q.step (opposite face) = some p := by
  rcases p with ⟨px, py, pz⟩
  rcases q with ⟨qx, qy, qz⟩
  cases face <;> simp only [Cell.step, opposite] at step ⊢
  all_goals
    first
    | split at step
      · simp at step
      · simp only [Option.some.injEq, Cell.mk.injEq] at step ⊢
        omega
    | simp only [Option.some.injEq, Cell.mk.injEq] at step
      split
      · omega
      · simp only [Option.some.injEq, Cell.mk.injEq]
        omega

namespace Mask

noncomputable section

local instance activeFintype (mask : Mask) : Fintype mask.Active := Fintype.ofFinite mask.Active

def outlets (mask : Mask) : Finset mask.Active :=
  Finset.univ.filter fun p => mask.graph.outlet p = true

@[simp] theorem mem_outlets (mask : Mask) (p : mask.Active) :
    p ∈ mask.outlets ↔ mask.graph.outlet p = true := by
  simp [outlets]

private def inlets (mask : Mask) : Finset mask.Active :=
  Finset.univ.filter fun p => mask.graph.inlet p = true

private theorem mem_inlets (mask : Mask) (p : mask.Active) :
    p ∈ mask.inlets ↔ Dimensions.inlet p.val = true := by
  simp [inlets, graph]

private theorem inlet_card (mask : Mask) (admissible : mask.Admissible) :
    mask.inlets.card = mask.size.ny * mask.size.nz := by
  let toPlane (p : ↥mask.inlets) : Fin mask.size.ny × Fin mask.size.nz :=
    (⟨p.val.val.y, (mask.bounds p.val).2.1⟩, ⟨p.val.val.z, (mask.bounds p.val).2.2⟩)
  let fromPlane (yz : Fin mask.size.ny × Fin mask.size.nz) : ↥mask.inlets := by
    let cell : Cell := ⟨0, yz.1.val, yz.2.val⟩
    have axial := admissible.axial
    have nxPos : 0 < mask.size.nx := by omega
    have inBounds : mask.size.inBounds cell = true := by
      simp [Dimensions.inBounds, cell, nxPos, yz.1.isLt, yz.2.isLt]
    have atInlet : Dimensions.inlet cell = true := rfl
    let active : mask.Active := ⟨cell, admissible.openings cell inBounds (.inl atInlet)⟩
    exact ⟨active, (mask.mem_inlets active).2 atInlet⟩
  let equivalence : ↥mask.inlets ≃ Fin mask.size.ny × Fin mask.size.nz :=
    { toFun := toPlane
      invFun := fromPlane
      left_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        change (⟨0, p.val.val.y, p.val.val.z⟩ : Cell) = p.val.val
        have hx : p.val.val.x = 0 := by
          simpa only [Dimensions.inlet, beq_iff_eq] using (mask.mem_inlets p.val).1 p.property
        rw [← hx]
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_congr equivalence

private theorem neighbor_reverse {mask : Mask} {p q : mask.Active} {face : Face}
    (neighbor : mask.graph.neighbor p face = some q) :
    mask.graph.neighbor q (opposite face) = some p :=
  (mask.neighbor_iff_step q p _).2 (step_reverse ((mask.neighbor_iff_step p q face).1 neighbor))

private def directedFlux (mask : Mask) (u : mask.Active → ℝ) (face : Face)
    (p q : mask.Active) : ℝ :=
  if mask.graph.neighbor p face = some q then u p - u q else 0

private theorem opposite_flux (mask : Mask) (u : mask.Active → ℝ) (face : Face)
    (p q : mask.Active) : mask.directedFlux u face p q = -mask.directedFlux u (opposite face) q p := by
  have reverse : mask.graph.neighbor p face = some q ↔
      mask.graph.neighbor q (opposite face) = some p := by
    refine ⟨neighbor_reverse, fun h => ?_⟩
    simpa only [opposite_twice] using neighbor_reverse h
  simp only [directedFlux, reverse]
  split <;> simp [neg_sub]

private theorem sum_directedFlux (mask : Mask) (u : mask.Active → ℝ) (face : Face)
    (p : mask.Active) : (∑ q, mask.directedFlux u face p q) = mask.graph.difference u p face := by
  classical
  cases neighbor : mask.graph.neighbor p face with
  | none => simp [directedFlux, Graph.difference, neighbor]
  | some q => simp [directedFlux, Graph.difference, neighbor]

private theorem sum_opposite (mask : Mask) (u : mask.Active → ℝ) (face : Face) :
    (∑ p, mask.graph.difference u p face) = -(∑ p, mask.graph.difference u p (opposite face)) := by
  simp_rw [← mask.sum_directedFlux]
  calc
    (∑ p, ∑ q, mask.directedFlux u face p q) =
        ∑ p, ∑ q, -mask.directedFlux u (opposite face) q p := by
      simp_rw [mask.opposite_flux u face]
    _ = -(∑ p, ∑ q, mask.directedFlux u (opposite face) p q) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_neg_distrib]

private theorem sum_internal (mask : Mask) (u : mask.Active → ℝ) :
    (∑ p, Face.sum (mask.graph.difference u p)) = 0 := by
  simp only [Face.sum, Finset.sum_add_distrib]
  have x := mask.sum_opposite u .xMin
  have y := mask.sum_opposite u .yMin
  have z := mask.sum_opposite u .zMin
  simp only [opposite] at x y z
  linarith

/-- Unit forcing on the complete inlet discharges through the coefficient-two outlet. -/
theorem outlet_flux_balance (mask : Mask) (admissible : mask.Admissible)
    {u : mask.Active → ℝ} (solved : mask.graph.Solution u) :
    2 * (∑ p ∈ mask.outlets, u p) = (mask.size.ny : ℝ) * (mask.size.nz : ℝ) := by
  have rows : (∑ p, mask.graph.row u p) = ∑ p, mask.graph.source (1 : ℝ) p :=
    Finset.sum_congr rfl fun p _ => solved p
  simp only [Graph.row, Finset.sum_add_distrib, mask.sum_internal, zero_add] at rows
  calc
    2 * (∑ p ∈ mask.outlets, u p) = ∑ p, mask.graph.ground u p := by
      simp only [outlets, Finset.mul_sum, Graph.ground, Finset.sum_filter, mul_ite, mul_zero]
    _ = ∑ p, mask.graph.source (1 : ℝ) p := rows
    _ = ∑ p ∈ mask.inlets, (1 : ℝ) := by
      simp only [inlets, Graph.source, Finset.sum_filter]
    _ = (mask.inlets.card : ℝ) := by simp
    _ = (mask.size.ny : ℝ) * (mask.size.nz : ℝ) := by exact_mod_cast mask.inlet_card admissible

end
end Mask
end Navier.GroundedPotential

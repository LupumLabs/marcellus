import Navier.GroundedPotential.RoutedData
import Mathlib.Tactic.IntervalCases

/-! Kernel replay of the routed occupancy, forced solution, and exact shared-face data. -/

namespace Navier.GroundedPotential.Routed

theorem size_eq : certificate.size = ⟨101, 15, 16⟩ := rfl

theorem denominator_ne_zero : certificate.denominator ≠ 0 := by decide +kernel

-- Small blocks cap the kernel's local reduction cache for the literal table.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_block (block : Nat) (inside : block < 25) :
    (List.range' (4 * block) 4).all certificate.checkPlane = true := by
  interval_cases block <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_last : certificate.checkPlane 100 = true := by decide +kernel

theorem covered : certificate.Covered := by
  intro x inside
  change x < 101 at inside
  by_cases main : x < 100
  · have inBlock : x ∈ List.range' (4 * (x / 4)) 4 := List.mem_range'_1.mpr (by omega)
    exact List.all_eq_true.mp (checked_block (x / 4) (by omega)) x inBlock
  · have final : x = 100 := by omega
    rw [final]
    exact checked_last

theorem admissible : certificate.mask.Admissible where
  axial := by decide +kernel
  lateral := by decide +kernel
  openings := certificate.full_openings covered
  outletReachable := certificate.outlet_reachable covered

theorem solved : certificate.mask.graph.Solution certificate.potential :=
  certificate.solution covered denominator_ne_zero

theorem forced : ∃! u : certificate.mask.Active → ℝ, certificate.mask.graph.Solution u :=
  ⟨certificate.potential, solved, fun _ candidate =>
    certificate.mask.graph.unique admissible.outletReachable candidate solved⟩

noncomputable def lower : certificate.mask.Active := ⟨⟨50, 7, 7⟩, by decide +kernel⟩

noncomputable def upper : certificate.mask.Active := ⟨⟨50, 7, 8⟩, by decide +kernel⟩

theorem shared : certificate.mask.graph.neighbor lower .zMax = some upper :=
  (certificate.mask.neighbor_iff_step lower upper .zMax).2 rfl

theorem shared_reverse : certificate.mask.graph.neighbor upper .zMin = some lower :=
  (certificate.mask.neighbor_iff_step upper lower .zMin).2 rfl

theorem shared_zero : certificate.potential lower = certificate.potential upper := by
  have equal : certificate.numerator lower = certificate.numerator upper := by decide +kernel
  unfold Certificate.potential
  rw [equal]

/-- The two face traces use common tangential cell centres and the shared normal origin. -/
noncomputable def faceOrigin : ℝ × ℝ × ℝ :=
  ((lower.val.x : ℝ) + 1 / 2, (lower.val.y : ℝ) + 1 / 2, (upper.val.z : ℝ))

theorem face_origin_eq : faceOrigin = (101 / 2, 15 / 2, 8) := by
  norm_num [faceOrigin, lower, upper]

def lowerExpected : Face → ℤ × ℤ
  | .xMin => (-1639008, 79427)
  | .xMax => (22605, 364)
  | .yMin => (-1434240, 79427)
  | .yMax => (21075, 364)
  | .zMin => (-6457992, 79427)
  | .zMax => (0, 1)

def upperExpected : Face → ℤ × ℤ
  | .xMin => (-1434240, 79427)
  | .xMax => (21075, 364)
  | .yMin => (-1639008, 79427)
  | .yMax => (22605, 364)
  | .zMin => (0, 1)
  | .zMax => (-6457992, 79427)

theorem lower_outward (face : Face) : certificate.outward lower face =
    ((lowerExpected face).1 : ℝ) / ((lowerExpected face).2 : ℝ) := by
  apply certificate.outward_eq denominator_ne_zero
  · cases face <;> decide +kernel
  · cases face <;> decide +kernel

theorem upper_outward (face : Face) : certificate.outward upper face =
    ((upperExpected face).1 : ℝ) / ((upperExpected face).2 : ℝ) := by
  apply certificate.outward_eq denominator_ne_zero
  · cases face <;> decide +kernel
  · cases face <;> decide +kernel

end Navier.GroundedPotential.Routed

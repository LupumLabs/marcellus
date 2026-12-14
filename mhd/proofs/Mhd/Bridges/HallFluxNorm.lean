import Mhd.Bridges.HallSquare
import Mhd.Hall.HallFrozenStencil

/-!
# From accepted flux streams to the Hall defect in density units

Each site contributes one residual flux sample on each of its three faces.
The site enumeration fixes the storage order. The integer totals come from
the captured accumulator. Sample enclosures and outward bounds for floating
point rescaling, addition and square root are explicit hypotheses.
-/

namespace Mhd.HallDirectional

open Aeneas.Std Result
open HallSquare HallMidpoint NativeHallGuide

variable {Site : Type*} {n : ℕ}

/-- One axis of the flux accumulator. The unit of `upper` is squared density.
The two transverse mesh spacings determine the face area. A zero sample may
be represented by a zero significand at any lag. -/
structure AxisRun (e : Fin n ≃ Site) (area : ℝ) (component : Site → ℝ) where
  samples : List (U64 × U32)
  peak : ℤ
  total : U128
  upper : ℝ
  accepted : accumulate 0#u128 samples = ok (some total)
  covers : List.Forall₂ (Covers peak) (List.ofFn fun i ↦ area * component (e i)) samples
  scaled : (total.val : ℝ) * (2 : ℝ) ^ (2 * peak - 62) / area ^ 2 ≤ upper

/-- One accepted stream per face orientation, with the same site order but
independent peak exponents. The field `r` is in physical density units. -/
structure ResidualRuns (grid : Grid Site) (e : Fin n ≃ Site) (r : Density Site) (R : ℝ) where
  x : AxisRun e (grid.spacing.2.1 * grid.spacing.2.2) (fun q ↦ (r q).1)
  y : AxisRun e (grid.spacing.2.2 * grid.spacing.1) (fun q ↦ (r q).2.1)
  z : AxisRun e (grid.spacing.1 * grid.spacing.2.1) (fun q ↦ (r q).2.2)
  nonneg : 0 ≤ R
  sum_le : x.upper + y.upper + z.upper ≤ R ^ 2

variable [Fintype Site] {e : Fin n ≃ Site}

/-- Undo the flux scaling on the full sum after the captured fold. -/
theorem AxisRun.sum_sq_le {area : ℝ} {component : Site → ℝ}
    (run : AxisRun e area component) (ha : 0 < area) :
    ∑ q, component q ^ 2 ≤ run.upper := by
  have h := accumulate_enclosure run.accepted run.covers
  rw [List.map_ofFn, List.sum_ofFn] at h
  refine le_trans ?_ run.scaled
  rw [le_div_iff₀ (pow_pos ha 2), ← Equiv.sum_comp e (fun q ↦ component q ^ 2),
    Finset.sum_mul]
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply, mul_pow, mul_comm]

/-- Three accepted streams bound an unweighted Euclidean density norm. -/
theorem ResidualRuns.densityL2_le {grid : Grid Site} {r : Density Site} {R : ℝ}
    (runs : ResidualRuns grid e r R) : densityL2 r ≤ R := by
  obtain ⟨hx, hy, hz⟩ := grid.spacing_pos
  refine Real.sqrt_le_iff.mpr ⟨runs.nonneg, le_trans ?_ runs.sum_le⟩
  simp only [HallAdjoint.Periodic.pair, HallAdjoint.dot, Finset.sum_add_distrib, ← sq]
  exact add_le_add (add_le_add (runs.x.sum_sq_le (mul_pos hy hz))
    (runs.y.sum_sq_le (mul_pos hz hx))) (runs.z.sum_sq_le (mul_pos hx hy))

/-- info: 'Mhd.HallDirectional.AxisRun.sum_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AxisRun.sum_sq_le

/-- info: 'Mhd.HallDirectional.ResidualRuns.densityL2_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ResidualRuns.densityL2_le

end Mhd.HallDirectional

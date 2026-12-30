import Max.Hypotheses.PolyMax.Scratch.Resolution.FloorSum
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightProject

/-! # Aggregate determinant budget on a single integer array

The sum of the bit losses of any finite sample of regular Maxwell
equilibria is bounded by a single polynomial-relation cost, after a
uniform overhead of 3 + ⌈log₂(|sample|+1)²⌉ bits per observation. The
determinants need not be distinct. Sites may collide, equilibrium
positions may be arbitrarily large and other roots may be singular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightTotal

open Electrostatics Lift LiftInteger LiftProject

set_option autoImplicit false
noncomputable section

def cap (n h w : ℕ) := Floor.cost (n + 4) 25 (128 * h + w + 3)

variable {n h w L : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {s : Finset Space}

theorem total (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ s, Nondegenerate (sites a) (charges q) x)
    (size : (s.card + 1) ^ 2 ≤ 2 ^ w) {bits : Space → ℕ}
    (low : ∀ x ∈ s, (2 : ℝ) ^ (bits x + w + 3) * |relative (sites a) (charges q) x| ≤ 1) :
    ∑ x ∈ s, bits x ≤ cap n h w := by
  have active := HeightFloor.active live
  obtain ⟨c, bd, inj, nz⟩ := projection reg active
  have sm (j) := (bd j).trans size
  let point := atRoot (sites a) (charges q)
  let proj := HeightProject.project a q c
  have val (x) (hx : x ∈ s) : Height.value (proj none) (point x) =
      base (sites a) (charges q) x * FloorProject.affine c (coordinates x) :=
    HeightProject.observable a q c (reg x hx).1.1
  have dim : Fintype.card (Slot n) = n + 4 := by
    simp only [Slot, Index, Annulus.Lift.Coord, Fintype.card_option, Fintype.card_sum,
      Fintype.card_fin]
    omega
  rw [cap, ← dim]
  have cost := HeightProject.bound H sm
  refine FloorSum.total (fun i => (cost i).degree) (fun i => (cost i).bits)
    (HeightProject.equations a q c) (x := point)
    (fun x hx => section_at (reg x hx) active) ?_ ?_ ?_
  · intro x hx y hy e
    exact inj hx hy ((val x hx).symm.trans (e.trans (val y hy)))
  · intro x hx
    exact fun e => nz x hx ((val x hx).symm.trans e)
  intro x hx
  change (2 : ℝ) ^ (bits x + 1) * |Height.value (proj none) (point x)| ≤ 1
  rw [val x hx]
  exact small sm (low x hx)

theorem tail (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ s, Nondegenerate (sites a) (charges q) x)
    (size : (s.card + 1) ^ 2 ≤ 2 ^ w)
    (low : ∀ x ∈ s, (2 : ℝ) ^ (L + w + 3) * |relative (sites a) (charges q) x| ≤ 1) :
    s.card * L ≤ cap n h w := by
  simpa using total (bits := fun _ => L) H live reg size low

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightTotal

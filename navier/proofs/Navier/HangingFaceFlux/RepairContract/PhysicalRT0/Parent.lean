import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Constraints

/-! Exact restriction of a pre-refinement RT₀ parent field to the four children. -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (lo)
open FiniteComparison.SplitRT0 (coefficientIndex horizontalComponent verticalComponent cellDivergence)

noncomputable section

/-- Physical coefficients `(A+B*x, C+D*y)` on the unsplit unit square. -/
structure ParentRT0 where
  xConst : ℝ
  xSlope : ℝ
  yConst : ℝ
  ySlope : ℝ

namespace ParentRT0

def eval (p : ParentRT0) (z : ℂ) : ℂ := ⟨p.xConst+p.xSlope*z.re, p.yConst+p.ySlope*z.im⟩

/-- Restriction uses the child center for the constant mode and cell half-width for the slope. -/
def restrict (p : ParentRT0) (k : Fin 16) : ℝ :=
  let i : Fin 2 := ⟨k.val / 8, by omega⟩
  let j : Fin 2 := ⟨k.val / 4 % 2, by omega⟩
  match k.val % 4 with
  | 0 => p.xConst + p.xSlope*(lo i + 1/4)
  | 1 => p.xSlope/4
  | 2 => p.yConst + p.ySlope*(lo j + 1/4)
  | _ => p.ySlope/4

private theorem coefficients (p : ParentRT0) (i j : Fin 2) :
    p.restrict (coefficientIndex i j 0) = p.xConst + p.xSlope*(lo i+1/4) ∧
    p.restrict (coefficientIndex i j 1) = p.xSlope/4 ∧
    p.restrict (coefficientIndex i j 2) = p.yConst + p.ySlope*(lo j+1/4) ∧
    p.restrict (coefficientIndex i j 3) = p.ySlope/4 := by
  fin_cases i <;> fin_cases j <;> norm_num [restrict, coefficientIndex, lo]

theorem restriction_eq (p : ParentRT0) (c : TargetGap.Child) (z : ℂ) : fluxPiece p.restrict c z = p.eval z := by
  obtain ⟨a,b,c',d⟩ := p.coefficients c.1 c.2
  apply Complex.ext <;> simp only [fluxPiece, horizontalComponent, verticalComponent, a,b,c',d,
    centeredCoordinate, referenceCoordinate, eval] <;> ring

/-- A supplied parent must already realize the prescribed source and half-edge normals. -/
structure Admitted (p : ParentRT0) (d : Data) : Prop where
  source : ∀ c, p.xSlope+p.ySlope = d.source c
  west : ∀ j, p.xConst = d.west j
  east : ∀ j, p.xConst+p.xSlope = d.east j
  south : ∀ i, p.yConst = d.south i
  north : ∀ i, p.yConst+p.ySlope = d.north i

theorem restriction_admits (p : ParentRT0) {d : Data} (h : p.Admitted d) : Admits d p.restrict := by
  have hor (i j : Fin 2) (r : ℝ) : horizontalComponent p.restrict i j r =
      p.xConst + p.xSlope*(lo i + (r+1)/4) := by
    rw [horizontalComponent, (p.coefficients i j).1, (p.coefficients i j).2.1]; ring
  have ver (i j : Fin 2) (r : ℝ) : verticalComponent p.restrict i j r =
      p.yConst + p.ySlope*(lo j + (r+1)/4) := by
    rw [verticalComponent, (p.coefficients i j).2.2.1, (p.coefficients i j).2.2.2]; ring
  constructor
  · intro i j
    rw [cellDivergence, (p.coefficients i j).2.1, (p.coefficients i j).2.2.2, ← h.source]
    ring
  · intro j; rw [hor, hor]; norm_num [lo]
  · intro i; rw [ver, ver]; norm_num [lo]
  · intro j; rw [hor, ← h.west]; norm_num [lo]
  · intro j; rw [hor, ← h.east]; norm_num [lo]
  · intro i; rw [ver, ← h.south]; norm_num [lo]
  · intro i; rw [ver, ← h.north]; norm_num [lo]

end ParentRT0
end
end Navier.HangingFaceFlux.RepairContract.PhysicalRT0

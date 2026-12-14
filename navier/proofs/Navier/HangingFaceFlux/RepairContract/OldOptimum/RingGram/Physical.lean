import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram.Physical.Axes

/-! Physical weak-gradient annihilation, Gram entries and RT₀ coupling for the five tests. -/

open MeasureTheory InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram

open TargetGap (rotatedGradient rotatedField Field Child lo hi box)
open PhysicalRT0 (fluxBasis fluxField fluxPiece centeredCoordinate)
open FrozenTrace (dot)
open FiniteComparison.SplitRT0 (coefficientIndex horizontalComponent verticalComponent)

noncomputable section

/-- The five tests are the rotated gradients of globally C² tensor streams. -/
def testField (i : Fin 5) : Field :=
  rotatedField (stream (testX i) (testY i)) (stream_smooth _ _)

theorem test_orthogonal {v q} (h : TargetGap.WeakGradient v q) (i : Fin 5) :
    ⟪testField i, q⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact h.inner_rotatedField_eq_zero _ (stream_smooth _ _) (fun _ => stream_support _ _)

/-- The rational stiffness entries pair the five physical rotated gradient fields. -/
theorem stiffness_inner (i j : Fin 5) : (S i j : ℝ) = ⟪testField i, testField j⟫_ℝ := by
  simp only [testField, stream_inner, window_mass, window_stiffness, S, Rat.cast_add, Rat.cast_mul]

private theorem coefficient_position (j : Fin 16) (c : Child) (k : Fin 4) :
    coefficientIndex c.1 c.2 k = j ↔ c = (cellX j, cellY j) ∧ k.val = j.val % 4 := by
  simp only [Fin.ext_iff, coefficientIndex, Prod.ext_iff, cellX, cellY]
  omega

private theorem cell_separated (c : Child) (f g : ℝ → ℝ) :
    (∫ z in (box c).cell, f z.re * g z.im) =
      (∫ x in lo c.1..hi c.1, f x) * (∫ y in lo c.2..hi c.2, g y) :=
  (box c).integral_separated f g

/-- On the supporting child the constant and affine modes give four separated products. -/
private theorem active_coupling (i : Fin 5) (j : Fin 16) :
    (∫ z in (box (cellX j, cellY j)).cell,
      dot (rotatedGradient (stream (testX i) (testY i)) z)
        (fluxPiece (Pi.single j 1) (cellX j, cellY j) z)) = (B i j : ℝ) := by
  let c := (cellX j, cellY j)
  let f := axisWindow (testX i)
  let g := axisWindow (testY i)
  let d := deriv f
  let e := deriv g
  have hindex (k : Fin 4) : coefficientIndex (cellX j) (cellY j) k = j ↔ k.val = j.val % 4 :=
    (coefficient_position j c k).trans (by simp [c])
  have hm : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
  rcases hm with hm|hm|hm|hm
  · simpa [dot, stream_rotatedGradient, fluxPiece, horizontalComponent, verticalComponent,
      Pi.single_apply, hindex, hm, B, c, f, e, g, window_mean, window_derivative_mean]
      using cell_separated c f e
  · calc
      _ = ∫ z in (box c).cell, (f z.re * centeredCoordinate c.1 z.re) * e z.im := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro z
        simp [dot, stream_rotatedGradient, fluxPiece, horizontalComponent, verticalComponent,
          Pi.single_apply, hindex, hm, c, f, e, g]
        ring
      _ = _ := by
        rw [cell_separated c (fun x => f x * centeredCoordinate c.1 x) e]
        simp [B, hm, c, f, e, g, window_centered, window_derivative_mean]
  · calc
      _ = ∫ z in (box c).cell, -(d z.re * g z.im) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro z
        simp [dot, stream_rotatedGradient, fluxPiece, horizontalComponent, verticalComponent,
          Pi.single_apply, hindex, hm, d, f, g]
      _ = _ := by
        rw [integral_neg, cell_separated c d g]
        simp [B, hm, c, d, f, g, window_mean, window_derivative_mean]
  · calc
      _ = ∫ z in (box c).cell, -(d z.re * (g z.im * centeredCoordinate c.2 z.im)) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro z
        simp [dot, stream_rotatedGradient, fluxPiece, horizontalComponent, verticalComponent,
          Pi.single_apply, hindex, hm, c, d, f, g]
        ring
      _ = _ := by
        rw [integral_neg, cell_separated c d (fun y => g y * centeredCoordinate c.2 y)]
        simp [B, hm, c, d, f, g, window_centered, window_derivative_mean]

/-- Each coupling entry uses the supporting physical half-square of the broken RT₀ basis mode. -/
theorem coupling_inner (i : Fin 5) (j : Fin 16) :
    (B i j : ℝ) = ⟪testField i, PhysicalRT0.fluxBasis j⟫_ℝ := by
  simp only [testField, rotatedField, fluxBasis, fluxField, TargetGap.inner_field]
  rw [Finset.sum_eq_single (cellX j, cellY j)]
  · exact (active_coupling i j).symm
  · intro c _ hc
    have hne (k : Fin 4) : coefficientIndex c.1 c.2 k ≠ j := fun h =>
      hc ((coefficient_position j c k).mp h).1
    simp [dot, fluxPiece, horizontalComponent, verticalComponent, hne]
  · simp

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram

import Navier.Grid3.VortexStretching.Counterexamples

/-! A common transverse shear can give both counterexample fields spanwise
variation. Its contribution to the difference in mean stretching sums to zero. -/

namespace Navier.Grid3.VortexStretching.ShearedCounterexample

open Finset NavierGrid3Source.cartesian.grid3
open FaceTable MomentumTransport PeriodicCurlHodge Counterexamples Navier.StretchingSource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section

def commonShear (g : Fin 3 → ℝ) : Faces layout → ℝ :=
  fun face =>
    let entry := FaceTable.decode layout admitted face
    if entry.1 = 2 then 0 else g (Coordinates.decode layout admitted entry.2).2.2

def velocityWithShear (g : Fin 3 → ℝ) (amplitude : ℝ) : Faces layout → ℝ :=
  velocity amplitude + commonShear g

private theorem shear_face (g : Fin 3 → ℝ) (i : Fin 3) (cell : Cells layout) :
    faceValue layout admitted (commonShear g) i cell =
      if i = 2 then 0 else g (Coordinates.decode layout admitted cell).2.2 := by
  simp only [faceValue, commonShear, FaceTable.decode_encode]

theorem face_at (g : Fin 3 → ℝ) (amplitude : ℝ) (i : Fin 3) (p : Point) :
    faceValue layout admitted (velocityWithShear g amplitude) i (cellAt p) =
      profile amplitude i p + (if i = 2 then 0 else g p.2.2) := by
  change faceValue layout admitted (velocity amplitude) i (cellAt p) +
    faceValue layout admitted (commonShear g) i (cellAt p) = _
  rw [Counterexamples.face_at, shear_face, Coordinates.decode_flatten]

private theorem shear_gradient (g : Fin 3 → ℝ) (i j : Fin 3) (cell : Cells layout) :
    centeredGradient layout admitted unitSpacing (commonShear g) i j cell =
      if i ≠ 2 ∧ j = 2 then centeredDifference g (Coordinates.decode layout admitted cell).2.2 else 0 := by
  fin_cases i <;> fin_cases j
  all_goals
    first | rw [centeredGradient_diagonal] |
      rw [centeredGradient_off_diagonal _ _ _ _ _ _ _ (by decide)]
    simp [edgeAverage, pairEdgeAnchors, forward, backward, shear_face, verticalIndex_shift,
      unitSpacing, centeredDifference]
  all_goals ring

private theorem shear_curl (g : Fin 3 → ℝ) (i : Fin 3) (cell : Cells layout) :
    let d := centeredDifference g (Coordinates.decode layout admitted cell).2.2
    centeredCurl layout admitted unitSpacing (commonShear g) i cell = ![-d, d, 0] i := by
  fin_cases i <;> simp [centeredCurl, shear_gradient]

theorem divergence_zero (g : Fin 3 → ℝ) (amplitude : ℝ) (cell : Cells layout) :
    divergence layout admitted unitSpacing (velocityWithShear g amplitude) cell = 0 := by
  have zeroShear : (∑ i, centeredGradient layout admitted unitSpacing (commonShear g) i i cell) = 0 := by
    simp [shear_gradient]
  rw [← trace_eq_divergence]
  simp only [velocityWithShear, centeredGradient_add, sum_add_distrib, zeroShear, add_zero]
  exact (trace_eq_divergence _ _ _ _ _).trans (velocity_divergence_zero _ _)

theorem centeredCurl_eq (g : Fin 3 → ℝ) (left right : ℝ) :
    centeredCurl layout admitted unitSpacing (velocityWithShear g left) =
      centeredCurl layout admitted unitSpacing (velocityWithShear g right) := by
  funext i cell
  simp only [velocityWithShear, centeredCurl_add, centeredCurl_velocity_eq left right]

theorem centeredGradient_squares_eq (g : Fin 3 → ℝ) (amplitude : ℝ) :
    (fun i j cell => centeredGradient layout admitted unitSpacing
      (velocityWithShear g (-amplitude)) i j cell ^ 2) =
      fun i j cell => centeredGradient layout admitted unitSpacing
        (velocityWithShear g amplitude) i j cell ^ 2 := by
  funext i j cell
  rw [← Coordinates.flatten_decode layout admitted cell]
  fin_cases i <;> fin_cases j <;>
    simp [velocityWithShear, centeredGradient_add, centeredGradient_at, shear_gradient,
      gradientProfile, mul_neg, neg_mul]

/-- Squared speed of the three oriented face values associated with each cell. -/
def anchoredSpeedSquared (u : Faces layout → ℝ) (cell : Cells layout) : ℝ :=
  ∑ i, faceValue layout admitted u i cell ^ 2

theorem anchoredSpeed_eq (g : Fin 3 → ℝ) (amplitude : ℝ) :
    anchoredSpeedSquared (velocityWithShear g (-amplitude)) =
      anchoredSpeedSquared (velocityWithShear g amplitude) := by
  funext cell
  rw [← Coordinates.flatten_decode layout admitted cell]
  simp [anchoredSpeedSquared, Fin.sum_univ_three, face_at, profile]
  ring

private theorem face_energy_sum (u : Faces layout → ℝ) :
    (∑ face, u face ^ 2) = ∑ cell, anchoredSpeedSquared u cell := by
  calc
    _ = ∑ i : Fin 3, ∑ cell : Cells layout, faceValue layout admitted u i cell ^ 2 := by
      have same := (Equiv.sum_comp (FaceTable.equivalence layout admitted).symm
        (fun face => u face ^ 2)).symm
      change (∑ face, u face ^ 2) = ∑ entry : Fin 3 × Cells layout,
        u (FaceTable.encode layout admitted entry) ^ 2 at same
      rw [Fintype.sum_prod_type] at same
      exact same
    _ = _ := sum_comm

theorem energy_eq (g : Fin 3 → ℝ) (volume amplitude : ℝ) :
    energy layout volume (velocityWithShear g (-amplitude)) =
      energy layout volume (velocityWithShear g amplitude) := by
  simp only [energy, face_energy_sum, anchoredSpeed_eq]

private theorem density_at (g : Fin 3 → ℝ) (amplitude : ℝ) (x : Fin 8) (y : Fin 4) (z : Fin 3) :
    density layout admitted unitSpacing (velocityWithShear g amplitude) (cellAt (x, y, z)) =
      density layout admitted unitSpacing (velocity amplitude) (cellAt (x, y, z)) +
        4 * amplitude * (alternating x * alternating y) *
          (centeredDifference verticalX x * verticalY y - verticalX x * centeredDifference verticalY y) *
          centeredDifference g z := by
  simp [density, contraction, Fin.sum_univ_three, velocityWithShear, centeredGradient_add,
    centeredCurl_add, centeredGradient_at, centeredCurl_at, gradientProfile, checker,
    shear_gradient, shear_curl, Coordinates.decode_flatten]
  ring

private theorem sum_centeredDifference (g : Fin 3 → ℝ) :
    (∑ z, centeredDifference g z) = 0 := by
  simp only [centeredDifference, div_eq_mul_inv, ← sum_mul, sum_sub_distrib,
    Equiv.sum_comp (finRotate 3) g, Equiv.sum_comp (finRotate 3).symm g, sub_self, zero_mul]

theorem mean_velocityWithShear (g : Fin 3 → ℝ) (amplitude : ℝ) :
    mean layout admitted unitSpacing (velocityWithShear g amplitude) = amplitude / 8 := by
  rw [← mean_velocity amplitude, mean, mean, Coordinates.cell_sum layout admitted,
    Coordinates.cell_sum layout admitted]
  change (∑ x : Fin 8, ∑ y : Fin 4, ∑ z : Fin 3,
    density layout admitted unitSpacing (velocityWithShear g amplitude) (cellAt (x, y, z))) / 96 =
    (∑ x : Fin 8, ∑ y : Fin 4, ∑ z : Fin 3,
      density layout admitted unitSpacing (velocity amplitude) (cellAt (x, y, z))) / 96
  simp only [density_at, sum_add_distrib, ← mul_sum, sum_centeredDifference, mul_zero, add_zero]

theorem halfPeriodFilter_velocityWithShear (g : Fin 3 → ℝ) (amplitude : ℝ) :
    halfPeriodFilter (velocityWithShear g amplitude) = velocity 0 := by
  apply faceValue_ext
  intro i cell
  have retained := congrArg (fun u => faceValue layout admitted u i cell)
    (halfPeriodFilter_velocity amplitude)
  rw [halfPeriodFilter_at] at retained ⊢
  have aligned (other : Cells layout) :
      faceValue layout admitted (velocityWithShear g amplitude) i other =
        faceValue layout admitted (velocity amplitude) i other +
          faceValue layout admitted (commonShear g) i other := rfl
  have sameIndex : (Coordinates.decode layout admitted (halfPeriod cell)).2.2 =
      (Coordinates.decode layout admitted cell).2.2 := by
    simp [halfPeriod, Function.iterate_succ_apply', verticalIndex_shift, show (0 : Fin 3) ≠ 2 by decide]
  rw [aligned, aligned, shear_face, shear_face, sameIndex, ← retained]
  ring

def spanwiseProfile (z : Fin 3) : ℝ := if z.val = 1 then 1 else 0

/-- A unit shear pulse gives genuine dependence on each of X, Y and Z. -/
theorem varies_on_every_axis (amplitude : ℝ) (direction : Fin 3) :
    let u := velocityWithShear spanwiseProfile amplitude
    ∃ (i : Fin 3) (cell : Cells layout),
      faceValue layout admitted u i (shift layout admitted direction true cell) ≠
        faceValue layout admitted u i cell := by
  dsimp only
  fin_cases direction
  · refine ⟨2, cellAt (0, 1, 0), ?_⟩
    rw [shift, Coordinates.neighbor_flatten]
    change faceValue layout admitted _ 2 (cellAt (1, 1, 0)) ≠ faceValue layout admitted _ 2 (cellAt (0, 1, 0))
    norm_num [face_at, profile, verticalX, verticalY]
  · refine ⟨2, cellAt (0, 0, 0), ?_⟩
    rw [shift, Coordinates.neighbor_flatten]
    change faceValue layout admitted _ 2 (cellAt (0, 1, 0)) ≠ faceValue layout admitted _ 2 (cellAt (0, 0, 0))
    norm_num [face_at, profile, verticalX, verticalY]
  · refine ⟨0, cellAt (0, 0, 0), ?_⟩
    rw [shift, Coordinates.neighbor_flatten]
    change faceValue layout admitted _ 0 (cellAt (0, 0, 1)) ≠ faceValue layout admitted _ 0 (cellAt (0, 0, 0))
    norm_num [face_at, profile, checker, alternating, spanwiseProfile, show (0 : Fin 3) ≠ 2 by decide]

end
end Navier.Grid3.VortexStretching.ShearedCounterexample
